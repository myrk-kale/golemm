package check

import (
	"go/ast"
	"go/types"
	"sort"

	"github.com/myrk-kale/golemm/internal/loader"
)

type ExternalCall struct {
	Site       int
	BoundaryID int
	Package    string
	Symbol     string
	Arguments  []Role
	ReturnRole *Role `json:",omitempty"`
	Spawn      bool
}

func isAnyInterface(t types.Type) bool {
	iface, ok := types.Unalias(t).(*types.Interface)
	return ok && iface.NumMethods() == 0 && iface.IsMethodSet()
}

func (c *checker) isVerifiedDataType(t types.Type) bool {
	t = types.Unalias(t)
	if basic(t) {
		return true
	}
	switch x := t.(type) {
	case *types.Array:
		return x.Len() > 0 && x.Len() <= (1<<31-1) && c.isVerifiedDataType(x.Elem())
	case *types.Named:
		if !c.isInternalPkg(x.Obj().Pkg()) {
			return false
		}
		st, ok := x.Underlying().(*types.Struct)
		if !ok || st.NumFields() == 0 {
			return false
		}
		for i := 0; i < st.NumFields(); i++ {
			if !c.isVerifiedDataType(st.Field(i).Type()) {
				return false
			}
		}
		return true
	}
	return false
}

func (c *checker) isVerifiedType(t types.Type) bool {
	t = types.Unalias(t)
	if c.isVerifiedDataType(t) {
		return true
	}
	switch x := t.(type) {
	case *types.Pointer:
		return c.isVerifiedDataType(x.Elem())
	case *types.Slice:
		return c.isVerifiedDataType(x.Elem())
	case *types.Map:
		return basic(types.Unalias(x.Key())) && c.isVerifiedDataType(x.Elem())
	case *types.Chan:
		return x.Dir() == types.SendRecv && c.isVerifiedDataType(x.Elem())
	}
	return false
}

func (c *checker) inferPureBoundary(pkgPath string, fn *types.Func) (loader.Boundary, bool) {
	sig := fn.Type().(*types.Signature)
	nParams := sig.Params().Len()
	modes := make([]loader.ArgMode, 0, nParams)
	for i := 0; i < nParams; i++ {
		pt := types.Unalias(sig.Params().At(i).Type())
		if sig.Variadic() && i == nParams-1 {
			sl, ok := pt.(*types.Slice)
			if !ok {
				return loader.Boundary{}, false
			}
			pt = types.Unalias(sl.Elem())
		}
		if !isAnyInterface(pt) && !c.isVerifiedDataType(pt) {
			return loader.Boundary{}, false
		}
		modes = append(modes, loader.ArgData)
	}
	ret := loader.RetNone
	if sig.Results().Len() == 1 && c.isVerifiedDataType(sig.Results().At(0).Type()) {
		ret = loader.RetData
	}
	return loader.Boundary{
		ID:         loader.BoundaryID(pkgPath, fn.Name()),
		Package:    pkgPath,
		Symbol:     fn.Name(),
		Args:       modes,
		Variadic:   sig.Variadic(),
		Return:     ret,
		AllowSpawn: false,
		Inferred:   true,
	}, true
}

func contractArgMode(b loader.Boundary, idx int) (loader.ArgMode, bool) {
	if !b.Variadic {
		if idx >= len(b.Args) {
			return "", false
		}
		return b.Args[idx], true
	}
	if len(b.Args) == 0 {
		return "", false
	}
	if idx < len(b.Args)-1 {
		return b.Args[idx], true
	}
	return b.Args[len(b.Args)-1], true
}

func (c *checker) invokeExternal(call *ast.CallExpr, fn *types.Func, spawn, result bool) {
	if call.Ellipsis.IsValid() {
		c.reject(call, "S12", "variadic expansion is not supported")
	}
	pkgPath := fn.Pkg().Path()
	key := loader.BoundaryKey{Package: pkgPath, Symbol: fn.Name()}
	contract, ok := c.prog.ExplicitBoundaries[key]
	if !ok {
		inferred, pure := c.inferPureBoundary(pkgPath, fn)
		if !pure {
			c.reject(call, "S20", "external call "+pkgPath+"."+fn.Name()+" requires an explicit boundary contract")
		}
		contract = inferred
	}
	sig := fn.Type().(*types.Signature)
	if !contract.Variadic {
		if len(call.Args) != len(contract.Args) {
			c.reject(call, "S20", "external call argument count does not match boundary contract")
		}
	} else if len(call.Args) < len(contract.Args)-1 {
		c.reject(call, "S20", "external call has fewer arguments than required by boundary contract")
	}
	if spawn && !contract.AllowSpawn {
		c.reject(call, "S20", "launching external call "+pkgPath+"."+fn.Name()+" requires allow_spawn in boundary contract")
	}

	ext := ExternalCall{
		Site:       int(call.Pos()),
		BoundaryID: contract.ID,
		Package:    pkgPath,
		Symbol:     fn.Name(),
		Spawn:      spawn,
	}

	for j, arg := range call.Args {
		mode, ok := contractArgMode(contract, j)
		if !ok {
			c.reject(arg, "S20", "argument exceeds boundary contract arity")
		}
		argType := types.Unalias(c.info.TypeOf(arg))
		if !c.isVerifiedType(argType) {
			c.reject(arg, "S20", "argument type cannot cross the trust boundary")
		}
		r := role(argType)
		ext.Arguments = append(ext.Arguments, r)
		c.expr(arg)

		// Check parameter type compatibility for empty interface (any): never pass handles through any.
		var paramType types.Type
		if sig.Variadic() && j >= sig.Params().Len()-1 {
			paramType = types.Unalias(sig.Params().At(sig.Params().Len() - 1).Type().(*types.Slice).Elem())
		} else if j < sig.Params().Len() {
			paramType = types.Unalias(sig.Params().At(j).Type())
		}
		if paramType != nil && isAnyInterface(paramType) && r != Value {
			c.reject(arg, "S20", "handles cannot be boxed into any across the trust boundary")
		}

		switch mode {
		case loader.ArgData:
			if r != Value {
				c.reject(arg, "S20", "boundary contract requires pure data argument (got handle)")
			}
		case loader.ArgBorrow:
			if r != Private {
				c.reject(arg, "S20", "boundary contract borrow mode requires a private handle")
			}
			if spawn {
				c.reject(arg, "S14", "private references cannot cross a goroutine boundary")
			}
			v := c.variable(arg)
			c.emit(".atom (.alias " + reg(v) + " " + temporary(v, arg.Pos()) + ")")
		case loader.ArgChannel:
			if r != Channel {
				c.reject(arg, "S20", "boundary contract channel mode requires a data channel")
			}
			v := c.variable(arg)
			if spawn {
				c.transfer(v, arg.Pos())
			} else {
				c.emit(".atom (.alias " + reg(v) + " " + temporary(v, arg.Pos()) + ")")
			}
		default:
			c.reject(arg, "S20", "unsupported boundary argument mode")
		}
	}

	if result {
		if sig.Results().Len() != 1 {
			c.reject(call, "S20", "external call used as value must return a single result")
		}
		retType := types.Unalias(sig.Results().At(0).Type())
		if !c.isVerifiedType(retType) {
			c.reject(call, "S20", "external return type is outside the verified type grammar")
		}
		rr := role(retType)
		switch rr {
		case Value:
			if contract.Return != loader.RetData {
				c.reject(call, "S20", "boundary contract must declare return: data for "+pkgPath+"."+fn.Name())
			}
		case Private:
			if contract.Return != loader.RetFreshHandle {
				c.reject(call, "S20", "external handle return requires explicit return: fresh_handle boundary contract")
			}
		case Channel:
			if contract.Return != loader.RetFreshChannel {
				c.reject(call, "S20", "external channel return requires explicit return: fresh_channel boundary contract")
			}
		}
		ext.ReturnRole = &rr
	}

	c.usedBoundaries[key] = contract
	c.result.ExternalCalls = append(c.result.ExternalCalls, ext)
}

func (c *checker) finalizeBoundaries() {
	if len(c.usedBoundaries) == 0 && len(c.prog.ExplicitBoundaries) == 0 {
		return
	}
	merged := make(map[loader.BoundaryKey]loader.Boundary, len(c.usedBoundaries)+len(c.prog.ExplicitBoundaries))
	for k, b := range c.prog.ExplicitBoundaries {
		merged[k] = b
	}
	for k, b := range c.usedBoundaries {
		merged[k] = b
	}
	out := make([]loader.Boundary, 0, len(merged))
	for _, b := range merged {
		out = append(out, b)
	}
	sort.Slice(out, func(i, j int) bool {
		if out[i].Package != out[j].Package {
			return out[i].Package < out[j].Package
		}
		return out[i].Symbol < out[j].Symbol
	})
	c.result.Boundaries = out
}
