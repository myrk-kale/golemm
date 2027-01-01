#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d "${TMPDIR:-/tmp}/golemm.XXXXXXXX")
trap 'rm -f "$build"/Golemm/*.olean "$build"/audit.txt; rmdir "$build/Golemm" "$build"' EXIT
mkdir "$build/Golemm"
export LEAN_PATH="$build"
lean --version
for name in Model Data Preservation Access Trace Safety Regions Control Replay Frontend Values Examples; do
  echo "Golemm.$name"
  lean -DwarningAsError=true -o "$build/Golemm/$name.olean" "Golemm/$name.lean"
done
lean -DwarningAsError=true --trust=0 Audit.lean >"$build/audit.txt" || {
  cat "$build/audit.txt"
  exit 1
}
cat "$build/audit.txt"
python3 - "$build/audit.txt" <<'PY'
import pathlib
import re
import sys

required = {"Replay.certified", "Replay.linkage",
            "Frontend.boundariesVerified", "Frontend.goCall_recorded", "Frontend.goExtCall_recorded",
            "Frontend.deferCall_recorded", "Frontend.deferExtCall_recorded",
            "Frontend.sendMove_consumes_handle",
            "Frontend.methodCallback_no_private_capture", "Frontend.closureCallback_no_private_capture",
            "Frontend.goCall_no_private_escape", "Frontend.goExtCall_no_private_escape",
            "Frontend.callbacks_verified",
            "Frontend.frontend_sound", "Frontend.translation_valid", "Frontend.func_translation_valid",
            "soundness", "SG", "transport", "publication",
            "Examples.trafficSafe", "Examples.unsafeRejected",
            "Examples.noUseAfterMove", "Examples.noMoveAfterAlias",
            "siblings", "Examples.loopSafe",
            "fieldStore", "noMessageReference"}
approved = {"propext", "Quot.sound", "Classical.choice"}
output = pathlib.Path(sys.argv[1]).read_text()
for theorem in required:
    m = re.search(r"'Golemm\." + re.escape(theorem) +
                  r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", output)
    if m is None:
        sys.exit(f"Missing audit for {theorem}")
    if m[1]:
        extra = {a.strip() for a in m[1].split(",")} - approved
        if extra:
            sys.exit(f"{theorem} depends on {sorted(extra)}")
PY
