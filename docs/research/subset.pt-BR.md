# golemm 0.1

Especificação normativa • Go 1.26 • análise estática de programa inteiro

Um programa passa se cada construção tiver uma derivação pelas regras abaixo. Uma construção desconhecida, uma obrigação sem prova ou uma análise incompleta impedem a aprovação. A [demonstração](proof.pt-BR.md) trata de todas as execuções permitidas e explicita o que se assume do ambiente. A [prova do núcleo em Lean](lean.pt-BR.md) identifica o projeto como Golemm. Os arquivos em [formal/smt/](../../formal/smt/) permitem reproduzir as duas verificações auxiliares com Z3.

Esta versão define um subconjunto de Go para computação concorrente fechada. Permite mutação, referências locais com aliases, alocação dinâmica, recursão, goroutines e comunicação. Ainda não permite importar uma biblioteca, ler uma requisição HTTP ou fazer chamadas de sistema. A CLI `golemm check` emite um certificado após a reprodução dos planos em Lean. Consulte os [limites da certificação](../verification.md).

## 1. Contrato

Para cada programa aceito, exigimos as seis propriedades abaixo em todo prefixo de execução. Uma localização é lógica, com identidade de alocação e caminho tipado. Reaproveitar o mesmo endereço físico para outra alocação cria outra identidade.

| Propriedade | Evento proibido |
|---|---|
| Ausência de data races | Dois acessos conflitantes à mesma localização, pelo menos um ordinário, sem ordem de happens-before. Um conflito exige ao menos uma escrita. |
| Ausência de corrupção de memória | Uma escrita fora do objeto, caminho, tipo ou permissão do destino, inclusive adulteração de descritores ou de metadados de execução. |
| Ausência de desreferenciamento de nil | Usar uma referência nula para acessar o objeto referenciado. Exige-se ainda que todo handle observável seja não nulo. |
| Ausência de use-after-free | Acessar uma identidade depois do fim da sua vida. |
| Ausência de double-free | Encerrar a vida da mesma identidade duas vezes. |
| Ausência de acessos inválidos | Ler ou escrever sem objeto vivo, sem permissão, com tipo ou caminho inválido, fora dos limites ou antes da inicialização. Inclui a tentativa de indexar fora do comprimento, mesmo quando Go a converteria em panic. |

O teorema cobre o comportamento do programa na semântica da linguagem. Não garante acerto do valor calculado, ausência de overflow aritmético, término, justiça, ausência de deadlock, vazamentos, exaustão de recursos nem ausência geral de panic. As hipóteses sobre compilador, runtime e máquina estão em proof.pt-BR.md. A versão não certifica um binário nem a implementação do front-end Go.

## 2. Unidade de aceitação

**S01.** A entrada é um conjunto finito não vazio e fechado de arquivos fonte Go explícitos, com bytes imutáveis durante a análise. Usar o perfil de linguagem go1.26, tipos e tamanhos de darwin/arm64 ou linux/amd64 ou linux/arm64, com int de 64 bits, implementação gc, sem experimentos, cgo ou instrumentação. Um alvo por julgamento. A referência de validação desta edição é Go 1.26.2. Registrar o alvo, a versão exata da ferramenta, a edição golemm e a lista de arquivos com seus conteúdos ou identificadores vinculados aos bytes. Uma mudança exige novo julgamento.

**S02.** Um único pacote main, uma única função main sem parâmetros nem resultados. Só se admitem arquivos regulares com nome que corresponda a `^[A-Za-z][A-Za-z0-9]*[.]go$`, sem sufixos de seleção. O conjunto deve coincidir com o de fontes compiladas. Rejeitar seleção condicional, arquivos extras de código no pacote, testes, overlays, geração durante a análise, assembly, objetos, symlinks, diretivas de compilador, de linha ou de build. Para tornar a delimitação objetiva, só se admitem comentários de linha com espaço ASCII após as duas barras e sem continuação, ou a linha de comentário vazia. Nenhum comentário tem efeito semântico. Não há imports, init, variáveis de pacote nem código externo vinculado pelo usuário. O runtime padrão implícito é parte da base de confiança.

**S03.** Exigir parsing completo e tipagem Go válidos sem recuperação de erros, símbolos resolvidos e corpos disponíveis. Verificar *todos* os nós de todos os arquivos, inclusive funções não chamadas e ramos constantes. A gramática abaixo descreve a árvore sintática já resolvida. Cada ocorrência de x, a, i, p, m, s ou c nas produções de variável deve resolver para uma variável. A gramática restringe a de Go por interseção. Onde o texto não dá uma produção ou regra, rejeitar. Não há extensões por similaridade de sintaxe, anotações de confiança ou exceções por nome.

**S04.** Identificadores declarados usam letras ASCII, dígitos e sublinhado, começando por letra. Nenhuma declaração sombreia um nome visível ou predefinido. Nomes em funções distintas ou em blocos irmãos podem coincidir. Campos são nomes diretos únicos no respectivo struct. Não há identificador em branco. Resolver cada uso pela identidade da declaração, incluindo os predefinidos. Parênteses de agrupamento, espaços e pontos e vírgulas sintáticos de Go são transparentes. Não se admitem instruções vazias explícitas.

## 3. Tipos e valores

A notação usa D para dados, H para referências privadas e C para canais. Os parâmetros das produções devem satisfazer exatamente as categorias indicadas.

~~~text
I ::= int | int8 | int16 | int32 | int64 | uint | uint8 | uint16 | uint32 | uint64
B ::= bool | string | I
D ::= B | [N]D | S
S ::= nome de um struct de dados declarado no pacote
H ::= *D | []D | map[B]D
C ::= chan D
T ::= D | H | C
~~~

**S05.** N é um literal inteiro decimal entre 1 e 2147483647. Um struct é declarado por `type S struct { f D; ... }`, com um ou mais campos nomeados, um por declaração, sem tags nem incorporação. O grafo de dependência entre structs é acíclico, inclusive através de arrays. Exigir tamanhos e offsets representáveis e aceitos para o alvo. Nenhum outro tipo nomeado ou alias. Em particular, proíbem-se uintptr, interfaces, tipos função, variádicos, parâmetros de tipo e genéricos.

**S06.** Dados são fechados recursivamente. Um valor D nunca contém H nem C, nem na chave de um mapa, campo privado, array interno ou caminho indireto. Strings têm semântica de bytes imutáveis. A implementação pode compartilhar sua representação somente para leitura. D pode ser copiado entre goroutines. H permite aliases livremente dentro da mesma goroutine. C pode ser compartilhado entre goroutines por argumento de chamada. Um canal só transporta D.

**S07.** Declarações no pacote são exclusivamente os structs acima, funções e constantes individuais `const x B = e`, com e constante de Go no fragmento puro abaixo. Não há iota. Uma função é `func f(x T, ...) R { ... }` com zero ou mais parâmetros nomeados individualmente e R ausente ou um único T sem nome. Sem métodos, closures, declarações sem corpo ou valores função. Recursão direta e mútua são permitidas. Verificar assinaturas antes dos corpos. Uma função pode receber e devolver H em chamadas síncronas.

**S08.** Para cada posição com tipo esperado, exigir identidade de tipos Go ou uma constante sem tipo representável e atribuível conforme Go. Na inferência de declarações curtas, aplicar o tipo padrão Go a constantes sem tipo e exigir T. Tipos intermediários de valores em execução pertencem a T. Constantes intermediárias seguem a aritmética constante de Go. Sem conversões explícitas, coerções por interface ou reinterpretar bytes.

## 4. Expressões e locais

Variáveis x, a, i, p, m, s, c são identificadores simples, com tipos conforme cada regra. Expressões e são puras no sentido de que não modificam variáveis, objetos privados ou canais. Ler um mapa privado é permitido.

~~~text
e ::= literal | true | false | constante | x | (e)
    | unário e | e binário e | len(x)
    | e.f | *p | a[j] | m[e] | S{f: e, ...}
j ::= constante inteira de Go no fragmento | variável i de tipo int
L ::= x | *p | a[j] | L.f
r ::= e | new(D) | make([]D, n) | make(map[B]D)
    | make(chan D) | make(chan D, n) | append(s, e)
    | f(e, ...) | <-c
~~~

**S09.** Literais são inteiros decimais sem separadores (0 ou primeiro dígito não zero) e strings Go, interpretadas ou cruas. Operadores unários permitidos são `!`, `+`, `-` e `^`. Binários são `+ - * / % & | ^ &^ == != < <= > >= && ||`. Exigir operandos de dados e operação definida por Go. Para `/` e `%`, o divisor é constante inteira não zero. Comparações só entre dados. `len` só em variável de tipo array, slice, string ou mapa. Lógica de curto-circuito de Go, sem inferir fatos entre operandos. Um literal de struct especifica todos os campos exatamente uma vez, por nome, com valor do tipo do campo. Sem outros literais compostos.

**S10.** `e.f` exige que e já seja um struct de dados com campo direto f. `*p` exige p de tipo *D, com resultado D. Usar `(*p).f` para um campo. Não há desreferenciamento automático, aritmética de ponteiros, operador de endereço, slicing ou conversão de string em memória gravável. `a[j]` só em variável array, slice ou string, sob S15–S18. Indexar string lê um uint8. `m[e]` exige mapa e chave do tipo da chave, retorna D ou o zero de D se ausente. Não se admite forma de dois resultados.

**S11.** Um local L precisa ser gravável em Go. `a[j]` em L exige array ou slice. `L.f` exige local struct com campo direto. Escritas de mapa têm instrução própria. Um local de tipo H ou C é necessariamente uma variável inteira. O tipo de cada escrita coincide com o do destino. Um descritor não admite escrita parcial.

**S12.** Os casos de r além de e só aparecem como inicializadores ou lados direitos completos nas posições admitidas em S13. n é literal decimal de 0 a 2147483647, representável, tamanho válido em Go para o alvo. `make([]D,n)` cria comprimento e capacidade n. `new(D)` cria célula inicializada com zero de D. `make` de mapa cria mapa vazio e de canal cria canal aberto, sem buffer se a capacidade for zero. `append(s,e)` acrescenta exatamente um D a um slice []D e devolve o novo descritor. `<-c` recebe D de chan D. `f` é sempre uma função estática do pacote, com aridade e tipos exatos e um resultado em posição de valor. Argumentos são e, nunca outra operação com efeito.

## 5. Instruções e concorrência

~~~text
bloco ::= { instrução ... }
instrução ::= bloco | var x D | var x T = r | x := r
            | x = r | L = e | m[e] = e | x++ | x--
            | f(e, ...) | go f(e, ...) | c <- e
            | if e bloco [else bloco]
            | for bloco | for e bloco
            | for i := 0; i < len(a); i++ bloco
            | return | return e
~~~

**S13.** Toda declaração curta cria uma variável nova. Apenas D pode ser declarado sem inicializador. Chamamos de handle o descritor completo de tipo H ou C. Toda origem de H ou C precisa ser uma construção de S12 do tipo correto, uma cópia, um parâmetro ou um resultado garantido pelas regras. `nil` é proibido. O lado esquerdo de uma atribuição com efeito no lado direito é um identificador simples. Uma escrita de mapa exige chave B e valor D do tipo correto. Incremento e decremento só em variável inteira. Condições são booleanas. Retornos correspondem à assinatura. Chamadas como instrução são sem resultado. Atribuições múltiplas, operações compostas e todo controle ausente da gramática ficam de fora, inclusive defer, select, range, break, continue e goto.

**S14.** `go f(...)` exige função sem resultado cujos parâmetros são todos D ou C. Avaliar argumentos na goroutine chamadora e inicializar variáveis distintas na filha. É permitido passar `*p` quando o resultado é D. É proibido passar o próprio p, um slice ou um mapa. `c <- e` exige c de tipo chan D e expressão D correspondente. Não existem close, canais de canais, cópias de referências privadas por mensagem nem funções anônimas. O único estado mutável compartilhável é o estado abstrato de canais, acessível exclusivamente por operações de sincronização. A variável que guarda o canal continua privada.

## 6. Prova estática de índices

**S15.** Em cada ponto há um conjunto finito F de pares de identidades (i,a). Seu significado é `0 <= valor(i) < len(valor(a))` naquele ponto. Só se formam pares com i variável int e a variável array, slice ou string. Na entrada de cada função F é vazio. Um índice constante é aceito apenas para array e apenas quando o valor matemático está em [0,N). Um índice variável é aceito exatamente quando (i,a) pertence a F. A regra vale também em argumentos, condições, índices de leitura embutidos em chaves, destinos e expressões avaliadas antes de go. Mapas usam S10.

**S16.** Para `if`, verificar primeiro toda a condição em F. Se ela for exatamente `0 <= i && i < len(a)`, verificar o bloco verdadeiro com F acrescido de (i,a). Nos demais casos usar F. O bloco falso recebe F original. Na saída de qualquer if usar o conjunto vazio, mesmo sem else. A forma sintática da guarda usa o literal 0 e as mesmas declarações, após remover parênteses. Não se inferem desigualdades equivalentes.

**S17.** Ao entrar num laço descartar todos os fatos. Em `for e` verificar a condição no conjunto vazio e usar no corpo apenas o fato de uma guarda reconhecida por S16, se houver. Em `for {}` iniciar o corpo sem fatos. No laço contado da gramática, i é uma nova variável int, a é array, string ou slice e as identidades devem coincidir nas três cláusulas. Iniciar cada corpo com (i,a), **proibindo qualquer escrita em i no corpo inteiro**, inclusive em blocos internos. A prova de não overflow do pós-incremento está em proof.pt-BR.md. Ao sair de qualquer laço descartar todos os fatos.

**S18.** Verificar todas as leituras e destinos no estado de entrada da instrução. Depois de substituir uma variável x, inclusive por incremento, decremento, resultado de chamada, append ou recepção, remover de F todos os pares que mencionam x. Escrever somente em elemento, campo, célula ou entrada de mapa preserva F. Chamadas síncronas não recebem endereços de variáveis do chamador. Em um bloco sequencial, compor transferências na ordem escrita, removendo fatos sobre nomes que saem de escopo. Outras instruções preservam F. Após return usar F vazio para verificar texto inalcançável. Nenhuma hipótese flui de volta por uma aresta de laço.

## 7. Veredito

Escrevemos `Γ;F ⊢ e : T` quando uma produção de expressão se aplica e todos os seus operandos têm derivações com os tipos e as condições laterais acima. Analogamente `Γ;F ⊢ L : loc T` e `Γ;F ⊢ r ⇒ T`. Γ contém declarações resolvidas, assinaturas, tipo de retorno e variáveis de controle protegidas. O julgamento `Γ;F ⊢ comando ⇒ F′` segue a gramática e as transferências de S13–S18 com extensão lexical de Γ. Estas regras formam a menor relação fechada pelas produções, sem regra de subsunção.

~~~text
S01–S04(P, alvo)    S05–S08(Γ,P)    cada inicializador constante é derivável
para toda função f de P, Γ com os parâmetros de f ; ∅ ⊢ corpo(f) ⇒ Ff
────────────────────────────────────────────────────────────────────────────
                              Aceita(P, alvo)
~~~

**S19.** A única saída positiva é uma derivação completa desse julgamento para a entrada exata. Violação conhecida implica rejeição. Ausência de evidência, nó futuro, alvo desconhecido, dependência não resolvida, diagnóstico parcial, cancelamento, timeout, falha interna ou inconsistência da entrada implicam análise inconclusiva, que também bloqueia. Uma aprovação anterior não cobre outro conjunto de bytes. O consumidor precisa de uma resposta positiva completa para a entrada atual. Não existe aprovação por silêncio.

A decisão ideal termina sobre entradas finitas bem formadas. A checagem de dependências de tipos visita um grafo finito, assinaturas eliminam expansão recursiva de chamadas e a análise de fatos visita cada construção sem desenrolar laços. O custo de constantes e tipos pode esgotar um orçamento real. Aplica-se S19.

## 8. Programa aceito

~~~go
package main

type Result struct {
    total int
}

func sum(seed int, out chan Result) {
    p := new(int)
    values := make([]int, 0)
    values = append(values, seed)
    values = append(values, seed + 1)
    for i := 0; i < len(values); i++ {
        *p = *p + values[i]
    }
    out <- Result{total: *p}
}

func main() {
    out := make(chan Result, 2)
    go sum(4, out)
    go sum(9, out)
    first := <-out
    second := <-out
    totals := make(map[int]int)
    totals[0] = first.total + second.total
}
~~~

Cada chamada de sum cria sua própria célula e seu próprio buffer. O laço introduz (i,values). A escrita em *p preserva o fato. O envio transfere apenas um struct de int. O mapa pertence a main. A ordem das duas mensagens pode variar.

| Alteração ou fragmento em contexto bem tipado | Primeira obrigação que falha |
|---|---|
| Acrescentar campo `items []int` a Result | S05, o campo não é D |
| Mudar sum para receber `p *int` e passar o ponteiro por go | S14, parâmetro privado |
| Declarar `var p *int` antes de atribuir | S13, zero de H proibido |
| Usar `values[i]` depois de `values = make([]int, 0)` no laço | S18 remove o par exigido por S15 |
| Incrementar i no corpo do laço contado | S17, variável protegida |
| Usar `a[0]` com a variável a do tipo slice e tamanho conhecido pelo leitor | S15, a regra de constante só cobre array |
| Usar `go func(){...}()` mesmo sem captura | S07 e S14, alvo não declarado |
| Importar uma biblioteca, inclusive da distribuição Go | S02, código fora da unidade fechada |

A rejeição pode ser conservadora. Uma nova construção precisa de regra de tipagem, caso de preservação, prova de confinamento e de acesso válido antes de entrar nesta edição.
