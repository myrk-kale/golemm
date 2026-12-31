# golemm 0.1 • Demonstração de segurança

Esta demonstração usa [S01–S19](subset.pt-BR.md). O [teorema Golemm.soundness em Lean](lean.pt-BR.md) verifica o núcleo tipado de efeitos de memória e controle. O Z3 verifica duas projeções auxiliares. A passagem das construções de Go ao núcleo continua sendo um argumento em papel. O enunciado SG sobre os bytes do programa é mais amplo que o teorema verificado pelo Lean.

## 1. Enunciado e hipóteses

Sejam P os bytes do programa, A o alvo, Exec(P,A) o conjunto das execuções admitidas e pref(ρ) os prefixos finitos de uma execução ρ. Escreva B(π) para a união dos conjuntos de testemunhas das seis violações da seção 1 da especificação no prefixo π.

~~~text
Teorema SG
∀ P,A.  Aceita(P,A) ∧ H(A)
        ⇒ ∀ ρ ∈ Exec(P,A). ∀ π ∈ pref(ρ). B(π) = ∅
~~~

Cada violação é testemunhada por um evento ou um par de eventos. Logo uma violação em execução infinita também teria testemunha em algum prefixo finito.

**Base de confiança H(A).** Usamos o significado dos tipos, cópias, expressões, alocações, chamadas, operações de mapa, strings e canais da [especificação de Go](https://go.dev/ref/spec), restrita às construções disponíveis em go1.26, e as relações de ordem do [modelo de memória de Go](https://go.dev/ref/mem). Pressupomos o seguinte.

1. Os bytes executados correspondem ao julgamento. Resolução de nomes, tipos, constantes e tamanhos corresponde a Go no alvo. Compilador e máquina implementam essas operações e o modelo de memória. Não há interferência externa que escreva na memória do programa.
2. Uma alocação bem-sucedida oferece identidade lógica fresca e não nula, espaço e alinhamento adequados e inicialização prescrita. Uma operação que falha por recursos pode interromper a execução sem produzir uma referência inválida. O modelo não impõe memória infinita ao computador.
3. O runtime implementa cópias tipadas, mapas, strings imutáveis, crescimento de slices e canais conforme seus contratos. Em particular, comunicação entrega o valor correspondente e os mecanismos internos de sincronização protegem o estado do canal. Não expõe cabeçalhos, filas ou buckets para escrita bruta.
4. O gerenciador de memória mantém o significado das referências vivas, inclusive durante cópias, movimentação de pilha e suspensão. Pode aposentar somente uma identidade viva que já não seja alcançável para uso. Isso é uma hipótese sobre a implementação do gerenciamento automático. Sem ela, até um coletor que libera duas vezes um objeto inalcançável seria admissível e nenhuma regra sobre o fonte bastaria para excluí-lo.

São obrigações da prova mostrar que o programa só invoca essas operações com argumentos válidos, que nenhuma referência de uso fica invisível ao gerenciamento e que o próprio programa não pode liberar memória. Não se assume que o programa é livre de races ou que seus índices são válidos. Um defeito interno do runtime, um erro no futuro verificador ou uma divergência entre o que foi analisado e compilado exigem outras provas.

## 2. Máquina e predicados

Usamos identidades naturais positivas, com 0 reservado para nil. Uma configuração é

~~~text
σ = (G, O, Q, R, E)
G(g) = pilha de ativações, ponto de controle, temporários e estado de espera
O(o) = (vida, classe, dono, forma, conteúdo)
Q(c) = sequência de dados e operações pendentes do canal c
R    = raízes tipadas e suas referências alcançáveis
E    = eventos, ordem sequencial sb e ordem de sincronização sw
~~~

Vida percorre `inédita → viva → aposentada`. Os donos são identidades de goroutines frescas que nunca são recicladas. Cada ativação tem slots distintos para parâmetros e locais. Slots, células, buffers de slices e mapas são privados. Uma variável de canal é um slot privado que contém uma identidade de canal compartilhável. Bytes de strings já construídas são imutáveis. Um array armazenado por valor faz parte do objeto que o contém.

Uma raiz inclui qualquer valor ainda utilizável, inclusive um destino em avaliação, argumento em trânsito, temporário de retorno, chamada suspensa ou operação bloqueada. A identidade do slot de uma variável e a do objeto ao qual seu conteúdo se refere são distintas. Sair de uma função pode eliminar o slot de p e preservar o alvo de p por meio do valor retornado. A representação lógica de um slice vazio tem descritor não nulo e pode ter extensão zero, mesmo que o runtime compartilhe uma sentinela física. Nenhum elemento de extensão zero é acessível.

Para uma forma T, Path(T) é o menor conjunto contendo a raiz ε e os caminhos produzidos por:

~~~text
q : S       campo f:D em S                   ⇒ q.f : D
q : [N]D    0 ≤ j < N                        ⇒ q[j] : D
p : *D      alvo(p) = o                      ⇒ (o,ε) : D
s : []D     desc(s) = (o,n,c)    0 ≤ j < n   ⇒ (o,j) : D
x : string  0 ≤ j < len(x)                   ⇒ byte(x,j) : uint8, leitura
m : map[K]D k : K                            ⇒ consulta/atualização tipada em k
~~~

Para array e struct os sufixos são concatenados ao caminho anterior. Mapas são funções parciais finitas. Uma consulta ausente produz zero(D), sem ler um slot inexistente. O interno de append pode escrever na posição n se n for menor que a capacidade. Essa permissão não faz parte de Path para indexação pelo usuário.

Definimos `Val(g,T,v,σ)` por casos.

- Para escalar, v pertence ao domínio Go correspondente. Para string, qualquer representação compartilhada é imutável e seus bytes acessíveis estão vivos.
- Para struct ou array, todos os componentes são Val nos respectivos tipos, recursivamente.
- Para *D, v identifica uma célula viva de g com conteúdo Val de tipo D. Para []D, v descreve um buffer vivo de g com elementos D inicializados e `0 ≤ n ≤ c ≤ extensão ≤ MaxInt`. Para map[K]D, v identifica mapa vivo de g com domínio K e imagens D bem formadas.
- Para chan D, v identifica canal vivo, aberto, com mensagens do tipo D e capacidade válida. Uma espera em canal sem buffer é uma operação pendente, sem exigir que exista uma posição no buffer.

Como os conteúdos referenciados são dados, a definição termina por S05–S06. Em particular, Val de H ou C implica identidade positiva.

**Transições.** Escrevemos `σ —g,α→ σ′` para um passo de g. A avaliação de e produz leituras de slots e caminhos, seguida das operações puras de Go. Uma escrita substitui o valor do caminho resolvido. Uma chamada empilha slots frescos, um retorno transporta o resultado e desempilha. Uma criação inicia outra pilha. Envio e recepção transferem um dado via fila ou encontro, ou suspendem o participante. Conclusão de main pode truncar qualquer execução. São passos administrativos a criação de temporários, a saída de escopo e a coleta. As únicas operações de vida são

~~~text
o inédito, o > 0     alocação bem-sucedida   ⇒ O′(o) = viva com forma inicializada
O(o) viva, o ∉ R     aposentadoria           ⇒ O′(o).vida = aposentada
~~~

Cada transição altera apenas os componentes descritos. A ordem de avaliações segue as escolhas permitidas por Go. A prova usa a pureza dos operandos para cobrir qualquer dessas escolhas. Operações em valores compostos podem ser decompostas em acessos aos seus componentes. Não se presume atomicidade de cópia de struct, string ou slice.

## 3. Confinamento antes de usar consistência sequencial

**Lema 1 (transporte).** Se D é derivável, copiar um valor D entre g e h não transporta acesso a um objeto privado de g.

*Prova por indução na altura de D.* Inteiros e booleanos não têm referências. Uma string concede somente leitura de bytes imutáveis, e o destinatário tem seu próprio slot de string. Para [N]D, aplicar a hipótese em cada posição, e para S, em cada campo. A altura diminui pela aciclicidade. Nenhum outro construtor é D. Uma cópia de C concede operações de canal, sem expor o slot da origem ou um objeto privado no conteúdo. ∎

**Lema 2 (proveniência).** Cada operação ordinária sobre memória mutável de usuário só pode ser emitida pela goroutine que criou essa localização.

*Prova.* Considere os possíveis caminhos de obtenção de uma localização, ignorando valores numéricos e tomando todos os ramos possíveis. Um identificador mutável denota um slot da ativação corrente. Não há globais mutáveis, closures, acesso por endereço ou importação. Um seletor ou índice deriva sua base de um slot ou valor já obtido. A única origem primitiva de H é uma alocação da goroutine que executa a operação, inclusive realocação por append. Cópias, argumentos e retornos síncronos preservam a goroutine. H não pode ser conteúdo de uma célula de dados, mapa, array, mensagem ou struct. Os únicos caminhos entre goroutines são parâmetros de go e mensagens. S14 e o lema 1 excluem H nos dois. Uma referência de canal dá acesso somente às primitivas sincronizantes.

Formalmente, rotule cada origem privada em g com g. A propagação por uma aresta local preserva o rótulo. A projeção de rótulos privados por qualquer aresta entre goroutines é vazia. Por indução no comprimento de um caminho de propagação, todo rótulo de um operando privado em g é g. Um ciclo de chamadas não cria origem. Isso vale inclusive para índices ou condições arbitrários, sem escolher uma intercalação sequencial. Uma operação fora de faixa não é uma forma de obter outro objeto em Go. A seção 4 exclui também a própria tentativa. ∎

**Corolário 1 (data races).** Defina `hb = (sb ∪ sw)⁺`. Um conflito ordinário entre goroutines distintas sobre memória mutável contradiz o lema 2. Argumentos de go são avaliados na chamadora e a criação precede por sincronização o início da filha. A inicialização de bytes imutáveis precede suas leituras locais e sua publicação. Em cada salto para outra goroutine há criação ou envio sincronizado antes da conclusão da recepção correspondente. Pela transitividade de hb a inicialização precede as leituras remotas. Não há escrita posterior nesses bytes. Operações no canal em si são sincronizantes e não há close.

Dentro da mesma goroutine, operandos sem ordem fixada são somente leituras puras. A fase de escrita de uma atribuição sucede a avaliação necessária, e operações com efeito ocupam posições isoladas por S12–S13. Os demais conflitos locais seguem sb. Logo não existe par conflitante não ordenado com ao menos uma operação ordinária. A propriedade DRF-SC do modelo de Go permite então explicar os resultados por intercalações sequencialmente consistentes. Para a segurança dos prefixos basta um argumento mais local. Cada leitura ordinária privada observa a última escrita local segundo o requisito de visibilidade do modelo. Cada recepção concluída obtém o dado do envio correspondente. Assim a indução abaixo só depende da ordem local e da publicação dos dados, sem exigir uma ordem física total entre eventos independentes. ∎

## 4. Preservação

Usamos o seguinte invariante I(σ) em todo ponto de controle, com uma continuação tipada para cada avaliação em curso.

~~~text
I1  Cada slot observável e temporário satisfaz Val em seu tipo estático.
I2  Todo alvo privado acessível tem o dono da goroutine que o acessa.
I3  Todo caminho armazenado por uma avaliação em curso é válido e enraizado.
I4  Cada mensagem é D bem formado. Cada espera conserva raízes e tipos.
I5  F do ponto corrente é verdadeiro. Contadores protegidos são não negativos.
I6  Identidades aposentadas não são alcançáveis e nunca voltam a ser alocadas.
~~~

Slots em inicialização não estão no ambiente observável. Uma escrita composta em curso tem destino privado, com os componentes já escritos tipados e o restante inicializado ou ainda inacessível. Os temporários retêm as referências necessárias até o fim do uso. Para uma ativação suspensa, I5 refere-se aos fatos ainda exigidos no ponto da suspensão. O retorno que substitui um slot aplica S18 antes da próxima instrução.

**Base.** A entrada de main tem pilha fresca, sem parâmetros, fatos vazios, nenhuma referência de usuário, canal ou identidade aposentada. Constantes não têm slots mutáveis. Por indução em D, zero(D) é Val, pois os zeros escalares são definidos, a string vazia é válida e arrays e structs recebem zeros componente a componente. Isso justifica qualquer criação inicial de slots de dados. ∎

**Lema 3 (validade dos fatos).** Se os fatos de entrada valem e as escritas são as descritas pelas instruções, cada fato usado antes de uma leitura ou escrita é verdadeiro.

*Prova estrutural das transferências, com indução nas iterações.*

1. O conjunto vazio é verdadeiro em qualquer estado. Um teste reconhecido que entra no ramo verdadeiro observou ambas as comparações sobre as mesmas declarações, sem efeitos intermediários. Pelo lema 2 nenhuma outra goroutine pode substituir os slots observados. Logo o par adicionado satisfaz a desigualdade. Ramos falsos mantêm só as hipóteses prévias e junções descartam tudo.
2. Para um par que sobrevive a S18, nem i nem o comprimento da variável a mudaram. Um campo ou elemento não coincide com o slot inteiro de i ou com um descritor. Um array tem comprimento fixo. Um alias de slice pode alterar elementos, mas recebe uma cópia do descritor. Mesmo append por um alias não modifica o comprimento armazenado em a. Uma função não obtém o endereço de um slot do chamador, pois todo *D nasce de new e não há operador de endereço. Só o resultado atribuído pode substituir um desses slots e então o fato é removido. Mapas nunca são bases de fatos. Saída de escopo apenas retira pares.
3. Nos laços comuns cada entrada parte de vazio e reaplica a guarda se reconhecida. Para o laço contado, a primeira cabeça tem i = 0. Suponha `0 ≤ i ≤ MaxInt` na cabeça. Se entrou, `i < len(a) ≤ MaxInt`, portanto o par vale na entrada do corpo. O corpo pode invalidar o fato ao substituir a, mas não pode alterar i por S17 e pelo item 2. Se chegar ao pós-incremento, `0 ≤ i + 1 ≤ MaxInt` pelo comprimento **da entrada**. Não ocorre overflow. A próxima cabeça testa o comprimento atual. Retorno antecipado não executa o pós-incremento.
4. Composição sequencial usa a saída de um comando como entrada do próximo. Descarte de fatos dispensa provar implicações entre caminhos. Segue por indução que todos os pares usados valem. ∎

**Lema 4 (expressões e destinos).** Sob I e uma derivação de e ou L, a avaliação só emite acessos válidos. Ao produzir um resultado ele satisfaz Val, ou é um destino gravável de seu tipo.

*Prova por indução na derivação.*

- Literais e constantes vêm da tipagem Go. Variáveis vêm de I1, com slots privados. Agrupamento mantém a hipótese. Operadores só recebem dados e devolvem dados de seus tipos Go. O curto-circuito pode omitir uma avaliação já válida. Overflow permitido de inteiros produz outro valor do tipo e não concede uma prova de limite. Os divisores são não nulos. Concatenação cria bytes imutáveis ou reutiliza bytes imutáveis. len usa uma base válida e produz inteiro representável.
- O literal de struct inicializa cada componente uma vez por hipótese. O seletor tem campo direto existente e tipo declarado. Na forma de destino herda a permissão da base. Um *p usa I1 para obter célula positiva, viva e do tipo D, e I2 para obter a permissão. O valor lido já foi inicializado.
- O índice constante de array satisfaz S15. O variável satisfaz o lema 3. Para slice, `0 ≤ i < n ≤ c ≤ extensão` implica posição física válida, inclusive quando um alias guarda um comprimento diferente. Para string o resultado é um byte em faixa, sem destino gravável. Para array a posição pertence ao objeto. A composição com campos preserva o caminho. Todas as desigualdades são sobre os valores efetivamente representados.
- A consulta de mapa recebe mapa privado vivo e chave do tipo B. O valor está em Val ou vem do lema do zero. O destino de mapa só admite atualização tipada. Não se cria referência para uma posição interna que possa mover-se.

Nenhuma forma pura substitui slots. Uma pausa durante a avaliação conserva as raízes e nenhuma outra goroutine tem permissão para invalidar esses destinos. ∎

**Lema 5 (passo).** Se I(σ) e o próximo comando tem derivação, então todo passo admitido preserva I e não introduz uma violação de acesso, tipo ou vida.

*Prova por casos da última regra, usando os lemas 1–4.*

| Caso | Justificativa de preservação |
|---|---|
| Declaração sem inicializador | S13 exige D. Aplica-se o lema do zero. |
| new, make | Uma operação bem-sucedida produz identidade fresca positiva. Célula e buffer recebem zeros de D, comprimento e capacidade válidos. Mapa e canal começam vazios. A permissão inicial pertence à criadora, salvo o estado sincronizado de canal. |
| append | Seja o descritor (o,n,c). Se n < c, n é uma posição gravável já alocada, e n+1 ≤ c. O dado inserido satisfaz Val. Se n = c, um crescimento bem-sucedido fornece novo buffer com capacidade d ≥ n+1, copia [0,n) e escreve n. Uma falha não publica descritor. Em ambos os casos, aliases anteriores preservam tipo, vida e limites próprios. |
| Declaração inicializada, atribuição e atualização | Pelo lema 4 e pelo caso do lado direito, o valor tem o tipo do destino. Um destino composto só recebe e puro. Uma atribuição de H ou C substitui o descritor inteiro de um slot privado. A escrita de mapa preserva o domínio e o tipo das imagens. Incrementos e decrementos comuns escrevem inteiros e matam fatos afetados. |
| Chamada síncrona | Avaliar cada argumento pelo lema 4. Parâmetros frescos recebem cópias válidas na mesma goroutine. Continuam válidos os aliases privados. A nova ativação inicia com fatos vazios. A anterior fica suspensa com suas raízes. |
| Retorno e fim do corpo | Pelo lema 4 o resultado corresponde à assinatura. O resultado fica enraizado em trânsito antes de descartar os slots da ativação. Nenhum slot local é endereçável por outra ativação. Um objeto retornado continua alcançável. Uma função sem resultado apenas retoma a continuação ou conclui a goroutine. |
| go | Pelo lema 1 cada dado copiado satisfaz Val na filha. Cada canal continua vivo e aberto, com um novo slot privado para o handle. Criam-se pilha e identidade frescas. Nenhuma raiz para objeto privado da mãe passa à filha. |
| Envio, recepção, bloqueio | A fila aceita somente D. Um encontro direto e uma remoção de fila entregam um D válido pelo lema 1 e I4. O destino é um slot privado. Sem parceiro ou espaço, o participante fica suspenso com as raízes necessárias. Não há close nem recepção de handle. |
| Blocos, decisões e laços | As condições têm tipo bool pelo lema 4. O lema 3 preserva I5 nas arestas. Entradas e saídas de bloco criam ou removem somente nomes locais. |
| Coleta e fim de execução | Remover uma raiz não destrói outros aliases. Uma aposentadoria exige objeto vivo fora de R. Nenhum valor observável ou acesso pendente o menciona. Frescor impede reintrodução. O fim da execução não acrescenta acessos de usuário. |

A indução é no número de passos, sem supor término de funções. Em particular uma chamada recursiva usa apenas a assinatura e o caso de empilhar. A validade de cada resultado é exigida no passo de retorno que realmente ocorrer. Os casos cobrem S09–S18. Os demais requisitos ou limitam a entrada ou eliminam formas adicionais. ∎

## 5. As seis conclusões

Pela base e pelo lema 5, I vale ao longo de cada prefixo. Suponha uma primeira testemunha de violação.

1. **Data race.** O par contradiz o corolário 1, provado antes de usar DRF-SC.
2. **Corrupção.** O último evento precisaria alterar uma posição ou um tipo que não é o destino autorizado. Pelo lema 4 cada caminho existe e é gravável. Pelo lema 5 toda escrita conserva o tipo e a extensão do destino ou aloca nova extensão adequada. Nenhuma produção nomeia metadados brutos. Contradição.
3. **Desreferenciamento de nil.** O operando teria identidade zero. Por I1 e Val toda referência observável tem identidade positiva. O único zero implícito de variável ou elemento é de D. Não há outra origem. Contradição.
4. **Use-after-free.** O evento exigiria uma raiz para uma identidade já aposentada. Por I3 toda operação em curso tem raiz e por I6 nenhuma identidade aposentada tem raiz. A sintaxe não pode reconstruir uma referência a partir de um número. Contradição.
5. **Double-free.** Nenhuma transição de programa libera objetos explicitamente. A primeira aposentadoria muda a vida para aposentada. A segunda exigiria vida viva na mesma identidade, impossível por I6 e pelas regras de vida em H. Isso cobre a liberação lógica. A execução correta do coletor físico pertence a H.
6. **Acesso inválido.** Um primeiro acesso sem permissão, fora de faixa, sem inicialização, com tipo incorreto ou sem objeto vivo contradiz os lemas 3–5, inclusive para leituras e operações internas de cópia. Uma tentativa de indexar fora da faixa já contradiria S15 com o lema 3 antes de tocar a memória.

Portanto B(π) é vazio. Como P, A, ρ e π foram arbitrários, vale SG. ∎

**Corolário fail-closed.** Se um consumidor aceita somente mediante a derivação completa de S19, então toda entrada que ele aprova satisfaz SG sob H. A obrigação de correção do front-end é demonstrar `retorna_aprovação(P,A) ⇒ Aceita(P,A)`. O teorema não exige a recíproca. Ele também não justifica aprovar um programa porque nenhum diagnóstico foi emitido.

## 6. Verificações auxiliares com Z3

Executar na raiz do repositório com Z3. As duas saídas esperadas são `unsat`. Erro, ausência de resposta, timeout, unknown ou sat não validam a respectiva obrigação.

~~~sh
z3 formal/smt/lifetime.smt2
z3 formal/smt/views.smt2
~~~

### Projeção de vida e compartilhamento

[lifetime.smt2](../../formal/smt/lifetime.smt2) usa cláusulas de Horn. Fixe uma identidade arbitrária x e uma goroutine arbitrária A. B agrega todas as demais. A relação Obj guarda estágio, classe de canal, dois bits de presença de raiz e quatro bits históricos de leitura e escrita ordinárias. Reduzir todos os campos de um objeto a uma localização torna a condição de conflito mais forte. O estágio 0 representa identidade inédita, 1 viva e 2 aposentada.

A projeção de cada passo concreto é uma sequência finita, possivelmente vazia, de transições. Escreva πₓ,ₐ para a projeção que abstrai tudo salvo x e os dois grupos. Para toda configuração alcançável σ e passo σ → σ′ vale

~~~text
πₓ,ₐ(σ) →*Obj πₓ,ₐ(σ′).
~~~

Decompor um passo composto em criação, aquisição de raízes, uso e perda de raízes, nessa ordem quando dependentes. Para um objeto que não participa do passo, a sequência é vazia. Uma criação marca o lado criador. Cópias no mesmo lado conservam a presença. Pelo lema 1 só o canal cruza a divisão como referência compartilhável. Perder a última raiz de um lado limpa seu bit. Uma leitura ou escrita marca o histórico de quem tem raiz, sem testar vida ou exclusividade na regra de acesso. Canais não têm acessos ordinários ao seu estado. Bytes imutáveis são tratados no corolário 1 e slots que guardam strings ou canais são objetos privados. A coleta está sujeita ao contrato H4.

Se duas goroutines distintas tivessem conflito ordinário privado, escolher a primeira como A separaria as duas na projeção. Logo a consulta cobre qualquer quantidade de goroutines. A relação Bad também procura raízes nulas, raízes fora da vida, escape privado e aposentadoria inválida ou repetida. No comando `query Bad`, unsat significa que Bad é inalcançável no menor ponto fixo. A propriedade vale sem limite prefixado de passos.

### Projeção de índices e extensão

[views.smt2](../../formal/smt/views.smt2) verifica a negação de seis condições de indução sobre inteiros matemáticos. View relaciona tipo do armazenamento, tipo exposto, comprimento, capacidade e extensão inicializada. At representa a implicação entre a presença de um fato e a validade do índice. Head dá o intervalo do contador. Access exige tipo e limites lógico e físico. As constantes livres representam valores arbitrários.

| Obrigação | Passo coberto |
|---|---|
| init | Inicialização, célula, contador zero, ausência de fatos |
| indexOK | Uso de fato anterior e índice constante |
| transfer | Guarda, invalidação por troca de índice ou descritor e preservação quando ambos ficam iguais |
| counted | Entrada no corpo e representabilidade do incremento do contador protegido |
| reuse | Escrita em capacidade livre e validade do descritor devolvido |
| grow | Cópia do prefixo, nova posição e nova extensão após crescimento bem-sucedido |

O uso de inteiros matemáticos no incremento só é justificado porque counted prova o limite superior de 64 bits. Mudanças comuns de índice admitem um novo valor arbitrário e eliminam o fato. S17 e o lema 3 justificam aplicar counted ao contador de entrada. Em `check-sat`, unsat exclui uma valoração que falsifique qualquer obrigação.

**Limite das consultas.** O solver não lê Go. Os passos de ligação, cópia recursiva de dados, regras para campos e mapas, hipóteses de runtime e argumento de happens-before são parte da demonstração matemática. As consultas não verificam uma CLI. Os contratos de alocação e coleta são premissas também nos modelos.


### Controles de sensibilidade

Na validação desta edição com Z3 5.5.0, as duas consultas originais deram `unsat`. Cada alteração isolada abaixo deu `sat` em uma cópia temporária da consulta correspondente. Os testes servem para detectar consultas insensíveis à retirada de uma premissa. Não substituem a indução.

| Modelo | Mudança que admite uma testemunha |
|---|---|
| Vida | Permitir que uma referência privada seja copiada para o outro grupo |
| Vida | Admitir identidade zero na alocação |
| Vida | Permitir coleta de objeto ainda enraizado |
| Vida | Permitir nova aposentadoria a partir do estágio 2 |
| Vida | Transferir raiz privada de A para B sem simultaneidade, violando o confinamento histórico |
| Índices | Manter o fato após trocar o comprimento |
| Índices | Manter o fato após trocar o índice |
| Índices | Permitir i igual ao comprimento na entrada do corpo contado |
| Índices | Permitir append em posição igual à capacidade sem crescer |
| Índices | Alterar o tipo exposto ao reutilizar o buffer |

O quinto controle viola uma propriedade mais forte que a ausência de races. Uma transferência exclusiva com sincronização poderia ser segura em outro subconjunto. golemm 0.1 mantém o dono fixo durante toda a vida da alocação.
