# Golemm 0.1 • Prova em Lean

**Resultado.** O kernel do Lean 4.14.0 verificou `Golemm.soundness`. Para cada programa tipado da linguagem de efeitos definida aqui, toda execução finita a partir do estado inicial satisfaz as seis propriedades de `Six`. A demonstração é por indução, sem cota de passos ou de goroutines. Um contraexemplo em execução infinita teria uma testemunha em um prefixo finito.

A [especificação](subset.pt-BR.md) recebe o nome golemm. O namespace em Lean é Golemm. A [demonstração em papel](proof.pt-BR.md) fala também de programas Go concretos. O limite entre os dois enunciados está na seção 4 abaixo.

## 1. Reprodução

Com Elan, Python 3 e um shell POSIX, executar a partir da raiz do repositório.

~~~sh
cd formal/lean
sh verify.sh
~~~

O arquivo `lean-toolchain` fixa a versão. Basta a biblioteca que acompanha o Lean. O script constrói todos os módulos em um diretório temporário vazio, trata avisos como erros, revalida as importações com `--trust=0` e imprime os axiomas dos resultados selecionados. A verificação falha se um resultado esperado estiver ausente ou se a lista contiver um axioma fora de `propext`, `Classical.choice` e `Quot.sound`. São os princípios padrão de extensionalidade proposicional, escolha clássica e quocientes do Lean. Não há `sorry`, `admit`, axiomas do projeto, Mathlib, chamadas ao Z3 ou resultado de teste usado como premissa.

O kernel ainda precisa estar correto. As definições também precisam representar o que queremos afirmar. Uma checagem bem-sucedida não decide se escolhemos as definições certas.

## 2. Teorema principal

Em `Golemm/Control.lean`, o enunciado, com os parâmetros implícitos omitidos, tem esta forma.

~~~text
Bodies D →
Typed D S empty main r →
Execution D h main a s log →
  Six h log ∧
  ∃ f, Typed D S f a r ∧ ∀ k, f.active k →
    0 < (s.reg k).id ∧ s.life (s.reg k).id = live
~~~

- `Bodies` exige derivação estática de cada corpo sob sua assinatura. A regra de chamada usa a assinatura. Não exige que a função termine.
- `Typed` exige uma derivação para o programa inicial com fatos vazios. Inclui os dois ramos de uma escolha. Um laço precisa restaurar o invariante de entrada. Os dois ramos paralelos precisam ter conjuntos disjuntos de identidades de goroutine.
- `Execution` combina um passo de controle e um de memória. Também permite coleta entre passos. Não consulta a derivação estática. Uma tentativa de acesso inválido aparece no histórico de um programa sem tipagem.
- O histórico começa pelo evento mais recente. O resultado inclui tipagem residual, referências ativas positivas e vivas e os seis predicados abaixo.

| Propriedade | O que a conclusão exige |
|---|---|
| `RaceFree` | Dois acessos ao mesmo objeto com pelo menos uma escrita e pelo menos um acesso ordinário têm o mesmo ator. O lema `siblings` exclui conflitos entre ramos paralelos distintos, inclusive por aliases de uma mesma alocação. |
| `NoCorruption` | Toda escrita registrada obedece à permissão do objeto e às condições de caminho, tipo e extensão da operação. O lema `fieldStore` mostra ainda que substituir um campo por dado do tipo esperado preserva a forma do valor. |
| `NoNil` | Todo alvo tocado tem identidade positiva. A segunda parte do teorema estende isso a cada registrador ativo no fim do prefixo. |
| `NoUAF` | Para cada par de posições em ordem temporal, um acesso posterior não pode usar uma identidade aposentada antes. |
| `NoDoubleFree` | Para cada par de posições em ordem temporal, duas aposentadorias não podem atingir a mesma identidade. |
| `AccessSafe` | Todo passo respeita `Legal` e cada alvo tocado permanece vivo após o passo. Leituras e escritas comuns verificam também a vida antes do passo. Uma realocação pode criar seu destino no próprio passo. |

### Como examinar a prova

1. Em `Model.lean`, compare `check` e `after` com `Step`. A regra dinâmica `Step.use` não testa limites, permissão, tipo ou vida. `Step.alias` também não consulta a regra de transferência.
2. Em `Preservation.lean`, `Inv` relaciona o fluxo estático ao armazenamento concreto. `preserve` demonstra a conservação em cada passo. `counter` prova que o ramo de overflow do pós-incremento não é tomado.
3. Em `Access.lean`, `access` e `appendOK` deduzem o caminho e os limites a partir desse invariante. A indexação usa comprimento. A escrita interna de append pode usar a capacidade.
4. Em `Trace.lean` e `Safety.lean`, a indução percorre históricos inteiros. A tabela de alocações é fixa por execução. Cada alocação escolhe uma identidade inédita com os metadados correspondentes. A prova quantifica sobre todas as tabelas. O histórico de vida impede reciclar a identidade, mesmo que a implementação recicle o endereço.
5. Em `Regions.lean` e `Control.lean`, o lema de separação conserva os fatos do outro ramo. `reduce` tipa a continuação após cada escolha do escalonador. `annotate` constrói a derivação intermediária de cada execução. O usuário do teorema final não precisa presumir que cada passo dinâmico passou no verificador.
6. Em `Data.lean`, `Raw` inclui referências arbitrárias. `transport` exclui referências em dados tipados por indução, inclusive dentro de arrays e produtos. `noMessageReference` estende o resultado à recepção em uma fila cujos envios são tipados. `publication` deriva a ordem entre criação de bytes imutáveis e leitura através de cópias, criação de goroutine e mensagens. Em `Values.lean`, `fieldStore` usa o tipo efetivo do objeto de uma execução aceita.

## 3. Testes de sentido da formalização

`Examples.lean` contém provas que o Lean recompila junto com o resultado principal.

- `trafficRuns` constrói uma execução com duas goroutines que compartilham um canal. `trafficSafe` aplica o teorema a esse histórico concreto.
- `unsafeRuns` constrói uma execução partindo de estado vazio que usa uma referência de identidade zero. `unsafeFails` prova que ela viola `Six`. `unsafeRejected` prova que o programa não admite derivação estática para nenhuma saída.
- `validIndex`, `replaceHeader` e `replaceIndex` distinguem um acesso sob guarda de um acesso que reaproveita uma guarda vencida.
- `loopSafe` cobre um laço contado que troca o slice dentro do corpo. O acesso usa o comprimento anterior à troca. O incremento conserva a prova de espaço para mais uma unidade, mesmo após perder o fato de indexação.
- `noPrivateTransfer`, `noHiddenRef`, `aliasesNotSiblings` e `aliasPreventsFree` verificam as restrições de transporte, separação e vida.

Também rechecamos cópias temporárias do núcleo com sete mudanças isoladas. Permitir transferência privada, aceitar igualdade na guarda, preservar fato após trocar o descritor, reutilizar um buffer cheio, admitir identidade zero, coletar mantendo raízes e repetir a aposentadoria impediram o Lean de aceitar as provas originais. Esses ensaios mostram dependência das hipóteses. Falha de compilação de uma prova alterada, sozinha, não demonstra que o teorema alterado é falso.

## 4. Correspondência com o Golemm escrito em Go

A entrada de Lean é uma árvore de operações de memória com nomes e tipos já resolvidos. Esta seção estabelece a interpretação pretendida e as obrigações de uma tradução de Go. Não existe aqui um parser Go verificado.

| Regras | Representação e fronteira |
|---|---|
| S01–S04 | A unidade fechada, valores de constantes, seleção de arquivos, resolução e identidade de declarações são fornecidos pelo front-end. Cada registrador inclui goroutine, nome fresco por ativação e tipo. |
| S05–S08 | Os dados são árvores de escalares, strings, produtos e arrays. Campos viram caminhos em produtos. O front-end precisa conservar a identidade nominal, a ordem e o tipo de cada campo. Referências inteiras ficam em registradores próprios. |
| S09–S11 | A expressão produz uma sequência de leituras e, quando aplicável, uma escrita. O destino depende do tipo do registrador e do caminho de campos. Leituras puras independentes podem ocorrer em qualquer ordem admitida. A aritmética geral é abstraída por valores arbitrários. Novos valores de índices ou descritores exigem substituição do registrador. |
| S12–S14 | Novas alocações usam `fresh`, cópias de handles usam `alias`, saídas de escopo usam `drop`. Cópias de dados por valor usam armazenamento privado novo. Um append usa `push` ou `grow`. Chamadas passam por registradores de parâmetros, temporários e resultados. O início de uma filha prepara os argumentos antes de `parallel`. Apenas handles de canais atravessam a fronteira por alias. |
| S15–S18 | `guard` observa os dois testes. `zero`, `test` e `inc` modelam o laço contado. `put` mata pares afetados. Enfraquecimento descarta fatos em junções e entradas de laço. O front-end ainda deve reconhecer as formas sintáticas exatas permitidas. |
| S19 | `Typed` é uma relação matemática. O verificador exige uma prova do plano de cada função e da tabela de chamadas. O front-end Go que os produz segue na base de confiança. |

**O que foi abstraído.** A tabela de objetos descreve o tipo, o dono e a extensão inicializada. O estado não mantém o valor de cada byte, o algoritmo de hashing de mapas ou os bits dos descritores. O valor de um registrador acompanha apenas identidade, comprimento e inteiro relevante. Os slots de registradores são logicamente privados pela identidade da goroutine. Os eventos `Hits` tratam dos alvos referenciados. A fila tipada e a publicação de strings têm lemas separados, sem implementar a rede de filas, buffers e bloqueios de Go em `Execution`. Uma operação sincronizante pode avançar mesmo sem parceiro no modelo de efeitos. Isso amplia os históricos possíveis e impede conclusões sobre progresso.

**O que o runtime fornece.** `Alloc` exige identidade nova positiva, capacidade e tipo corretos em alocação bem-sucedida. A regra de coleta exige objeto vivo e ausência de qualquer raiz, inclusive temporários. A prova demonstra as consequências dessas premissas. Ela não verifica o código do coletor, do compilador ou da máquina. Uma implementação física que libere duas vezes uma alocação por defeito próprio viola a premissa de coleta.

**Obrigação restante para o enunciado sobre Go.** Para cada programa aceito por S01–S19 é preciso mostrar que as operações de memória das execuções Go têm uma representação tipada neste núcleo e que uma violação concreta observável também seria testemunhada na representação. Isso inclui completude dos eventos, atores, operações implícitas de cópia, inicialização, referências em trânsito e metadados. A interpretação dessa passagem permanece no argumento em papel. Nem a tradução nem um teorema de simulação partindo de uma semântica independente de Go foram mecanizados. O resultado auditado é sobre o núcleo formal do Golemm.
