# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.25.0"
app = marimo.App(width="medium")

with app.setup:
    import marimo as mo


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Esta célula importa o Z3 e define a função \(B_{\max}\) e a classe CFA, que representa os estados, locais, transições e guardas do programa. No final, cria as instâncias usadas nos testes, com Int e BitVec
    """)
    return


@app.cell
def _():
    import z3

    def B_max(w):
        if w < 2 or w % 2 != 0:
            raise ValueError("w tem de ser par e pelo menos 2")
        return (2**(w//2) - 1)**2


    class CFA:
        def __init__(self, w, B, tipo="Int"):
            if w < 2 or w % 2 != 0:
                raise ValueError("w tem de ser par e pelo menos 2")
            if tipo not in ("Int", "BitVec"):
                raise ValueError("Tipo inválido")
            if not (1 <= B <= 2**w - 1):
                raise ValueError("B inválido")

            self.w, self.B = w, B
            self.M = 2**w - 1
            self.bv = (tipo == "BitVec")

            sort = z3.BitVecSort(w) if self.bv else z3.IntSort()
            tag = f"{tipo}_{w}_{B}"

            self.X = [z3.Const(v + "_" + tag, sort)
                      for v in ("n", "r", "s", "t")]
            self.X1 = [z3.Const(v + "1_" + tag, sort)
                       for v in ("n", "r", "s", "t")]

            self.locations = [
                "system", "test", "inc", "sum", "stop", "error"
            ]

            self.edges = [
                ("system", "test"),
                ("test", "inc"),
                ("test", "stop"),
                ("inc", "sum"),
                ("inc", "error"),
                ("sum", "test")
            ]

        def num(self, k):
            return z3.BitVecVal(k, self.w) if self.bv else z3.IntVal(k)

        def le(self, a, b):
            return z3.ULE(a, b) if self.bv else a <= b

        def gt(self, a, b):
            return z3.UGT(a, b) if self.bv else a > b

        def valid(self, x):
            if self.bv:
                return z3.BoolVal(True)
            return z3.And(*[z3.And(v >= 0, v <= self.M) for v in x])

        def frame(self, x, x1):
            return z3.And(*[b == a for a, b in zip(x, x1)])

        def sum_ok(self, x):
            n, r, s, t = x

            if self.bv:
                total = z3.ZeroExt(1, s) + z3.ZeroExt(1, t)
                return z3.ULE(total, z3.BitVecVal(self.M, self.w + 1))

            return s + t <= self.M

        def trans(self, local, x, x1):
            n, r, s, t = x
            n1, r1, s1, t1 = x1

            if local == "system":
                domain = (
                    z3.ULT(n1, z3.BitVecVal(self.B, self.w))
                    if self.bv else z3.And(n1 >= 0, n1 < self.B)
                )
                return z3.And(
                    domain,
                    r1 == self.num(0),
                    s1 == self.num(1),
                    t1 == self.num(1),
                    self.valid(x1)
                )

            if local in ("test", "stop", "error"):
                return z3.And(
                    self.valid(x),
                    self.valid(x1),
                    self.frame(x, x1)
                )

            if local == "inc":
                return z3.And(
                    self.valid(x),
                    self.valid(x1),
                    n1 == n,
                    r1 == r + self.num(1),
                    s1 == s,
                    t1 == t + self.num(2)
                )

            if local == "sum":
                return z3.And(
                    self.valid(x),
                    self.valid(x1),
                    n1 == n,
                    r1 == r,
                    s1 == s + t,
                    t1 == t
                )

            raise ValueError("Local desconhecido")

        def switch(self, edge, x):
            n, r, s, t = x

            if edge in (("system", "test"), ("sum", "test")):
                return z3.BoolVal(True)

            if edge == ("test", "inc"):
                return self.le(s, n)

            if edge == ("test", "stop"):
                return self.gt(s, n)

            if edge == ("inc", "sum"):
                return self.sum_ok(x)

            if edge == ("inc", "error"):
                return z3.Not(self.sum_ok(x))

            raise ValueError("Ramo desconhecido")

        def wp(self, local, Q):
            Q1 = z3.substitute(
                Q, *list(zip(self.X, self.X1))
            )
            return z3.ForAll(
                self.X1,
                z3.Implies(
                    self.trans(local, self.X, self.X1), Q1
                )
            )

        def post(self, x):
            n, r, s, t = x

            if not self.bv:
                return z3.And(
                    r*r <= n,
                    n < (r+1)*(r+1)
                )

            wide = 2*self.w + 1
            nw = z3.ZeroExt(self.w + 1, n)
            rw = z3.ZeroExt(self.w + 1, r)
            one = z3.BitVecVal(1, wide)

            return z3.And(
                z3.ULE(rw*rw, nw),
                z3.ULT(nw, (rw+one)*(rw+one))
            )


    # Instâncias de teste

    w = 4
    B = B_max(w)

    cfa_int = CFA(w, B, "Int")
    cfa_bv = CFA(w, B, "BitVec")

    print("M =", cfa_int.M)
    print("B máximo =", B)
    print("Locais =", cfa_int.locations)
    print("Ramos =", cfa_int.edges)
    return B_max, CFA, cfa_bv, cfa_int, z3


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 1. Modelação do programa e CFA

    Consideram-se as variáveis de estado \(X=(n,r,s,t)\), com valores inteiros sem sinal de \(w\) bits. Definimos \(M=2^w-1\).

    O CFA tem seis locais:

    | Local | Comportamento |
    |---|---|
    | `system` | Escolha de \(n\) e inicialização de \(r=0,s=1,t=1\) |
    | `test` | Teste da condição do ciclo |
    | `inc` | \(r'=r+1,\ t'=t+2\) |
    | `sum` | \(s'=s+t\) |
    | `stop` | Terminação normal |
    | `error` | Overflow na soma |

    Os ramos e respetivas guardas são:

    | Ramo | Guarda |
    |---|---|
    | `system → test` | Verdadeiro |
    | `test → inc` | \(s\leq n\) |
    | `test → stop` | \(s>n\) |
    | `inc → sum` | \(s+t\leq M\) |
    | `inc → error` | \(s+t>M\) |
    | `sum → test` | Verdadeiro |

    Nos ramos que saem de `inc`, a variável \(t\) já foi atualizada. Assim, a verificação de overflow respeita a ordem das atribuições do programa.

    ### Transformadores de predicados

    Para cada local, utiliza-se a weakest pre-condition:

    \[
    wp_\ell(Q)(X)=
    \forall X'\;(T_\ell(X,X')\Rightarrow Q(X')).
    \]

    Os transformadores correspondem às seguintes operações:

    | Local | Transformador |
    |---|---|
    | `system` | \(\forall n'.\ 0\leq n'<B\Rightarrow Q(n',0,1,1)\) |
    | `test` | \(Q(n,r,s,t)\) |
    | `inc` | \(Q(n,r+1,s,t+2)\) |
    | `sum` | \(Q(n,r,s+t,t)\) |
    | `stop` | \(Q(n,r,s,t)\) |
    | `error` | \(Q(n,r,s,t)\) |

    As transformações têm de respeitar os limites de representação das variáveis. As guardas dos ramos são tratadas separadamente.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 2. Sistemas de CHCs

    Para cada local \(\ell\), introduz-se um predicado desconhecido. São construídos dois sistemas de cláusulas de Horn.

    ### Orientação às pré-condições

    Utilizam-se os predicados \(P_\ell\). Para cada ramo \(\ell\to\ell'\):

    \[
    T_\ell(X,X')\land
    sw_{\ell,\ell'}(X')\land P_\ell(X)
    \rightarrow P_{\ell'}(X')
    \]

    Acrescentam-se as condições:

    \[
    True\rightarrow P_{system}(X)
    \]

    \[
    P_{stop}(X)\land\neg\varphi(X)\rightarrow False
    \]

    \[
    P_{error}(X)\rightarrow False
    \]

    ### Orientação às pós-condições

    Utilizam-se os predicados \(Q_\ell\). Para cada ramo:

    \[
    T_{\ell'}(X,X')\land
    sw_{\ell,\ell'}(X)\land Q_\ell(X)
    \rightarrow Q_{\ell'}(X')
    \]

    A condição inicial é:

    \[
    T_{system}(X,X')\rightarrow Q_{system}(X')
    \]

    Mantêm-se os objetivos:

    \[
    Q_{stop}(X)\land\neg\varphi(X)\rightarrow False
    \]

    \[
    Q_{error}(X)\rightarrow False
    \]

    Os dois sistemas são resolvidos com o Spacer do Z3. Um resultado `sat` fornece um modelo para os predicados; `unsat` indica que não existe modelo e `unknown` significa que não foi possível decidir.
    """)
    return


@app.cell
def _(z3):

    def chcs_pre(cfa):
        X, X1 = cfa.X, cfa.X1
        sorts = [v.sort() for v in X]

        P = {
            l: z3.Function(
                f"P_{l}_{cfa.w}_{cfa.B}_{cfa.bv}",
                *sorts, z3.BoolSort()
            )
            for l in cfa.locations
        }

        cs = [("init", P["system"](*X))]

        for o, d in cfa.edges:
            body = z3.Implies(
                z3.And(
                    cfa.trans(o, X, X1),
                    cfa.switch((o, d), X1),
                    P[o](*X)
                ),
                P[d](*X1)
            )
            cs.append((f"{o}->{d}", body))

        cs.append((
            "error",
            z3.Implies(P["error"](*X), z3.BoolVal(False))
        ))

        cs.append((
            "post",
            z3.Implies(
                z3.And(P["stop"](*X), z3.Not(cfa.post(X))),
                z3.BoolVal(False)
            )
        ))

        return {"clauses": cs, "predicates": P,
                "X": X, "X1": X1}


    def chcs_pos(cfa):
        X, X1 = cfa.X, cfa.X1
        sorts = [v.sort() for v in X]

        Q = {
            l: z3.Function(
                f"Q_{l}_{cfa.w}_{cfa.B}_{cfa.bv}",
                *sorts, z3.BoolSort()
            )
            for l in cfa.locations
        }

        cs = [(
            "init",
            z3.Implies(
                cfa.trans("system", X, X1),
                Q["system"](*X1)
            )
        )]

        for o, d in cfa.edges:
            body = z3.Implies(
                z3.And(
                    cfa.trans(d, X, X1),
                    cfa.switch((o, d), X),
                    Q[o](*X)
                ),
                Q[d](*X1)
            )
            cs.append((f"{o}->{d}", body))

        cs.append((
            "error",
            z3.Implies(Q["error"](*X), z3.BoolVal(False))
        ))

        cs.append((
            "post",
            z3.Implies(
                z3.And(Q["stop"](*X), z3.Not(cfa.post(X))),
                z3.BoolVal(False)
            )
        ))

        return {"clauses": cs, "predicates": Q,
                "X": X, "X1": X1}


    return chcs_pos, chcs_pre


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Esta célula define a função que envia um sistema de CHCs ao Spacer do Z3, estabelece um limite de tempo e devolve o resultado e, quando existe, o modelo encontrado.
    """)
    return


@app.cell
def _(z3):

    def spacer(system, timeout=30000):
        solver = z3.SolverFor("HORN")
        solver.set(timeout=timeout)

        X, X1 = system["X"], system["X1"]

        for _, clause in system["clauses"]:
            solver.add(z3.ForAll(X + X1, clause))

        result = solver.check()

        if result == z3.sat:
            return result, solver.model()

        if result == z3.unknown:
            return result, solver.reason_unknown()

        return result, None


    return (spacer,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Esta célula constrói os dois sistemas de CHCs para o CFA definido e apresenta o número de cláusulas geradas em cada sistema.
    """)
    return


@app.cell
def _(cfa_int, chcs_pos, chcs_pre):
    pre = chcs_pre(cfa_int)
    pos = chcs_pos(cfa_int)

    print("Número de cláusulas (pré-condições):",
          len(pre["clauses"]))

    print("Número de cláusulas (pós-condições):",
          len(pos["clauses"]))
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Esta célula executa os dois sistemas de CHCs com as representações Int e BitVec, para \(w=4\), e regista os resultados devolvidos pelo Spacer.
    """)
    return


@app.cell
def _(cfa_bv, cfa_int, chcs_pos, chcs_pre, spacer, z3):
    testes = [
        ("Int - pré-condições", cfa_int, chcs_pre),
        ("Int - pós-condições", cfa_int, chcs_pos),
        ("BitVec - pré-condições", cfa_bv, chcs_pre),
        ("BitVec - pós-condições", cfa_bv, chcs_pos)
    ]

    resultados = {}

    for nome, cfa, construir in testes:
        sistema = construir(cfa)
        resultado, modelo = spacer(sistema, timeout=10000)

        resultados[nome] = (resultado, modelo)

        print("\n", nome)
        print("Resultado:", resultado)

        if resultado == z3.sat:
            print("Modelo encontrado.")
    

        elif resultado == z3.unknown:
            print("  Motivo:", modelo)

        else:
            print("  Não foi encontrado um modelo.")

    return resultados, testes


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Esta célula define uma função auxiliar para verificar se cada cláusula do sistema é satisfeita pelo modelo devolvido pelo Spacer.
    """)
    return


@app.cell
def _(z3):

    def verifica_modelo(sistema, modelo):
        resultados = []

        for nome, clausula in sistema["clauses"]:
            formula = modelo.eval(clausula, model_completion=True)

            s = z3.Solver()
            s.set(timeout=10000)
            s.add(z3.Not(formula))

            resultado = s.check()
            resultados.append((nome, resultado))

            print(nome, "válida" if resultado == z3.unsat else resultado)

        return all(r == z3.unsat for _, r in resultados)


    return (verifica_modelo,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Esta célula aplica a verificação aos modelos encontrados, distinguindo os resultados conclusivos dos casos em que o Spacer não conseguiu decidir.
    """)
    return


@app.cell
def _(resultados, testes, verifica_modelo, z3):


    def validar_modelos():
        for nome_teste, cfa_teste, construir_teste in testes:
            resultado_teste, modelo_teste = resultados[nome_teste]

            print("\n", nome_teste)

            if resultado_teste == z3.sat:
                sistema_teste = construir_teste(cfa_teste)

                valido = verifica_modelo(sistema_teste, modelo_teste)

                print("Modelo válido:", valido)
            
            elif resultado_teste == z3.unknown:
                print("Sem resultado conclusivo:", modelo_teste)

            else:
                print("Sistema sem modelo (unsat).")


    validar_modelos()

    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 3. Determinação do limite de segurança

    Seja \(k\) o número de iterações já realizadas. No início de cada iteração verifica-se:

    \[
    r=k,\qquad s=(k+1)^2,\qquad t=2k+1.
    \]

    Após a atualização de \(r\) e \(t\), temos:

    \[
    r'=k+1,\qquad t'=2k+3.
    \]

    A soma seguinte seria:

    \[
    s+t'=(k+1)^2+2k+3=(k+2)^2.
    \]

    O maior valor representável é:

    \[
    M=2^w-1.
    \]

    Como \(w\) é par, definimos \(q=2^{w/2}\). O primeiro overflow ocorre quando:

    \[
    (k+2)^2>q^2-1,
    \]

    isto é, para \(k=q-2\).

    Nesse momento, a condição do ciclo exige:

    \[
    s=(q-1)^2\leq n.
    \]

    Assim, o menor valor de \(n\) que provoca overflow é:

    \[
    \boxed{B_{\max}(w)=(2^{w/2}-1)^2}
    \]

    Como a condição de entrada é \(n<B\), o maior limite admissível é:

    \[
    \boxed{B=B_{\max}(w)}
    \]

    Para este limite, o estado `error` é inacessível. Para \(B+1\), a entrada \(n=B_{\max}(w)\) já é permitida e provoca overflow.


    ### Representação em BitVec

    Na iteração que provoca overflow, temos:

    \[
    r'=q-1,\qquad t'=2q-1.
    \]

    Como \(q\geq2\), ambos os valores são representáveis em \(w\) bits, pois não excedem \(M=q^2-1\). Assim, o overflow ocorre na soma \(s+t'\), que produz \(q^2=2^w\).

    Na pós-condição, os operandos são alargados para \(2w+1\) bits antes das multiplicações. Esta largura permite representar \((r+1)^2\), dado que \(r+1\leq2^w\).

    A soma usada para detetar overflow também é alargada para \(w+1\) bits.


    ### Validação experimental

    Testámos todas as entradas \(0\leq n<2^w\), para \(w=2,4,6,8,10,12\).

    Em todos os casos:
    - O primeiro valor que provoca overflow coincide com \(B_{\max}(w)\).
    - Para todas as entradas sem overflow, o resultado coincide com `math.isqrt(n)`.
    """)
    return


@app.cell
def _(B_max):

    def simula(n, w):
        M = 2**w - 1
        r, s, t = 0, 1, 1

        while s <= n:
            r, t = r + 1, t + 2

            if s + t > M:
                return None

            s = s + t

        return r


    def testar_limite():
        import math

        for w in (2, 4, 6, 8, 10, 12):
            B = B_max(w)
            overflow = []

            for n in range(2**w):
                r = simula(n, w)

                if r is None:
                    overflow.append(n)
                else:
                    assert r == math.isqrt(n)

            assert overflow == list(range(B, 2**w))

            print(
                f"w={w}: B={B}, "
                f"maior entrada segura={B-1}, "
                f"primeira entrada insegura={overflow[0]}"
            )


    testar_limite()

    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Esta célula constrói um traço de execução para a primeira entrada que provoca overflow e verifica se cada transição respeita as relações e guardas definidas no CFA.
    """)
    return


@app.cell
def _(B_max, CFA, z3):

    def testar_overflow(w):
        M = 2**w - 1
        B = B_max(w)
        cfa = CFA(w, B + 1, "BitVec")

        n = B
        r, s, t = 0, 1, 1

        traco = [
            ("system", (0, 0, 0, 0)),
            ("test", (n, r, s, t))
        ]

        while s <= n:
            traco.append(("inc", (n, r, s, t)))

            r, t = r + 1, t + 2

            estado = (n, r, s, t)

            if s + t > M:
                traco.append(("error", estado))
                break

            traco.append(("sum", estado))

            s = s + t
            traco.append(("test", (n, r, s, t)))

        print("Traço de execução:")

        valido = True

        for (origem, x), (destino, x1) in zip(traco, traco[1:]):
            formula = z3.And(
                cfa.trans(origem, cfa.X, cfa.X1),
                cfa.switch((origem, destino), cfa.X1)
            )

            substituicoes = [
                (v, cfa.num(k))
                for v, k in zip(cfa.X + cfa.X1, x + x1)
            ]

            formula = z3.substitute(formula, *substituicoes)

            solver = z3.Solver()
            solver.add(z3.Not(formula))

            passagem = solver.check() == z3.unsat
            valido = valido and passagem

            print(
                f"{origem} -> {destino}: "
                f"{x1} | válida: {passagem}"
            )

        print("\nTraço válido:", valido)
        print("Overflow:", traco[-1][0] == "error")


    testar_overflow(4)

    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Esta célula volta a executar os dois sistemas de CHCs com \(B=B_{\max}+1\), verificando os resultados do Spacer para o limite que já permite uma execução com overflow.
    """)
    return


@app.cell
def _(B_max, CFA, chcs_pos, chcs_pre, spacer, z3):

    def testar_chcs_inseguro(w):
        cfa = CFA(w, B_max(w) + 1, "BitVec")

        for nome, construir in [
            ("Pré-condições", chcs_pre),
            ("Pós-condições", chcs_pos)
        ]:
            sistema = construir(cfa)
            resultado, modelo = spacer(sistema, timeout=30000)

            print(nome, ":", resultado)

            if resultado == z3.unknown:
                print("Motivo:", modelo)


    testar_chcs_inseguro(4)

    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 4. Prova de terminação

    Considera-se a função de ranking:

    \[
    \rho(n,r,s,t)=n-s+1.
    \]

    No local `test`, quando a guarda do ciclo é verdadeira, temos \(s\leq n\). Logo:

    \[
    \rho(n,r,s,t)\geq1.
    \]

    Durante uma iteração completa, o programa atualiza:

    \[
    t'=t+2,\qquad s'=s+t+2.
    \]

    Assim:

    \[
    \begin{aligned}
    \rho'&=n-s'+1\\
    &=n-(s+t+2)+1\\
    &=\rho-(t+2).
    \end{aligned}
    \]

    Como inicialmente \(t=1\) e aumenta duas unidades em cada iteração, temos sempre \(t\geq1\). Portanto:

    \[
    \boxed{\rho'<\rho}
    \]

    A função de ranking assume valores inteiros não negativos e diminui estritamente em cada iteração completa. Como não existem sequências infinitas com estas propriedades, o programa termina.

    ### Verificação por CHCs

    A propriedade \(t\geq1\), necessária para a demonstração, é verificada através de um sistema de CHCs resolvido pelo Spacer. O modelo encontrado é:

    \[
    Inv(n,r,s,t)\equiv t>0.
    \]

    As restantes cláusulas verificam a não negatividade e a diminuição estrita da função de ranking.
    """)
    return


@app.cell
def _(cfa_int, z3):

    def ranking_chcs(cfa):
        n, r, s, t = z3.Ints("rn rr rs rt")

        Inv = z3.Function(
            "Inv_ranking",
            z3.IntSort(), z3.IntSort(),
            z3.IntSort(), z3.IntSort(),
            z3.BoolSort()
        )

        rho = n - s + 1
        rho_next = n - (s + t + 2) + 1

        clauses = [
            # Estado inicial
            z3.ForAll([n], z3.Implies(
                z3.And(n >= 0, n < cfa.B),
                Inv(n, 0, 1, 1)
            )),

            # Uma iteração completa, sem overflow
            z3.ForAll([n, r, s, t], z3.Implies(
                z3.And(
                    Inv(n, r, s, t),
                    s <= n,
                    s + t + 2 <= cfa.M
                ),
                Inv(n, r+1, s+t+2, t+2)
            )),

            # Invariante t >= 1
            z3.ForAll([n, r, s, t], z3.Implies(
                z3.And(Inv(n, r, s, t), t < 1),
                z3.BoolVal(False)
            )),

            # Ranking não negativo
            z3.ForAll([n, r, s, t], z3.Implies(
                z3.And(Inv(n, r, s, t), s <= n, rho < 0),
                z3.BoolVal(False)
            )),

            # Ranking estritamente decrescente
            z3.ForAll([n, r, s, t], z3.Implies(
                z3.And(
                    Inv(n, r, s, t),
                    s <= n,
                    t >= 1,
                    rho_next >= rho
                ),
                z3.BoolVal(False)
            ))
        ]

        solver = z3.SolverFor("HORN")
        solver.add(*clauses)
        solver.set(timeout=30000)

        resultado = solver.check()

        print("Resultado das CHCs:", resultado)

        if resultado == z3.sat:
            print("Invariante encontrado:", solver.model()[Inv])

        return resultado


    ranking_chcs(cfa_int)

    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    O Spacer devolveu `sat` e encontrou o invariante \(t>0\).

    Este resultado confirma as condições necessárias para a função de ranking. Consequentemente, fica demonstrada a terminação do programa.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 5. Resultados e conclusões

    ### Resultados experimentais

    | Experiência | Resultado |
    |---|---|
    | Spacer, Int, pré-condições (\(w=4\)) | `unknown` — timeout |
    | Spacer, Int, pós-condições (\(w=4\)) | `unknown` — timeout |
    | Spacer, BitVec, pré-condições (\(w=4\)) | `sat`, modelo validado |
    | Spacer, BitVec, pós-condições (\(w=4\)) | `sat`, modelo validado |
    | Spacer, BitVec, \(B+1\), pré-condições | `unsat` |
    | Spacer, BitVec, \(B+1\), pós-condições | `unsat` |
    | Verificação da terminação por CHCs | `sat` |

    Os testes exaustivos para \(w=2,4,6,8,10,12\) confirmaram a fórmula:

    \[
    \boxed{B_{\max}(w)=(2^{w/2}-1)^2}
    \]

    Em todas as entradas sem overflow, o resultado coincidiu com `math.isqrt(n)`.


    ### Conclusão

    Foi construído um CFA para representar o programa e foram implementados os dois sistemas de CHCs, orientados às pré-condições e às pós-condições.

    Determinou-se e demonstrou-se o maior limite de entrada que garante a segurança, validando também a existência de overflow para \(B+1\).

    Por fim, demonstrou-se a terminação através de uma função de ranking e da sua verificação com CHCs e Spacer.
    """)
    return


if __name__ == "__main__":
    app.run()
