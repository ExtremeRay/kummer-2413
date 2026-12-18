# Real fibered morphisms and tangent spaces

**Theorem 2.4.13.** Let $R$ be a real closed field and let $f:X\to Y$ be a dominant
real fibered morphism of equidimensional $R$-varieties. Suppose $x\in X(R)$,
$X$ is smooth at $x$, and $Y$ is smooth at $y=f(x)$. Then

$$
d f_x:T_xX\longrightarrow T_yY
$$

is an isomorphism of $R$-vector spaces.

The source is Mario Kummer, [*From Hyperbolic Polynomials to Real Fibered Morphisms*](https://d-nb.info/1114894567/34#page=26),
doctoral dissertation, Universität Konstanz, 2016, p. 23. See also §1.1 and Definition 2.1.1.

The hypothesis on fibers says that over every real closed field, each point
in a fiber over a rational point is rational over that field. For example,
the squaring map on the affine line has zero differential at the origin.
It fails the fiber condition over $-1$, where the residue field is $R(i)$.
The theorem rules out a loss of tangent directions under the stated hypotheses
even in higher dimensions and for reducible varieties.

## Reading the statement

[Challenge.lean](Challenge.lean) gives a self-contained statement over Mathlib.
[Solution.lean](Solution.lean) proves it as `Kummer.theorem_2_4_13`.
The two modules are checked separately. For downstream use, import `Solution`.

| Lean expression | Mathematical meaning |
| --- | --- |
| `Variety pX` | A reduced scheme with a separated, finite type structure map to $\operatorname{Spec}R$. Finite type is expressed as quasi-compact and locally of finite type. |
| `Equidimensional X` | Each irreducible component has the Krull dimension of $X$. |
| `hf`, `hx` | The morphism is over $R$ and the rational point is a section of the structure map. |
| `IsDominant f` | The image of $f$ is dense. |
| `RealFibered f` | For every $\operatorname{Spec}S\to Y$ with $S$ real closed, the projection from the pullback induces an isomorphism on residue fields at **every** point. Test fields range over the same Lean universe as the schemes. |
| `SmoothPoint x` | Regularity of the local ring, using the smoothness criterion at a rational point of a variety over a field. |
| `Tangent pX x` | Derivations of the local ring into $R$ via evaluation at $x$, killing constants from the base. |
| `Function.Bijective (tangentMap (x := x) f hf rfl)` | Precomposition with the stalk homomorphism gives a bijective linear map, hence a linear isomorphism. |

There is no assumption of global finiteness, flatness, irreducibility or equality
of dimensions. The statement retains equidimensionality of the target as in
the thesis. The proof uses only equidimensionality of the source.

## Proof guide

The formal proof follows the reduction to curves on pp. 22–23. It constructs
the curve germs in the local rings. In the valuation argument it uses a trace
estimate in place of counting extensions of orderings.

### 1. Compare dimensions at the two points

Write $A=\mathcal O_{Y,y}$ and $B=\mathcal O_{X,x}$. In the fiber over $y$,
all points are rational and hence closed. The fiber is locally Artinian and
discrete. This gives quasi-finiteness at $x$ and $\dim B\leq\dim A$.
For the reverse inequality, dominance gives $\dim Y\leq\dim X$.
The rational point $x$ is closed, so equidimensionality gives
$\dim B=\dim X$. Finally $\dim A\leq\dim Y$. By regularity the tangent
spaces are finite dimensional of equal dimension. It suffices to prove
surjectivity, including when both dimensions are zero.

See [RationalFibers](Kummer2413/RationalFibers.lean),
[Dimension](Kummer2413/Dimension.lean),
[GlobalDimension](Kummer2413/GlobalDimension.lean) and
[TangentDimension](Kummer2413/TangentDimension.lean).

### 2. Detect a missing tangent direction on a curve

Failure of surjectivity would give $a\in\mathfrak m_A\setminus\mathfrak m_A^2$
whose image lies in $\mathfrak m_B^2$. Complete $a$ to a minimal
generating set of $\mathfrak m_A$. In $B$, cut by the images of the
other generators and use
Krull's height theorem to obtain a prime $Q$ with $\dim(B/Q)=1$.
Its contraction $P$ to $A$ is nonmaximal by quasi-finiteness.
Then $V=A/P$ is a discrete valuation ring with uniformizer $t$ given by $a$,
and $W=B/Q$ may be singular. Real fiberedness passes to the resulting finite
extension $L/K$ of their fraction fields. The image of $t$ would lie in
$\mathfrak m_W^2$.

See [Ramification](Kummer2413/Ramification.lean),
[Slice](Kummer2413/Slice.lean),
[CurvePrime](Kummer2413/CurvePrime.lean),
[RealFibered](Kummer2413/RealFibered.lean) and
[LocalCurves](Kummer2413/LocalCurves.lean).

### 3. Exclude ramification

For $u\in L$ set

$$
z=\frac{u}{t+u^2},\qquad q=\operatorname{Tr}_{L/K}(z^2).
$$

Choose two orderings on $K$ inducing the given residue ordering, with
opposite signs of $t$ and with $V$ convex. In an ordered real closed
extension of $K$, real fiberedness makes all conjugates real. Thus $q$
is a sum of squares in that extension, hence nonnegative in each ordering
of $K$. For $t>0$ the denominator is nonzero and the estimate
$t(s/(t+s^2))^2\leq 1$ on each conjugate gives $0\leq tq\leq[L:K]$.
By convexity $tq\in V$. In the other ordering $tq\leq 0$, so its residue
must be zero. Therefore $q\in V$. Each conjugate of $z$ has
square at most $q$ in the extension for $t>0$. This bounds the conjugates
in absolute value by $1+q$, so the coefficients of the monic minimal
polynomial of $z$ are bounded by elements of $V$ as well. These coefficients
lie in $K$, and convexity puts them in $V$. Hence $z$ is integral over $V$.

Take a valuation ring $D$ of $L$ dominating $W$. If $t=uv$ with $u,v$
nonunits in $D$, then $z=1/(u+v)$ belongs to $D$ by integrality. This is
impossible since $u+v$ is a nonunit. Divisibility in $D$ is total, so $t$
generates its maximal ideal and cannot belong to its square. This contradicts
$t\in\mathfrak m_W^2$. The differential is therefore surjective and hence
bijective.

See [Signs](Kummer2413/Signs.lean), [RealClosure](Kummer2413/RealClosure.lean),
[TraceBounds](Kummer2413/TraceBounds.lean), [TraceArgument](Kummer2413/TraceArgument.lean),
[IntegralBound](Kummer2413/IntegralBound.lean), [Resolvent](Kummer2413/Resolvent.lean)
and [DVR](Kummer2413/DVR.lean). [Kummer2413.lean](Kummer2413.lean) combines
the arithmetic lemmas. [LocalTheorem](Kummer2413/LocalTheorem.lean) applies
them to the local rings.

[CurveLemma](Kummer2413/CurveLemma.lean) separately proves the contrapositive
of Lemma 2.4.11, allowing a singular source curve. [CurveTest](Kummer2413/CurveTest.lean)
also records a reduction using explicit geometric curve data. The main theorem
constructs the requisite prime quotients directly and requires no curve-selection
hypothesis. Only Theorem 2.4.13 is selected in [comparator.json](comparator.json).

## Build and verify

Use Git, [Elan](https://github.com/leanprover/elan), Bash, Python 3 and Ruby.
The toolchain and Mathlib are pinned to v4.37.0. In a fresh checkout run

```bash
lake exe cache get
lake build
bash scripts/check.sh
```

The check script checks the Lean source layout, screens the metadata for
template values, builds both entry points and the curve lemma, and verifies
their proof dependencies. The expected axioms for each proof are
`propext`, `Classical.choice` and `Quot.sound`. The single `sorry` in the
independent Challenge is intentional. The Solution has no proof holes.

For full local comparison on Linux with Bubblewrap and user namespaces enabled, run

```bash
bash scripts/verify-comparator.sh
```

The script generates a temporary kernel configuration using the pinned
toolchain. The submitted configuration stays unchanged. Palomar runs its own
verification of the public commit.

## Attribution and review

Mario Kummer is the formalization author and responsible maintainer. He
provided the theorem, dissertation and project attribution. OpenAI Codex
(GPT-6) developed the Lean code, adapted the argument and prepared the
checks and documentation. No independent human review of the Lean proof is
claimed. See [formalization.yaml](formalization.yaml) for scope and provenance.

This repository contains the proof development. The project layout,
dependency pins and validation scripts are based on
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/tree/0b86903f2555fa132465c8a5c4d9f16d9051a2e0).
The local Comparator script leaves cache retrieval to the build step above.
The project is licensed under [Apache-2.0](LICENSE).
