# Skolem Positivity

> **Verification status:** Lean `v4.34.1` (`Mathlib d13f23b7`) · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project: `project-03`

## 1. What the Theorem Asserts

**Both positivity and ultimate positivity are decidable for simple integer linear recurrences of arbitrary order.** For recurrences of order at most five, the simplicity requirement can be dropped, provided the characteristic polynomial has nonzero constant term.

Let $k\in\mathbb N$, let $a_0,\ldots,a_{k-1}\in\mathbb Z$, and let $u:\mathbb N\to\mathbb Z$ satisfy

$$
u_{m+k}=\sum_{i=0}^{k-1}a_i u_{m+i}
\qquad(m\in\mathbb N).
$$

The associated [characteristic polynomial](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemPositivity.lean#L16-L22) is

$$
P(X)=X^k-\sum_{i=0}^{k-1}a_iX^i\in\mathbb Q[X].
$$

The input consists of two integer lists $a$ and $\mathrm{init}$ of equal length $k$, containing the coefficients and initial values respectively. The [list formulation](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemPositivity.lean#L49-L55) calls the input **simple** when $P(0)\ne0$ and $P$ is separable, so its complex roots are nonzero and pairwise distinct.

This condition permits distinct roots whose quotient is a root of unity. In particular, simplicity does not imply nondegeneracy in the usual terminology of recurrence sequences.

The [two decision theorems](../deobfuscated/Arithmetic/project-03/src/P/ListRecurrenceDominantDegreeZero_M30657.lean#L80-L92) assert the existence of **uniform computable functions**

$$
f,g:\operatorname{List}(\mathbb Z)\times\operatorname{List}(\mathbb Z)
\longrightarrow\{\mathrm{false},\mathrm{true}\}
$$

such that, for every simple input $(a,\mathrm{init})$ generating $u$,

$$
\begin{aligned}
f(a,\mathrm{init})=\mathrm{true}
&\iff \forall m\in\mathbb N,\quad u_m\ge0,\\
g(a,\mathrm{init})=\mathrm{true}
&\iff \exists M\in\mathbb N,\ \forall m\ge M,\quad u_m\ge0.
\end{aligned}
$$

Here positivity means **nonnegativity**, not strict positivity. For example, $u_m=2^m-2$ has characteristic polynomial $(X-1)(X-2)$ and begins $-1,0,2,6,\ldots$. It is ultimately positive but not positive.

The full [formal statement, `SkolemPositivity.Statement`](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemPositivity.lean#L201-L211), comprises ten conjuncts:

- **Three structural and effective results:** existence of exponential-polynomial class forms, a bound on their total multiplicity, and a computable sign threshold.
- **Four decision results:** positivity and ultimate positivity for stable-or-oscillating classes, tame classes, classes of dominant degree zero, and recurrences of order at most five. The first two results also establish effective class dichotomies.
- **Three results for simple inputs:** reduction to dominant degree zero, followed by the two unrestricted-order decision theorems above.

## 2. The Core Mathematical Strategy

The difficulty is not merely that infinitely many terms must be controlled. Even when the characteristic roots are known, several roots of maximal modulus can contribute oscillating terms that nearly cancel. A smaller exponential contribution can then matter precisely where the dominant sum approaches zero.

### Separate periodic cancellation from asymptotic cancellation

The proof first restricts the recurrence to arithmetic progressions with the explicit [Skolem period](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemPositivity.lean#L22-L37)

$$
T(d)=(2d)^{d+1},
\qquad
L=T(k!)!=\bigl((2k!)^{k!+1}\bigr)!.
$$

Passing to $L$-th powers merges roots whose quotient has torsion order dividing $L$. For example, the two roots of $u_n=1+(-1)^n$ merge on every even-step progression: the even terms become the constant $2$, while the odd terms vanish identically.

For each residue $0\le r<L$, the resulting [class form](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemPositivity.lean#L67-L76) is

$$
u_{Lm+r}=\sum_{i=1}^{s}Q_i(m)\beta_i^m,
\qquad
\beta_i\in\mathbb C^\times,\quad Q_i\in\mathbb C[X]\setminus\{0\},
$$

where the bases are pairwise distinct. The [multiplicity estimate](../deobfuscated/Arithmetic/project-03/src/P/IntegralRelationOfRelativelyClosed_M15990.lean#L76-L93) gives $\sum_i(\deg Q_i+1)\le k$. An empty sum represents an identically zero progression, which needs no further sign analysis.

### Control the sign despite near-cancellation

For a nonempty class form, put $\rho=\max_i|\beta_i|$ and $I=\{i:|\beta_i|=\rho\}$. The [dominant part, degree, and count](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemPositivity.lean#L78-L94) are

$$
D(x,m)=\operatorname{Re}\sum_{i\in I}Q_i(x)\beta_i^m,
\qquad
d=\max_{i\in I}\deg Q_i,
\qquad
c=\sum_{i\in I}(\deg Q_i+1).
$$

After division by $\rho^m$, every subdominant contribution decays exponentially up to a polynomial factor. The catch is that this observation alone gives no lower bound on $|D(m,m)|/\rho^m$.

The [effective sign threshold](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemPositivity.lean#L125-L131) resolves exactly that comparison. There exists a computable $N:\mathbb N^2\to\mathbb N$, uniform in the order $k$ and input bound $H$, such that every nonempty class form of a recurrence satisfying `IsRecurrence` obeys

$$
m\ge N(k,H)\quad\Longrightarrow\quad u_{Lm+r}\,D(m,m)>0.
$$

Thus, beyond the threshold, neither quantity vanishes and their signs agree. The theorem asserts computability of this threshold, not that the displayed factorial period is itself a sufficient cutoff.

### Decide what the dominant terms do

The distinction between the real variable $x$ and the integer exponent $m$ is deliberate. It separates polynomial growth from the phases of the complex bases. The [class predicates](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemPositivity.lean#L96-L110) exploit that separation:

- A class is **stable** if some $X\in\mathbb R$ satisfies $D(x,m)\ge0$ for every real $x\ge X$ and every $m\in\mathbb N$.
- A class is **oscillating** if, for some $m\in\mathbb N$, the leading contribution $\operatorname{Re}\sum_{i\in I}[X^d]Q_i\,\beta_i^m$ is negative.
- The broader **tame** predicate includes both cases, as well as classes with $c\le5$ or $c=7$.

When $d=0$, the dominant polynomials are constant, so $D(x,m)$ is independent of $x$ and equals its leading contribution. Either it is nonnegative for every $m$, or some $m$ witnesses negativity. This is why dominant degree zero gives a particularly clean route to both decisions.

## 3. Step-by-Step Proof Spine

### 1. Establish uniqueness after grouping equal bases

Two expressions for the same progression need not initially have the same bases. The [grouping identity, `sum_grouped_exp_poly`](../deobfuscated/Arithmetic/project-03/src/P/IntegralRelationOfRelativelyClosed_M15990.lean#L9-L32), replaces all terms with base $b$ by the single polynomial coefficient $R_b=\sum_{\beta_i=b}Q_i$ without changing the sum.

Once the bases are grouped, the [vanishing lemma, `integral_relation_of_relatively_closed`](../deobfuscated/Arithmetic/project-03/src/P/IntegralRelationOfRelativelyClosed_M15990.lean#L34-L48), gives, for every finite $S\subset\mathbb C^\times$,

$$
\left(\forall m\in\mathbb N,\quad\sum_{b\in S}R_b(m)b^m=0\right)
\Longrightarrow
\left(\forall b\in S,\quad R_b=0\right).
$$

Subtracting two representations over the union of their bases therefore identifies their grouped coefficients. This uniqueness lets the proof transfer multiplicity bounds from a constructed representation to an arbitrary class form.

### 2. Turn the structural bounds into effective decisions

The [assembly theorem, `positivity_cases`](../deobfuscated/Arithmetic/project-03/src/P/PositivityCases_M40932.lean#L11-L31), combines the proved Skolem positivity property with `finite_polynomial_principle`. The resulting criterion and the computable extension bound supply the inputs to `effective_sign_threshold_of_bounds`.

From there, `computable_of_sign_threshold` supplies the additional computability condition needed for the class analysis. Together with effective results for finite polynomial families and number-field polynomials, this yields all seven general results through `positivity_cases_of_effective_threshold`.

In particular, the multiplicity bound gives $c\le k$. Hence $k\le5$ puts every class in the tame range, even when repeated roots produce nonconstant polynomial coefficients.

### 3. Show that simple roots force constant class coefficients

For a simple recurrence, the [number-field representation and comparison argument](../deobfuscated/Arithmetic/project-03/src/P/ListRecurrenceDominantDegreeZero_M30657.lean#L23-L64) supplies a field $K$, an embedding $\sigma:K\hookrightarrow\mathbb C$, nonzero roots $z_j$, and coefficients $\gamma_j$ such that $u_n=\sum_j\gamma_jz_j^n$ in $K$.

Restricting each summand to a progression gives

$$
\sigma(\gamma_jz_j^{Lm+r})
=\underbrace{\sigma(\gamma_j)\sigma(z_j)^r}_{\text{constant in }m}
\bigl(\sigma(z_j)^L\bigr)^m.
$$

Distinct roots may acquire the same $L$-th power, but grouping their coefficients still produces a constant polynomial. By uniqueness, the polynomial attached to any surviving base $\beta_i$ must therefore be

$$
Q_i(X)=\sum_{\sigma(z_j)^L=\beta_i}\sigma(\gamma_j)\sigma(z_j)^r.
$$

This proves more than required: **every** class-form polynomial has degree zero, not just the dominant ones. Taking the supremum over dominant indices gives [`list_recurrence_dominant_degree_zero`](../deobfuscated/Arithmetic/project-03/src/P/ListRecurrenceDominantDegreeZero_M30657.lean#L66-L78).

### 4. Transfer both deciders and identify the direct bounds proof

The preceding reduction supplies exactly the hypotheses of `positivity_simple_dominant`. Its two computable functions become the [simple positivity and ultimate positivity deciders](../deobfuscated/Arithmetic/project-03/src/P/ListRecurrenceDominantDegreeZero_M30657.lean#L80-L92) without modification.

A [second proof of simple positivity](../deobfuscated/Arithmetic/project-03/src/P/PositivitySimple_M89629.lean#L7-L30) works directly with computable bounds. Its auxiliary degree bound is $2d^3$ on input $(n,d)$. The [degree specification](../deobfuscated/Arithmetic/project-03/src/P/CoreDegreeBoundSpec_M21545.lean#L62-L69) and [proved arithmetic bound, `rational_abc_inequality_3`](../deobfuscated/Arithmetic/project-03/src/P/RationalAbcInequality_M96370.lean#L11-L22), yield computable threshold and finite-search bounds, as well as the standalone theorem `positivitySimple_1`.

Finally, the [public wrapper](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemPositivityProved.lean#L42-L76) identifies the ten conjuncts with their proved internal counterparts, assembles them into `SkolemPositivityProof.statement_proved_2`, and verifies that the direct and reduced formulations of simple positivity agree definitionally.

## 4. Verification & Reproducibility

| Project | Proved target | Axiom receipt |
|---|---|---|
| `project-03` | [`Statements.SkolemPositivityProved`](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemPositivityProved.lean#L55-L65) | [Verified dependencies](../receipts/axioms/project-03__SkolemPositivityProved.txt) |

From the `project-03` project root, rebuild the verified target with:

```bash
lake build Statements.SkolemPositivityProved
```

The receipt covers all five declarations in `SkolemPositivityProof`: `definitions_eq_2`, `sta_101`, `statement_proved_2`, `row`, and `implies`. Each depends only on `propext`, `Classical.choice`, and `Quot.sound`.

**All ten conjuncts are proved.** No conjectural axiom or open mathematical hypothesis remains.
