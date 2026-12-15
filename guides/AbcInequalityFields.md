# The $abc$ Inequality over Number Fields

> **Verification status:** Lean `v4.34.1` (`Mathlib d13f23b7`) kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project: `project-13`

## 1. What the Theorem Asserts

The classical $abc$ problem asks how large a sum $a+b=c$ of coprime positive integers can be relative to the product of the distinct primes dividing $abc$. Writing $x=a/c$ puts the three integers on an equal footing: the primes dividing $abc$ are precisely those at which $x$ or $x-1=-b/c$ fails to be a unit.

That formulation makes sense over any number field. Let $F$ be a number field of degree $d=[F:\mathbb Q]$, with ring of integers $\mathcal O_F$ and discriminant $\Delta_F$. For $x\in F\setminus\{0,1\}$, write

$$
h(x)=\frac{\operatorname{logHeight}_1(x)}{d},
\qquad
D_F=\frac{\log|\Delta_F|}{d}
$$

for the **absolute logarithmic height** and the **normalized log-discriminant**. The **logarithmic radical** is

$$
r_F(x)=\frac1d
\sum_{\substack{\mathfrak p\subset\mathcal O_F\text{ nonzero prime}\\
v_{\mathfrak p}(x)\ne1\ \lor\ v_{\mathfrak p}(x-1)\ne1}}
\log N\mathfrak p,
\qquad
N\mathfrak p=\#(\mathcal O_F/\mathfrak p).
$$

The [formal definitions of height and radical](../deobfuscated/Arithmetic/project-13/src/Statements/AbcInequalityFields.lean#L15-L21) use multiplicative valuations, so a local unit has valuation $1$. Each contributing prime ideal counts **once**, even when both valuations differ from $1$.

For $F=\mathbb Q$ and $x=a/c$ as above, these quantities reduce to $h(x)=\log c$, $D_F=0$, and $r_F(x)=\log\operatorname{rad}(abc)$. The number-field theorem gives three explicit versions of the resulting height bound.

### Two sharp bounds for the radical and discriminant together

To display the constants without ambiguous exponent towers, define $T_0(u)=u$ and $T_{k+1}(u)=2^{T_k(u)}$, exactly as in the recursive definition of [`tower`](../deobfuscated/Arithmetic/project-13/src/Statements/AbcInequalityFields.lean#L31-L33).

For every $d,n\in\mathbb N$, every number field $F$ of degree $d$, and every $x\in F\setminus\{0,1\}$, **each** of the following two choices of $C(d,n)$ gives the inequality

$$
h(x)\le
\left(1+\frac1{n+1}\right)\bigl(r_F(x)+D_F\bigr)+C(d,n).
$$

| Form | Explicit additive constant $C(d,n)$ |
|---|---|
| [All degrees](../deobfuscated/Arithmetic/project-13/src/Statements/AbcInequalityFields.lean#L57-L58) | $T_3\!\left(((d+3)!)^{80(d+1)}(n+2)^{d+1}\right)$ |
| [Fixed degree](../deobfuscated/Arithmetic/project-13/src/Statements/AbcInequalityFields.lean#L68) | $T_2\!\left(((d+3)!)^{160}(n+2)^2\right)$ |

Both assertions use the same [sharp inequality predicate](../deobfuscated/Arithmetic/project-13/src/Statements/AbcInequalityFields.lean#L45-L47) and quantify over **all** degrees. The distinction lies in the constants: the fixed-degree estimate removes one exponential layer and makes the dependence on $n+2$ quadratic inside the tower.

### A separate bound for the discriminant

The third assertion keeps the coefficient of the radical arbitrarily close to $1$ but allows a larger coefficient on the discriminant. In return, the remaining degree dependence is only a power of $1+\log d$.

Precisely, for every $t\in\mathbb N$, every number field $F$, and every $x\in F\setminus\{0,1\}$, with $d=[F:\mathbb Q]$,

$$
h(x)\le
\left(1+\frac1{t+1}\right)r_F(x)
+
T_2\!\left(2^{16}(t+2)\right)
\left(
D_F+(1+\log d)^{\,2^{\,2^{13}(t+2)}}
\right).
$$

In this [third inequality](../deobfuscated/Arithmetic/project-13/src/Statements/AbcInequalityFields.lean#L76-L78), both the multiplier of $D_F$ and the exponent of $1+\log d$ depend on $t$ alone. The public proposition [`AbcInequalityFields.Statement`](../deobfuscated/Arithmetic/project-13/src/Statements/AbcInequalityFields.lean#L82-L85) is the conjunction of all three bounds.

## 2. The Core Mathematical Strategy

The difficulty is the loss of multiplicity. If $p^k$ divides $a$, the radical credits that prime with only $\log p$, however large $k$ becomes. The height, by contrast, measures the full size of the triple. A pointwise comparison of the two contributions at $p$ cannot recover the desired inequality. The proof must exploit the relation between $x$ and $x-1$ across places.

The three bounds approach that problem through different intermediate statements.

- **All degrees: control degree and size simultaneously.** An auxiliary polynomial can have modest degree but enormous coefficients, so degree control alone does not give height control. The proof combines polynomial degree and size bounds with estimates for evaluation, height, and trace. Comparisons of absolute values under field extension and across places enter the same reduction, which produces both quantitative relative bounds and the relative $abc$ condition needed for the first inequality.
- **Fixed degree: retain finite local information through polynomial evaluation.** At a prime $p$, two families of Witt vectors agreeing through the first $n$ coordinates give the same polynomial evaluations after truncation to length $n$. To accommodate denominators, the proof localizes at the zeroth Witt coordinate of the evaluated denominator. This makes that coordinate invertible and permits a Witt-unit construction, denominator clearing, and coefficient bounds. The resulting control feeds a reduction that also uses integral matrices and bihomogeneous height estimates.
- **Separate discriminant: organize the local comparisons by prime.** The proof constructs a system of rational places with compatible residue-field specializations, local subspace maps, and integral matrix relations. Prime-level descent then establishes an almost-superadditivity property: an auxiliary quantity satisfies a lower bound under combination, up to an error. An explicit arithmetic approximation theorem converts that property into the height inequality with the discriminant term separated.

The relative $abc$ conditions, the lifting principles, and almost-superadditivity are all **proved intermediate results**. None remains an open hypothesis of the final theorem.

## 3. Step-by-Step Proof Spine

### 1. Obtain the relative condition for arbitrary degrees

The first reduction takes four groups of inputs: arithmetic polynomial estimates; height, evaluation, and trace estimates; absolute-value comparisons; and algebraic reductions involving derivations, integral solutions, factorial growth, elimination, and Witt and Dedekind relations.

Together they establish [`relative_bounds_and_relative_abc`](../deobfuscated/Arithmetic/project-13/src/P/RelativeBoundsAndRelativeAbc_M26645.lean#L22-L33). Its first conclusion gives, for every pair $r,n$, a relative estimate with the explicit degree and size functions `polynomial_degree_bound_two_params` and `polynomial_size_bound_of_degree_and_dimension`. Its second conclusion is the relative $abc$ condition itself.

Projecting onto that second conclusion gives [`relative_abc_condition_holds`](../deobfuscated/Arithmetic/project-13/src/P/RelativeBoundsAndRelativeAbc_M26645.lean#L35). The [first component of the final proof](../deobfuscated/Arithmetic/project-13/src/Statements/AbcInequalityFieldsProved.lean#L24-L25) applies `sharp_inequality_all_degrees_of_relative_abc` to precisely this result.

### 2. Control Witt-coordinate complexity at finite precision

The fixed-degree argument begins with a useful compatibility. For a prime $p$, a polynomial $P$ over the Witt vectors $W_p(K)$, and two families of Witt-vector inputs $z,z'$, write $\tau_n$ for truncation to length $n$. Then

$$
\bigl(\forall i,\ \tau_n(z_i)=\tau_n(z'_i)\bigr)
\quad\Longrightarrow\quad
\tau_n(P(z))=\tau_n(P(z')).
$$

The proof of [`truncate_witt_eval_congr`](../deobfuscated/Arithmetic/project-13/src/P/EvVariable_M04846.lean#L32-L40) uses the fact that truncation is a ring homomorphism. Consequently, higher Witt coordinates cannot affect the retained output.

The catch is division. The proof [localizes the coordinate algebra](../deobfuscated/Arithmetic/project-13/src/P/EvVariable_M04846.lean#L73-L104) at the zeroth coordinate of the universal denominator evaluation and constructs a distinguished Witt unit in characteristic $p$. For positive truncation length, specialization extends to this localization whenever the corresponding zeroth coordinate is a unit. The ensuing [denominator-clearing and coefficient estimates](../deobfuscated/Arithmetic/project-13/src/P/EvVariable_M04846.lean#L118-L181) establish `witt_complexity_transfer_holds`.

### 3. Convert model lifting into the sharp fixed-degree bound

Witt-coordinate control supplies one of the twenty-five requirements in [`ModelLiftingPrinciples`](../deobfuscated/Arithmetic/project-13/src/P/ModelLiftingPrinciples_M71211.lean#L21-L46). The others include auxiliary matrices, polynomial inversion and vanishing, homogeneity, and absolute-value estimates. The construction [`model_lifting_principles_1`](../deobfuscated/Arithmetic/project-13/src/P/ModelLiftingPrinciples_M23062.lean#L25-L50) supplies a proof of every field.

The [fixed-degree relative reduction](../deobfuscated/Arithmetic/project-13/src/P/ModelLiftingPrinciples_M71211.lean#L70-L82) first obtains bihomogeneous height bounds. From these it takes integral matrix witnesses for two distinct purposes: transferring factorial growth and bounding arithmetic polynomials. It combines those estimates with elimination, a derivation-basis result, and absolute-value bounds across places.

Applying this reduction to the completed lifting principles proves `relative_abc_fixed_degree`. The [next application](../deobfuscated/Arithmetic/project-13/src/P/ModelLiftingPrinciples_M23062.lean#L54-L56) converts that relative theorem into `sharp_fixed_degree_inequality`, the second conjunct.

### 4. Construct the local data for prime-level descent

For the third bound, a [closed flat family and a lifted constraint subspace](../deobfuscated/Arithmetic/project-13/src/P/ExponentGrowth_M14770.lean#L8-L10) establish the exponent-growth condition. The proof uses this condition to access a projective image criterion, which yields [a matrix relation, configuration measure data, and then a dense rational place system](../deobfuscated/Arithmetic/project-13/src/P/ExistsAlgClosedValuationExtension_M27266.lean#L64-L68).

The [construction of that system](../deobfuscated/Arithmetic/project-13/src/P/ExistsAlgClosedValuationExtension_M27266.lean#L36-L62) chooses, for each rational prime $\ell$, a chart whose denominator avoids $\ell$. This permits specialization to an algebraic closure of the prime field. The system records how reduction interacts with the action, how subspaces compare after scalar extension, and how relations pass to integral matrices. These compatibilities supply the local submodule condition used in descent.

### 5. Extract the separate discriminant estimate

The [prime-level descent argument](../deobfuscated/Arithmetic/project-13/src/P/FixedDegreeInequality_M30189.lean#L22-L29) combines that local submodule condition with number-field prime bounds, polynomial and matrix conditions, a map of projective relations, and model lifting. Its conclusion is `observable_almost_superadditive`, exactly the input required by the arithmetic approximation theorem.

Applying `LieFactorIsomorphism.explicit_arithmetic_approximation_bound` to this result gives the estimate for $t,F,x$. A [trace-nondegeneracy identity and a rearrangement of the sum](../deobfuscated/Arithmetic/project-13/src/P/FixedDegreeInequality_M30189.lean#L31-L33) put it in the stated form, proving `fixed_degree_inequality`.

### 6. Identify and assemble the public theorem

The [seven definition equalities](../deobfuscated/Arithmetic/project-13/src/Statements/AbcInequalityFieldsProved.lean#L7-L16) hold by reflexivity, including the height and radical normalizations and the tower recursion. The [statement identification](../deobfuscated/Arithmetic/project-13/src/Statements/AbcInequalityFieldsProved.lean#L18-L22) likewise holds by reflexivity: the public proposition is definitionally the conjunction of the three proven conclusions.

The final theorem [`EffectiveFaltingsProof.statement_proved_2`](../deobfuscated/Arithmetic/project-13/src/Statements/AbcInequalityFieldsProved.lean#L24-L27) therefore assembles the three proofs directly, without any additional mathematical hypothesis.

## 4. Verification & Reproducibility

A single verified target contains all three inequalities.

| Project | Proved target | Axiom receipt |
|---|---|---|
| `project-13` | [`Statements.AbcInequalityFieldsProved`](../deobfuscated/Arithmetic/project-13/src/Statements/AbcInequalityFieldsProved.lean#L1-L27) | [Verified axiom dependencies](../receipts/axioms/project-13__AbcInequalityFieldsProved.txt) |

The receipt reports exactly `propext`, `Classical.choice`, and `Quot.sound` for each of `EffectiveFaltingsProof.definitions_eq_2`, `EffectiveFaltingsProof.sta_101`, and `EffectiveFaltingsProof.statement_proved_2`.

To rebuild the target from the `project-13` project root:

```bash
lake build Statements.AbcInequalityFieldsProved
```
