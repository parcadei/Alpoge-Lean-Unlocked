# Fueter–Pólya Conjecture

> **Verification status:** Lean `v4.34.1` · Mathlib `d13f23b7` · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Projects `project-07` and `project-05`

## 1. What the Theorem Asserts

Cantor's pairing polynomials enumerate the lattice $\mathbb N^2$ by successive diagonals, where $\mathbb N=\{0,1,2,\ldots\}$. The Fueter–Pólya conjecture asserts that these are the **only polynomial bijections** from $\mathbb N^2$ onto $\mathbb N$, without any restriction on degree.

### The uniqueness theorem

Let $f\in\mathbb R[X,Y]$ and let $e:\mathbb N^2\to\mathbb N$ be a bijection. Suppose that

$$
f(x,y)=e(x,y)\qquad\text{for every }x,y\in\mathbb N.
$$

Then one of the following identities holds in $\mathbb R[X,Y]$:

$$
\boxed{
\begin{aligned}
2f&=(X+Y)^2+3X+Y,\\
&\text{or}\\
2f&=(X+Y)^2+X+3Y.
\end{aligned}
}
$$

This is precisely [`PairingUnique`](../deobfuscated/Arithmetic/project-05/src/Statements/FueterPolyaConjecture.lean#L23-L25). The coefficients may initially be arbitrary real numbers; both their rationality and the quadratic degree follow from the conclusion.

To see why these two formulas work, write $s=x+y$ and $T_s=s(s+1)/2$. The formulas become $T_s+x$ and $T_s+y$. On the diagonal $x+y=s$, each enumerates the consecutive integers

$$
T_s,\ T_s+1,\ \ldots,\ T_{s+1}-1,
$$

but in opposite directions. Because successive intervals meet without gaps or overlap, each formula gives a bijection.

### Four companion theorems

The remaining results concern polynomials $f\in\mathbb Q[X,Y]$. For integer inputs, evaluation still takes values in $\mathbb Q$, so the target sets $\mathbb N$ and $\mathbb Z$ are understood through their canonical embeddings into $\mathbb Q$.

| Domain | Precise conclusion | Formal statement |
|---|---|---|
| $\mathbb Z^2$ | For every $f$, the image $f(\mathbb Z^2)$ is not equal to $\mathbb N$. No injectivity assumption is needed. | [`NotOntoNat`](../deobfuscated/Arithmetic/project-05/src/Statements/FueterPolyaConjecture.lean#L15-L21) |
| $\mathbb Z^2$ | No $f$ restricts to a bijection from $\mathbb Z^2$ onto $\mathbb Z$. | [`NoIntPairing`](../deobfuscated/Arithmetic/project-05/src/Statements/FueterPolyaConjecture.lean#L27) |
| $\mathbb Q^2$ | No $f$ induces a bijection from $\mathbb Q^2$ onto $\mathbb Q$. | [`NoRatPairing`](../deobfuscated/Arithmetic/project-05/src/Statements/FueterPolyaConjecture.lean#L37-L38) |
| $\mathbb Q^2$ | For every odd $n\in\mathbb N$ with $n>24+2A$, the map $(x,y)\mapsto x^n+3y^n$ is injective. | [`RatInjective`](../deobfuscated/Arithmetic/project-05/src/Statements/FueterPolyaConjecture.lean#L40) |

The last theorem gives an **explicit sufficient exponent threshold**, not merely the existence of some sufficiently large exponent. Writing $S$ for the three-parameter subspace bound, the threshold is

$$
A=S(2,1,0)+S(3,1,0),\qquad N=24+2A.
$$

The [internal definition of $S$](../deobfuscated/Arithmetic/project-05/src/P/ValuationMonomialLtComparison_M48583.lean#L31-L39) is the following composition, with $\kappa_i$ denoting the corresponding `kappa` functions:

$$
S=\kappa_{40}\!\left(
\kappa_{39}\!\left(
\kappa_{41},\kappa_{34},\kappa_{33}(\kappa_{32}),
\kappa_{35}(\kappa_{34}),\kappa_{36}
\right)\right).
$$

The underlying [constant definitions](../deobfuscated/Arithmetic/project-05/src/Statements/FueterPolyaConjecture.lean#L48-L81) already include the towers $\mathrm{constantSizeC}(k)=2^{2^{2^{k+4}}}$ and $\mathrm{auxiliaryConstant}(m)=2^{2^{100000m+100000}}$. The [subspace bounds](../deobfuscated/Arithmetic/project-05/src/Statements/FueterPolyaConjecture.lean#L99-L216) add further exponentiation and recursion. The resulting threshold is explicit, but no claim of optimality is made.

## 2. The Core Mathematical Strategy

### From counting lattice points to identifying a polynomial

The difficulty is that bijectivity controls the distribution of values, not the geometry of the level sets. For example, a pairing polynomial necessarily satisfies

$$
\#\{(x,y)\in\mathbb N^2:f(x,y)\le B\}=B+1
\qquad(B\in\mathbb N).
$$

For a polynomial of degree $d$ whose leading homogeneous part is strictly positive on the nonnegative quadrant away from the origin, the natural scale of this count is $B^{2/d}$. Comparing exponents suggests $d=2$.

The catch is that the leading form may vanish in some directions. Along those directions, lower-degree terms can govern growth, so the simple scaling argument does not establish quadraticity in general.

The [integer-domain proof](../deobfuscated/Arithmetic/project-07/src/P/ModelLiftingPrinciples_M00790.lean#L59-L114) brings together polynomial-value bounds, Dirichlet-type approximation results and a Galois-tower construction for constant periods. Its final deduction requires two additional arithmetic inputs: an elimination result obtained from a Faltings coset bound and a uniform sharp Mordell bound.

These inputs support a single theorem that gives both the Cantor classification and the two impossibility results on $\mathbb Z^2$, together with an auxiliary polynomial-value estimate.

### Why rational injectivity and bijectivity diverge

Over $\mathbb Q$, the two questions separate. A polynomial bijection would require every rational level set $f(x,y)=t$ to contain exactly one rational point. Injectivity alone permits empty level sets.

The [rational non-bijectivity argument](../deobfuscated/Arithmetic/project-05/src/P/ModelLiftingPrinciples_M37896.lean#L37-L70) combines elimination with a Jacobian-and-packing criterion, finiteness of exceptional fibres, specialization, valuation bounds and a ring model of a Galois extension of a rational function field. The final deduction also requires an arithmetic reduction, a rational-vector condition and a compatible complex structure.

By contrast, the injectivity theorem must rule out nontrivial solutions of the collision equation

$$
x^n-u^n=3(v^n-y^n),\qquad x,y,u,v\in\mathbb Q.
$$

Here the decisive input is a [number-field valuation estimate obtained from a computable subspace-packing bound](../deobfuscated/Arithmetic/project-05/src/P/ValuationMonomialLtComparison_M48583.lean#L31-L42). The contributions at parameters $(2,1,0)$ and $(3,1,0)$ add to give precisely the constant $A$ in the exponent threshold.

Oddness is essential: for positive even $n$, replacing a nonzero $x$ by $-x$ immediately produces a collision.

## 3. Step-by-Step Proof Spine

### 1. Establish the two arithmetic inputs for the integer domain

The [arithmetic input module](../deobfuscated/Arithmetic/project-07/src/P/ExistsSectionDerivativeMatrix_M05948.lean#L8-L10) supplies two independently proved statements:

- **Elimination.** The theorem `exists_section_derivative_matrix` applies `modular_independence_reduction` to `arithmetic_bounds_of_faltings_coset_bound`, producing `elimination_value`.
- **Uniformity.** The theorem `stable_lift_of_fibre_and_high` applies `auxiliary_condition_18` to the corresponding stable-lifting result from `IntegerIntegral`, producing `exists_uniform_sharp_mordell_bound`.

These are exactly the two hypotheses required by the integer model-lifting theorem.

### 2. Deduce all three integer-domain conclusions at once

With elimination and uniformity available, [`independence_bounds_of_model_lifting_jump`](../deobfuscated/Arithmetic/project-07/src/P/ModelLiftingPrinciples_M00790.lean#L113-L114) proves the conjunction

$$
\mathrm{NotOntoNat}\ \land\ \mathrm{FewIfBelow}\ \land\
\mathrm{PairingUnique}\ \land\ \mathrm{NoIntPairing}.
$$

The [four projection theorems](../deobfuscated/Arithmetic/project-07/src/P/NotOntoNat_M03983.lean#L6-L12) extract the individual conclusions. In particular, `pairing_unique` and `no_integer_pairing` use the same two arithmetic inputs as `not_onto_nat`; none of the three public conclusions is assumed to prove another.

The [integer wrapper](../deobfuscated/Arithmetic/project-07/src/Statements/FueterPolyaConjectureProvedA.lean#L4-L22) then identifies the public polynomial and evaluation definitions with their internal counterparts by definitional equality. It assembles the three requested conclusions into `FueterPolyaConjecture.IntegerStatement`.

### 3. Supply the three inputs excluding rational bijections

The [rational model-lifting theorem](../deobfuscated/Arithmetic/project-05/src/P/ModelLiftingPrinciples_M37896.lean#L69-L70) reduces non-bijectivity to three conditions. Their [proofs](../deobfuscated/Arithmetic/project-05/src/P/ValuationMonomialLtComparison_M48583.lean#L18-L29) explain how the arithmetic and geometric ingredients fit together:

1. The arithmetic reduction follows from an intermediate-field condition applied to the established scheme-computability and polynomial conditions.
2. The rational-vector condition follows from absolute-value-to-valuation transfer, using a valuation-polynomial specification, a valued-field criterion and an invariant complex weight.
3. The compatible complex structure uses that rational-vector condition together with compatibility of absolute values and valuations on curves, curve integrality and a tower-pairing reduction.

Because all three conditions have now been proved, [`no_rational_pairing`](../deobfuscated/Arithmetic/project-05/src/P/NoRationalPairing_M90531.lean#L7) applies the reduction without leaving any arithmetic or geometric hypothesis open.

### 4. Convert the packing estimate into an exponent bound

The quantitative argument first constructs `subspaceConstant_1` and defines `termsConst_1` as the sum of its two specified evaluations.

The theorem [`valuation_monomial_lt_comparison`](../deobfuscated/Arithmetic/project-05/src/P/ValuationMonomialLtComparison_M48583.lean#L35-L42) then applies `number_field_valuation_of_dimension_bound` to this subspace constant and `computable_packing_composition`. Its conclusion is the intermediate assertion `fueter_polya_assertion termsConst_1`.

That assertion is precisely what [`rational_injective_of_terms_constant`](../deobfuscated/Arithmetic/project-05/src/P/NoRationalPairing_M90531.lean#L9-L10) needs to establish injectivity for every odd $n>24+2A$ whenever $A$ equals `termsConst_1`.

### 5. Match the public constants and assemble the rational result

The public exponent bound must agree with the one used in the valuation proof. The [rational wrapper](../deobfuscated/Arithmetic/project-05/src/Statements/FueterPolyaConjectureProvedB.lean#L4-L107) therefore identifies the two rational predicates and matches the constituent bounds, including the derivative constant, the primitive-element and norm-form constants, and the recursive packing bound.

These identifications allow `FueterPolyaConjectureProofB.statement_proved_2` to establish `RationalCase` with the specified public constant. The same [wrapper](../deobfuscated/Arithmetic/project-05/src/Statements/FueterPolyaConjectureProvedB.lean#L184-L202) supplies `exists_int_of_linear_tests`, which combines `IntegerStatement` with the rational result to yield `FueterPolyaConjecture.Statement`.

The integer and rational components are thus both proved independently. **No additional conjecture remains as an open hypothesis.**

## 4. Verification & Reproducibility

Both build targets are kernel-verified. Their final theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

| Project | Proved target | Verified scope | Axiom audit |
|---|---|---|---|
| `project-07` | [`Statements.FueterPolyaConjectureProvedA`](../deobfuscated/Arithmetic/project-07/src/Statements/FueterPolyaConjectureProvedA.lean#L1-L22) | `IntegerStatement`: `PairingUnique`, `NotOntoNat`, `NoIntPairing` | [Receipt A](../receipts/axioms/project-07__FueterPolyaConjectureProvedA.txt) |
| `project-05` | [`Statements.FueterPolyaConjectureProvedB`](../deobfuscated/Arithmetic/project-05/src/Statements/FueterPolyaConjectureProvedB.lean#L1-L202) | `RationalCase`: `NoRatPairing`, `RatInjective (24 + 2 * termsConst)`; combination with `IntegerStatement` | [Receipt B](../receipts/axioms/project-05__FueterPolyaConjectureProvedB.txt) |

Run each command from its corresponding project root:

```bash
# project-07
lake build Statements.FueterPolyaConjectureProvedA

# project-05
lake build Statements.FueterPolyaConjectureProvedB
```
