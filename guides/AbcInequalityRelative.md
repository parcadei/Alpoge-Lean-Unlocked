# Relative abc Inequality

> **Verification status:** Lean `v4.34.1` (Mathlib `d13f23b7`) · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Projects: `project-13`, `project-02`

## 1. What the Theorem Asserts

The classical $abc$ problem asks how large a solution of $a+b=c$ can be relative to the primes dividing $abc$. Writing $x=a/c$ gives $1-x=b/c$, so the same question can be expressed in terms of the height of $x$ and the primes at which either $x$ or $1-x$ fails to be a unit.

Over number fields, a second issue arises: **how much does the inequality cost as the field varies?** The theorem gives two answers. One fixes the relative degree of an extension while allowing its base field to vary. The other allows arbitrary absolute degrees and gives two explicit tradeoffs between the radical and discriminant coefficients.

### Heights, radicals, and discriminants

For a number field $F$, write $d_F=[F:\mathbb Q]$. For $x\in F\setminus\{0,1\}$, define

$$
h_F(x)=\frac{\operatorname{logHeight}_1(x)}{d_F},
\qquad
D_F=\frac{\log|\operatorname{discr}F|}{d_F},
$$

$$
R_F(x)=\frac{1}{d_F}
\sum_{\substack{\mathfrak p\subset\mathcal O_F\text{ nonzero prime}\\
v_{\mathfrak p}(x)\ne1\ \lor\ v_{\mathfrak p}(x-1)\ne1}}
\log N\mathfrak p.
$$

Here $h_F$ is the absolute logarithmic height, $D_F$ is the logarithm of the root discriminant, and $N\mathfrak p=|\mathcal O_F/\mathfrak p|$. The valuations are multiplicative, so a local unit has valuation $1$. The radical counts each contributing prime **once**, regardless of its multiplicity or whether both conditions hold.

For example, if $F=\mathbb Q$ and $x=a/c$ with $a,b,c$ positive coprime integers satisfying $a+b=c$, then $h_F(x)=\log c$, $D_F=0$, and $R_F(x)=\log\operatorname{rad}(abc)$.

The formal definitions are [`absoluteLogHeight` and `logarithmicRadical`](../deobfuscated/Arithmetic/project-02/src/Statements/AbcInequalityRelative.lean#L14-L18).

### Part A — Fixed relative degree

For every $r,n\in\mathbb N$, every extension of number fields $F/k$ with $[F:k]=r$, and every $x\in F\setminus\{0,1\}$,

$$
h_F(x)\le
\left(1+\frac1{n+1}\right)\bigl(R_F(x)+D_F\bigr)
+C\left(D_k+(1+\log d_k)^E\right),
$$

where the constants depend only on $r$ and $n$:

$$
M=((r+3)!)^{160}(n+2)^2,
\qquad E=2^M,
\qquad C=2^{2^M}.
$$

The same coefficient, arbitrarily close to $1$, multiplies both the radical and the top-field discriminant. The remaining error depends on the base field through its root discriminant and logarithmic degree, with no further dependence on $F$.

In particular, taking $k=\mathbb Q$ makes the additive error exactly $C$. This gives a bound uniform over **all number fields of absolute degree $r$**, not merely over the elements of one fixed field.

See [`RelativeAt` and `AbcRelativeFixedDegree`](../deobfuscated/Arithmetic/project-02/src/Statements/AbcInequalityRelative.lean#L25-L36).

### Part B — All degrees

For every $t\in\mathbb N$, every number field $F$, and every $x\in F\setminus\{0,1\}$, **both** inequalities below hold in the common form

$$
h_F(x)\le A R_F(x)+B D_F+C(1+\log d_F)^E.
$$

The coefficients are explicit, with no restriction on $d_F$:

| Family | Radical coefficient $A$ | Discriminant coefficient $B$ | Constant $C$ | Exponent $E$ |
|---|---|---|---|---|
| Slope two | $2+\frac1{t+1}$ | $2+\frac1{t+1}$ | $2^{(4096(t+1))^{864}}$ | $2^{60}$ |
| Slope one | $1+\frac1{t+1}$ | $2^{2^{13}(t+2)}$ | $2^{2^{2^{16}(t+2)}}$ | $2^{2^{13}(t+2)}$ |

The slope-two family keeps the radical and discriminant coefficients equal and the logarithmic exponent independent of $t$. The slope-one family brings the radical coefficient arbitrarily close to $1$, but the discriminant coefficient and logarithmic exponent grow with $t$.

Thus the unrestricted-degree result does **not** assert that both coefficients can simultaneously approach $1$ with the displayed all-degree error. That simultaneous control is the distinguishing feature of Part A.

See [`AllFieldsAt`, `SlopeTwoExplicit`, and `SlopeOneExplicit`](../deobfuscated/Arithmetic/project-02/src/Statements/AbcInequalityRelative.lean#L43-L57). The [full statement](../deobfuscated/Arithmetic/project-02/src/Statements/AbcInequalityRelative.lean#L61-L68) is `RelativeForm ∧ AllDegrees`, where `AllDegrees` is itself the conjunction of the two slope bounds.

## 2. The Core Mathematical Strategy

The difficulty is that height remembers **multiplicity**, whereas the radical remembers only **support**. A prime dividing a numerator to order $m$ still contributes just $\log N\mathfrak p$ to the unnormalized radical. A direct comparison of local contributions therefore cannot recover the desired coefficient. The proof must exploit the relation between $x$ and $1-x$ while controlling the arithmetic cost of the auxiliary constructions.

For fixed relative degree, the proof brings together three kinds of control:

- **Polynomial relations in Witt coordinates.** Truncation makes evaluation depend on finitely many coordinates. Localizing at the zeroth Witt coefficient of a denominator makes that coefficient invertible, so rational expressions can be handled through polynomial relations after clearing denominators. A coefficient bound then supplies the required transfer of Witt-coordinate complexity.
- **Height bounds and integral matrices.** A bihomogeneous height estimate supplies two inputs, one for roots and one for heights. Integral matrix witnesses and shifted polynomial estimates turn these into separate bounds for factorial growth and arithmetic polynomial size.
- **Absolute values across places.** The reduction combines bounds at places with a rank-one absolute-value condition. These inputs provide the arithmetic control needed alongside polynomial elimination and a basis of derivations.

For unrestricted degree, the proof instead establishes a common numerical bound from arithmetic polynomial estimates and a bounded basis of multiples. The slope-two argument combines this bound with conductor-ring and lifting results. The slope-one argument needs additional control over linear independence, polynomial degrees, and discriminants.

The two all-degree inequalities are therefore **parallel consequences of shared arithmetic inputs**. The slope-one inequality is not obtained by simply adjusting the constants in the slope-two inequality.

## 3. Step-by-Step Proof Spine

### A. Fixed relative degree — `project-13`

1. **Reduce Witt evaluation to finite coordinate data.**  
   Agreement of the first $n$ coordinates gives agreement of the corresponding polynomial evaluations, and equality after truncation is preserved by Witt-polynomial evaluation. These [truncation and functoriality lemmas](../deobfuscated/Arithmetic/project-13/src/P/EvVariable_M04846.lean#L17-L40) allow the argument to work with finitely many coordinates. The proof then [localizes at the denominator’s zeroth coefficient](../deobfuscated/Arithmetic/project-13/src/P/EvVariable_M04846.lean#L73-L118) and constructs a distinguished Witt unit. The resulting [coefficient estimate and complexity transfer](../deobfuscated/Arithmetic/project-13/src/P/EvVariable_M04846.lean#L160-L181) supply `witt_complexity_transfer_holds`.

2. **Prove the lifting and absolute-value conditions.**  
   The relative argument packages its requirements in [`ModelLiftingPrinciples`](../deobfuscated/Arithmetic/project-13/src/P/ModelLiftingPrinciples_M71211.lean#L21-L44). The [construction of `model_lifting_principles_1`](../deobfuscated/Arithmetic/project-13/src/P/ModelLiftingPrinciples_M23062.lean#L25-L50) supplies all 25 fields, including the Witt transfer, auxiliary matrices, polynomial lifting and substitution, absolute-value comparisons, and the relative reduction itself. From this package, [`absolute_value_condition_of_model_lifting`](../deobfuscated/Arithmetic/project-13/src/P/ModelLiftingPrinciples_M71211.lean#L48-L49) extracts the rank-one number-field condition.

3. **Use the same height estimate in two distinct ways.**  
   The [relative height reduction](../deobfuscated/Arithmetic/project-13/src/P/ModelLiftingPrinciples_M71211.lean#L70-L82) begins with `DifferentialMatrixModel.bihomogeneous_height_bounds`. Its `root` component supplies an integral matrix witness for `factorial_growth_transfer_holds`; its `height` component supplies one for `arithmetic_polynomial_bound_holds_4`. Both branches use a shifted polynomial estimate and the same generator-step bound. The reduction then combines these results with `derivation_basis_indexed_by_triple_card`, number-field elimination, and the two absolute-value inputs.

4. **Discharge the relative reduction.**  
   Applying the reduction to the completed lifting package proves [`relative_abc_fixed_degree`](../deobfuscated/Arithmetic/project-13/src/P/ModelLiftingPrinciples_M23062.lean#L52-L54). The [public wrapper](../deobfuscated/Arithmetic/project-13/src/Statements/AbcInequalityRelativeProvedA.lean#L10-L17) identifies the internal height, radical, and relative inequality with their public definitions by reflexivity, then transports the proof to `RelativeForm`.

### B. Unrestricted degree — `project-02`

5. **Establish the shared numerical bound.**  
   The proof combines a number-field ideal principle and a number-field bound to obtain an arithmetic polynomial condition. Together with a ring property and `exists_bounded_basis_of_multiples`, this gives [`natural_number_condition_holds`](../deobfuscated/Arithmetic/project-02/src/P/NaturalNumberConditionHolds_M21881.lean#L9-L10) through `nat_bound_of_height_and_frame`. Both slope arguments use this result.

6. **Obtain the explicit slope-two estimate.**  
   The numerical bound, `conductor_ring_hypotheses`, and `LieFactorIsomorphism.model_lifting_principles_1` are the three inputs to `slope_two_of_model_lifting`. Its first conclusion gives a height estimate in terms of auxiliary bounding functions; its second gives the [explicit slope-two inequality](../deobfuscated/Arithmetic/project-02/src/P/NaturalNumberConditionHolds_M21881.lean#L12-L15) with the constants in Section 1.

7. **Strengthen the arithmetic inputs for slope one.**  
   A [separate 13-field lifting package](../deobfuscated/Arithmetic/project-02/src/P/ModelLiftingPrinciples_M41463.lean#L24-L37) supplies, among other results, $p$-adic polynomial reduction, coefficient-height bounds, finite-place sum estimates, Dedekind-ring bounds, and growth control under squarefree specialization. The [effective-bound reduction](../deobfuscated/Arithmetic/project-02/src/P/ModelLiftingPrinciples_M41463.lean#L39-L43) adds number-field and ideal linear-independence estimates, a computable polynomial-degree estimate at parameter $3$, and a numerical inequality using positivity of the squared residue index. Finally, `explicit_slope_one_bound` combines that effective bound with `discriminant_bound_3`.

8. **Supply the remaining inputs and pair the conclusions.**  
   The [slope-one application](../deobfuscated/Arithmetic/project-02/src/P/FixedDegreeInequality_M25374.lean#L6-L7) supplies the shared numerical bound, the conductor-ring theorem, and the required Dedekind arithmetic condition from the existing lifting package. The [public wrapper](../deobfuscated/Arithmetic/project-02/src/Statements/AbcInequalityRelativeProvedB.lean#L10-L20) pairs `explicit_slope_two` with `slope_one_explicit` and transports their conjunction to `AllDegrees`.

Every conditional reduction used in these final applications receives proved inputs. **Neither target leaves an open arithmetic hypothesis.**

## 4. Verification & Reproducibility

The two verified targets establish complementary conjuncts of the full statement.

| Project | Proved target | Conclusion | Axiom receipt |
|---|---|---|---|
| `project-13` | [`Statements.AbcInequalityRelativeProvedA`](../deobfuscated/Arithmetic/project-13/src/Statements/AbcInequalityRelativeProvedA.lean#L15-L17) | `RelativeForm` | [Receipt A](../receipts/axioms/project-13__AbcInequalityRelativeProvedA.txt) |
| `project-02` | [`Statements.AbcInequalityRelativeProvedB`](../deobfuscated/Arithmetic/project-02/src/Statements/AbcInequalityRelativeProvedB.lean#L18-L20) | `AllDegrees` | [Receipt B](../receipts/axioms/project-02__AbcInequalityRelativeProvedB.txt) |

Both final theorems, `AbcInequalityRelativeProofA.statement_proved_2` and `AbcInequalityRelativeProofB.statement_proved_2`, depend only on `propext`, `Classical.choice`, and `Quot.sound`.

Run each build from the corresponding project root.

**`project-13` — Fixed relative degree**

```sh
lake build Statements.AbcInequalityRelativeProvedA
```

**`project-02` — Both unrestricted-degree inequalities**

```sh
lake build Statements.AbcInequalityRelativeProvedB
```
