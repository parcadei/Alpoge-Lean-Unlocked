# Sharp Szpiro Conjecture

> **Verification status:** Lean `v4.34.1` · Mathlib `d13f23b7` · Kernel-verified with `propext`, `Classical.choice`, and `Quot.sound` only · Projects: `project-01`, `project-10`

## 1. What the Theorem Asserts

The conductor of an elliptic curve records where and how the curve has bad reduction. The minimal discriminant records considerably more: even at a prime of multiplicative reduction, its valuation can be arbitrarily large while the conductor exponent remains $1$. The sharp Szpiro conjecture bounds this excess globally, with a coefficient arbitrarily close to $6$ and an explicit error term.

The [formal statement `SzpiroConjectureSharp.Statement`](../deobfuscated/Arithmetic/project-01/src/Statements/SzpiroConjectureSharp.lean#L237-L251) has two conjuncts. The first bounds three logarithmic heights over arbitrary number fields. The second gives simultaneous bounds on the algebraic invariants, Faltings height, and Tamagawa product of a globally minimal integral model over $\mathbb Q$.

### Over number fields

Let $d,m\in\mathbb N$, let $F$ be any number field of degree $d=[F:\mathbb Q]$, and let $W/F$ be any Weierstrass model with $\Delta\ne0$. Write $D_F$ for the field discriminant and $j=c_4^3/\Delta$.

At each finite prime $v$ of $F$, let $\delta_v$ be the least discriminant valuation among models obtained from $W$ by a change of variables over $F$ and integral at $v$. The [tame conductor exponent](../deobfuscated/Arithmetic/project-01/src/Statements/SzpiroConjectureSharp.lean#L47-L73) is

$$
f_v=
\begin{cases}
0 & \delta_v=0,\\
1 & \delta_v>0\text{ and some minimal model at }v\text{ has }c_4\text{ a unit},\\
2 & \text{otherwise}.
\end{cases}
$$

Writing $Nv$ for the absolute ideal norm, define the normalized logarithmic minimal discriminant and tame conductor by

$$
D(W)=\frac1d\sum_v\delta_v\log Nv,
\qquad
T(W)=\frac1d\sum_v f_v\log Nv.
$$

The other two quantities are the [absolute logarithmic height](../deobfuscated/Arithmetic/project-01/src/Statements/SzpiroConjectureSharp.lean#L19-L23) $h(j)=\operatorname{logHeight}_1(j)/d$ and the [naive curve height](../deobfuscated/Arithmetic/project-01/src/Statements/SzpiroConjectureSharp.lean#L101-L102)

$$
h_{\mathrm{naive}}(W)
=D(W)+\frac1d\sum_{\sigma:F\hookrightarrow\mathbb C}
\log\max\{1,|\sigma(j)|\}.
$$

For the explicit double-exponential constant

$$
C(d,m)=7\cdot 2^{2^{((d+3)!)^{160}(36m+42)^2}}+72,
$$

the [number-field assertion `OverField`](../deobfuscated/Arithmetic/project-01/src/Statements/SzpiroConjectureSharp.lean#L237-L239) gives [all three inequalities](../deobfuscated/Arithmetic/project-01/src/Statements/SzpiroConjectureSharp.lean#L112-L128) with the same right-hand side:

$$
\boxed{
\max\{D(W),h(j),h_{\mathrm{naive}}(W)\}
\le
\left(6+\frac1{m+1}\right)
\left(T(W)+\frac{\log|D_F|}{d}\right)+C(d,m).
}
$$

The constant is uniform over all fields of degree $d$. In particular, the dependence on the individual field enters through the normalized logarithm of its discriminant, not through an unspecified field-dependent constant.

### Over the rationals

Let $n\in\mathbb N$ and let $W/\mathbb Z$ have $\Delta\ne0$. Assume that $W$ is [globally minimal](../deobfuscated/Arithmetic/project-01/src/Statements/SzpiroConjectureSharp.lean#L39-L41): no rational change of variables producing another integral model decreases $|\Delta|$.

Here the conductor $N=\prod_p p^{f_p}$ uses [Ogg's component-count formula](../deobfuscated/Arithmetic/project-01/src/Statements/SzpiroConjectureSharp.lean#L189-L201), rather than the tame exponents above. For each prime $p$, the exponent $f_p$ is the infimum of the natural numbers $f$ realized by an integral $p$-adic model $W_p$ in Tate form of Kodaira type $\kappa$ satisfying

$$
f+\operatorname{componentCount}(\kappa)=v_p(\Delta(W_p))+1.
$$

Define the [tower constant](../deobfuscated/Arithmetic/project-01/src/Statements/SzpiroConjectureSharp.lean#L11-L31) and the [common size bound](../deobfuscated/Arithmetic/project-01/src/Statements/SzpiroConjectureSharp.lean#L211-L212) by

$$
\varepsilon=\frac1{n+6},\qquad
K=2^{2^{2^{12(n+5)+90}}},\qquad
B=6\left(K(36N)^{1+\varepsilon}\right)^{1/(2(1-5\varepsilon))}.
$$

The [rational assertion `OverRationals`](../deobfuscated/Arithmetic/project-01/src/Statements/SzpiroConjectureSharp.lean#L241-L247) states that

$$
\begin{aligned}
\max\{|c_4|^3,c_6^2,1728|\Delta|\}&\le B^{12},\\
h_F(W)&\le\log B,\\
\operatorname{Tam}(W)&\le(2k)^{2^k}B^{12/k}
&&\text{for every }k\in\mathbb N,\ k\ge1.
\end{aligned}
$$

The [integral-model Faltings height](../deobfuscated/Arithmetic/project-01/src/Statements/SzpiroConjectureSharp.lean#L89-L95) uses the precise normalization

$$
h_F(W)=-\frac12\log\left(
2\int_{\mathbb C}\frac{dA(x)}{|4x^3+b_2x^2+2b_4x+b_6|}
\right),
$$

where $dA$ is planar Lebesgue measure. The [Tamagawa product](../deobfuscated/Arithmetic/project-01/src/Statements/SzpiroConjectureSharp.lean#L221-L232) is $\prod_p c_p$, where $c_p$ is the index in $W(\mathbb Q_p)$ of the subgroup generated by points with nonsingular reduction.

## 2. The Core Mathematical Strategy

The classical difficulty is that **the conductor largely forgets multiplicities**. A prime dividing $\Delta$ to order $100$ need contribute no more to the tame conductor than one dividing it to order $1$. A termwise comparison of valuations therefore cannot establish the desired global inequality.

The arithmetic leverage comes from the identity

$$
c_4^3-c_6^2=1728\Delta.
$$

This is an additive relation among quantities with large prescribed powers. An ABC inequality controls the height of such a relation through its prime support, rather than through the full multiplicities of its terms. The two proofs exploit that distinction in different ways.

**Over number fields**, the proof establishes a fixed-degree ABC inequality using polynomial lifting, Witt-vector constructions, and estimates at the places of a number field. It then transfers that inequality to Weierstrass models through their associated ideals. The naive-height bound requires a separate transfer: adding independent bounds for the discriminant and the archimedean contribution would risk doubling the leading coefficient.

**Over the rationals**, the local analysis produces a conductor comparison and a divisor-count bound. More precisely, for a globally minimal model it establishes

$$
\prod_{p\mid\Delta}p^{1+\mathbf1_{p\mid c_4}}\mid N,
\qquad
1\le c_p\le\max\{1,v_p(\Delta)\},
\qquad
\operatorname{Tam}(W)\le\tau(|\Delta|),
$$

where $\tau$ counts positive divisors. The first comparison lets the proof replace an auxiliary arithmetic conductor by $N$; the last turns control of the discriminant into control of the Tamagawa product.

The exponent of $N$ in $B^{12}$ is $6(1+\varepsilon)/(1-5\varepsilon)$, which tends to $6$ as $n\to\infty$. Both branches thus approach the same limiting exponent. Neither leaves ABC or a local reduction estimate as an open hypothesis.

## 3. Step-by-Step Proof Spine

### Number fields: from model lifting to three height bounds

1. **Construct the arithmetic lifting principles.**  
   The [model-lifting construction](../deobfuscated/Arithmetic/project-01/src/P/ModelLiftingPrinciples_M84814.lean#L30-L55) assembles `model_lifting_principles_1`. Its algebraic ingredients include auxiliary polynomials in characteristic $p$, Witt-vector complexity estimates, symplectic polynomial relations, and a criterion for vanishing on a grid. Chart overlaps, lifting over parameter fibers, and finite polynomial encodings supply the geometric data. Uniform absolute-value estimates and bounded multiplicities supply the arithmetic data.

2. **Deduce a uniform fixed-degree ABC inequality.**  
   These principles yield `relative_abc_fixed_degree`, from which the [sharp fixed-degree deduction](../deobfuscated/Arithmetic/project-01/src/P/ModelLiftingPrinciples_M84814.lean#L57-L61) obtains `sharp_fixed_degree_inequality`. For every $d,t\in\mathbb N$, the [reciprocal specialization](../deobfuscated/Arithmetic/project-01/src/P/OverField_M62298.lean#L7-L21) supplies the ABC bound with error parameter $1/(t+1)$ and additive constant

   $$
   A(d,t)=2^{2^{((d+3)!)^{160}(t+2)^2}}.
   $$

   Thus the curve estimates can use a whole family of proved inequalities, with the dependence on both degree and precision explicit.

3. **Transfer the ABC bound to the curve invariants.**  
   The [two number-field transfers](../deobfuscated/Arithmetic/project-01/src/P/NumberFieldDegreeHypothesisHolds_M18111.lean#L54-L61) use different properties of Weierstrass models over Dedekind domains. The integrality theorem `number_field_integrality_holds_1` yields the discriminant and $j$-height bounds together. The extension theorem `dedekind_extension_condition_holds_8` yields the bound on the combined naive height.

4. **Identify the common constant.**  
   The [field assembly](../deobfuscated/Arithmetic/project-01/src/P/OverField_M62298.lean#L9-L27) verifies the exact identity $C(d,m)=7A(d,36m+40)+72$. The shift explains the occurrence of $36m+42$ inside the double exponential. With this substitution, `OverField_1` applies both transfers to the same proved ABC family and collects the three conclusions.

### Rationals: from local reduction to a common size bound

5. **Compare the auxiliary conductor with the Ogg conductor.**  
   The [local reduction analysis](../deobfuscated/Arithmetic/project-10/src/P/CurvePrimeBound_M64755.lean#L56-L71) combines integral rescaling by changes of variables with discriminant-valuation bounds by reduction type, including the small-prime cases. The resulting `curve_reduction_estimate` yields `sharp_szpiro_condition_holds`: the conductor is positive and is divisible by the auxiliary product over primes dividing $\Delta$.

6. **Bound the local indices and their product.**  
   A separate [analysis of local points](../deobfuscated/Arithmetic/project-10/src/P/CurvePrimeBound_M64755.lean#L76-L109) uses $p$-adic norm conditions on addition and a case split by reduction type. The theorem `weierstrass_prime_comparison` relates the local index to reduction multiplicity. From there, `szpiro_prime_condition_holds` supplies both the individual index bounds and the global divisor-count estimate.

7. **Insert the proved natural-number ABC inequality.**  
   The [joint estimate](../deobfuscated/Arithmetic/project-10/src/P/SharpSzpiroConjectureOfSzpiroCondition_M56423.lean#L9-L11) passes the conductor and Tamagawa comparisons to `real_nat_estimate`. The [rational assembly](../deobfuscated/Arithmetic/project-10/src/P/OverRationals_M04824.lean#L9-L25) then supplies `natural_inequality_at_reciprocal (n + 5)`. The shift guarantees $0<\varepsilon<1/5$, and the tower gives $K\ge1$. This yields the algebraic and Faltings-height bounds; the Tamagawa estimate follows from

   $$
   \operatorname{Tam}(W)
   \le\tau(|\Delta|)
   \le(2k)^{2^k}|\Delta|^{1/k}
   \le(2k)^{2^k}B^{12/k}.
   $$

8. **Identify both conclusions with the public statement.**  
   The [number-field wrapper](../deobfuscated/Arithmetic/project-01/src/Statements/SzpiroConjectureSharpProvedF.lean#L8-L34) identifies the height definitions and all three predicates by reflexivity. The [rational wrapper](../deobfuscated/Arithmetic/project-10/src/Statements/SzpiroConjectureSharpProvedQ.lean#L20-L92) also proves equality of the sets of admissible Ogg exponents, hence of the conductor exponents and conductors. Each wrapper then transports its internal theorem to the corresponding public conjunct.

## 4. Verification & Reproducibility

The two proved targets cover both conjuncts of [`SzpiroConjectureSharp.Statement`](../deobfuscated/Arithmetic/project-01/src/Statements/SzpiroConjectureSharp.lean#L249-L251).

| Project | Proved target | Public conclusion | Axiom receipt |
|---|---|---|---|
| `project-01` | [`Statements.SzpiroConjectureSharpProvedF`](../deobfuscated/Arithmetic/project-01/src/Statements/SzpiroConjectureSharpProvedF.lean#L27-L34) | `SzpiroConjectureSharp.OverField` | [Number fields](../receipts/axioms/project-01__SzpiroConjectureSharpProvedF.txt) |
| `project-10` | [`Statements.SzpiroConjectureSharpProvedQ`](../deobfuscated/Arithmetic/project-10/src/Statements/SzpiroConjectureSharpProvedQ.lean#L82-L92) | `SzpiroConjectureSharp.OverRationals` | [Rationals](../receipts/axioms/project-10__SzpiroConjectureSharpProvedQ.txt) |

Run each command from its corresponding project root:

```bash
# project-01
lake build Statements.SzpiroConjectureSharpProvedF

# project-10
lake build Statements.SzpiroConjectureSharpProvedQ
```

Both final theorems, `SzpiroConjectureSharpProofF.statement_proved_2` and `SzpiroConjectureSharpProofQ.statement_proved_2`, depend only on `propext`, `Classical.choice`, and `Quot.sound`. No additional arithmetic axioms or unproved conjectures remain.
