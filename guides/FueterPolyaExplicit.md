# Fueter–Pólya Explicit

> **Verification status:** Lean `v4.34.1` (`Mathlib d13f23b7`) · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project: `project-03`

## 1. What the Theorem Asserts

For each natural number $n$, consider the polynomial map

$$
F_n:\mathbb Q^2\longrightarrow\mathbb Q,
\qquad F_n(x,y)=x^n+3y^n.
$$

The theorem gives an explicit exponent beyond which **every odd member of this family is injective**.

To specify the cutoff, define a tower of powers of $2$ with seed $z\in\mathbb N$ by

$$
T_0(z)=z,\qquad T_{h+1}(z)=2^{T_h(z)}.
$$

**Theorem.** For every $n\in\mathbb N$ satisfying

$$
\boxed{n\ \text{odd}\qquad\text{and}\qquad n\ge T_6(421),}
$$

and for all $a,b,c,d\in\mathbb Q$,

$$
a^n+3b^n=c^n+3d^n
\quad\Longrightarrow\quad
a=c\ \text{and}\ b=d.
$$

The cutoff uses exactly six applications of $x\mapsto 2^x$ to $421$. Oddness is essential: for every positive even exponent, $F_n(x,y)=F_n(-x,y)$. The theorem makes no claim that the cutoff is optimal.

The formal definition [`InjectiveFrom`](../deobfuscated/Arithmetic/project-03/src/Statements/FueterPolyaExplicit.lean#L11-L12) allows an arbitrary seed $z$, writing the cutoff as `(fun x : ℕ => 2 ^ x)^[6] z`. The public proposition [`FueterPolyaExplicit.Statement`](../deobfuscated/Arithmetic/project-03/src/Statements/FueterPolyaExplicit.lean#L16-L17) takes $z=421$.

## 2. The Core Mathematical Strategy

The difficulty is that equality of two polynomial values gives only one equation in four variables. After clearing denominators, a collision becomes an integer relation

$$
a^n+3b^n-c^n-3d^n=0.
$$

The proof exploits a disparity between **the size of an integer and the primes supporting it**. Raising an integer to the $n$-th power multiplies its prime multiplicities by $n$ but introduces no new primes. The coefficients in the collision introduce at most one additional prime, namely $3$.

To quantify that disparity, consider a zero sum $x_1+\cdots+x_r=0$ of integers, with $r=3$ or $4$. Suppose it is *primitive*, meaning $\gcd(|x_1|,\ldots,|x_r|)=1$, and *nondegenerate*, meaning no nonempty proper subsum vanishes. Define its radical by

$$
R=\operatorname{rad}\left(\left|\prod_{j=1}^{r}x_j\right|\right)
=\prod_{p\,\mid\,|\prod_j x_j|}p,
$$

where the product runs over distinct primes. The decisive arithmetic estimate is

$$
\boxed{|x_i|\le e^B R^4\qquad\text{for every }i.}
$$

Why does a fourth power suffice? For weighted powers $x_i=s_i z_i^n$ with $s_i\in\{\pm1,\pm3\}$ and nonzero integer bases of maximum absolute value $M$, their radical satisfies $R\le 3M^4$. Thus the radical contributes at most $3^4M^{16}$ to the bound, whereas a largest base contributes a power of size at least $M^n$ before normalization. The proof controls the common factor removed in making the relation primitive and obtains the sufficient condition

$$
24+2B<n.
$$

The catch is that a radical estimate with an unspecified constant would give no numerical cutoff. The proof instead derives a logarithmic height bound with an explicit additive constant, exponentiates it, and shows that **$B=T_6(420)$ suffices**. Increasing the seed from $420$ to $421$ then absorbs both the factor $2$ and the additive $24$.

The independence bound, the auxiliary finite-field results, and the numerical comparison are all supplied by proved theorems. No radical inequality or other conjectural arithmetic hypothesis remains open.

## 3. Step-by-Step Proof Spine

### Step 1. Turn a rational collision into an integer collision

Choose a common nonzero denominator $D$ for the four rational coordinates $u,v,u',v'$. The [denominator-clearing lemma](../deobfuscated/Arithmetic/project-03/src/P/ExistsIntegerMulOfDenDvd_M15143.lean#L333-L339) gives integers $a,b,c,e$ representing $Du,Dv,Du',Dv'$.

Because the polynomial is homogeneous of degree $n$, multiplying the collision by $D^n$ gives

$$
a^n+3b^n=c^n+3e^n.
$$

The [rational reduction](../deobfuscated/Arithmetic/project-03/src/P/ExistsIntegerMulOfDenDvd_M15143.lean#L340-L360) therefore needs only integer injectivity: once $a=c$ and $b=e$, cancellation of $D$ recovers both rational coordinates.

### Step 2. Separate genuine power sums from cancellations

The radical estimate applies only when no proper subsum vanishes. A cancellation between terms of different weights would require, after adjusting signs using oddness, an equation $x^n=3y^n$. If $y\ne0$, taking $3$-adic valuations gives

$$
n\,v_3(|x|)=1+n\,v_3(|y|),
$$

which is impossible modulo $n$ for $n\ge2$. The [valuation argument](../deobfuscated/Arithmetic/project-03/src/P/ExistsIntegerMulOfDenDvd_M15143.lean#L16-L28) thus rules out nonzero mixed-weight cancellations. Cancellations between matching weights instead give equality of the corresponding bases because odd powers are injective on $\mathbb Z$.

For three nonzero terms summing to zero, a vanishing pair would force the remaining term to vanish. For four terms, a vanishing pair has a vanishing complementary pair, so it suffices to check the three pairs containing the first term. The [proper-subsum lemmas](../deobfuscated/Arithmetic/project-03/src/P/ExistsIntegerMulOfDenDvd_M15143.lean#L30-L66) establish precisely these reductions.

### Step 3. Use the radical estimate to force integer injectivity

The [weighted power-sum bound](../deobfuscated/Arithmetic/project-03/src/P/ExistsIntegerMulOfDenDvd_M15143.lean#L67-L204) applies the radical estimate to three or four nonzero powers whose integer coefficients divide $3$. Its exponent hypothesis is exactly $24+2B<n$.

The [primitive power-sum and injectivity lemmas](../deobfuscated/Arithmetic/project-03/src/P/ExistsIntegerMulOfDenDvd_M15143.lean#L205-L301) combine that bound with the cancellation analysis. At the small end, the [odd-power identity](../deobfuscated/Arithmetic/project-03/src/P/ExistsIntegerMulOfDenDvd_M15143.lean#L8-L14) gives $x^n=x$ for $x\in\{-1,0,1\}$. On this set, $a-c=3(e-b)$ forces $a=c$ because $|a-c|\le2$, and hence $b=e$.

Finally, [removing the common factor](../deobfuscated/Arithmetic/project-03/src/P/ExistsIntegerMulOfDenDvd_M15143.lean#L302-L332) extends primitive injectivity to arbitrary integer coordinates. This supplies Step 1 with its required conclusion, provided the radical estimate holds.

### Step 4. Derive the radical estimate from a logarithmic height bound

For a primitive, nondegenerate zero sum of $m+1$ integers, the [uniform growth theorem](../deobfuscated/Arithmetic/project-03/src/P/UniformGrowthOfIndependenceBound_M22364.lean#L13-L45) passes to rational coordinates and applies the uniform independence bound over $\mathbb Q$, a number field of degree $1$.

The auxiliary finite-field results relate the resulting height and prime contributions to the integer vector height $H$ and the radical $R$. Since $|x_i|\le H$, the comparison gives, for $m\ge2$ and $t\in\mathbb N$,

$$
\log H\le A(m,1,t)
+\left(\binom m2+\frac1{t+1}\right)\log R.
$$

Exponentiating gives $|x_i|\le e^{A(m,1,t)}R^{\binom m2+1/(t+1)}$. Taking $t=0$ yields exponent $2$ for three terms and $4$ for four terms. Because $R\ge1$, the [small-index specialization](../deobfuscated/Arithmetic/project-03/src/P/DerivationPolynomialRelation_M12871.lean#L13-L29) bounds both cases by $e^B R^4$ whenever $A(m,1,0)\le B$ for all $m\le3$.

### Step 5. Evaluate the constant and close the tower gap

For every $z\ge421$, the [explicit specialization](../deobfuscated/Arithmetic/project-03/src/P/DerivationPolynomialRelation_M12871.lean#L44-L50) writes $z=y+400+1$. It constructs the uniform independence bound from proved inputs and uses `ExplicitConstantsForm_1.filtered_lift_zero_parameter` to dominate the required small-index constants by

$$
B=2^{2^{T_4(y+400)}}=T_6(z-1).
$$

The [double-exponential gap lemma](../deobfuscated/Arithmetic/project-03/src/P/DerivationPolynomialRelation_M12871.lean#L31-L37) proves that $2\le u$ and $u+1\le v$ imply $24+2\cdot2^{2^u}<2^{2^v}$. Taking $u=T_4(z-1)$ and $v=T_4(z)$ gives

$$
24+2B<T_6(z)\le n.
$$

The [iterate identity](../deobfuscated/Arithmetic/project-03/src/P/DerivationPolynomialRelation_M12871.lean#L39-L42) identifies this tower with the cutoff in the public definition. The strict inequality now supplies exactly the exponent hypothesis of Step 3.

At $z=421$, the resulting theorem is [`Statement_4`](../deobfuscated/Arithmetic/project-03/src/P/DerivationPolynomialRelation_M12871.lean#L52). The [proved wrapper](../deobfuscated/Arithmetic/project-03/src/Statements/FueterPolyaExplicitProved.lean#L4-L12) identifies the internal and public definitions by reflexivity, specializes their equality at $421$, and transports the proof to `FueterPolyaExplicit.Statement`.

## 4. Verification & Reproducibility

| Project | Proved target | Axiom receipt |
|---|---|---|
| `project-03` | [`Statements.FueterPolyaExplicitProved`](../deobfuscated/Arithmetic/project-03/src/Statements/FueterPolyaExplicitProved.lean#L1-L12) | [Verified dependencies](../receipts/axioms/project-03__FueterPolyaExplicitProved.txt) |

The receipt verifies that all three declarations in the `FueterPolyaExplicitProof` namespace — `definitions_eq_2`, `sta_101`, and `statement_proved_2` — depend only on `propext`, `Classical.choice`, and `Quot.sound`.

From the `project-03` root, run:

```bash
lake build Statements.FueterPolyaExplicitProved
```
