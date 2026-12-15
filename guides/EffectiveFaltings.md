# Effective Faltings

> **Verification status:** Lean `v4.34.1` (`Mathlib d13f23b7`) · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project: `project-02`

## 1. What the Theorem Asserts

Let $A$ be an abelian variety over a number field $F\subseteq\overline{\mathbb Q}$, and let $X$ be a closed subset of $A$. A point of $X$ with projective coordinates in $F$ either lies on a translate of an infinite subgroup contained in $X$ or has explicitly bounded logarithmic height.

The striking feature is **uniform effectivity**: a single computable function controls the height bound for every number field, abelian variety, and polynomial presentation of $X$.

### The geometric data

The formalization defines an [abelian variety](../deobfuscated/Arithmetic/project-02/src/Statements/EffectiveFaltings.lean#L14-L20) as a proper, geometrically integral group object over $\operatorname{Spec}F$. Fix $r\in\mathbb N$ and a system of [projective charts](../deobfuscated/Arithmetic/project-02/src/Statements/EffectiveFaltings.lean#L38-L56) with $r+1$ coordinates. On the chart $U_j$, the coordinate ratios generate the ring of regular functions, and a tuple $y$ represents a point $P$ precisely when, for some $j$,

$$
P\in U_j,\qquad y_j\ne 0,\qquad
y_i=y_j\,\operatorname{ratio}_{ji}(P)\quad\text{for every }i.
$$

Relative to these charts, a presentation of $X$ consists of two polynomial families over $F$:

- **Defining equations.** There are $m$ homogeneous polynomials $\sigma_i$ in $r+1$ variables, not necessarily of the same degree. For every nonzero $y\in\overline{\mathbb Q}^{r+1}$, all $\sigma_i(y)$ vanish if and only if $y$ represents a geometric point of $X$.
- **Difference laws.** There are $n$ tuples $L_j=(\mathrm{law}_{j\ell})_{\ell=0}^{r}$ of polynomials in two blocks of $r+1$ variables. For every pair of coordinate tuples $x,y$ representing $P,Q\in X(\overline{\mathbb Q})$, at least one $L_j(x,y)$ is nonzero, and every nonzero $L_j(x,y)$ represents $PQ^{-1}$.

Thus the [difference-law condition](../deobfuscated/Arithmetic/project-02/src/Statements/EffectiveFaltings.lean#L89-L93) permits individual formulas to vanish on exceptional pairs, provided the family covers every pair. It does not require $PQ^{-1}$ itself to belong to $X$.

The first assertion, [`AdditionLawsExist`](../deobfuscated/Arithmetic/project-02/src/Statements/EffectiveFaltings.lean#L107-L112), guarantees such a presentation for every closed $X$ and every chosen chart system.

### The uniform height bound

For **any** presentation satisfying the preceding conditions, choose $g\in\mathbb N$ such that

$$
m+n+r\le g,\qquad
\deg\sigma_i\le g,\qquad
\deg\mathrm{law}_{j\ell}\le g
$$

for all indices, with total degree understood throughout. Write $d=[F:\mathbb Q]$ and let $\Delta_F$ denote the field discriminant.

The arithmetic complexity of the presentation is measured coefficient by coefficient. For a polynomial $p=\sum_\alpha c_\alpha T^\alpha$, define its [coefficient height](../deobfuscated/Arithmetic/project-02/src/Statements/EffectiveFaltings.lean#L78-L79) by

$$
h_{\mathrm{coeff}}(p)
=\sum_{\alpha\in\operatorname{supp}(p)}\operatorname{logHeight}_1(c_\alpha),
\qquad
C=\sum_i h_{\mathrm{coeff}}(\sigma_i)
+\sum_{j,\ell}h_{\mathrm{coeff}}(\mathrm{law}_{j\ell}).
$$

There exists a computable function $a:\mathbb N\to\mathbb N$, independent of all these data, such that for every $P\in X(\overline{\mathbb Q})$ and every tuple $z\in F^{r+1}$ representing $P$, [at least one of the following holds](../deobfuscated/Arithmetic/project-02/src/Statements/EffectiveFaltings.lean#L95-L105):

1. **Infinite translate.** There exists an infinite subgroup $H\le A(\overline{\mathbb Q})$ such that $PH\subseteq X(\overline{\mathbb Q})$.
2. **Height bound.** The projective logarithmic height of $z$ satisfies

   $$
   \boxed{\operatorname{logHeight}(z)
   \le a(g)\,C+a(g+d)\bigl(1+\log|\Delta_F|\bigr).}
   $$

The same function satisfies the explicit Ackermann bound

$$
\boxed{\displaystyle
\forall b\in\mathbb N,\qquad a(b)\le\operatorname{ack}(17,b+5).}
$$

The [full statement](../deobfuscated/Arithmetic/project-02/src/Statements/EffectiveFaltings.lean#L116-L120) combines presentation existence with this uniform computable bound. Closedness is needed for the existence assertion; the height assertion applies whenever the presentation conditions hold.

## 2. The Core Mathematical Strategy

Classical finiteness does not tell us how far to search for rational points. For a fixed number field and projective dimension, Northcott's theorem turns a height bound into finiteness, but the reverse implication supplies no computable ceiling. The problem is therefore to control the height of an individual point from the equations and arithmetic of its ambient setting.

**The geometric obstruction is translation.** A point lying on an infinite translate contained in $X$ belongs to a configuration that the theorem explicitly exempts from the height estimate. The subgroup here consists of geometric points: it need not be defined over $F$, nor need the translate contain infinitely many $F$-rational points.

To distinguish this obstruction from the bounded-height case, the proof combines abelian-coordinate compatibility with a polynomial derivation-rank criterion. The rank criterion itself draws on polynomial factorization, elimination polynomials, and polynomial identities. Together with projective equations, these ingredients support both [finite coset-cover and logarithmic-height results](../deobfuscated/Arithmetic/project-02/src/P/AbelianFiniteSetBound_M48639.lean#L16-L22).

**The arithmetic difficulty is passage through field extensions.** The proof must control valuations compatibly across intermediate number fields. It combines vanishing of derivations, coefficients of Galois products, and differences within fibers with valuation-extension and field-tower compatibility results. These furnish the [number-field extension condition](../deobfuscated/Arithmetic/project-02/src/P/EffectiveFaltingsBoundOfIteratedJump_M74759.lean#L16-L19) used in the final geometric argument.

**The quantitative mechanism is iteration.** Write $V$ for the initial function `vojtaConst_1` and $J$ for the operator `jump_1` on numerical bounds. Set

$$
V_i=J^{[i]}(V),\qquad V_0=V.
$$

The extension argument reaches $V_4$. Passing from that arithmetic input to the abelian-variety height dichotomy requires one further jump, giving $a=V_5$. The proof then establishes computability and the Ackermann ceiling for this very function, rather than replacing it by an unspecified larger constant.

## 3. Step-by-Step Proof Spine

1. **Make the successive bounds comparable.**  
   Each arithmetic reduction needs a bound large enough to absorb the preceding estimates. For every $i<j$, [`prime_power_window_iterate_jump_1`](../deobfuscated/Arithmetic/project-02/src/P/PrimePowerWindowIterateJump_M77791.lean#L24-L30) supplies the comparison `theta_locus_at 1` between $V_i$ and $V_j$. For every positive $i$, [`growth_duality_hypotheses_of_size_bounds`](../deobfuscated/Arithmetic/project-02/src/P/PrimePowerWindowIterateJump_M77791.lean#L32-L35) supplies the accompanying growth hypotheses.

2. **Build the extension estimate at four jumps.**  
   The comparison $V_1\to V_2$ supports the valuation-extension condition. The comparison $V_2\to V_3$ supports number-field valuation estimates and compatibility along a field tower. Combining those inputs with the intermediate-field argument and the comparison $V_3\to V_4$ proves [`number_field_extension_condition_vojta_jump`](../deobfuscated/Arithmetic/project-02/src/P/EffectiveFaltingsBoundOfIteratedJump_M74759.lean#L16-L19). The resulting condition also yields [bounds for finite subextensions](../deobfuscated/Arithmetic/project-02/src/P/EffectiveFaltingsBoundOfIteratedJump_M74759.lean#L21-L22).

3. **Pass from field estimates to an abelian-variety height bound.**  
   The extension condition now meets the geometric inputs: coordinate compatibility and the derivation-rank criterion. A subfield-growth argument supplies the additional extension hypothesis, while the comparison $V_4\to V_5$ permits the final increase in the bound. This proves [`effective_faltings_bound_of_iterated_jump`](../deobfuscated/Arithmetic/project-02/src/P/EffectiveFaltingsBoundOfIteratedJump_M74759.lean#L30-L32) at exactly five jumps.

4. **Establish the existence of presentations separately.**  
   The same coordinate and rank criteria, now combined with the projective-equation criterion, prove [`effective_faltings_condition_holds`](../deobfuscated/Arithmetic/project-02/src/P/EffectiveFaltingsBoundOfIteratedJump_M74759.lean#L34-L35). This supplies the geometric existence assertion without requiring a presentation as an additional hypothesis of the final theorem.

5. **Prove computability and account for Ackermann level 17.**  
   Computability of the initial function propagates through every jump. In fact, [`computable_iterated_faltings_bound`](../deobfuscated/Arithmetic/project-02/src/P/PrimePowerWindowIterateJump_M77791.lean#L51-L55) proves computability of both $V_i$ and its associated two-variable bound. For the growth estimate, [`exists_complementary_rank_minor`](../deobfuscated/Arithmetic/project-02/src/P/ExistsComplementaryRankMinor_M86270.lean#L9-L14) unfolds $V$ as seven jumps of a base bound, combines the iterates, and applies the Ackermann comparison to obtain

   $$
   \forall j,b\in\mathbb N,\qquad
   V_j(b)\le\operatorname{ack}(12+j,b+5).
   $$

   Taking $j=5$ gives $12+5=17$.

6. **Identify the exact coefficients and close the theorem.**  
   The internal two-variable bound is [definitionally equal](../deobfuscated/Arithmetic/project-02/src/Statements/EffectiveFaltingsProved.lean#L13-L14) to $(g,d)\mapsto a(g+d)$. The [equivalence `sta_101`](../deobfuscated/Arithmetic/project-02/src/Statements/EffectiveFaltingsProved.lean#L16-L20) therefore transfers the five-jump result to the stated height inequality. Finally, [`effective_faltings_of_iterated_jump` and `statement_proved_2`](../deobfuscated/Arithmetic/project-02/src/Statements/EffectiveFaltingsProved.lean#L22-L27) combine that inequality, computability, the Ackermann bound, and presentation existence. **No open mathematical hypotheses remain.**

## 4. Verification & Reproducibility

| Project | Proved target | Axiom audit |
|---|---|---|
| `project-02` | [`Statements.EffectiveFaltingsProved`](../deobfuscated/Arithmetic/project-02/src/Statements/EffectiveFaltingsProved.lean#L1-L31) | [Verification receipt](../receipts/axioms/project-02__EffectiveFaltingsProved.txt) |

The final theorem is [`EffectiveFaltingsProof.statement_proved_2`](../deobfuscated/Arithmetic/project-02/src/Statements/EffectiveFaltingsProved.lean#L26-L27). The equality `faltings_coset_bound_eq` uses no axioms. The remaining audited declarations—`sta_101`, `effective_faltings_of_iterated_jump`, and `statement_proved_2`—depend only on `propext`, `Classical.choice`, and `Quot.sound`.

From the `project-02` project root, rebuild the verified target with:

```bash
lake build Statements.EffectiveFaltingsProved
```
