# Extended Riemann Hypothesis

> **Verification status:** Lean `v4.34.1` (`Mathlib d13f23b7`) kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project: `project-zeros`

## 1. What the Theorem Asserts

Let $F$ be a number field, with ring of integers $\mathcal O_F$. Its Dedekind zeta function counts nonzero integral ideals by their absolute norms. On the half-plane $\operatorname{Re}(s)>1$, it admits the two familiar descriptions

$$
\zeta_F(s)
=\sum_{0\ne\mathfrak a\subseteq\mathcal O_F}
\frac{1}{(N\mathfrak a)^s}
=\prod_{\mathfrak p}
\left(1-(N\mathfrak p)^{-s}\right)^{-1},
$$

where $N\mathfrak a=|\mathcal O_F/\mathfrak a|$ and the product runs over nonzero prime ideals.

The formal theorem concerns the function obtained by removing the simple pole at $s=1$. It asserts that **for every number field $F$, there exists an entire function $Z:\mathbb C\to\mathbb C$** satisfying both of the following conditions:

- **Agreement:** For every $s\in\mathbb C$ with $\operatorname{Re}(s)>1$, one has $Z(s)=(s-1)\zeta_F(s)$.
- **Zero location:** For every $s\in\mathbb C$ with $\operatorname{Re}(s)>0$,

$$
\boxed{Z(s)=0\quad\Longrightarrow\quad\operatorname{Re}(s)=\tfrac12.}
$$

The distinction between the two half-planes is essential. Agreement specifies $Z$ only where the defining Dirichlet series converges absolutely. The zero-location conclusion extends throughout the open right half-plane, including the boundary $\operatorname{Re}(s)=1$ of that convergence region.

In particular, the conclusion forces $Z(1)\ne 0$: removing the pole does not introduce a spurious zero. It imposes no restriction on zeros with $\operatorname{Re}(s)\le 0$. Taking $F=\mathbb Q$ recovers the corresponding assertion for the Riemann zeta function.

The [formal statement](../deobfuscated/Arithmetic/project-zeros/src/Statements/ExtendedRiemannHypothesis.lean#L8-L12), `ExtendedRiemannHypothesis.Statement`, expresses these quantifiers directly:

```lean
def Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)
```

Thus analytic continuation is part of the conclusion, not an assumption supplied by the reader.

## 2. The Core Mathematical Strategy

The Euler product explains why $\zeta_F(s)$ cannot vanish for $\operatorname{Re}(s)>1$: there the product converges absolutely to a nonzero value. The difficulty begins precisely where that argument ceases to apply.

Analytic continuation alone does not resolve the difficulty. The identity theorem determines the entire continuation uniquely, but uniqueness supplies no estimate excluding zeros away from the critical line. Even the classical functional equation, which pairs zeros across that line, is compatible with symmetric pairs of off-line zeros.

The formal proof separates the analytic deduction from the verification of its inputs. The [central deduction](../deobfuscated/Arithmetic/project-zeros/src/P/GaloisTowerModuleRelation_M05175.lean#L72-L73) requires exactly two propositions:

| Mathematical input | Formal condition | Proof supplied at assembly |
|---|---|---|
| Dirichlet-series condition | `dirichlet_series_condition` | `Deduction_1.Moc_101.erh_dirichlet_series_condition_1` |
| Dedekind-zeta condition | `com_125.dedekind_zeta_condition_1` | `com_125.dedekind_zeta_condition` |

Both proofs enter the [final assembly](../deobfuscated/Arithmetic/project-zeros/src/P/ProvedExtendedRiemannHypothesisStateme_M80051.lean#L11-L12) directly. The underlying deduction returns the entire continuation and its zero-location property together, leaving **no open analytic hypotheses**.

A companion argument makes the arithmetic side of the construction particularly concrete. It transports Galois series from a number field to $\mathbb Q$, compares their prime-power terms through Frobenius values, and decomposes the transported character into an integral combination of induced characters. Character induction then connects the resulting analytic functions to a product of local prime factors.

These two arguments have different logical roles. The companion argument establishes a prime-ideal condition; the direct proof of the Extended Riemann Hypothesis does not invoke that result. The central analytic implication is delegated to `ideal_growth_bound.proved_ExtendedRiemannHypothesis_Statement`, rather than established by the tower comparison itself.

## 3. Step-by-Step Proof Spine

### 1. Supply the two analytic inputs

The [assembly theorem](../deobfuscated/Arithmetic/project-zeros/src/P/ProvedExtendedRiemannHypothesisStateme_M80051.lean#L11-L12) proves the internal proposition `ExtendedRiemannHypothesis_1.Statement_3` by a single application:

```lean
statement_of_dedekind_zeta_condition
  Deduction_1.Moc_101.erh_dirichlet_series_condition_1
  com_125.dedekind_zeta_condition
```

The first argument supplies the required Dirichlet-series result; the second supplies the Dedekind-zeta result. Because both arguments are proofs rather than additional premises, the assembled proposition is unconditional.

### 2. Deduce the continuation and the zero restriction together

The [deduction theorem](../deobfuscated/Arithmetic/project-zeros/src/P/GaloisTowerModuleRelation_M05175.lean#L72-L73), `statement_of_dedekind_zeta_condition`, passes precisely those two arguments to `ideal_growth_bound.proved_ExtendedRiemannHypothesis_Statement`.

Its conclusion is already the full internal statement. In particular, no further argument is required at this stage to extend the domain of $Z$, remove the pole, or strengthen a zero-free region into the critical-line assertion.

### 3. Identify the internal conclusion with the public theorem

The [public statement bridge](../deobfuscated/Arithmetic/project-zeros/src/Statements/ExtendedRiemannHypothesisProvedB.lean#L8-L10) proves that `ExtendedRiemannHypothesis.Statement` and `ExtendedRiemannHypothesis_1.Statement_3` are equal by `rfl`.

This is definitional equality: the two propositions agree without a separate mathematical equivalence argument. Consequently, `ExtendedRiemannHypothesisProofB.statement_proved_2` can use the assembled proof directly. This completes the main theorem.

### 4. Companion argument: lift a character while preserving its invariant dimension

For the prime-ideal result, start with a Galois extension $L/K$ of number fields and a finite-dimensional complex representation $\rho$ of $\operatorname{Gal}(L/K)$ on $V$.

The [character-invariance theorem](../deobfuscated/Arithmetic/project-zeros/src/P/CharacterInvarianceConditionHolds_M58902.lean#L21-L22) packages eight proved results, including a finite-group matrix estimate, a finite-sum trace property, and a finite-group induction principle.

Using these inputs, the [Galois-extension construction](../deobfuscated/Arithmetic/project-zeros/src/P/GaloisTowerModuleRelation_M05175.lean#L35-L44) chooses a common extension $M$ containing $L$ and Galois over $\mathbb Q$. It realizes the lifted character $\widetilde\chi$ as the character of a complex representation of $G=\operatorname{Gal}(M/\mathbb Q)$ and proves

$$
\frac{1}{|G|}\sum_{g\in G}\widetilde\chi(g)
=\dim_{\mathbb C}V^{\operatorname{Gal}(L/K)}.
$$

Thus passage to the larger group preserves the multiplicity of the trivial representation. The induction argument needs this numerical identity as well as the character itself.

### 5. Compare the two Galois series prime power by prime power

The lifted character lives over $\mathbb Q$, whereas the original local factors belong to $K$. To connect them, the [tower comparison](../deobfuscated/Arithmetic/project-zeros/src/P/GaloisTowerModuleRelation_M05175.lean#L23-L33), `galois_tower_module_relation`, proves that for $\operatorname{Re}(s)>1$,

$$
\mathcal G_K(\chi_\rho,s)
=\mathcal G_{\mathbb Q}(\widetilde\chi,s),
$$

where $\mathcal G$ denotes the formal `galois_series` and $\chi_\rho$ denotes `cyclotomic_galois_character ρ`.

The proof expands the series into prime-power terms. For each index $(v,j)$, it applies `FiniteModularConfigurations.frobenius_power_value_formula` at the positive exponent $j+1$. This termwise comparison is what permits an identity proved for the lifted character to be used for the original series.

### 6. Apply character induction and recover the local product

The [character decomposition](../deobfuscated/Arithmetic/project-zeros/src/P/GaloisTowerModuleRelation_M05175.lean#L63-L67) expresses the lifted character pointwise as

$$
\widetilde\chi(g)=\sum_i n_i\,\operatorname{Ind}_{H_i}^{G}(\psi_i)(g),
\qquad n_i\in\mathbb Z.
$$

The coefficients are integers, not necessarily nonnegative multiplicities. The proof therefore supplies the decomposition, the character-average identity, and the analytic conditions together to `ideal_growth_bound.galois_character_induction`, obtaining functions $f,g$ and the properties needed for the prime-ideal conclusion.

Finally, the [local-product argument](../deobfuscated/Arithmetic/project-zeros/src/P/GaloisTowerModuleRelation_M05175.lean#L68-L70) applies `FiniteModularConfigurations.has_prod_prime_factors` and rewrites the resulting expression using the tower comparison and the identity supplied by character induction.

The [companion assembly](../deobfuscated/Arithmetic/project-zeros/src/P/ProvedExtendedRiemannHypothesisStateme_M80051.lean#L14-L22) closes `prime_ideal_condition_holds_3` and separately proves that every height-one prime of $\mathcal O_K$ admits a local representation factor satisfying `local_representation_factor_condition`.

## 4. Verification & Reproducibility

| Project | Proved target | Axiom receipt |
|---|---|---|
| `project-zeros` | [`Statements.ExtendedRiemannHypothesisProvedB`](../deobfuscated/Arithmetic/project-zeros/src/Statements/ExtendedRiemannHypothesisProvedB.lean#L1-L12) | [Kernel axiom report](../receipts/axioms/project-zeros__ExtendedRiemannHypothesisProvedB.txt) |

The axiom report certifies both the definitional bridge, `ExtendedRiemannHypothesisProofB.sta_101`, and the public theorem, `ExtendedRiemannHypothesisProofB.statement_proved_2`. Each depends only on `propext`, `Classical.choice`, and `Quot.sound`. Neither requires an additional conjectural axiom.

From the `project-zeros` directory, rebuild the verified target with:

```bash
lake build Statements.ExtendedRiemannHypothesisProvedB
```
