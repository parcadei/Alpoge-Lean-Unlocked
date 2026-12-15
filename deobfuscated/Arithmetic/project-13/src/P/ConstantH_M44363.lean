import P.PolynomialAtlasHypotheses_M38138
import P.ConstantSizeC_M35199
import P.EtaleSolutionCombinedBound_M98778

namespace w_arith.E
open translated_modular_norm
def constantM_1 (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))

def constantH_1 (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2
end w_arith.E

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E
open Ari_102 Ari_102.number_field_zeta_condition MvPolynomial translated_modular_norm
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)

structure AdmissibleExponentData (T : FiniteVariableData) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, e v l * Real.log q ≤ (T.τ l - 1 / T.k) * J ∧ Q * (derivation_finset_prod (y v l) - e v l * Real.log q) ≤ J
  small : ∀ v ∈ T.small, e v = 0
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  height_data_reindex : ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ ¬ (q : ℤ) ∣ y r.z f.ϖ ∧
          2 * derivation_finset_prod (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)
def weighted_congruence_relation {α : Type} (q : ℕ) (m : ℤ) (y : α → ℤ) (e : α → ℕ) (y' : α → ℤ) : Prop :=
  ∀ l, (q : ℤ) ^ e l * y' l ≡ y l [ZMOD m]

def weighted_residue_sum_error_bound (F : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : RationalUltrascale, s.A ≤ F k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (ζ : IndependentSum W n) (σ : ℝ)
      (E : G.NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      Pri_101.BlockNormalForm ζ (σ ^ 2) → PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => E α ω) → F k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ F k * G.weighted_residue_sum s ζ E σ ∧ ∀ x x' : BoundedLatticePairs (SevenIndexConstraint ι V), x.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k) → x'.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k) →
        Pri_101.prime_power_bound_condition.matrix_list_prod_bound x + Pri_101.prime_power_bound_condition.matrix_list_prod_bound x' ≤ k →
        |Con_101.rel (G.residue_weighted_subobject s ζ E σ y x) (G.residue_weighted_subobject s ζ E σ y x') - G.weighted_residue_sum s ζ E σ * bounded_complexity_of_uniform_implication p dep (s.N * σ) y x x'| ≤
          1 / k * G.weighted_residue_sum s ζ E σ
def fueter_polya_condition_13 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ weighted_residue_sum_error_bound F
def lattice_length_condition (T : FiniteVariableData) (len : BoundedLatticePairs (SevenIndexConstraint T.ι T.V) → BoundedLatticePairs (SevenIndexConstraint T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e

def finite_atlas_condition (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ derivation_finset_prod (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f')) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (derivation_finset_prod (w j f) / J)) →
    M ≠ 0 → derivation_finset_prod M ≤ k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ),
      (∀ l, e l * Real.log q ≤ τ l * J ∧ Q * (derivation_finset_prod (y l) - e l * Real.log q) ≤ J) →
      (∀ i, has_negligible_height k Q J (ρ i) ∧ aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) →
      (∀ j < s, ∀ f, y (pl j f) = w j f) →
      ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ q * M ∧ k < p ∧
        ∀ z, weighted_congruence_relation q ((p : ℤ) ^ n) y e z → ConstantTuple_1.weighted_polynomial_family n s k p z ρ (fun j f => X (pl j f)) g τ γ

end w_arith.E
