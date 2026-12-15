import P.AffineRelationSystem_M66254

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open Ari_102.PrimeLocalAnalysis (exi_114 fin_110)
open w_arith.E (augmented_index_sum modular_observable_condition)

def weighted_witt_matrix_condition (I₀ : Finset prime_measure_index) (g : configuration_permutation_subgroup) : Prop := prime_power_lift_condition_reindex g (fin_110 I₀) = fin_110 I₀

namespace SubobjectIntervalQuotient
variable {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
def residue_approximation_outside_small_exception (I₀ I : Finset prime_measure_index) (y : A.M.F) (δ e m : ℝ) : Prop :=
  S.hol_101 m fun P => ∃ (Γ : Type) (E : characteristic_locus → Γ) (x : (A.exists_residue_specialization P).M.F), Indep E (fin_110 I) ∧
    (∀ h : configuration_permutation_subgroup, weighted_witt_matrix_condition I₀ h → prime_power_lift_condition_reindex h E = E → h • x = x) ∧
    (∀ g : configuration_permutation_subgroup, weighted_witt_matrix_condition I₀ g → Indep (prime_power_lift_condition_reindex g E) (exi_114 E (fin_110 I₀)) → dist x (g • x) ≤ δ) ∧ dist (A.map_105 P y) x ≤ e
def permutation_weight_condition (I₀ I : Finset prime_measure_index) (F : 𝒜 → augmented_index_sum) (g : configuration_permutation_subgroup) (p m : ℝ) : Prop :=
  S.hol_101 m fun P => ∃ E : prime_power_residue_family_condition A n P 𝒜, modular_observable_condition ((P.1 : ℕ) ^ n) F E p ∧ ∃ (Γ : Type) (V : characteristic_locus → Γ), Indep V (fin_110 I) ∧
    ∀ h : configuration_permutation_subgroup, weighted_witt_matrix_condition I₀ h → prime_power_lift_condition_reindex h V = V → ∀ α, prime_power_lift_condition_reindex h (prime_power_lift_condition_reindex g (E α)) = prime_power_lift_condition_reindex g (E α)
end SubobjectIntervalQuotient

def split_weights {R 𝒮 𝒜 σ : Type} [Zero R] (w : σ → 𝒮 ⊕ 𝒜 → R) : σ ⊕ σ → 𝒮 ⊕ 𝒜 ⊕ 𝒜 → R
  | .inl α => Sum.elim (w α ∘ .inl) (Sum.elim (w α ∘ .inr) 0)
  | .inr α => Sum.elim (w α ∘ .inl) (Sum.elim 0 (w α ∘ .inr))

def modular_finset_condition_1 : Prop := ∀ {Γ : Type} (E : characteristic_locus → Γ) (I K K' : Finset prime_measure_index) (g : configuration_permutation_subgroup), Disjoint I (K ∪ K') → Disjoint K' K →
  DependsOn E ((I ∪ K : Finset prime_measure_index) : Set prime_measure_index) → PrimeLocalAnalysis.residue_index_sets_compatible g K K' → Indep E (fin_110 I) →
  weighted_witt_matrix_condition I g ∧ Indep (prime_power_lift_condition_reindex g E) (fin_110 (I ∪ K))
def finite_modular_condition : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → augmented_index_sum) (I I' : Finset prime_measure_index)
  (E₀ : σ → characteristic_locus → ZMod q) (p : ℝ), (∀ α, DependsOn (V α) (I' : Set prime_measure_index)) → Disjoint I I' → modular_observable_condition q V E₀ p →
  ∃ (E : σ → characteristic_locus → ZMod q) (J : Finset prime_measure_index), modular_observable_condition q V E p ∧ Disjoint I J ∧ ∀ α, DependsOn (E α) (J : Set prime_measure_index)
def modular_configuration_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (F : 𝒜 → augmented_index_sum)
  (I₀ I : Finset prime_measure_index) (g : configuration_permutation_subgroup) (y : A.M.F) (e p m m' : ℝ), S.algebraic_coordinate_polynomial_condition F y e p m → S.permutation_weight_condition I₀ I F g p m' →
  S.residue_approximation_outside_small_exception I₀ I (g • y) (2 * (isi_100 y.exists_maximal_ideal_of_valuation + e)) e (m + m')
def permutation_action_condition : Prop := ∀ {K : Type} [Field K] (W : NormalizedMeasureAction K) {Γ : Type} (E : characteristic_locus → Γ) (I₀ : Finset prime_measure_index) (x : W.M.F)
  (δ : ℝ), Indep E (fin_110 I₀) → (∀ h : configuration_permutation_subgroup, weighted_witt_matrix_condition I₀ h → prime_power_lift_condition_reindex h E = E → h • x = x) →
  (∀ g : configuration_permutation_subgroup, weighted_witt_matrix_condition I₀ g → Indep (prime_power_lift_condition_reindex g E) (exi_114 E (fin_110 I₀)) → dist x (g • x) ≤ δ) →
  (∀ h : configuration_permutation_subgroup, weighted_witt_matrix_condition I₀ h → dist x (h • x) ≤ 2 * δ) ∧ ∀ g g' : configuration_permutation_subgroup, weighted_witt_matrix_condition I₀ g → weighted_witt_matrix_condition I₀ g' →
    Indep (prime_power_lift_condition_reindex g E) (exi_114 E (fin_110 I₀)) → Indep (prime_power_lift_condition_reindex g' (exi_114 (prime_power_lift_condition_reindex g E) E)) (exi_114 (exi_114 (prime_power_lift_condition_reindex g E) E) (fin_110 I₀)) →
    dist (x ⊞₂ g • x) (g' • (x ⊞₂ g • x)) ≤ √2 * δ
def modular_sum_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) (I₀ I : Finset prime_measure_index) (y : A.M.F) (δ e m : ℝ), I₀ ⊆ I →
  S.wit_100 y → S.residue_approximation_outside_small_exception I₀ I y δ e m →
  (∃ g : configuration_permutation_subgroup, E.IntegralZeroSetBounds.permutation_support_condition I g ∧ S.residue_approximation_outside_small_exception I₀ I (y ⊞₂ g • y) (√2 * δ) (2 * e + S.trdeg_of_independent_coordinate_polynomials) (m + S.prime_density_constant)) ∧
  (m + S.prime_density_constant < S.card → ∀ h : configuration_permutation_subgroup, weighted_witt_matrix_condition I₀ h → dist y (h • y) ≤ 2 * δ + 2 * e + S.trdeg_of_independent_coordinate_polynomials)
def has_residue_representatives : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) (I₀ I : Finset prime_measure_index) (Φ : A.M.F → ℝ) {j₀ : ℕ}
  (h : Fin j₀ → configuration_permutation_subgroup) (a₀ a₁ a' μ : ℝ), I₀ ⊆ I → (∀ l, weighted_witt_matrix_condition I₀ (h l)) → S.ApproximateInvariantBounds I Φ h a₀ a₁ a' μ → 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a' →
  0 ≤ μ → ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D δ e m : ℝ), A.ProbabilityAction ρ D y → 2 ^ j * ρ ≤ S.ThetaAdditionLaw → 2 ^ j * (D + S.scaled_observable_preserves_invariant_tensors) ≤ S.auxiliary_matrix_minor →
  S.residue_approximation_outside_small_exception I₀ I y δ e m → 0 ≤ δ → 0 ≤ e → m + (j + 1) * S.prime_density_constant < S.card →
  Φ y ≤ (a₀ + j * a') * isi_100 y.exists_maximal_ideal_of_valuation + a₁ * (2 * δ / √2 ^ j + 2 * (e + S.trdeg_of_independent_coordinate_polynomials)) + μ

def finite_modular_condition_1 : Prop := subobject_interval_small_exception_laws → modular_configuration_condition
def residue_finset_condition : Prop := modular_finset_condition_1 → permutation_action_condition
def configuration_bound_condition : Prop := subobject_interval_small_exception_laws → HeightTransfer_1 → modular_finset_condition_1 → permutation_action_condition → modular_sum_condition
def modular_finset_condition : Prop := HeightTransfer_1 → modular_sum_condition → has_residue_representatives

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
