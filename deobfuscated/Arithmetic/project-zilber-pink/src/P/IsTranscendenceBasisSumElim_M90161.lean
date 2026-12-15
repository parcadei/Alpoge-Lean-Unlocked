module
public import P.WeightedFiberEstimate_M51880

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100

def Ext.is_transcendence_basis_sum_elim {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (τ : L ≃ₐ[ℚ] L) :
    Module.Basis h.D ℤ (𝓞 L) :=
  h.ω.map (MulSemiringAction.toAlgEquiv ℤ (𝓞 L) τ).toLinearEquiv

namespace MaskedCoefficientBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L) (extension_set_of_finset : ℝ) (m0 : ℕ)

def residue_transition_parity_and_height_bound : Prop := ∀ (x : configuration_space prime_measure_index) (δ θ : ℝ) (hδ : 0 < δ) (a : ℝ≥0), x.EventualResidueModel →
  h.type_a_weight_parity_condition (((h.W.F x).modular_transition δ θ hδ).prime_weight_bound_of_uniform_estimate a) ∧
    h.height_1 (((h.W.F x).modular_transition δ θ hδ).prime_weight_bound_of_uniform_estimate a) ≤ extension_set_of_finset * (isi_100 (h.W.F x) + δ)

def arithmetic_measure_condition : Prop := ∀ {k : ℕ} (E : h.IntegralUnimodularLifts k), ∃ eventually_common_zero_condition : PadicComplexValuation L → ℝ, (∀ p, 0 ≤ eventually_common_zero_condition p) ∧
  (∀ s : Finset (PadicComplexValuation L), ∑ p ∈ s, eventually_common_zero_condition p * h.log_place_weight p ≤
    2 * E.arithmetic_compatibility_of_three_comparisons * (∑ v, h.height_1 (E.z v) + extension_set_of_finset * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons))) ∧
  ∀ (p : PadicComplexValuation L) (E' : weighted_atlas_transform.Data_1 (h.A.res p.1.P).M k), E.IsValuationRingSpecialization p E' →
    (∀ (q : L × L) (q' : prime_field_alg_closure p.1.P × prime_field_alg_closure p.1.P), q ≠ 0 → q' ≠ 0 →
      isi_100 ((E'.h (h.A.res p.1.P).mass).exi_113 q') ^ 2 = isi_100 ((E.h h.W.mass).exi_113 q) ^ 2 + 2 * eventually_common_zero_condition p) ∧
    ∀ q : 𝓞 L × 𝓞 L, E'.uniform_polynomial_criterion (p.1.ι q.1, p.1.ι q.2) →
      dist (h.map_105 p (E.exi_113 ((q.1 : L), (q.2 : L)))) (E'.exi_113 (p.1.ι q.1, p.1.ι q.2)) ^ 2 ≤ 4 * E.arithmetic_compatibility_of_three_comparisons * eventually_common_zero_condition p

def global_measure_hypothesis : Prop := ∀ (τ : L ≃ₐ[ℚ] L) (𝔞 : Ideal (𝓞 L)), 𝔞 ≠ ⊥ → ∀ x : 𝓞 L, ∃ y : 𝓞 L, x - y ∈ 𝔞 ∧
  ∀ j, (|(h.is_transcendence_basis_sum_elim τ).repr y j| : ℝ) ≤ extension_set_of_finset * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D)

def uniform_measure_hypothesis : Prop := ∀ (τ : L ≃ₐ[ℚ] L) (a : 𝓞 L),
  (∀ j, (|(h.is_transcendence_basis_sum_elim τ).repr a j| : ℝ) ≤ extension_set_of_finset * NumberField.house (a : L)) ∧
    NumberField.house (a : L) ≤ extension_set_of_finset * ∑ j, (|(h.is_transcendence_basis_sum_elim τ).repr a j| : ℝ)

def balanced_principal_multiple_spec : Prop := ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∃ π ∈ 𝔞, ∃ 𝔪 : Ideal (𝓞 L),
  Ideal.span {π} = 𝔞 * 𝔪 ∧ Ideal.span {((m0 : ℕ) : 𝓞 L)} ≤ 𝔪 ∧ ∀ φ : L →+* ℂ,
    ‖φ π‖ ≤ extension_set_of_finset * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D) ∧
      (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D) ≤ extension_set_of_finset * ‖φ π‖

end MaskedCoefficientBounds

namespace MaskedCoefficientBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

def local_pair_estimate (p : PadicComplexValuation L) (y z : h.W.M.F) (R : ℝ) : ℝ :=
  (isi_100 (h.map_105 p y ⊞₂ h.map_105 p z).exists_maximal_ideal_of_valuation ^ 2 -
    matrix_family_bilinear_form (h.map_105 p (y ⊞₂ z)).exists_maximal_ideal_of_valuation (h.map_105 p y ⊞₂ h.map_105 p z).exists_maximal_ideal_of_valuation) / (4 * R)

def measure_bound_condition (extension_set_of_finset : ℝ) : Prop :=
  ∀ (y z : h.W.M.F) (δ R : ℝ), 0 < δ → δ ≤ R → h.type_a_weight_parity_condition y → h.type_a_weight_parity_condition z → scale_radius_condition_1 y δ R → scale_radius_condition_1 z δ R →
    ∀ (ν : h.LocalDivisorSpaces) (s : Finset (PadicComplexValuation L)), (∀ p ∈ s, ∀ q ∈ ν.supp, p.1.P ≠ q.1.P) →
      h.local_divisor_weight ν (y ⊞₂ z) + ∑ p ∈ s, h.log_place_weight p * h.local_pair_estimate p y z R ≤
        h.local_divisor_weight ν y + h.local_divisor_weight ν z + extension_set_of_finset * R * Real.log (2 * R / δ)

def measure_scale_condition_2 (extension_set_of_finset : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.IntegralUnimodularLifts k),
    (∀ s : 𝓞 L, E.uniform_polynomial_criterion ((s : L), 1) → h.type_a_weight_parity_condition (E.exi_113 ((s : L), 1)) ∧
      h.height_1 (E.exi_113 ((s : L), 1)) ≤ ∑ v, h.height_1 (E.z v) +
        extension_set_of_finset * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * (E.H + NumberField.house (s : L)) * (E.arithmetic_compatibility_of_three_comparisons + 1))) ∧
    ∀ p : ℤ × ℤ, IsCoprime p.1 p.2 → E.uniform_polynomial_criterion ((p.1 : L), (p.2 : L)) →
      h.type_a_weight_parity_condition (E.exi_113 ((p.1 : L), (p.2 : L))) ∧
      h.height_1 (E.exi_113 ((p.1 : L), (p.2 : L))) ≤ ∑ v, h.height_1 (E.z v) +
        extension_set_of_finset * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * (Real.log (2 * E.H * (E.arithmetic_compatibility_of_three_comparisons + 1)) + ht p)

structure WeightedSublatticeFiltration {k : ℕ} (E : h.IntegralUnimodularLifts k) (s : Fin k → ℕ) (W : ℤ → h.W.M.Sub Unit) : Prop where
  anti : Antitone W
  word : ∀ j, h.W.GeneratedSublattice (W j)
  pos : ∀ v, 1 ≤ s v
  le : ∀ v (j : ℤ), W (j + 1) ≤ (E.z v).step ((j : ℝ) * s v)
  ge : ∀ v (j : ℤ), (E.z v).step ((j : ℝ) * s v) ≤ W (j - 1)

def extension_bound (extension_set_of_finset : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.IntegralUnimodularLifts k), 1 ≤ k → E.uniform_polynomial_criterion (0, 1) → ∀ (s : Fin k → ℕ) (W : ℤ → h.W.M.Sub Unit),
    h.WeightedSublatticeFiltration E s W → ∀ m : ℕ, (∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) (m * s v)) →
      h.height_1 (E.exi_113 (0, 1)) ≤ ∑ v, h.height_1 (E.z v) + extension_set_of_finset * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) +
        extension_set_of_finset * (m + 2) * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ))

def measure_extension_condition_1 (extension_set_of_finset : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.IntegralUnimodularLifts k) {R Q : ℕ}, 1 ≤ k → 1 ≤ R → 1 ≤ Q → (∀ v, E.R v = R) → E.H = k →
    (∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) →
    h.height_1 (E.exi_113 ((Q : L), 1)) ≤ ∑ v, h.height_1 (E.z v) +
      Real.log Q * (∑ v, matrix_family_bilinear_form (E.z v) (E.exi_107.exi_113 (-((v : ℕ) : L), 1)) - isi_100 (E.exi_113 ((Q : L), 1)) ^ 2) +
      extension_set_of_finset * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Real.log (4 * Fintype.card h.D * (k : ℝ) ^ 2 * R)

def unimodular_lift_bound_1 (extension_set_of_finset : ℝ) {k : ℕ} (E : h.IntegralUnimodularLifts k) (Hp : ℕ) : ℝ :=
  extension_set_of_finset * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * (∑ v, h.height_1 (E.z v) +
    ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) + ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * Real.log Hp)

def extension_bound_condition (extension_set_of_finset : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.IntegralUnimodularLifts k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    h.type_a_weight_parity_condition (E.exi_107.exi_113 ((p.1 : L), (p.2 : L))) ∧
    h.height_1 (E.exi_107.exi_113 ((p.1 : L), (p.2 : L))) ≤ h.unimodular_lift_bound_1 extension_set_of_finset E Hp ∧
    ∃ err : PadicComplexValuation L → ℝ, (∀ q, 0 ≤ err q) ∧ (∀ s : Finset (PadicComplexValuation L), ∑ q ∈ s, err q * h.log_place_weight q ≤ h.unimodular_lift_bound_1 extension_set_of_finset E Hp) ∧
      ∀ (q : PadicComplexValuation L) (E' : weighted_atlas_transform.Data_1 (h.A.res q.1.P).M k), E.IsValuationRingSpecialization q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        dist (h.map_105 q (E.exi_107.exi_113 ((p.1 : L), (p.2 : L)))) (E'.exi_107.exi_113 (q.1.ι p.1, q.1.ι p.2)) ^ 2 ≤
          4 * E.arithmetic_compatibility_of_three_comparisons * err q

end MaskedCoefficientBounds


namespace MaskedCoefficientBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

def local_divisor_measure (ν : h.LocalDivisorSpaces) : ℝ := ∑ p ∈ ν.supp, h.log_place_weight p * dist (ν.n p) ProjectiveKobayashiChain.o

def field_measure_condition (extension_set_of_finset : ℝ) : Prop :=
  ∀ (y : h.W.M.F) (R B δ : ℝ) (I I₀ : Finset prime_measure_index), h.IsRat y R B → PrimeLocalAnalysis.supported_on_variables I y → 1 ≤ R → 0 < δ →
    δ ≤ 1 → ∃ (y' : h.W.M.F) (J : Finset prime_measure_index), Disjoint J I₀ ∧ PrimeLocalAnalysis.supported_on_variables (I ∪ J) y' ∧
      h.IsRat y' (extension_set_of_finset * R) (B + extension_set_of_finset * R * Real.log (2 * R / δ)) ∧
      dist y' y ≤ extension_set_of_finset * isi_100 (PrimeLocalAnalysis.exi_148 y) + δ ∧ isi_100 (PrimeLocalAnalysis.exi_148 y') ≤ δ ∧
      ∀ ν : h.LocalDivisorSpaces, h.local_divisor_weight ν y' ≤ h.local_divisor_weight ν y + extension_set_of_finset * R * Real.log (2 * R / δ) + dist y' y * h.local_divisor_measure ν

def uniform_scale_condition (extension_set_of_finset : ℝ) : Prop :=
  ∀ (S₀ : h.W.M.F) (R B κ δ : ℝ) (J I' : Finset prime_measure_index), h.type_a_weight_parity_condition S₀ → scale_radius_condition_1 S₀ δ R → PrimeLocalAnalysis.supported_on_variables J S₀ →
    h.height_1 S₀ ≤ B → Disjoint I' J → 1 ≤ R → 0 ≤ B → 0 < κ → κ ≤ 1 → 0 < δ → δ ≤ κ / (B + 3) →
    ∃ Adj_101 : h.W.M.F, h.type_a_weight_parity_condition Adj_101 ∧ scale_radius_condition_1 Adj_101 δ (R + 1) ∧ (∃ J' : Finset prime_measure_index, PrimeLocalAnalysis.supported_on_variables J' Adj_101 ∧ Disjoint J' I') ∧
      dist Adj_101 S₀ ≤ κ ∧ h.height_1 Adj_101 ≤ B + 1 ∧
      ∀ x : h.W.M.F, h.type_a_weight_parity_condition x → scale_radius_condition_1 x δ R → PrimeLocalAnalysis.supported_on_variables I' x → isi_100 (PrimeLocalAnalysis.exi_148 x) ≤ κ / (B + 3) →
        h.height_1 Adj_101 - extension_set_of_finset - extension_set_of_finset * R * Real.log (2 * R / δ) ^ 2 ≤ h.height_1 (Adj_101 ⊞₂ x)

end MaskedCoefficientBounds

structure EquivariantRadialContraction {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L) (extension_set_of_finset : ℝ) (m0 : ℕ) :
    Prop where
  hundred : 100 ≤ extension_set_of_finset
  finite_conjugates_of_integral_tuple : (Fintype.card h.D : ℝ) ≤ extension_set_of_finset
  initial_index_pos_1 : 0 < m0
  initial_mass_le_extension : (m0 : ℝ) ≤ extension_set_of_finset
  differential_height_data_of_coordinates_2 : h.residue_transition_parity_and_height_bound extension_set_of_finset
  box : h.measure_bound_condition extension_set_of_finset
  ideal_multiplicity_le : h.measure_scale_condition_2 extension_set_of_finset
  theta_subobject : h.extension_bound extension_set_of_finset
  finite_log_condition_3 : h.measure_extension_condition_1 extension_set_of_finset
  node : h.extension_bound_condition extension_set_of_finset
  extension_set_bound : h.field_measure_condition extension_set_of_finset
  finset_log_condition : h.uniform_scale_condition extension_set_of_finset
  goodReduction : h.arithmetic_measure_condition extension_set_of_finset
  cover : h.global_measure_hypothesis extension_set_of_finset
  house : h.uniform_measure_hypothesis extension_set_of_finset
  short : h.balanced_principal_multiple_spec extension_set_of_finset m0

end com_125.Field
