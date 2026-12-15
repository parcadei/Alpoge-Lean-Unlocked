module
public import P.BaseChangeCompatibility_M95510
public import P.ResidueMapPreservesInvariants_M93060
public import P.MapToResidueFieldSmul_M56492
public import P.BoundedFiltrationResidue_M22073
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.ScaledEntropyErrorLeInvPow_M44968
public import P.EventuallyFiltrationDistLe_M15416
import P.NormKroneckerEqMul_M07387
import P.PairingSingletonEqIntegral_M11882

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem residue_map_eq_of_prime {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (y : w.W.M.F) : w.dist_le_of_rare_residue_error P y = w.map_105 (w.pair_of_node_eq_some P hP) y := by
  simp [dist_le_of_rare_residue_error, pair_of_node_eq_some, hP]

theorem residue_projection_nonexpansive (P : Nat.Primes) (y z : w.W.M.F) : dist (w.dist_le_of_rare_residue_error P y) (w.dist_le_of_rare_residue_error P z) ≤ dist y z := by
  by_cases hP : P ∈ w.GermExpressionBound
  · simp only [dist_le_of_rare_residue_error, dif_pos hP]
    exact MaskedCoefficientBounds.dist_map_to_residue_field_le _ _ y z
  · simp only [dist_le_of_rare_residue_error, dif_neg hP, dist_self]
    exact dist_nonneg

theorem residue_algebra_map_mul (P : Nat.Primes) (t : ℝ≥0) (y : w.W.M.F) : w.dist_le_of_rare_residue_error P (t • y) = t • w.dist_le_of_rare_residue_error P y := by
  by_cases hP : P ∈ w.GermExpressionBound
  · simp only [dist_le_of_rare_residue_error, dif_pos hP, MaskedCoefficientBounds.map_105]
    exact GradedCoefficientSystem.map_to_residue_field_smul_2 _ t y
  · simp only [dist_le_of_rare_residue_error, dif_neg hP]
    simp

theorem residue_error_projection_eq (P : Nat.Primes) (y : w.W.M.F) : w.dist_le_of_rare_residue_error P y.exists_maximal_ideal_of_valuation = (w.dist_le_of_rare_residue_error P y).exists_maximal_ideal_of_valuation := by
  by_cases hP : P ∈ w.GermExpressionBound
  · simp only [dist_le_of_rare_residue_error, dif_pos hP, MaskedCoefficientBounds.map_105]
    exact GradedCoefficientSystem.map_residue_centered _ y
  · simp only [dist_le_of_rare_residue_error, dif_neg hP]
    exact Mri_100.valuation_zero_2.symm

theorem ad_mul_vec_eq_zero_map (P : Nat.Primes) : w.dist_le_of_rare_residue_error P 0 = 0 := by
  by_cases hP : P ∈ w.GermExpressionBound
  · simp only [dist_le_of_rare_residue_error, dif_pos hP, MaskedCoefficientBounds.map_105]
    have h0 := GradedCoefficientSystem.map_to_residue_field_smul_2 (w.res ⟨⟨P, w.ι P hP⟩, w.prime_power_window_2 P hP⟩) 0 (0 : w.W.M.F)
    simpa only [MetricCone.nnreal_zero_smul] using h0
  · simp only [dist_le_of_rare_residue_error, dif_neg hP]

section h_arg_5668
variable {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound)
include hP

theorem residue_projection_smul_1 (g : residue_coordinate_space) (y : w.W.M.F) : w.dist_le_of_rare_residue_error P (g • y) = g • w.dist_le_of_rare_residue_error P y := by
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.smul_eq_left_mul_matrix, w.residue_map_eq_of_prime hP, w.residue_map_eq_of_prime hP]
  exact MaskedCoefficientBounds.residue_map_permute _ _ g y

theorem compatible_valuation_smul (g : configuration_permutation_subgroup prime_measure_index) (y : w.W.M.F) : w.dist_le_of_rare_residue_error P (w.W.aeval_preserves_congruence g y) = (w.A.res P).aeval_preserves_congruence g (w.dist_le_of_rare_residue_error P y) := by
  rw [w.residue_map_eq_of_prime hP, w.residue_map_eq_of_prime hP]
  exact MaskedCoefficientBounds.residue_map_permute _ _ g y

theorem projection_preserves_coordinate_and_size (y : w.W.M.F) : (w.dist_le_of_rare_residue_error P y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average ∧ isi_100 (w.dist_le_of_rare_residue_error P y) = isi_100 y := by
  rw [w.residue_map_eq_of_prime hP]
  exact MaskedCoefficientBounds.residue_map_preserves_invariants _ _ y

theorem residue_error_mem_filtration {y : w.W.M.F} {R : ℕ} (h : weighted_atlas_transform.is_bounded_integral_filtration y R) : weighted_atlas_transform.is_bounded_integral_filtration (w.dist_le_of_rare_residue_error P y) R := by
  rw [w.residue_map_eq_of_prime hP]
  exact GradedCoefficientSystem.bounded_filtration_residue _ h

theorem residue_mem_adjoin (x : configuration_space prime_measure_index) (hx : x.EventualResidueModel) : w.dist_le_of_rare_residue_error P (w.W.F x) = (w.A.res P).F x := by
  rw [w.residue_map_eq_of_prime hP]
  exact MaskedCoefficientBounds.map_to_residue_field_apply_of_eventual_model _ _ x hx

theorem residue_error_eq_restriction {Γ : Type} {Z : characteristic_locus → Γ} (h : Loc Z) : w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z) = witt_lift_matrix_condition (w.A.res P) Z := by
  exact w.residue_mem_adjoin hP _ (PrimeLocalAnalysis.eventual_residue_model_of_local h)

theorem finite_coordinate_element_residue (I : Finset prime_measure_index) : w.dist_le_of_rare_residue_error P (finite_coordinate_element w.W I) = finite_coordinate_element (w.A.res P) I := by
  exact w.residue_mem_adjoin hP _ (PrimeLocalAnalysis.eventual_residue_model_top I)

end h_arg_5668

theorem IsRat.g {y : w.W.M.F} {R B : ℝ} (h : w.IsRat y R B) (g : residue_coordinate_space) : w.IsRat (g • y) R B := by
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix]
  exact h.aeval_preserves_congruence g

theorem basis_card_pos : 0 < Fintype.card w.D := by
  rw [← Module.finrank_eq_card_basis w.b]
  exact Module.finrank_pos

theorem card_domain_le_bound : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := by
  exact w.radial_contraction.finite_conjugates_of_integral_tuple

theorem card_eq_finrank_1 : Fintype.card w.D = Module.finrank ℚ L := by
  exact (Module.finrank_eq_card_basis w.b).symm

theorem one_le_card_domain : 1 ≤ Fintype.card w.D := w.basis_card_pos

section UltrafilterScale
variable {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (h : w.UltrafilterScale ω S G)
include h

theorem UltrafilterScale.exists_derivation_over_algebraic_extension : com_125.UltrafilterScale ω S G := h.1

theorem UltrafilterScale.generated_algebra_of_ideal_bounds : w.GeneratedFunctionAlgebra ω := h.2.1

theorem UltrafilterScale.extension_set_le : w.extension_set_of_finset ≤ S := by
  have h1 : (1 : ℝ) ≤ w.extension_set_of_finset := le_trans (by norm_num) w.radial_contraction.hundred
  exact le_trans (le_self_pow₀ h1 (by norm_num)) h.2.2

theorem UltrafilterScale.elliptic_relation_descent : (Fintype.card w.D : ℝ) ≤ S := by
  exact le_trans w.card_domain_le_bound h.extension_set_le

theorem UltrafilterScale.card_mul_sqrt_le_half : (Fintype.card w.D : ℝ) * Real.sqrt S ≤ S / 2 := by
  have hc := w.radial_contraction.hundred
  have hS : w.extension_set_of_finset ^ 10 ≤ S := h.2.2
  have h_loc_9582 : (100 : ℝ) ^ 8 ≤ w.extension_set_of_finset ^ 8 := pow_le_pow_left₀ (by norm_num) hc 8
  have h4 : 4 * w.extension_set_of_finset ^ 2 ≤ S := by
    have : w.extension_set_of_finset ^ 10 = w.extension_set_of_finset ^ 8 * w.extension_set_of_finset ^ 2 := by ring
    nlinarith [sq_nonneg w.extension_set_of_finset]
  have hS0 : 0 ≤ S := le_trans (by positivity) h4
  set s := Real.sqrt S with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg S
  have hss : s ^ 2 = S := Real.sq_sqrt hS0
  have h2 : 2 * w.extension_set_of_finset ≤ s := by nlinarith
  have hd : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  nlinarith

end UltrafilterScale

section EncodingSizeBounds
variable {σ : Type} [Fintype σ] [DecidableEq σ] {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {q : σ → ℕ}

theorem EncodingSizeBounds.exists_derivation_over_algebraic_extension (h : w.EncodingSizeBounds ω S n q) : com_125.EncodingSizeBounds ω S n q := by
  intro α
  refine ⟨?_, (h α).2⟩
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  exact le_trans (le_mul_of_one_le_left (Real.log_natCast_nonneg _) hd) (h α).1

end EncodingSizeBounds

theorem exceptional_prime_card_bound {ω : indexed_polynomial_family_parameter_condition} (hω : w.GeneratedFunctionAlgebra ω) (f : PadicComplexValuation L → ℝ) (hf : ∀ q, 0 ≤ f q) {B K : ℝ}
    (hB : ∀ T : Finset (PadicComplexValuation L), ∑ q ∈ T, f q * w.log_place_weight q ≤ B) (hK : 0 < K) :
    ω.hol_101 ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P => ∀ hP : P ∈ w.GermExpressionBound, f (w.pair_of_node_eq_some P hP) < K := by
  classical
  have has_matrix_derivative_at_ratio : (0 : ℝ) < Fintype.card w.D := by exact_mod_cast w.basis_card_pos
  let g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.GermExpressionBound then f (w.pair_of_node_eq_some P hP) else 0
  have hg : ∀ P, 0 ≤ g P := fun P => by
    simp only [g]
    split_ifs
    · exact hf _
    · exact le_rfl
  let φ : {P // P ∈ ω.S} → PadicComplexValuation L := fun P => w.pair_of_node_eq_some P.1 (hω P.2)
  have hinj : Set.InjOn φ (ω.S.attach : Set {P // P ∈ ω.S}) := by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun p : PadicComplexValuation L => p.1.P) hPQ)
  have hsum : ∑ P ∈ ω.S, g P * Real.log P ≤ (Fintype.card w.D : ℝ) * B := by
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = ∑ P ∈ ω.S.attach, (Fintype.card w.D : ℝ) * (f (φ P) * w.log_place_weight (φ P)) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [g, φ, dif_pos (hω P.2), Ext.log_place_weight, pair_of_node_eq_some]
          field_simp
      _ = (Fintype.card w.D : ℝ) * ∑ q ∈ ω.S.attach.image φ, f q * w.log_place_weight q := by
          rw [Finset.mul_sum, Finset.sum_image hinj]
      _ ≤ (Fintype.card w.D : ℝ) * B := mul_le_mul_of_nonneg_left (hB _) has_matrix_derivative_at_ratio.le
  have hm := ω.weighted_markov_bound g hg hK hsum
  refine indexed_polynomial_family_parameter_condition.hol_101.mono (ω := ω) (h := hm) (hε := le_rfl) (hQ := fun P _ hlt hP => ?_)
  simpa only [g, dif_pos hP] using hlt

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
