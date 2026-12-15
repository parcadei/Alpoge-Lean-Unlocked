module
public import P.PolynomialSumBound_M52273
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.IsTranscendenceBasisSumElim_M90161
public import P.DisjointAverageNormDistBounds_M28661
public import P.ExistsUniformTraceBound_M27058
public import P.CompactChartDensityGluing_M69642
public import P.ExistsLipschitzRemainder_M12605
public import P.ExistsMaximalIdealOfValuation_M25131

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.ScaleStepHypotheses
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem exists_index_of_distinct_coordinates {Γ Δ : Type} {W₀ : characteristic_locus → Γ} {Z : characteristic_locus → Δ} {I₀ J₀ : Finset prime_measure_index}
    (h_loc_17559 : DependsOn W₀ (I₀ : Set prime_measure_index)) (h_loc_19782 : DependsOn Z (J₀ : Set prime_measure_index)) (hIJ : Disjoint I₀ J₀)
    {y f S : h.W.M.F} (hy : is_admissible_point y) (hf : is_admissible_point f) (hS : is_admissible_point S) :
    ∃ (g g' : residue_coordinate_space) (I J : Finset prime_measure_index), Disjoint I J ∧ prime_power_lift_condition_reindex g W₀ = W₀ ∧ prime_power_lift_condition_reindex g' Z = Z ∧
      supported_on_variables I (g • y) ∧ supported_on_variables I (g • f) ∧ supported_on_variables J (g' • S) := by
  classical
  obtain ⟨integral_matrix_relation_1, h_loc_4297⟩ := hy
  obtain ⟨CyclotomicBaseField, hKf⟩ := hf
  obtain ⟨local_section_transform_1, h_loc_20812⟩ := hS
  obtain ⟨g, I₁, hI₁, hg⟩ := exists_disjoint_translate ((integral_matrix_relation_1 ∪ CyclotomicBaseField) \ I₀) (I₀ ∪ J₀)
  obtain ⟨g', J₁, hJ₁, hg'⟩ := exists_disjoint_translate (local_section_transform_1 \ J₀) (J₀ ∪ ((integral_matrix_relation_1 ∪ CyclotomicBaseField) ∩ I₀ ∪ I₁))
  have hK : (integral_matrix_relation_1 ∪ CyclotomicBaseField) ∩ I₀ ∪ (integral_matrix_relation_1 ∪ CyclotomicBaseField) \ I₀ = integral_matrix_relation_1 ∪ CyclotomicBaseField := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have h_loc_14137 : local_section_transform_1 ∩ J₀ ∪ local_section_transform_1 \ J₀ = local_section_transform_1 := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hd : Disjoint ((integral_matrix_relation_1 ∪ CyclotomicBaseField) ∩ I₀) ((integral_matrix_relation_1 ∪ CyclotomicBaseField) \ I₀ ∪ I₁) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1
    tauto
  have hd' : Disjoint (local_section_transform_1 ∩ J₀) (local_section_transform_1 \ J₀ ∪ J₁) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1
    tauto
  refine ⟨g, g', (integral_matrix_relation_1 ∪ CyclotomicBaseField) ∩ I₀ ∪ I₁, local_section_transform_1 ∩ J₀ ∪ J₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    have h2 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    have h3 := fun (hm : x ∈ I₀) => Finset.disjoint_left.mp hIJ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1 h2
    tauto
  · refine PrimeLocalAnalysis.Renaming.reindex_eq_self_of_depends_on hg.renaming.1 ?_ h_loc_17559
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx h1
    tauto
  · refine PrimeLocalAnalysis.Renaming.reindex_eq_self_of_depends_on hg'.renaming.1 ?_ h_loc_19782
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx h1
    tauto
  · exact (h_loc_4297.mono (by rw [hK]; exact Finset.subset_union_left)).exists_coordinate_basis_extension hg hd
  · exact (hKf.mono (by rw [hK]; exact Finset.subset_union_right)).exists_coordinate_basis_extension hg hd
  · exact (h_loc_20812.mono h_loc_14137.symm.le).exists_coordinate_basis_extension hg' hd'

theorem is_rat_smul_1 {y : h.W.M.F} {R B : ℝ} (hy : h.IsRat y R B) (g : residue_coordinate_space) : h.IsRat (g • y) R B := by
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix]
  exact hy.aeval_preserves_congruence g

theorem local_divisor_weight_smul (ν : h.LocalDivisorSpaces) (t : PadicComplexValuation L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (t p))
    (g : residue_coordinate_space) (hg : ∀ p ∈ ν.supp, g • t p = t p) {y : h.W.M.F} (hy : h.type_a_weight_parity_condition y) :
    h.local_divisor_weight ν (g • y) = h.local_divisor_weight ν y := by
  have hs : ∑ p ∈ ν.supp, h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b (g • y) (ν.n p) =
      ∑ p ∈ ν.supp, h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b y (ν.n p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have key : (h.exists_universal_polynomial_system p).ordered_iso_apply_mem g ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (t p)) = (h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (t p) := by
      rw [← MaskedCoefficientBounds.equivariant_permutation, ← NormalizedMeasureAction.smul_eq_left_mul_matrix, hg p hp]
    have hb : (h.exists_alg_closed_valuation_extension p).b (g • y) (ν.n p) = (h.exists_alg_closed_valuation_extension p).b y (ν.n p) := by
      rw [ht p hp, NormalizedMeasureAction.smul_eq_left_mul_matrix]
      conv_lhs => rw [← key]
      exact MaskedCoefficientBounds.pairing_action_invariant h p g y _
    rw [hb]
  have hh : h.height_1 (g • y) = h.height_1 y := by
    rw [NormalizedMeasureAction.smul_eq_left_mul_matrix]
    exact h.toExt.height_invariant_of_parity g hy
  unfold MaskedCoefficientBounds.local_divisor_weight
  rw [hh, hs]

end com_125.Field.Quantitative_1.ScaleStepHypotheses
