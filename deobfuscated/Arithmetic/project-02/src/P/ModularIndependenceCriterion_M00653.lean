import P.CoefficientBoundOfAlgebraicIndependenc_M87277
import P.ResidueCongrMul_M50120

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Height

open Module

namespace FieldAlgebra

theorem ramification_count_eq (hL : Bou_101) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]
    (X : Frame Ω F) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F) {c : ℤ} (hc : 2 ≤ c) :
    (finrank Ω (X.R c 0) : ℝ) = (2 * c - 1) * ((prime_matrix_condition_of_siegel_geometry Ω F : ℝ) - 1) := by
  have hK := hL.algebraic_extension_condition_2 Ω F X
  have exists_weighted_homogeneous_monic_relation : (c • X.K + 0).finrank_adjoin_le_card_of_galois_labels = c * (2 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) - 2) := by
    rw [add_zero, CartierDivisor.integral_relation_over_fraction_field, hK]
  have hlt : 2 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) - 2 < (c • X.K + 0).finrank_adjoin_le_card_of_galois_labels := by
    rw [exists_weighted_homogeneous_monic_relation]
    have : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry Ω F := by exact_mod_cast hg
    nlinarith
  have h := hL.field_algebra_condition_16 Ω F (c • X.K + 0) hlt
  rw [exists_weighted_homogeneous_monic_relation] at h
  have h' : ((finrank Ω (X.R c 0) : ℤ) : ℝ) =
      ((c * (2 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) - 2) + 1 - prime_matrix_condition_of_siegel_geometry Ω F : ℤ) : ℝ) := by
    rw [← h]; rfl
  push_cast at h'
  rw [h']
  ring

end FieldAlgebra

theorem modular_independence_criterion : bounded_embedding_set_of_rank_conditions := by
  intro hL hA hB hM L Ω F _ _ _ _ _ _ t ht hg C c hc
  have hr := FieldAlgebra.ramification_count_eq hL C.X hg hc
  have hpos : (0 : ℝ) < finrank Ω (C.X.R c 0) := by
    rw [hr]
    have : (2 : ℝ) ≤ prime_matrix_condition_of_siegel_geometry Ω F := by exact_mod_cast hg
    have : (2 : ℝ) ≤ c := by exact_mod_cast hc
    nlinarith
  have eva_108 : C.X.R c 0 ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hpos
    simp at hpos
  obtain ⟨valuation_test_element, -⟩ := hB L Ω F t ht hg C c hc
  obtain ⟨v, wed_100, height_cons_one_le_sum, eval2_smul_of_is_homogeneous⟩ := (hA.degree L Ω t ht F F F).small (C.ν c) (C.X.R c 0) 1 valuation_test_element eva_108 one_pos
  refine ⟨v, wed_100, height_cons_one_le_sum, ?_⟩
  rw [← (hM L Ω F t ht hg C).2.2 c hc, ← hr]
  rw [div_sub_one hpos.ne', div_le_iff₀ hpos] at eval2_smul_of_is_homogeneous
  linarith

end w_arith.IntermediateFieldIndependence_2.Height
