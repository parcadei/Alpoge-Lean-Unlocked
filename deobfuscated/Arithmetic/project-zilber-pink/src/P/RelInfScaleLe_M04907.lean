module
public import P.LocalComponentLifting_M17457
import P.RelTriangle_M51352

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field.NumberFieldPrimeSets
open Ari_102

variable {T : Closed_1} {ι : Type} [Fintype ι]

theorem rel_inf_scale_le {R B B' : T.Sub ι} (hR : R ∈ T.C ι) (hB : B ∈ T.C ι) (hB' : B' ∈ T.C ι)
    (h_loc_20404 : B ≤ B') (hfin : T.rel (R ⊓ B') B ≠ ⊤) {s : ℝ} (hs : 0 ≤ s) :
    T.rel (R ⊓ B') (T.exists_uniform_valuation_bound_of_is_algebraic s B') ≤ T.rel (R ⊓ B) (T.exists_uniform_valuation_bound_of_is_algebraic s B) := by
  have h_loc_13832 : R ⊓ B ∈ T.C ι := (T.C ι).inf_mem hR hB
  have h_loc_16985 : R ⊓ B' ∈ T.C ι := (T.C ι).inf_mem hR hB'
  have h_loc_24806 : T.exists_uniform_valuation_bound_of_is_algebraic s B ≤ B := T.ackermann_iterate_bound s hs B hB
  have h_loc_13053 : T.exists_uniform_valuation_bound_of_is_algebraic s B' ≤ B' := T.ackermann_iterate_bound s hs B' hB'
  have h_loc_18133 : T.exists_uniform_valuation_bound_of_is_algebraic s B ≤ T.exists_uniform_valuation_bound_of_is_algebraic s B' := (Closed_1.transform_le_transform_iff s hB hB').2 h_loc_20404
  have h_loc_4634 : R ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-s) R := by
    have h := Closed_1.span_power_bound_antitone_1 (S := R) (show -s ≤ 0 by linarith) hR
    rwa [Closed_1.zero_stage_eq_self hR] at h
  have hR' : T.exists_uniform_valuation_bound_of_is_algebraic s (T.exists_uniform_valuation_bound_of_is_algebraic (-s) R) = R := by
    rw [← Closed_1.matrix_pow_prod_add_single s (-s) hR, add_neg_cancel, Closed_1.zero_stage_eq_self hR]
  have leibniz_defect_le_1 : R ⊓ T.exists_uniform_valuation_bound_of_is_algebraic s B' = T.exists_uniform_valuation_bound_of_is_algebraic s (T.exists_uniform_valuation_bound_of_is_algebraic (-s) R ⊓ B') := by
    rw [Closed_1.shift_inf s (T.iterate_mem_ratio_closure _ R hR) hB', hR']
  have shifted_commutator_sandwich_eq_zero : T.rel (R ⊓ B') (R ⊓ B) = T.rel (R ⊓ B') B := by
    rw [← T.rel_inf_right (R ⊓ B') B, inf_assoc, inf_eq_right.2 h_loc_20404]
  have mul_106 : T.rel (R ⊓ B) (R ⊓ T.exists_uniform_valuation_bound_of_is_algebraic s B) = T.rel (R ⊓ B) (T.exists_uniform_valuation_bound_of_is_algebraic s B) := by
    rw [← T.rel_inf_right (R ⊓ B) (T.exists_uniform_valuation_bound_of_is_algebraic s B), inf_assoc, inf_eq_right.2 h_loc_24806]
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : T.rel (R ⊓ B') (R ⊓ T.exists_uniform_valuation_bound_of_is_algebraic s B') = T.rel (R ⊓ B') (T.exists_uniform_valuation_bound_of_is_algebraic s B') := by
    rw [← T.rel_inf_right (R ⊓ B') (T.exists_uniform_valuation_bound_of_is_algebraic s B'), inf_assoc, inf_eq_right.2 h_loc_13053]
  have scaled_product_le_scaled_sq : T.rel (R ⊓ T.exists_uniform_valuation_bound_of_is_algebraic s B') (R ⊓ T.exists_uniform_valuation_bound_of_is_algebraic s B) = T.rel (R ⊓ T.exists_uniform_valuation_bound_of_is_algebraic s B') (T.exists_uniform_valuation_bound_of_is_algebraic s B) := by
    rw [← T.rel_inf_right (R ⊓ T.exists_uniform_valuation_bound_of_is_algebraic s B') (T.exists_uniform_valuation_bound_of_is_algebraic s B), inf_assoc, inf_eq_right.2 h_loc_18133]
  have connected_invariant_open_comparison : T.rel (R ⊓ B') B ≤ T.rel (R ⊓ T.exists_uniform_valuation_bound_of_is_algebraic s B') (T.exists_uniform_valuation_bound_of_is_algebraic s B) := by
    rw [leibniz_defect_le_1, Closed_1.rel_transform_eq s ((T.C ι).inf_mem (T.iterate_mem_ratio_closure _ R hR) hB') hB]
    exact Ari_102.MatrixSubspaces_1.rel_monotone_left _ (inf_le_inf_right B' h_loc_4634) B
  have h1 := T.rel_add (A := R ⊓ B') (B := R ⊓ B) (C := R ⊓ T.exists_uniform_valuation_bound_of_is_algebraic s B)
    (inf_le_inf_left R h_loc_24806) (inf_le_inf_left R h_loc_20404)
  have h2 := T.rel_add (A := R ⊓ B') (B := R ⊓ T.exists_uniform_valuation_bound_of_is_algebraic s B') (C := R ⊓ T.exists_uniform_valuation_bound_of_is_algebraic s B)
    (inf_le_inf_left R h_loc_18133) (inf_le_inf_left R h_loc_13053)
  rw [shifted_commutator_sandwich_eq_zero, mul_106] at h1
  rw [ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq] at h2
  have key : T.rel (R ⊓ B') B + T.rel (R ⊓ B') (T.exists_uniform_valuation_bound_of_is_algebraic s B') ≤
      T.rel (R ⊓ B') B + T.rel (R ⊓ B) (T.exists_uniform_valuation_bound_of_is_algebraic s B) := by
    rw [← h1, h2, add_comm]
    gcongr
  exact ENNReal.le_of_add_le_add_left hfin key

end com_125.Field.NumberFieldPrimeSets
