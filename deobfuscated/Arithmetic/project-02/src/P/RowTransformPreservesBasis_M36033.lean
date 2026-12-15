import P.ResidueDistLeSqrt_M44601

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace prime_residue_reduction

variable {p : ℕ} [Fact p.Prime] {A : Type}

theorem transformed_constant_coeff (t : witt_vector_ring p) (w : Matrix Bool A (witt_vector_ring p)) (α : Bool) (l : A) :
    (witt_row_transform t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
  cases α <;> simp [witt_row_transform, paired_row_transform, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

theorem row_transform_preserves_basis (t : witt_vector_ring p) {w : Matrix Bool A (witt_vector_ring p)} (hw : IntegralDifferentialBasis w) :
    IntegralDifferentialBasis (witt_row_transform t w) := by
  unfold IntegralDifferentialBasis at *
  rw [Fintype.linearIndependent_iff] at *
  intro g hg
  have key := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have e := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, transformed_constant_coeff] at e ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at e ⊢
    linear_combination e)
  have h0 : g false = 0 := by simpa using key false
  have h1 : g true = 0 := by simpa [h0] using key true
  intro i
  cases i <;> assumption

theorem is_unit_sub_of_distinct_residues {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : witt_vector_ring p) - (b : witt_vector_ring p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (PrimeLocalAnalysis.padic_matrix_set_transform p) (a : ZMod p) = algebraMap (ZMod p) (PrimeLocalAnalysis.padic_matrix_set_transform p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (PrimeLocalAnalysis.padic_matrix_set_transform p)).injective e'

end prime_residue_reduction

open prime_residue_reduction

theorem prime_residue_reduction_2 : prime_residue_reduction := by
  intro h_loc_6447 h_loc_12706 h_loc_18719 h_arg_14038 h_arg_4075 p _ _ W n ζ ξ κ _ _ _ _ hne_107 intermediate_field_matrix_2 A _ _ Z w j k N c s int_109 hw hinj hunit
    hc0 hc1 hcle
  show dist (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) (fun v => c v • ξ Z (witt_row_transform (N v : witt_vector_ring p) w) (signed_coordinate_weight_1 j))
      (witt_to_projective_point s)) ((∑ v, c v) • ξ Z (witt_row_transform s w) (signed_coordinate_weight_1 j)) ≤ √(2 * κ)
  have hframe : ∀ t : witt_vector_ring p, IntegralDifferentialBasis (witt_row_transform t w) := fun t => row_transform_preserves_basis t hw
  have h_loc_6445 : ∀ v, isi_100 (ξ Z (witt_row_transform (N v : witt_vector_ring p) w) (signed_coordinate_weight_1 j)) =
      isi_100 (ξ Z (witt_row_transform s w) (signed_coordinate_weight_1 j)) := by
    intro v
    have h1 := (h_loc_12706 p W n ζ ξ κ hne_107 Z (witt_row_transform (N v : witt_vector_ring p) w) j int_109 (hframe _)).1
    have h2 := (h_loc_12706 p W n ζ ξ κ hne_107 Z (witt_row_transform s w) j int_109 (hframe s)).1
    exact (pow_left_inj₀ (MetricCone.matrix_norm_nonneg _) (MetricCone.matrix_norm_nonneg _) two_ne_zero).1 (h1.trans h2.symm)
  obtain ⟨-, g2, lift_compatibility_of_intertwining⟩ := h_loc_12706 p W n ζ ξ κ hne_107 Z (witt_row_transform s w) j int_109 (hframe s)
  have eva_108 : (N 0 : ZMod p) ≠ (N 1 : ZMod p) := fun e => by
    have := congrArg Fin.val (hinj e)
    simp at this
  have h_loc_7251 := h_loc_6447 p W n ζ ξ κ hne_107 Z w j (N 0) (N 1) s int_109 hw (is_unit_sub_of_distinct_residues eva_108)
  have h_loc_1188 := h_arg_4075 p W k N (fun v => c v • ξ Z (witt_row_transform (N v : witt_vector_ring p) w) (signed_coordinate_weight_1 j)) s hinj
  simp only [hc0, hc1, one_smul, h_loc_7251, MetricCone.gauss_valuation_smul, h_loc_6445] at h_loc_1188
  rw [← Finset.sum_mul] at h_loc_1188
  have h_loc_11649 := h_arg_14038 p W n ζ ξ κ hne_107 intermediate_field_matrix_2 Z w j (k + 2) N c s int_109 hw hinj hunit hcle
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, hc0, hc1]
    ring
  have h_mem_1513 : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  rw [h_mem_1513] at h_loc_11649
  rw [hsum]
  exact h_loc_18719 p W _ _ _ _ κ h_loc_11649 (by exact_mod_cast h_loc_1188) g2 lift_compatibility_of_intertwining

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
