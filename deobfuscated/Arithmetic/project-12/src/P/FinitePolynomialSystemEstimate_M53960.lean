module

public import P.HomogeneousMetricData_M63844
public import P.PolynomialExpressionBoundMapOfMonomial_M22760

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
namespace ProjectiveResidueMatrices
open weighted_atlas_transform weighted_atlas_transform.ProjectiveResidueMatrices int_102.Sub Fin_101 polynomial_data_over_field
variable {K : Type} [Field K] {M : Fin_101.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem card_prime_projective_line : (prime_field_projective_points p K).card = p + 1 := by
  have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [prime_field_projective_points, Finset.card_map, Finset.card_univ, this, Fintype.card_option, ZMod.card]

theorem projective_valuation_bound (z : OnePoint K → M.F) (R : ℕ) : (projective_filtration_data (prime_field_projective_points p K) z R).arithmetic_compatibility_of_three_comparisons = (p + 1) * R := by
  simp [Data_1.arithmetic_compatibility_of_three_comparisons, projective_filtration_data, card_prime_projective_line]

theorem exists_projective_rep_and_value {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, is_bounded_integral_filtration (y t) R) (v : Fin (prime_field_projective_points p K).card) :
    ∃ t, (projective_filtration_data (prime_field_projective_points p K) (lift_projective_values p y) R).g v = projective_point_matrix (exists_intermediate_field_with_indep_generators p t) ∧
      (projective_filtration_data (prime_field_projective_points p K) (lift_projective_values p y) R).z v = y t := by
  obtain ⟨t, -, ht⟩ := Finset.mem_map.1 ((prime_field_projective_points p K).equivFin.symm v).2
  refine ⟨t, congrArg projective_point_matrix ht.symm, ?_⟩
  change filtration_eq_self_of_bounded R (y (Function.invFun (exists_intermediate_field_with_indep_generators p) ((prime_field_projective_points p K).equivFin.symm v).1)) = _
  rw [← ht, Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective, (hy t).filtration_eq_self_of_bounded]

variable (K) in
def projective_line_matrix (j : OnePoint (ZMod p)) : Matrix (Fin 2) (Fin 2) K :=
  j.elim !![0, 1; 1, 0] fun s => !![1, algebraMap _ K s; 0, 1]
def finite_polynomial_system_estimate (a : K) : Matrix (Fin 3) (Fin 3) K := !![1, a, 0; 0, 1, 0; 0, 0, 1]

theorem projective_matrix_det_ne_zero (j : OnePoint (ZMod p)) : (projective_line_matrix K j).det ≠ 0 := by
  cases j <;> simp [projective_line_matrix]

theorem projective_representative_apply (j : OnePoint (ZMod p)) (a : ZMod p) : (projective_representative (K := K) p j a).det ≠ 0 := by
  cases j <;> simp [projective_representative, Matrix.det_fin_three]

theorem projective_representative_translation (j : OnePoint (ZMod p)) (a : ZMod p) : projective_representative (K := K) p j a 1 = Pi.single 0 1 := by
  funext i
  cases j <;> fin_cases i <;> simp [projective_representative]

theorem projective_representative_shift (j : OnePoint (ZMod p)) (a : ZMod p) :
    projective_representative (K := K) p j a = finite_polynomial_system_estimate (algebraMap _ K a) * projective_representative p j 0 := by
  ext r i
  cases j <;> fin_cases r <;> fin_cases i <;> simp [projective_representative, finite_polynomial_system_estimate, Matrix.mul_apply, Fin.sum_univ_three]

theorem projective_representative_condition (j : OnePoint (ZMod p)) :
    permuted_minor_condition (projective_representative (K := K) p j 0) (Equiv.swap 1 2) (finRotate 3) (projective_line_matrix K j) := by
  ext r i
  cases j <;> fin_cases r <;> fin_cases i <;> simp [projective_representative, projective_line_matrix, Equiv.swap_apply_def]

theorem swap_matrix_factorization (a : K) : permuted_minor_condition (finite_polynomial_system_estimate a) 1 (Equiv.swap 0 1) !![a, 1; 1, 0] := by
  ext r i
  fin_cases r <;> fin_cases i <;> simp [finite_polynomial_system_estimate, Equiv.swap_apply_def]

theorem adjoint_action_inv_cancel {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {n : ℕ} (y : Mat_100 n → M.W) :
    arithmeticAction_1 M.W (induced_adjoint_matrix g⁻¹ n) (arithmeticAction_1 M.W (induced_adjoint_matrix g n) y) = y := by
  rw [matrix_action_comp_1, ← induced_adjoint_matrix_mul, Matrix.mul_nonsing_inv g hg.isUnit, induced_adjoint_matrix_one, one_matrix_action]

variable (P : GaloisEquivariantPlaneData p M) {n : ℕ}

theorem mem_filtered_space_iff {x : Mat_100 n → M.W} : x ∈ (P.E n).1 ↔ (∀ m : Mat_100 n, (fun _ => x m) ∈ (P.c.z.step (P.c.R - m.1 0)).1) ∧
    ∀ j a, x ∈ (rational_adjoint_subspace (projective_representative p j a) (P.z j a) P.c.R n).1 := by
  rw [GaloisEquivariantPlaneData.E, mem_inf_iff_1, rational_adjoint_subspace, induced_adjoint_matrix_one, int_102.Sub.map_one_1, mem_coordinate_product_iff]
  simp only [PolynomialMatrixAction.mem_iinf_iff]

def value_direct_sum_ge_log_card (n i : ℕ) : M.Sub (Mat_100 n) :=
  P.E n ⊓ deriv_eq_sum_of_weighted_sum fun m : Mat_100 n => P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)

theorem adjoint_representative_action {i : ℕ} {j : OnePoint (ZMod p)} {y : Mat_100 n → M.W}
    (hy : arithmeticAction_1 M.W (induced_adjoint_matrix (projective_representative (K := K) p j 0) n) y ∈ (value_direct_sum_ge_log_card P n i).1) (m : Mat_100 n) :
    (fun _ => y m) ∈ (P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
  have hm : m.1 1 ≤ n := by have := permuted_exponent_sum 1 m; simp at this; omega
  have hd : n - m.1 1 ≤ n := Nat.sub_le ..
  obtain ⟨r, hr⟩ := algebraic_interpolation_bound (Equiv.swap 1 2) hd (m := m) (by simp; omega)
  have : y ∘ slice (Equiv.swap 1 2) hd ∈
      (deriv_eq_sum_of_weighted_sum fun _ => P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
    refine mem_constant_family_domain (det_symmetric_power_ne_zero (projective_matrix_det_ne_zero j) _) ?_
    rw [← (projective_representative_condition j).symmetric_power_action_slice hd]
    refine (mem_coordinate_product_iff _ _).2 fun r => ?_
    have e : (slice (finRotate 3) hd r).1 0 = m.1 1 := (slice_coordinate_eq_sub (finRotate 3) hd r).trans (by omega)
    simpa only [e, Function.comp_apply] using (mem_coordinate_product_iff _ _).1 hy.2 (slice (finRotate 3) hd r)
  simpa only [Function.comp_apply, hr] using (mem_coordinate_product_iff _ _).1 this r

abbrev star (j : OnePoint (ZMod p)) : Data_1 M (prime_field_projective_points p K).card := projective_filtration_data (prime_field_projective_points p K) (projective_residue_function P.c.z P.z j) P.c.R

theorem adjoint_action_preserves_subspace {j : OnePoint (ZMod p)} {y : Mat_100 n → M.W}
    (hy : arithmeticAction_1 M.W (induced_adjoint_matrix (projective_representative (K := K) p j 0) n) y ∈ (P.E n).1) {d : ℕ} (hd : d ≤ n) :
    arithmeticAction_1 M.W (symmetric_power_matrix (projective_point_matrix (K := K) OnePoint.infty) (d + 1)) (y ∘ slice (Equiv.swap 0 1) hd) ∈
      ((star P j).map_111 (d + 1)).1 := by
  refine PolynomialMatrixAction.mem_iinf_iff.2 fun v => ?_
  obtain ⟨t, hg, hz⟩ := exists_projective_rep_and_value (y := fun t => t.elim P.c.z (P.z j)) (R := P.c.R)
    (fun t => by cases t; exacts [P.c.int, P.int j _]) v
  change _ ∈ (NumberFieldGenerationBounds.exists_unimodular_of_eval_independent ((star P j).g v) (fun r => ((star P j).z v).step (P.c.R - r)) (d + 1)).1
  rw [show (star P j).g v = _ from hg, show (star P j).z v = _ from hz]
  cases t with
  | infty =>
    refine ⟨_, (mem_coordinate_product_iff _ _).2 fun r => ?_, rfl⟩
    have hy' : arithmeticAction_1 M.W (induced_adjoint_matrix (projective_representative (K := K) p j 0) n) y ∈ (value_direct_sum_ge_log_card P n 0).1 :=
      ⟨hy, (mem_coordinate_product_iff _ _).2 fun m => by simpa using ((mem_filtered_space_iff P).1 hy).1 m⟩
    have e : (slice (Equiv.swap 0 1) hd r).1 1 = r := slice_first_coordinate (Equiv.swap 0 1) hd r
    simpa [e] using adjoint_representative_action P hy' (slice (Equiv.swap 0 1) hd r)
  | coe a =>
    obtain ⟨y', hy', e⟩ := ((mem_filtered_space_iff P).1 hy).2 j a
    rw [projective_representative_shift, induced_adjoint_matrix_mul, matrix_mul_action_eq_comp_apply] at e
    obtain rfl : arithmeticAction_1 M.W (induced_adjoint_matrix (finite_polynomial_system_estimate (algebraMap _ K a)) n) y' = y := by
      rw [← adjoint_action_inv_cancel (projective_representative_apply j 0) y, ← e, adjoint_action_inv_cancel (projective_representative_apply j 0)]
    rw [(swap_matrix_factorization _).symmetric_power_action_slice hd, matrix_action_comp_1, ← symmetric_power_matrix_mul]
    refine generation_bound_mono (c := -1) (by rw [det_projective_point_matrix]; exact one_ne_zero) ?_
      (fun r r' h => Mri_100.anti _ (sub_le_sub_left (by exact_mod_cast h) _)) _ ⟨_, (mem_coordinate_product_iff _ _).2 fun r => ?_, rfl⟩
    · funext i
      fin_cases i <;> simp [projective_point_matrix, exists_intermediate_field_with_indep_generators, Matrix.mul_apply, Fin.sum_univ_two]
    · have e : (slice 1 hd r).1 0 = r := slice_first_coordinate 1 hd r
      simpa [e] using (mem_coordinate_product_iff _ _).1 hy' (slice 1 hd r)

variable [Infinite K]

theorem projective_action_infinity (j : OnePoint (ZMod p)) (a : ℝ) :
    (P.H j).step a = ((star P j).model_at_level ((star P j).exists_common_coordinate_indexing a)).matrix_action_value (projective_point_matrix OnePoint.infty) P.c := rfl

theorem bounded_projective_filtration (j : OnePoint (ZMod p)) : is_bounded_integral_filtration (P.H j) ((p + 1) * P.c.R) := by
  have hg : (projective_point_matrix (K := K) OnePoint.infty).det ≠ 0 := by rw [det_projective_point_matrix]; exact one_ne_zero
  rw [← projective_valuation_bound (K := K) (projective_residue_function P.c.z P.z j)]
  refine ⟨fun a => by simp only [projective_action_infinity, Data_1.exists_common_coordinate_indexing, Int.ceil_intCast], ?_, ?_⟩
  · have : (star P j).model_at_level ((star P j).exists_common_coordinate_indexing (-(star P j).arithmetic_compatibility_of_three_comparisons)) = SaturatedSiegelFamilyData.const ⊤ := SaturatedSiegelFamilyData.ext (funext fun e =>
      (Data_1.degree_map_eq_top _ (by rw [Data_1.exists_common_coordinate_indexing, Int.ceil_neg, Int.floor_natCast]; omega) e).trans (SaturatedSiegelFamilyData.const_top_apply e).symm)
    rw [projective_action_infinity, this, SaturatedSiegelFamilyData.constant_model_value_of_det_ne_zero hg, CoreHypotheses.submodule_limit_top]
  · have h₀ : (star P j).exists_common_coordinate_indexing ((star P j).arithmetic_compatibility_of_three_comparisons + 1) = 0 := by
      rw [Data_1.exists_common_coordinate_indexing, Int.ceil_add_one, Int.ceil_natCast]; omega
    have : (star P j).model_at_level 0 = SaturatedSiegelFamilyData.const ⊥ :=
      SaturatedSiegelFamilyData.ext (funext fun e => (Data_1.filtered_piece_zero_eq_bot _ e).trans (SaturatedSiegelFamilyData.const_bot_apply e).symm)
    rw [projective_action_infinity, h₀, this, SaturatedSiegelFamilyData.constant_model_value_of_det_ne_zero hg, CoreHypotheses.submodule_limit_bot]

theorem adjoint_action_preserves_kernel {j : OnePoint (ZMod p)} {y : Mat_100 n → M.W} {m : Mat_100 n}
    (hy : arithmeticAction_1 M.W (induced_adjoint_matrix (projective_representative (K := K) p j 0) n) y ∈ (value_direct_sum_ge_log_card P n (m.1 1)).1) {π}
    (hπ : HomogeneousMetricData P.c (P.c.R - m.1 1) π) :
    (fun _ => π (y m)) ∈ ((P.H j).step (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ))).1 := by
  have hm := permuted_exponent_sum 1 m
  simp only [Equiv.Perm.one_apply] at hm
  have hd : m.1 1 + m.1 0 ≤ n := by omega
  obtain ⟨i, hi⟩ := algebraic_interpolation_bound (Equiv.swap 0 1) hd (m := m) (by simp [Equiv.swap_apply_def]; omega)
  have e : ∀ r, (slice (Equiv.swap 0 1) hd r).1 1 = r := slice_first_coordinate (Equiv.swap 0 1) hd
  have hi' : m.1 1 = i := by rw [← e, hi]
  have idx : (star P j).exists_common_coordinate_indexing (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ)) = m.1 1 + m.1 0 + 1 := by
    rw [Data_1.exists_common_coordinate_indexing, Int.ceil_sub_natCast, Int.ceil_natCast, projective_valuation_bound]
    omega
  rw [projective_action_infinity, idx]
  have := HomogeneousMetricData.constant_section_step_bound P.c (𝔟 := (star P j).model_at_level _) (by rw [det_projective_point_matrix]; exact one_ne_zero)
    ((star P j).degree_piece_le_of_le le_rfl (adjoint_action_preserves_subspace P hy.1 hd)) (i := i)
    (fun r => by simpa only [e, ← hi', Function.comp_apply] using adjoint_representative_action P hy (slice (Equiv.swap 0 1) hd r))
    (hi' ▸ hπ)
  simpa only [Function.comp_apply, hi] using this

end ProjectiveResidueMatrices
end Ari_102.PrimeLocalAnalysis
