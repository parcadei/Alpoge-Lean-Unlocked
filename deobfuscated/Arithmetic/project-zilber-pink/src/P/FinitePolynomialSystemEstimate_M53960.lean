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
  simp [prime_field_projective_points]
  exact (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])
theorem projective_valuation_bound (z : OnePoint K → M.F) (R : ℕ) : (projective_filtration_data (prime_field_projective_points p K) z R).arithmetic_compatibility_of_three_comparisons = (p + 1) * R := by
  simp [Data_1.arithmetic_compatibility_of_three_comparisons, projective_filtration_data, card_prime_projective_line]

theorem exists_projective_rep_and_value {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, is_bounded_integral_filtration (y t) R) (v : Fin (prime_field_projective_points p K).card) :
    ∃ t, (projective_filtration_data (prime_field_projective_points p K) (lift_projective_values p y) R).g v = projective_point_matrix (exists_intermediate_field_with_indep_generators p t) ∧
      (projective_filtration_data (prime_field_projective_points p K) (lift_projective_values p y) R).z v = y t := by
  obtain ⟨t, -, ht⟩ := Finset.mem_map.1 ((prime_field_projective_points p K).equivFin.symm v).2
  refine ⟨t, by rw [ht]; rfl, ?_⟩
  show filtration_eq_self_of_bounded R (y (Function.invFun (exists_intermediate_field_with_indep_generators p) _)) = y t
  rw [← ht, Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective t, (hy t).filtration_eq_self_of_bounded]

variable (K) in
def projective_line_matrix (j : OnePoint (ZMod p)) : Matrix (Fin 2) (Fin 2) K :=
  j.elim !![0, 1; 1, 0] fun s => !![1, algebraMap _ K s; 0, 1]
def finite_polynomial_system_estimate (a : K) : Matrix (Fin 3) (Fin 3) K := !![1, a, 0; 0, 1, 0; 0, 0, 1]

theorem projective_matrix_det_ne_zero (j : OnePoint (ZMod p)) : (projective_line_matrix K j).det ≠ 0 := by
  induction j using OnePoint.rec <;> simp [projective_line_matrix, Matrix.det_fin_two]
theorem projective_representative_apply (j : OnePoint (ZMod p)) (a : ZMod p) : (projective_representative (K := K) p j a).det ≠ 0 := by
  induction j using OnePoint.rec <;> simp [projective_representative, Matrix.det_fin_three]
theorem projective_representative_translation (j : OnePoint (ZMod p)) (a : ZMod p) : projective_representative (K := K) p j a 1 = Pi.single 0 1 := by
  induction j using OnePoint.rec <;> funext i <;> fin_cases i <;> simp [projective_representative]
theorem projective_representative_shift (j : OnePoint (ZMod p)) (a : ZMod p) :
    projective_representative (K := K) p j a = finite_polynomial_system_estimate (algebraMap _ K a) * projective_representative p j 0 := by
  induction j using OnePoint.rec <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [projective_representative, finite_polynomial_system_estimate, Matrix.mul_apply, Fin.sum_univ_three]
theorem projective_representative_condition (j : OnePoint (ZMod p)) :
    permuted_minor_condition (projective_representative (K := K) p j 0) (Equiv.swap 1 2) (finRotate 3) (projective_line_matrix K j) := by
  unfold permuted_minor_condition
  induction j using OnePoint.rec <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [projective_representative, projective_line_matrix, finRotate_apply, Equiv.swap_apply_of_ne_of_ne]
theorem swap_matrix_factorization (a : K) : permuted_minor_condition (finite_polynomial_system_estimate a) 1 (Equiv.swap 0 1) !![a, 1; 1, 0] := by
  unfold permuted_minor_condition
  ext i k; fin_cases i <;> fin_cases k <;> simp [finite_polynomial_system_estimate, Equiv.swap_apply_of_ne_of_ne]
theorem adjoint_action_inv_cancel {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {n : ℕ} (y : Mat_100 n → M.W) :
    arithmeticAction_1 M.W (induced_adjoint_matrix g⁻¹ n) (arithmeticAction_1 M.W (induced_adjoint_matrix g n) y) = y := by
  rw [matrix_action_comp_1, ← induced_adjoint_matrix_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), induced_adjoint_matrix_one,
      one_matrix_action]
private theorem const_sum_smul_mem {S : M.Sub Unit} {e : ℕ} (c : Fin e → K) {w : Fin e → M.W}
    (h : ∀ r, (fun _ => w r) ∈ S.1) : (fun _ => ∑ r, c r • w r) ∈ S.1 := by
  convert S.1.sum_mem (t := Finset.univ) fun r _ => S.1.smul_mem (c r) (h r) using 1
  funext; simp [Finset.sum_apply]
private theorem weighted_solution_reflection_mem {e : ℕ} {X : Fin e → M.Sub Unit} {w : Fin e → M.W} (hw : w ∈ (deriv_eq_sum_of_weighted_sum X).1) :
    arithmeticAction_1 M.W (symmetric_power_matrix !![-1, 0; 0, (1 : K)] e) w ∈ (deriv_eq_sum_of_weighted_sum X).1 := by
  rw [mem_coordinate_product_iff] at hw ⊢
  intro i
  rw [binary_map_apply_eq_sum, Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)]
  · exact (X i).1.smul_mem _ (hw i)
  · have h0 : matrix_row_polynomial !![-1, 0; 0, (1 : K)] 0 = Polynomial.C (-1) * Polynomial.X := by simp [matrix_row_polynomial]
    have h1 : matrix_row_polynomial !![-1, 0; 0, (1 : K)] 1 = 1 := by simp [matrix_row_polynomial]
    rw [show symmetric_power_matrix !![-1, 0; 0, (1 : K)] e i k = 0 by
      simp only [symmetric_power_matrix, h0, h1, one_pow, mul_one, mul_pow, ← Polynomial.C_pow,
          Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.2 fun h => absurd (Fin.ext h).symm hk, zero_smul]

variable (P : GaloisEquivariantPlaneData p M) {n : ℕ}
theorem mem_filtered_space_iff {x : Mat_100 n → M.W} : x ∈ (P.E n).1 ↔ (∀ m : Mat_100 n, (fun _ => x m) ∈ (P.c.z.step (P.c.R - m.1 0)).1) ∧
    ∀ j a, x ∈ (rational_adjoint_subspace (projective_representative p j a) (P.z j a) P.c.R n).1 := by
  simp only [GaloisEquivariantPlaneData.E, int_102.Sub.inf_val, Submodule.mem_inf, weighted_atlas_transform.PolynomialMatrixAction.mem_iinf_iff]
  rw [rational_adjoint_subspace, induced_adjoint_matrix_one, int_102.Sub.map_one_1, mem_coordinate_product_iff]
def value_direct_sum_ge_log_card (n i : ℕ) : M.Sub (Mat_100 n) :=
  P.E n ⊓ deriv_eq_sum_of_weighted_sum fun m : Mat_100 n => P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)
theorem adjoint_representative_action {i : ℕ} {j : OnePoint (ZMod p)} {y : Mat_100 n → M.W}
    (hy : arithmeticAction_1 M.W (induced_adjoint_matrix (projective_representative (K := K) p j 0) n) y ∈ (value_direct_sum_ge_log_card P n i).1) (m : Mat_100 n) :
    (fun _ => y m) ∈ (P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
  have hs : m.1 0 + m.1 1 + m.1 2 = n := by simpa [Fin.sum_univ_three] using eq_sum_coefficient_images m
  obtain ⟨d, hd, h_le_3771⟩ : ∃ d, d ≤ n ∧ m.1 1 = n - d := ⟨n - m.1 1, Nat.sub_le _ _, by omega⟩
  obtain ⟨r, rfl⟩ := algebraic_interpolation_bound (Equiv.swap 1 2) hd (m := m) (by simpa using h_le_3771)
  have e2 : y ∘ slice (Equiv.swap 1 2) hd = arithmeticAction_1 M.W (symmetric_power_matrix (projective_line_matrix K j)⁻¹ (d + 1))
      (arithmeticAction_1 M.W (induced_adjoint_matrix (projective_representative (K := K) p j 0) n) y ∘ slice (finRotate 3) hd) := by
    rw [(projective_representative_condition j).symmetric_power_action_slice hd y, matrix_action_comp_1, ← symmetric_power_matrix_mul,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (projective_matrix_det_ne_zero j)), symmetric_power_matrix_one,
      one_matrix_action]
  have hx := (mem_coordinate_product_iff _ _).1 (Submodule.mem_inf.1 hy).2
  rw [show y (slice _ hd r) = _ from congrFun e2 r, binary_map_apply_eq_sum, h_le_3771]
  refine const_sum_smul_mem _ fun r' => ?_
  have h0 : (slice (finRotate 3) hd r').1 0 = n - d := by
    simpa [finRotate_apply] using slice_coordinate_eq_sub (finRotate 3) hd r'
  simpa [h0] using hx (slice (finRotate 3) hd r')
abbrev star (j : OnePoint (ZMod p)) : Data_1 M (prime_field_projective_points p K).card := projective_filtration_data (prime_field_projective_points p K) (projective_residue_function P.c.z P.z j) P.c.R
theorem adjoint_action_preserves_subspace {j : OnePoint (ZMod p)} {y : Mat_100 n → M.W}
    (hy : arithmeticAction_1 M.W (induced_adjoint_matrix (projective_representative (K := K) p j 0) n) y ∈ (P.E n).1) {d : ℕ} (hd : d ≤ n) :
    arithmeticAction_1 M.W (symmetric_power_matrix (projective_point_matrix (K := K) OnePoint.infty) (d + 1)) (y ∘ slice (Equiv.swap 0 1) hd) ∈
      ((star P j).map_111 (d + 1)).1 := by
  refine weighted_atlas_transform.PolynomialMatrixAction.mem_iinf_iff.2 fun v => ?_
  obtain ⟨t, hg, hz⟩ : ∃ t, (star P j).g v = projective_point_matrix (exists_intermediate_field_with_indep_generators p t) ∧ (star P j).z v = t.elim P.c.z (P.z j) :=
    exists_projective_rep_and_value (fun t => by induction t using OnePoint.rec; exacts [P.c.int, P.int j _]) v
  change _ ∈ ((deriv_eq_sum_of_weighted_sum fun i : Fin (d + 1) => ((star P j).z v).step (P.c.R - (i : ℕ))).map
    (symmetric_power_matrix ((star P j).g v) (d + 1))).1
  rw [hg, hz]
  induction t using OnePoint.rec
  · refine ⟨_, (mem_coordinate_product_iff _ _).2 fun r => ?_, rfl⟩
    have h1 : (slice (Equiv.swap (0 : Fin 3) 1) hd r).1 1 = r := by
      simpa using slice_first_coordinate (Equiv.swap (0 : Fin 3) 1) hd r
    have hc : arithmeticAction_1 M.W (induced_adjoint_matrix (projective_representative (K := K) p j 0) n) y ∈ (value_direct_sum_ge_log_card P n 0).1 :=
      Submodule.mem_inf.2 ⟨hy, (mem_coordinate_product_iff _ _).2 fun m => by simpa using ((mem_filtered_space_iff P).1 hy).1 m⟩
    simpa [h1] using adjoint_representative_action P hc (slice (Equiv.swap 0 1) hd r)
  · rename_i s
    obtain ⟨w, hw, hwy⟩ := ((mem_filtered_space_iff P).1 hy).2 j s
    rw [projective_representative_shift, induced_adjoint_matrix_mul, matrix_mul_action_eq_comp_apply] at hwy
    have hy' : arithmeticAction_1 M.W (induced_adjoint_matrix (finite_polynomial_system_estimate (algebraMap _ K s)) n) w = y := by
      simpa [adjoint_action_inv_cancel (projective_representative_apply j 0)] using congrArg (arithmeticAction_1 M.W (induced_adjoint_matrix (projective_representative (K := K) p j 0)⁻¹ n)) hwy
    have hB : !![algebraMap (ZMod p) K s, 1; 1, 0] * projective_point_matrix OnePoint.infty =
        !![-1, 0; 0, 1] * projective_point_matrix (exists_intermediate_field_with_indep_generators p (s : OnePoint (ZMod p))) := by
      ext i k; fin_cases i <;> fin_cases k <;> simp [projective_point_matrix, exists_intermediate_field_with_indep_generators, Algebra.algebraMap_eq_smul_one]
    rw [← hy', (swap_matrix_factorization _).symmetric_power_action_slice hd w, matrix_action_comp_1, ← symmetric_power_matrix_mul, hB, symmetric_power_matrix_mul, ← matrix_action_comp_1]
    refine ⟨_, weighted_solution_reflection_mem ((mem_coordinate_product_iff _ _).2 fun r => ?_), rfl⟩
    have h0 : (slice (1 : Equiv.Perm (Fin 3)) hd r).1 0 = r := by
      simpa using slice_first_coordinate (1 : Equiv.Perm (Fin 3)) hd r
    simpa [h0] using (mem_coordinate_product_iff _ _).1 hw (slice 1 hd r)

variable [Infinite K]
theorem projective_action_infinity (j : OnePoint (ZMod p)) (a : ℝ) :
    (P.H j).step a = ((star P j).model_at_level ((star P j).exists_common_coordinate_indexing a)).matrix_action_value (projective_point_matrix OnePoint.infty) P.c :=
  IsCompleteFiltration.step_eq_1 (FixedPairDecomposition.complete_filtration_matrix_action _ (by simp [det_projective_point_matrix]) _) a
theorem bounded_projective_filtration (j : OnePoint (ZMod p)) : is_bounded_integral_filtration (P.H j) ((p + 1) * P.c.R) := by
  have hR := projective_valuation_bound (K := K) (p := p) (projective_residue_function P.c.z P.z j) P.c.R
  have hinf : (projective_point_matrix (K := K) OnePoint.infty).det ≠ 0 := by simp [det_projective_point_matrix]
  generalize (p + 1) * P.c.R = N at hR ⊢
  refine ⟨fun a => by simp only [projective_action_infinity, Data_1.exists_common_coordinate_indexing, Int.ceil_intCast], ?_, ?_⟩ <;> rw [projective_action_infinity]
  · refine top_unique ?_
    calc ⊤ = (SaturatedSiegelFamilyData.const ⊤).matrix_action_value (projective_point_matrix OnePoint.infty) P.c := by rw [SaturatedSiegelFamilyData.constant_model_value_of_det_ne_zero hinf,
        CoreHypotheses.submodule_limit_top]
      _ ≤ _ := SaturatedSiegelFamilyData.matrix_action_value_le (c := P.c) (SaturatedSiegelFamilyData.le_iff_pointwise.2 fun e => le_top.trans_eq (Data_1.degree_map_eq_top _ ?_ e).symm)
    simp only [Data_1.exists_common_coordinate_indexing, hR, Int.ceil_neg, Int.floor_natCast]
    omega
  · refine bot_unique ?_
    calc _ ≤ (SaturatedSiegelFamilyData.const ⊥).matrix_action_value (projective_point_matrix OnePoint.infty) P.c := SaturatedSiegelFamilyData.matrix_action_value_le (c := P.c) (SaturatedSiegelFamilyData.le_iff_pointwise.2 fun e => ?_)
      _ = ⊥ := by rw [SaturatedSiegelFamilyData.constant_model_value_of_det_ne_zero hinf, CoreHypotheses.submodule_limit_bot]
    have h0 : (star P j).exists_common_coordinate_indexing (N + 1) = 0 := by
      simp [Data_1.exists_common_coordinate_indexing, hR]
    rw [h0]
    exact (Data_1.filtered_piece_zero_eq_bot _ e).trans_le bot_le
theorem adjoint_action_preserves_kernel {j : OnePoint (ZMod p)} {y : Mat_100 n → M.W} {m : Mat_100 n}
    (hy : arithmeticAction_1 M.W (induced_adjoint_matrix (projective_representative (K := K) p j 0) n) y ∈ (value_direct_sum_ge_log_card P n (m.1 1)).1) {π}
    (hπ : HomogeneousMetricData P.c (P.c.R - m.1 1) π) :
    (fun _ => π (y m)) ∈ ((P.H j).step (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ))).1 := by
  have hs : m.1 0 + m.1 1 + m.1 2 = n := by simpa [Fin.sum_univ_three] using eq_sum_coefficient_images m
  have hm : m.1 0 + m.1 1 ≤ n := by omega
  obtain ⟨r, hr⟩ := algebraic_interpolation_bound (Equiv.swap 0 1) hm (m := m) (by simp [Equiv.swap_apply_of_ne_of_ne]; omega)
  have hz : ∀ i', (slice (Equiv.swap (0 : Fin 3) 1) hm i').1 1 = i' := fun i' => by
    simpa using slice_first_coordinate (Equiv.swap (0 : Fin 3) 1) hm i'
  have hr1 : (r : ℕ) = m.1 1 := by rw [← hz r, hr]
  have hR := projective_valuation_bound (K := K) (p := p) (projective_residue_function P.c.z P.z j) P.c.R
  have hidx : (star P j).exists_common_coordinate_indexing (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ)) = m.1 0 + m.1 1 + 1 := by
    generalize (p + 1) * P.c.R = N at hR ⊢
    simp only [Data_1.exists_common_coordinate_indexing, hR, Int.ceil_sub_natCast, Int.ceil_natCast]
    omega
  have key := HomogeneousMetricData.constant_section_step_bound P.c (𝔟 := (star P j).model_at_level (m.1 0 + m.1 1 + 1))
    (by simp [det_projective_point_matrix]) (κ := y ∘ slice (Equiv.swap 0 1) hm) (i := r)
    (Data_1.degree_piece_le_of_le _ le_rfl (adjoint_action_preserves_subspace P (Submodule.mem_inf.1 hy).1 hm))
    (fun i' => by simpa [hz,
        hr1] using adjoint_representative_action P hy (slice (Equiv.swap 0 1) hm i')) (by rwa [hr1])
  rw [projective_action_infinity, hidx]
  simpa [hr] using key

end ProjectiveResidueMatrices
end Ari_102.PrimeLocalAnalysis
