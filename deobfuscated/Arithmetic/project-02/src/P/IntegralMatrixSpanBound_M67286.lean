import P.GaloisDimensionEq_M04669
import P.ExistsFiniteIterateRepresentatives_M08185
import P.FgAdjoinAndIsTranscendenceBasis_M40265

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open Module
open scoped Classical NNReal

theorem integral_matrix_span_bound : integral_matrix_height_bound := by
  intro cl scaled_det_eq_of_mem_span definable_of_prime_presentations rr co partial_derivative_relations rc L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n hn x hx
  obtain ⟨map_zeta_ratio_inv_action, -, -, -, -, mab_100⟩ := rc L Ω F t ht hg X b S M hM x hx
  have hE : ∀ (j : ℤ) y, Finsupp.single x j y ≠ 0 → M.sp y ∉ S.filtration_data_of_injective_cast := fun j y hy => by
    rwa [(Finsupp.single_apply_ne_zero.1 hy).1]
  have galois_valuation_estimate : ∀ (j : ℤ), ∀ q ∈ X.R n (Finsupp.single x j), (∀ i, M.complex_differentiable_iff_antilinear_zero X n i q ≤ 1) → ∀ i, _ := fun j q hq wed_100 =>
    mab_100 n q (wed_100 _) fun y hy _ => by simpa [Finsupp.single_eq_of_ne hy] using (mem_place_ring_iff cl).1 hq y
  have g2 : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry Ω F := by exact_mod_cast hg
  have affine_lie_morphism_of_torsion_fixed := fun (j : ℤ) (hj : 0 ≤ j) =>
    have h0 : ∀ i, 0 ≤ (M.push (Finsupp.single x j) i).finrank_adjoin_le_card_of_galois_labels := fun i => by
      rw [multiplicity_eq_fiber_sum, Finsupp.sum_single_index (by simp)]
      split_ifs <;> omega
    exists_finite_iterate_representatives cl scaled_det_eq_of_mem_span definable_of_prime_presentations rr ht hg hM n (Finsupp.single x j) {i | S.d i = 0} (hE j) (fun i hi => ⟨hi, (hB.1 i).2 hi, h0 i⟩)
      (fun β hβ h => ((hB.2 β hβ).1 h).ne')
      (fun i hi => add_pos_of_pos_of_nonneg (mul_pos (by omega) ((hB.1 i).1.lt_of_ne' hi)) (h0 i))
      (add_pos_of_pos_of_nonneg (mul_pos (by omega) (by omega)) (by simpa [CartierDivisor.finrank_adjoin_le_card_of_galois_labels] using hj))
  have top : ∀ j : ℕ, ∃ q ∈ X.R n (Finsupp.single x ((j : ℤ) + 1)), (∀ i, M.complex_differentiable_iff_antilinear_zero X n i q ≤ 1) ∧
      eval_two_relation_of_algebraic_coefficients X n (exists_common_valuation_denominator M x) x (polynomial_family_relation_of_det_bound j) q = 1 := fun j => by
    obtain ⟨d0, -⟩ := affine_lie_morphism_of_torsion_fixed j (by omega)
    obtain ⟨d1, on⟩ := affine_lie_morphism_of_torsion_fixed (j + 1) (by omega)
    simp only [CartierDivisor.finrank_adjoin_le_card_of_galois_labels, Finsupp.sum_single_index] at d0 d1
    have : Module.Finite L (S.FilteredRationalSection n (M.push (Finsupp.single x j))) := finite_of_finrank_pos (by
      have := mul_pos (show 0 < 2 * n - 1 by omega) (show (0 : ℤ) < prime_matrix_condition_of_siegel_geometry Ω F - 1 by omega)
      omega)
    obtain ⟨y, hy, hy'⟩ := SetLike.not_le_iff_exists.1 fun h : S.FilteredRationalSection n (M.push (Finsupp.single x ((j : ℤ) + 1))) ≤
        S.FilteredRationalSection n (M.push (Finsupp.single x j)) => by
      have := Submodule.finrank_mono h
      omega
    obtain ⟨q, hq, wed_100, rfl⟩ := on y hy
    have c1 := (galois_valuation_estimate _ q hq wed_100 (polynomial_family_relation_of_det_bound j)).eq_one_of_frame_mul_eq fun h0 => hy' (by
      obtain ⟨s1, s2⟩ := ((scaled_det_eq_of_mem_span.skel L S).2.2.2.2.2.1 n _ _ fun β hβ => push_eq_zero_of_avoids_marked M (hE _) hβ).1 hy
      refine Submodule.subset_span ⟨fun i => (mem_place_ring_iff cl).2 fun P => ?_, s2⟩
      have mul_vec_eq_zero_of_det_ne_zero := (mem_place_ring_iff cl).1 (s1 i) P
      rw [Finsupp.add_apply, push_single, single_divisor_apply _ ⟨i, P⟩] at mul_vec_eq_zero_of_det_ne_zero ⊢
      split_ifs at mul_vec_eq_zero_of_det_ne_zero ⊢ with e
      · have determinant_product_equations_of_fintype := (hM.par (M.sp x)).2.1
        rw [e] at determinant_product_equations_of_fintype h0 hx
        rw [Finsupp.smul_apply, (scaled_det_eq_of_mem_span.skel L S).2.1, if_neg hx, smul_zero, zero_add, local_order_iff_coeff_vanish _ co determinant_product_equations_of_fintype] at mul_vec_eq_zero_of_det_ne_zero ⊢
        intro l hl
        exact (lt_or_eq_of_le (show l ≤ polynomial_family_relation_of_det_bound j by rw [polynomial_family_relation_of_det_bound]; omega)).elim (mul_vec_eq_zero_of_det_ne_zero l) fun h => h ▸ h0
      · exact mul_vec_eq_zero_of_det_ne_zero)
    refine ⟨(eval_two_relation_of_algebraic_coefficients X n (exists_common_valuation_denominator M x) x (polynomial_family_relation_of_det_bound j) q)⁻¹ • q, Submodule.smul_mem _ _ hq, fun i => ?_, ?_⟩
    · simpa [coordinate_functional_smul hM, c1] using wed_100 i
    · rw [← galois_dimension_eq X co map_zeta_ratio_inv_action n _ (_ • q), map_smul, galois_dimension_eq, smul_eq_mul, inv_mul_cancel₀ fun h => by simp [h] at c1]
  have ex : ∀ j : ℕ, ∃ q, q ∈ X.R n (Finsupp.single x ((j : ℤ) + 1)) ∧ (∀ i, M.complex_differentiable_iff_antilinear_zero X n i q ≤ 1) ∧
      ∀ i, eval_two_relation_of_algebraic_coefficients X n (exists_common_valuation_denominator M x) x (polynomial_family_relation_of_det_bound i) q = if i = j then 1 else 0 := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    choose! e e1 e2 spe_100 using ih
    obtain ⟨q, hq, wed_100, h1⟩ := top j
    refine ⟨q - ∑ l ∈ Finset.range j, eval_two_relation_of_algebraic_coefficients X n (exists_common_valuation_denominator M x) x (polynomial_family_relation_of_det_bound l) q • e l, sub_mem hq (Submodule.sum_mem _
      fun l hl => Submodule.smul_mem _ _ (divisor_space_mono X cl n (Finsupp.single_le_single.2 ?_) (e1 l (by simpa using hl)))),
      fun i => (cusp_bounds_sub hM (wed_100 i) (cusp_bounds_sum hM _ fun l hl =>
        cusp_norm_smul hM (galois_valuation_estimate _ q hq wed_100 _) (e2 l (by simpa using hl) i)).1).1, fun i => ?_⟩
    · have := Finset.mem_range.1 hl
      omega
    · rw [← galois_dimension_eq X co map_zeta_ratio_inv_action, map_sub, map_sum, Finset.sum_congr rfl fun l hl => by
        rw [map_smul, galois_dimension_eq, spe_100 l (by simpa using hl)], galois_dimension_eq]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.ne]
      · simp [h1]
      · rw [if_neg h.not_gt, if_neg h.ne', sub_zero]
        exact (local_order_iff_coeff_vanish X co map_zeta_ratio_inv_action n _ q).1 ((mem_place_ring_iff cl).1 hq x) _ (by rw [Finsupp.single_eq_same, polynomial_family_relation_of_det_bound]; omega)
  choose e e1 e2 spe_100 using ex
  refine ⟨e, fun j => ⟨e1 j, spe_100 j⟩, e2, fun j => ⟨?_, fun i => (galois_valuation_estimate _ _ (e1 j) (e2 j) _).plane_interpolation_bound ?_⟩⟩
  · rw [← push_single]
    exact ((definable_of_prime_presentations L Ω F t ht hg X b S M hM).2.2.2.2 n _ (hE _)).1 _ (e1 j) (e2 j)
  · rw [spe_100]
    split_ifs <;> simp [SquareCornerBounds]

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
