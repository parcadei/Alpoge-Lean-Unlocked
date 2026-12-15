import P.NumberFieldCoordinateConditions_M62711
import P.ExistsSubstHomPreservingConstant_M31384
set_option autoImplicit false

open CanonicalHeights_1 Matrix in
theorem CanonicalHeights_1.P.parabolic_conjugation_integrality (canonical_height_bound : CanonicalHeights_1.uniform_height_difference_bound) (hk : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility) (eta_100 : CanonicalHeights_1.number_field_absolute_value_bound_1) (number_field_evaluation_estimate : CanonicalHeights_1.eval_zero_set_volume_zero) (height_data_reindex : CanonicalHeights_1.valuation_conditions_comap_iff) : CanonicalHeights_1.exists_adjoint_weight_projector := by
  intro ι T D _ _ _ k R β x ξ τ m L G e
  let ε : (Fin (2 + 2) → ι) ≃ (Fin 2 → ι) × (Fin 2 → ι) := (Fin.appendEquiv 2 2).symm
  let F : Matrix (ι × ι) (Fin 4 → ι) Q := fun q w => L q (ε w)
  have hF : ∀ y, F *ᵥ compare_compatible_matrix_images 4 y = exists_computable_theta_level L y y := fun y => funext fun q =>
    Fintype.sum_equiv ε _ _ fun w => congrArg (L q (ε w) * ·) (Fin.prod_univ_add (a := 2) (b := 2) fun s => y (w s))
  have valuation_det_le_of_span := e.mem_of_coordinate_extension
  have le := m.le.1
  obtain ⟨Δ, h_ne_zero_33, h_loc_9948, h⟩ := number_field_evaluation_estimate ι _ _ R 4 β F G (by omega) fun y g f => by_contra fun n => by
    obtain ⟨a, c, c0, rfl⟩ := (e.cut y n).1 g
    obtain ⟨c', c1, q⟩ := valuation_det_le_of_span.add a a
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (valuation_det_le_of_span.ne (a + a))
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (valuation_det_le_of_span.ne (a - a))
    have z : c ^ 2 * c ^ 2 * exists_computable_theta_level L (x a) (x a) (i, j) = 0 := (FilteredValuationUnit.normalized_eval_smul_smul (L (i, j)) c c (x a) (x a)).symm.trans (congrFun ((hF _).symm.trans f) (i, j))
    rw [q] at z
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 c0)) (mul_ne_zero c1 (mul_ne_zero hi hj)) z
  have sub : ∀ o, ∃ o', co F G o = co L G o' := by
    rintro (_ | q | q)
    exacts [⟨none, rfl⟩, ⟨some (.inl (q.1, ε q.2)), rfl⟩, ⟨some (.inr q), rfl⟩]
  have inc : GeneratedFunctionAlgebra k (Sum.elim (fun p : _ × _ => L p.1 p.2) fun p : _ × _ => G p.1 p.2) := by
    rintro (q | q)
    exacts [e.generated_algebra_1 _ _, e.generated_algebra _ _]
  have integrable_fderiv_smul : Δ ∈ k := h_loc_9948 k fun o => by
    obtain ⟨_ | o', q⟩ := sub o
    exacts [q ▸ k.one_mem, q ▸ inc o']
  obtain ⟨C, hC⟩ : ∃ C, exists_ring_maps_with_nilpotent_images 2 R = C := ⟨_, rfl⟩
  have c1 := canonical_height_bound.2.1 2 R
  have c2 := canonical_height_bound.2.2.1 2 R _ le_rfl
  rw [hC] at h c1 c2
  have curve_point_vanishing_of_fiber_hypotheses : C + 1 ≤ exists_ring_maps_with_nilpotent_images 3 R := by
    have p : 0 < C := by omega
    refine le_trans ?_ (((Nat.pow_le_pow_right p ((show 2 ≤ C by omega).trans (Nat.le_self_pow (pow_pos p _).ne' C))).trans (Nat.self_le_factorial _)).trans c2)
    nlinarith
  have h1 := eta_100 _ _ _ (tendsto_of_flat_valuation_transfer fun _ : Unit => Δ⁻¹) (co F G) (compare_compatible_matrix_images 0 (x 0)) Δ 1 C C h_ne_zero_33 (fun z => one_ne_zero (congrFun z none)) (fun z => one_ne_zero (congrFun z default)) (by omega) fun v => by
    have n1 : 1 ≤ sum_sq_norm_inner_matrix_mul_vec_eq v (co F G) := v.map_one.ge.trans (Finite.le_ciSup (fun o => v (co F G o)) none)
    have tez_100 : 1 ≤ wt v C := by
      unfold wt
      split_ifs
      exacts [le_rfl, Nat.one_le_cast.2 (by omega)]
    have map_zeta_ratio_inv_action : sum_sq_norm_inner_matrix_mul_vec_eq v (compare_compatible_matrix_images 0 (x 0)) = 1 := ciSup_unique.trans v.map_one
    rw [map_zeta_ratio_inv_action, mul_one, pow_one, ← le_inv_mul_iff₀ (v.pos h_ne_zero_33)]
    refine ciSup_le ?_
    rintro (_ | _)
    · exact (le_inv_mul_iff₀ (v.pos h_ne_zero_33)).2 (((v.map_mul Δ 1).symm.trans (congrArg v (mul_one Δ))).trans_le (h v).1)
    · exact (map_inv₀ v Δ).trans_le (le_mul_of_one_le_right (inv_nonneg.2 (v.nonneg Δ)) (one_le_mul_of_one_le_of_one_le tez_100 (one_le_pow₀ n1)))
  have h2 := (hk _ _ (co L G) (co F G)).2.2.2.2.2.1 fun o => .inr ((sub o).imp fun o' q => ⟨1, IsOfFinOrder.one, q.trans (one_mul _).symm⟩)
  have h3 := (hk _ _ (Sum.elim (fun p : _ × _ => L p.1 p.2) fun p : _ × _ => G p.1 p.2) fun _ : Unit => Δ⁻¹).2.2.2.2.2.2.1
  have h4 := (hk _ _ (co L G) (co L G)).1
  rw [(hk _ _ (x 0) (x 0)).2.2.2.2.1 0] at h1
  obtain ⟨N, is_compatible_lie_extension, hN, g⟩ := height_data_reindex _ k (Sum.elim (Sum.elim (fun p : _ × _ => L p.1 p.2) fun p : _ × _ => G p.1 p.2) fun _ : Unit => Δ⁻¹) m.fd (by
    rintro (q | q)
    exacts [inc q, k.inv_mem integrable_fderiv_smul])
  refine ⟨N, is_compatible_lie_extension, hN.trans ?_, fun v nonarchimedean_sum_le_one_mul v1 => ⟨fun i j => g v nonarchimedean_sum_le_one_mul v1 (.inl (.inl (i, j))), fun a => ?_⟩⟩
  · have a1 : ((C + 1 : ℕ) : ℝ) * (ht (co L G) + 1) ≤ exists_ring_maps_with_nilpotent_images 3 R * (ht (co L G) + 1) := mul_le_mul_of_nonneg_right (Nat.cast_le.2 curve_point_vanishing_of_fiber_hypotheses) (by linarith)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h3.trans (le_trans ?_ a1)) (Nat.cast_nonneg _)
    have a2 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) C)
    have a3 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) C)
    show ht (co L G) + _ ≤ _
    push_cast at h1 ⊢
    linarith
  have n0 : ∀ {κ : Type} (y : κ → Q), 0 ≤ sum_sq_norm_inner_matrix_mul_vec_eq v y := fun y => Real.iSup_nonneg fun i => v.nonneg _
  have n1 : sum_sq_norm_inner_matrix_mul_vec_eq v (co F G) ≤ 1 := ciSup_le fun o => by
    obtain ⟨_ | o', q⟩ := sub o
    exacts [q ▸ v.map_one.le, q ▸ g v nonarchimedean_sum_le_one_mul v1 (.inl o')]
  have d1 : 1 ≤ v Δ := (inv_le_one₀ (v.pos h_ne_zero_33)).1 ((map_inv₀ v Δ).ge.trans (g v nonarchimedean_sum_le_one_mul v1 (.inr ())))
  have b := (h v).2 (x a) (valuation_det_le_of_span.ne a) ((e.cut _ (valuation_det_le_of_span.ne a)).2 ⟨a, 1, one_ne_zero, (one_smul _ _).symm⟩)
  rw [hF, wt, if_pos nonarchimedean_sum_le_one_mul, one_mul] at b
  exact ((le_mul_of_one_le_left (pow_nonneg (n0 _) 4) d1).trans b).trans (mul_le_of_le_one_left (n0 _) (pow_le_one₀ (n0 _) n1))
