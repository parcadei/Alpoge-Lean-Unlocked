import P.ExistsGluedResidueData_M63090

set_option autoImplicit false
open scoped InnerProductSpace

namespace SmoothHypersurfaces_1.centralizes_rational_vector

theorem specializes_to_endomorphism_polynomial : BoundedPolynomialPresentation := by
  intro S _ _ h h₁ P P' x x' A A' δ N β hβ
  have K := N.kahler
  have T := N.shift
  have ap : ∀ {X Y : Module.End ℂ S}, X * Y = 0 → ∀ u, X (Y u) = 0 := fun e u => LinearMap.congr_fun e u
  have cm : ∀ {X Y : Module.End ℂ S}, Commute X Y → ∀ u, X (Y u) = Y (X u) := fun e u => LinearMap.congr_fun e.eq u
  have ana_103 : ∀ {X Y : Module.End ℂ S}, X * Y + Y * X = 0 → ∀ u, Y (X u) = -X (Y u) := fun e u =>
    eq_neg_of_add_eq_zero_right (LinearMap.congr_fun e u)
  have c0 : ∀ {X Y : Module.End ℂ S}, X * X = 0 → Commute X (X * Y + Y * X) := fun {X Y} e => by
    change X * _ = _ * X
    rw [mul_add, add_mul, ← mul_assoc, e, mul_assoc Y, e, zero_mul, mul_zero, zero_add, add_zero, mul_assoc]
  have coordinate_field_const := h.comm P (K.etale_solution_det ▸ c0 K.mul_self_eq_zero_1)
  have h_loc_6147 := h.comm P' (K.etale_solution_det ▸ add_comm (P' * P) (P * P') ▸ c0 K.p_prime_sq_zero)
  have continuous_dbar_norm_sq_sum := h.comm h.D (c0 h.sq)
  have sp : ∀ u, h.H u + (h.D (h.D' (h.G u)) + h.D' (h.D (h.G u))) = u := fun u => LinearMap.congr_fun h.split u
  have lp : ∀ u, P (P' u) + P' (P u) = h.D (h.D' u) + h.D' (h.D u) := fun u => LinearMap.congr_fun K.etale_solution_det u
  have eval_germ_hom : ∀ u, P (h.H u) = 0 ∧ P' (h.H u) = 0 := fun u => by
    have e := congrArg (fun v => RCLike.re ⟪h.H u, v⟫_ℂ) (lp (h.H u))
    simp only [ap h.mul_eq_zero_1, ap h.mul_eq_zero_2, map_zero, add_zero, inner_zero_right, inner_add_right, ← K.split_lie_quotient (h.H u),
      ← K.split_lie_quotient.symm (h.H u), map_add, inner_self_eq_norm_sq] at e
    exact ⟨norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖P (h.H u)‖, sq_nonneg ‖P' (h.H u)‖])),
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖P (h.H u)‖, sq_nonneg ‖P' (h.H u)‖]))⟩
  have HP : ∀ u, h.H (P u) = 0 := fun u => (cm coordinate_field_const.1 u).symm.trans (eval_germ_hom u).1
  have eA : ∀ u, A u = P (x u) - x (P u) := fun u => LinearMap.congr_fun T.map_eq_sum_single u
  have evr_100 : h.D β = 0 := hβ ▸ ap h.mul_eq_zero_1 β
  have blm_100 : h.D' β = 0 := hβ ▸ ap h.mul_eq_zero_2 β
  have def_100 : P β = 0 := hβ ▸ (eval_germ_hom β).1
  have par_102 : P' β = 0 := hβ ▸ (eval_germ_hom β).2
  have st : ∀ u, P u = 0 → A (h.D u) = 0 → h.D (h.D' (h.G (A u))) = A u ∧ P (h.D' (h.G (A u))) = 0 := fun u p a => by
    have e : A u = P (x u) := by rw [eA, p, map_zero, sub_zero]
    have d : h.D (A u) = 0 := by
      rw [eA, ana_103 K.valuation_parameter_space, p, map_zero, neg_zero, map_zero, sub_zero, ← cm T.transform_bivariate, ana_103 K.valuation_parameter_space, neg_eq_zero, ← e] at a
      exact a
    have s := sp (A u)
    rw [cm continuous_dbar_norm_sq_sum.2, d, map_zero, map_zero, add_zero, (congrArg h.H e).trans (HP _), zero_add] at s
    refine ⟨s, ?_⟩
    rw [ana_103 K.d_prime_anticommutes_p, cm coordinate_field_const.2, e, ap K.mul_self_eq_zero_1, map_zero, map_zero, neg_zero]
  have t1 : ∀ k, h.term A (k + 1) β = -h.D' (h.G (A (h.term A k β))) := fun k => by
    rw [ConePolynomialSystem.term, pow_succ']
    rfl
  have exists_uniform_adjoint_residual_bound : ∀ k, P (h.term A k β) = 0 ∧ A (h.D (h.term A k β)) = 0 := fun k => by
    induction k with
    | zero => exact ⟨def_100, (congrArg A evr_100).trans (map_zero A)⟩
    | succ k ih =>
      obtain ⟨a, b⟩ := st _ ih.1 ih.2
      rw [t1, map_neg, map_neg, map_neg, a, b, ap T.a_sq_zero, neg_zero]
      exact ⟨rfl, rfl⟩
  have r1 : ∀ k, h.D (h.term A (k + 1) β) = -A (h.term A k β) := fun k => by rw [t1, map_neg, (st _ (exists_uniform_adjoint_residual_bound k).1 (exists_uniform_adjoint_residual_bound k).2).1]
  have r2 : ∀ k, h.D' (h.term A (k + 1) β) = 0 := fun k => by rw [t1, map_neg, ap h.sq', neg_zero]
  have add_le_mul_add_div : ∀ k, h.H (h.term A (k + 1) β) = 0 := fun k => by rw [t1, map_neg, ap h.mul_deriv_eq_zero, neg_zero]
  refine ⟨fun k => ⟨r1 k, ?_, add_le_mul_add_div k, ?_⟩, ?_⟩
  · cases k with
    | zero => exact blm_100
    | succ k => exact r2 k
  · induction k with
    | zero =>
      change valuation_nat_cast_eq_one_of_ne_zero h.D h.D' β ≤ _
      simp [valuation_nat_cast_eq_one_of_ne_zero, evr_100, blm_100]
    | succ k ih =>
      have g := h.field_tower_derivation_property_of_uniformity (h.term A (k + 1) β)
      have b := N.bound (h.term A k β)
      have m := mul_le_mul_of_nonneg_left ih N.nonneg
      rw [r1, r2, add_le_mul_add_div, sub_zero, norm_neg, norm_zero] at g
      rw [valuation_nat_cast_eq_one_of_ne_zero, r1, r2, norm_neg, norm_zero, pow_succ']
      linarith
  obtain ⟨y, hy⟩ : ∃ y, y = x β - h.H (x β) := ⟨_, rfl⟩
  have mixed_anticommutator_eq_scaled_delta : h.H y = 0 := by
    have := congrArg h.H (sp (x β))
    rw [map_add, map_add, ap h.HD, ap h.mul_deriv_eq_zero, add_zero, add_zero] at this
    rw [hy, map_sub, this, sub_self]
  have y2 : P' y = 0 := by rw [hy, map_sub, cm T.LocalScaleSystem, par_102, map_zero, (eval_germ_hom _).2, sub_zero]
  have h_le_4472 : A β = P y := by rw [hy, map_sub, eA, def_100, map_zero, (eval_germ_hom _).1]
  have distinguished_value_2 := sp y
  rw [mixed_anticommutator_eq_scaled_delta, zero_add, ← lp, cm h_loc_6147.2, y2, map_zero, map_zero, zero_add] at distinguished_value_2
  have s := (st β def_100 ((congrArg A evr_100).trans (map_zero A))).1
  have n : ⟪h.D' (h.G (A β)), h.D' (h.G (A β))⟫_ℂ = ⟪y, y⟫_ℂ := by
    rw [h.adj.symm, s, h_le_4472, ← cm coordinate_field_const.2, ← K.split_lie_quotient.symm, distinguished_value_2]
  have n' := congrArg RCLike.re n
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at n'
  have o := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) y (h.H (x β)) (by
    rw [← h.split_lie_quotient_2, mixed_anticommutator_eq_scaled_delta, inner_zero_left])
  rw [show y + h.H (x β) = x β by rw [hy, sub_add_cancel]] at o
  have t : h.term A 1 β = -h.D' (h.G (A β)) := t1 0
  rw [t, norm_neg, n']
  linarith

end SmoothHypersurfaces_1.centralizes_rational_vector
