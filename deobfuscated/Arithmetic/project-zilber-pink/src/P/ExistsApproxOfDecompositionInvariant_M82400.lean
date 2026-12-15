import P.SmoothMollifierCommutatorDerivBound_M20521

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding.AnalyticLinearMaps
open Matrix Complex BinaryPolynomial_1 finite_scale_index.L
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal complex_of_rooted_direction_system finite_type_of_open_fiber_point exi_130)
open Lie (exists_integral_commutator_expansion)

variable {D : IsHypersurfacePresentation} {g g' : ℕ} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {τ : WittCoordinateLift g} {i : upper_half_plane_relation g ℚ}

theorem valuation_parameter_of_square_neg_one {t : ℂ} (h : t * t = -1) : mem_and_fixed_by_compatible_automorphisms 2 t := fun q O σ p n v b => by
  have o : t ∈ O := (O.mem_or_inv_mem t).elim id fun o => by
    rw [inv_eq_of_mul_eq_one_right (b := -t) (by rw [mul_neg, h, neg_neg])] at o
    simpa using neg_mem o
  have e : σ t * σ t = t * t := by rw [← map_mul, h, map_neg, map_one]
  refine (mul_self_eq_mul_self_iff.1 e).resolve_right fun e => ?_
  have v2 := comap_valuation_lt_one_iff (O.valuation_le_one ⟨t, o⟩) (b t o (IsAlgebraic.of_pow two_pos (by rw [pow_two, h]; exact isAlgebraic_one.neg)))
  obtain ⟨k, rfl⟩ := p.odd_of_ne_two fun e => n (e ▸ dvd_rfl)
  have v3 := comap_valuation_lt_one_iff (O.valuation_le_one ⟨k, natCast_mem O k⟩) v2
  rw [← map_mul, ← map_mul] at v3
  have := O.valuation.map_sub_lt v v3
  rw [show ((2 * k + 1 : ℕ) : ℂ) - k * (t * (σ t - t)) = 1 by rw [e]; push_cast; linear_combination 2 * k * h, map_one] at this
  exact lt_irrefl _ this
theorem theta_level_comparison {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {v : ι → ℂ} {a : ℂ} (v0 : v ≠ 0) (e : A *ᵥ v = a • v) :
    a ∈ spectrum ℂ A := spectrum.mem_iff.2 fun u => v0 (eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 u).ne_zero (by
  rw [sub_mulVec, e, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_self]))
theorem exists_approx_of_decomposition_invariant (j : i * i = -1) (c : ∀ x ∈ U, i * ρ x = ρ x * i) : ∀ a ∈ local_transform_compatibility U ρ i,
    ∃ p ∈ Algebra.adjoin ℚ (ρ '' U), ∃ q ∈ Algebra.adjoin ℚ (ρ '' U), a = p + i * q := fun a m => by
  have k : ∀ p ∈ Algebra.adjoin ℚ (ρ '' U), p * i = i * p := fun p m =>
    commute_of_mem_adjoin m (by rintro _ ⟨x, a, rfl⟩; exact (c x a).symm)
  induction m using Algebra.adjoin_induction with
  | mem s m =>
    rcases m with rfl | m
    · exact ⟨0, zero_mem _, 1, one_mem _, by simp⟩
    · exact ⟨s, Algebra.subset_adjoin m, 0, zero_mem _, by simp⟩
  | algebraMap r => exact ⟨_, algebraMap_mem _ r, 0, zero_mem _, by simp⟩
  | add s t _ _ a b =>
    obtain ⟨p, a, q, a', rfl⟩ := a
    obtain ⟨p', b, q', b', rfl⟩ := b
    exact ⟨_, add_mem a b, _, add_mem a' b', by noncomm_ring⟩
  | mul s t _ _ a b =>
    obtain ⟨p, a, q, a', rfl⟩ := a
    obtain ⟨p', b, q', b', rfl⟩ := b
    exact ⟨_, sub_mem (mul_mem a b) (mul_mem a' b'), _, add_mem (mul_mem a b') (mul_mem a' b), by
      linear_combination (norm := noncomm_ring) k p a * q' + i * k q a' * q' + j * (q * q')⟩

theorem prime_matrix_of_differential_condition (al : period_lattice_shift_condition) : prime_matrix_congruence := fun D g => ⟨0, fun y U ρ τ i h r t a m z s => by
  obtain ⟨j, -, c⟩ := h.im
  obtain ⟨_, al⟩ := al D g
  obtain ⟨α, h_loc_8021, h_loc_8104, h_arg_8779, h_arg_7486⟩ := al y U ρ τ i h ρ τ (-i) h.re (by rw [neg_mul_neg, j]) fun x a => by rw [neg_mul, mul_neg, c x a]
  have le : Algebra.adjoin ℚ (ρ '' U) ≤ local_transform_compatibility U ρ i := Algebra.adjoin_mono (Set.subset_insert _ _)
  have iA : i ∈ local_transform_compatibility U ρ i := Algebra.subset_adjoin (.inl rfl)
  have f : ∀ p ∈ Algebra.adjoin ℚ (ρ '' U), α p = p := fun p m => by
    induction m using Algebra.adjoin_induction with
    | mem s m => obtain ⟨x, a, rfl⟩ := m; exact h_arg_8779 x a
    | algebraMap r => rw [Algebra.algebraMap_eq_smul_one, map_smul, h_loc_8021]
    | add s t _ _ a b => rw [map_add, a, b]
    | mul s t u v a b => rw [h_arg_7486 _ (le u) _ (le v), a, b]
  obtain ⟨p, p1, q, bracket_quadratic_form_le, rfl⟩ := exists_approx_of_decomposition_invariant j c a m.1
  have k : ∀ x ∈ U, p * ρ x = ρ x * p ∧ q * ρ x = ρ x * q := fun x a => by
    have xA : ρ x ∈ local_transform_compatibility U ρ i := Algebra.subset_adjoin (.inr ⟨x, a, rfl⟩)
    have e : ρ x * (p + i * q) = (p + i * q) * ρ x := m.2 _ xA
    have e' := congrArg α e
    rw [h_arg_7486 _ xA _ m.1, h_arg_7486 _ m.1 _ xA, map_add, h_arg_7486 _ iA _ (le bracket_quadratic_form_le), f p p1, f q bracket_quadratic_form_le, h_loc_8104, h_arg_8779 x a] at e'
    have e1 : p * ρ x = ρ x * p := smul_right_injective _ (two_ne_zero (α := ℚ)) (by
      simp only [two_smul]; linear_combination (norm := noncomm_ring) -e - e')
    exact ⟨e1, by linear_combination (norm := noncomm_ring) i * e + i * e1 + i * c x a * q + j * (q * ρ x) - j * (ρ x * q)⟩
  have ce : ∀ w ∈ local_transform_compatibility U ρ i, (∀ x ∈ U, w * ρ x = ρ x * w) → w ∈ ind_102 (local_transform_compatibility U ρ i) := fun w n e => ⟨n, fun b o => commute_of_mem_adjoin o (by
    rintro _ (rfl | ⟨x, a, rfl⟩)
    exacts [(commute_of_mem_adjoin n (mem_radius_of_period_isogeny h)).symm, (e x a).symm])⟩
  obtain ⟨v, v0, v1, v2⟩ := continuous_at_eval_of_continuous_coeff (Z := skew_adjoint_of_hermitian_contraction ℂ '' ind_102 (local_transform_compatibility U ρ i)) (by
    rintro _ ⟨A, a, rfl⟩ _ ⟨B, b, rfl⟩
    rw [← map_mul, ← map_mul, b.2 A a.1]) ⟨_, m, rfl⟩ s
  obtain ⟨a, e1⟩ := v2 _ ⟨p, ce p (le p1) fun x a => (k x a).1, rfl⟩
  obtain ⟨b, e2⟩ := v2 _ ⟨q, ce q (le bracket_quadratic_form_le) fun x a => (k x a).2, rfl⟩
  obtain ⟨w, spe_100⟩ := v2 _ ⟨i, ce i iA c, rfl⟩
  have tez_100 : w * w = -1 := smul_left_injective ℂ v0 (by
    show (w * w) • v = (-1 : ℂ) • v
    rw [mul_smul, ← spe_100, ← mulVec_smul, ← spe_100, mulVec_mulVec, ← map_mul, j, map_neg, map_one, neg_mulVec, one_mulVec, neg_one_smul])
  have map_zeta_ratio_inv_action : z = a + b * w := smul_left_injective ℂ v0 (by
    show z • v = (a + b * w) • v
    rw [← v1, map_add, map_mul, add_mulVec, ← mulVec_mulVec, e1, e2, mulVec_smul, spe_100, add_smul, mul_smul])
  intro l O σ l1 exists_square_decomposition_of_quartic exi_119 exists_affine_fourth_power_repr
  have n : ¬l ∣ r := fun o => exists_square_decomposition_of_quartic (o.mul_left 2)
  rw [map_zeta_ratio_inv_action, map_add, map_mul, t.2 p p1 (fun x a => (k x a).1) a (theta_level_comparison v0 e1) l O σ l1 n exi_119 exists_affine_fourth_power_repr,
    t.2 q bracket_quadratic_form_le (fun x a => (k x a).2) b (theta_level_comparison v0 e2) l O σ l1 n exi_119 exists_affine_fourth_power_repr, valuation_parameter_of_square_neg_one tez_100 l O σ l1 (fun o => exists_square_decomposition_of_quartic (o.mul_right r)) exi_119 exists_affine_fourth_power_repr]⟩

end finite_scale_index.ClosedProjectiveEmbedding.AnalyticLinearMaps
