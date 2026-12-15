import P.NotCountableImageBall_M88619

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.MatrixAction
open Matrix L
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition pairing_condition_of_abs_det_le)
open W (aeval_eq_zero_iff_of_prime_relation valuative_differential_condition)
variable {D : IsHypersurfacePresentation} {M N : ℕ}
section
variable {δ w : growth_subalgebra D.n} (g : LocalSubgroupData D M δ w) {q q' : growth_subalgebra D.n}
theorem chart_subgroup_le (l : IntegralFieldRealization) : CompactChartedSpace D M l ≤ g.K' l := by rw [CompactChartedSpace, factorial_bound_congr g.pos.2.1]; exact (g.lo l).norm_kronecker_eq_mul.2.2.1
theorem normalized_inverse_at_place (l : IntegralFieldRealization) : has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) ‖(M : ℚ_[l])‖⁻¹ (g.t l) := by rw [factorial_bound_congr g.pos.2.1, inv_inv]; exact (g.lo l).norm_kronecker_eq_mul.2.2.2.2
theorem rational_image_mem_local_group : q ∈ g.Γ.map exists_factorial_unit_threshold_of_std ↔ q ∈ Q D ∧ ∀ l : IntegralFieldRealization, admissible_polynomial_family_estimate l q ∈ g.K' l := by
  refine ⟨?_, fun ⟨a, b⟩ => ?_⟩
  · rintro ⟨γ, h, rfl⟩
    exact ⟨((mem_congruence_image_iff three_pos dvd_rfl).1 ⟨γ, h.1, rfl⟩).1, Subgroup.mem_iInf.1 h.2⟩
  · obtain ⟨γ, h, rfl⟩ := (mem_congruence_image_iff three_pos dvd_rfl).2 ⟨a, fun l => (g.lo l).norm_kronecker_eq_mul.1 (b l)⟩
    exact ⟨γ, ⟨h, Subgroup.mem_iInf.2 b⟩, rfl⟩
theorem field_tower_polynomial_criterion : indexed_polynomial_row.Sig_100 D g.Γ M := ⟨g.pos.2.1, g.pos.2.2.1, fun γ h => by
  obtain ⟨a, b⟩ := (mem_congruence_image_iff g.pos.2.1 g.pos.2.2.1).1 ⟨γ, h, rfl⟩
  exact ⟨Subgroup.closure_mono (fun _ h => by exact ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 g.pos.2.2.1).trans (h.2 i j)⟩) h,
    Subgroup.mem_iInf.2 fun l => chart_subgroup_le g l (b l)⟩, inf_le_left⟩
theorem ideal_point_of_mem_adjoint_orbit (h : q ∈ g.Adj_101) : polynomial_ideal_point_set_condition M q.1 := (ideal_point_iff_norm_bounds g.pos.2.1).1 fun l => by
  obtain ⟨k, a, b⟩ := h.2 l
  simpa [mul_assoc] using normalized_inverse_data_mul_2 (normalized_inverse_data_mul_2 (normalized_inverse_of_mem ((g.lo l).norm_kronecker_eq_mul.2.1 a)) (normalized_inverse_at_place g l) one_pos.le (by positivity)) (normalized_inverse_of_mem ((g.lo l).norm_kronecker_eq_mul.1 b))
    (by positivity) one_pos.le
end
def exists_multiple_of_eigenvalue_mem (M N : ℕ) (q : growth_subalgebra D.n) : transform_compatible D.n (ZMod N) := fun i j => ((M * q.1 i j : ℚ).num : ZMod N)
theorem transport_mem_compact_chart {q q' : growth_subalgebra D.n} (a : q ∈ Q D) (a' : q' ∈ Q D) (b : polynomial_ideal_point_set_condition M q.1) (b' : polynomial_ideal_point_set_condition M q'.1) {N' : ℕ} (d : N * M ^ 2 ∣ N')
    (e : exists_multiple_of_eigenvalue_mem M N' q' = exists_multiple_of_eigenvalue_mem M N' q) (l : IntegralFieldRealization) : admissible_polynomial_family_estimate l (q'⁻¹ * q) ∈ CompactChartedSpace D N l := by
  have t : ∀ {q q' : growth_subalgebra D.n}, polynomial_ideal_point_set_condition M q.1 → polynomial_ideal_point_set_condition M q'.1 → exists_multiple_of_eigenvalue_mem M N' q' = exists_multiple_of_eigenvalue_mem M N' q →
      SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) ‖(N : ℚ_[l])‖ ((admissible_polynomial_family_estimate l (q'⁻¹ * q)).1 - 1) := fun {q q'} b b' e => by
    have o := coordinate_bound_pos_and_attained (p := l) b.1
    have := ((ideal_point_iff_norm_bounds b.1).2 b' l).2.mul (s := ‖(N : ℚ_[l])‖ * ‖(M : ℚ_[l])‖) (B := (admissible_polynomial_family_estimate l q).1 - (admissible_polynomial_family_estimate l q').1) (fun i j => ?_)
      (by positivity) (by positivity)
    · rw [mul_sub, Units.inv_mul] at this
      rw [map_mul, map_inv]
      exact separating_level_coordinates_mono_1 this (le_of_eq (by field_simp))
    obtain ⟨-, -, A, -, p, -⟩ := b
    obtain ⟨-, -, A', -, p', -⟩ := b'
    replace p : (A i j : ℚ) = M * q.1 i j := congrFun₂ p i j
    replace p' : (A' i j : ℚ) = M * q'.1 i j := congrFun₂ p' i j
    have e := congrFun₂ e i j
    rw [exists_multiple_of_eigenvalue_mem, exists_multiple_of_eigenvalue_mem, ← p, ← p', Rat.num_intCast, Rat.num_intCast, ZMod.intCast_eq_intCast_iff_dvd_sub] at e
    obtain ⟨c, e⟩ := (Int.natCast_dvd_natCast.2 d).trans e
    have : (M : ℚ_[l]) * ((q.1 i j : ℚ_[l]) - q'.1 i j) = M * (N * M * c) := by
      have : (M : ℚ) * (q.1 i j - q'.1 i j) = M * (N * M * c) := by rw [mul_sub, ← p, ← p', ← Int.cast_sub, e]; push_cast; ring
      exact_mod_cast this
    change ‖(q.1 i j : ℚ_[l]) - q'.1 i j‖ ≤ _
    rw [mul_left_cancel₀ (norm_pos_iff.1 o) this, norm_mul, norm_mul]
    exact mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one _)
  refine mem_bounded_family_of_inverse_bound (norm_nonneg _) (factorial_exp_bound_le_log_sum _) (padic_image_mem_group (mul_mem (inv_mem a') a) l) (t b b' e) ?_
  rw [← map_inv, _root_.mul_inv_rev, inv_inv]
  exact unit_bound_of_sub_one (t b' b e.symm) (factorial_exp_bound_le_log_sum _)
theorem card_matrix_zmod [NeZero N] : Fintype.card (transform_compatible D.n (ZMod N)) = N ^ D.n ^ 2 :=
  (Fintype.card_congr of.symm).trans (by simp [← pow_mul, sq])
theorem exists_theta_addition_numerator {α β : Type} [Fintype β] (S : Set α) (f : α → β) : ∃ R : Finset α, ↑R ⊆ S ∧ R.card ≤ Fintype.card β ∧
    ∀ a ∈ S, ∃ b ∈ R, f b = f a := by
  classical
  obtain ⟨R, a, b, c⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := f) S (f '' S).toFinset (by simp [Set.SurjOn])
  exact ⟨R, a, Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) b, fun x m =>
    Finset.mem_image.1 (c ▸ Set.mem_toFinset.2 ⟨x, m, rfl⟩)⟩
theorem matrix_specialization_of_nonzero_coord (level_presentation_criterion : polynomial_coefficient_condition_5) : scale_step_realization := fun D M δ w g => by
  classical
  have m := g.pos.2.1
  have : NeZero (M ^ 3) := ⟨by positivity⟩
  have ce : ∀ q ∈ g.Adj_101, ∀ q' ∈ g.Adj_101, exists_multiple_of_eigenvalue_mem M (M ^ 3) q' = exists_multiple_of_eigenvalue_mem M (M ^ 3) q → ∀ l : IntegralFieldRealization, admissible_polynomial_family_estimate l (q'⁻¹ * q) ∈ g.K' l := fun q a q' a' e l =>
    chart_subgroup_le g l (transport_mem_compact_chart a.1 a'.1 (ideal_point_of_mem_adjoint_orbit g a) (ideal_point_of_mem_adjoint_orbit g a') (dvd_of_eq (by ring)) e l)
  obtain ⟨R, r1, r2, add_le_mul_add_div⟩ := exists_theta_addition_numerator g.Adj_101 (exists_multiple_of_eigenvalue_mem M (M ^ 3))
  obtain ⟨q₀, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := g.q0
  choose 𝒮 s1 s2 using fun l => (g.lo l).sp
  have ex : ∀ k : ∀ l : g.T, 𝒮 l, ∃ q ∈ g.Adj_101, ∀ l : g.T, ((k l).1 * g.t l)⁻¹ * admissible_polynomial_family_estimate l.1 q ∈ g.K' l := fun k => by
    choose u u1 mem_subfield_of_algebraic_sequence using fun l : g.T => (s2 l _ (k l).2).2.1
    obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := level_presentation_criterion D g.pos.1 g.T (fun l => if h : l ∈ g.T then (u ⟨l, h⟩)⁻¹ else 1) (M * M ^ 2) (by positivity)
      (fun l h => by rw [dite_eq_left h]; exact inv_mem (u1 ⟨l, h⟩)) fun l h => dite_eq_right h
    have t := fun l => mul_mem (chart_subgroup_le g l (conjugate_mem_compact_chart m (g.lo l).norm_kronecker_eq_mul.2.2.2.1 (normalized_inverse_at_place g l) (definable_formula_exists_arrays l))) (determinant_product_equations_of_fintype l)
    have t' : ∀ l : g.T, ((k l).1 * g.t l)⁻¹ * admissible_polynomial_family_estimate l.1 (q * q₀) ∈ g.K' l := fun l => by
      convert mul_mem (inv_mem (mem_subfield_of_algebraic_sequence l)) (t l) using 1
      rw [dite_eq_left l.2, map_mul]; group
    refine ⟨_, ⟨mul_mem bracket_quadratic_form_le map_zeta_ratio_inv_action, fun l => ?_⟩, t'⟩
    by_cases h : l ∈ g.T
    · exact ⟨_, (s2 l _ (k ⟨l, h⟩).2).1, t' ⟨l, h⟩⟩
    · refine ⟨1, one_mem _, ?_⟩
      convert t l using 1
      rw [dite_eq_right h, map_mul]; group
  choose f f1 f2 using ex
  have sp : ∀ k k', (∀ l ∈ g.T, ∃ d ∈ G D.L ℚ_[l], d.1 * g.e l = g.e l ∧ (admissible_polynomial_family_estimate l (f k'))⁻¹ * d * admissible_polynomial_family_estimate l (f k) ∈ prime_level_subgroup_1 D.L l) → k = k' :=
    fun k k' h => funext fun l => Subtype.ext <| by
      obtain ⟨d, a, b, c⟩ := h l l.2
      refine (s2 l _ (k l).2).2.2 _ (k' l).2 d a b ?_
      convert mul_mem (mul_mem ((g.lo l).norm_kronecker_eq_mul.1 (f2 k' l)) c) (inv_mem ((g.lo l).norm_kronecker_eq_mul.1 (f2 k l))) using 1
      group
  have weighted_polynomial_degree : Function.Injective (exists_multiple_of_eigenvalue_mem M (M ^ 3) ∘ f) := fun k k' e => sp k k' fun l _ => ⟨1, one_mem _, one_mul _, by
    rw [mul_one, ← map_inv, ← map_mul]; exact (g.lo l).norm_kronecker_eq_mul.1 (ce _ (f1 k) _ (f1 k') e.symm l)⟩
  have exists_subst_hom_preserving_constant : ↑(Finset.univ.image f) ⊆ g.Adj_101 := fun q a => by obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 a; exact f1 k
  refine ⟨field_tower_polynomial_criterion g, fun _ => ideal_point_of_mem_adjoint_orbit g, R ∪ Finset.univ.image f, _, Finset.subset_union_right, ?_, ?_, fun q a => ?_, ⟨exists_subst_hom_preserving_constant, ?_⟩, ?_⟩
  · rw [Finset.coe_union]; exact Set.union_subset r1 exists_subst_hom_preserving_constant
  · rw [two_mul, pow_mul, ← card_matrix_zmod]
    exact (Finset.card_union_le _ _).trans (add_le_add r2 (Finset.card_image_le.trans (Fintype.card_le_of_injective _ weighted_polynomial_degree)))
  · obtain ⟨q', b, e⟩ := add_le_mul_add_div q a
    exact ⟨q', Finset.mem_union_left _ b, (rational_image_mem_local_group g).2 ⟨mul_mem (inv_mem (r1 b).1) a.1, ce q a q' (r1 b) e⟩⟩
  · simp only [Finset.forall_mem_image]
    exact fun k _ k' _ h => congrArg f (sp k k' h)
  · rw [Finset.card_image_of_injective _ weighted_polynomial_degree.of_comp, Finset.card_univ, Fintype.card_pi, ← g.T.prod_coe_sort]
    exact Finset.prod_congr rfl fun l _ => (Fintype.card_coe _).trans (s1 l)
end finite_scale_index.finitary_prime_condition.MatrixAction
