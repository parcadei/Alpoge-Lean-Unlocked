import P.ExistsIntertwiningCongruenceElement_M33388
import P.BoundedLatticePairs_M92253

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.admissible_weight
open finite_scale_index.fib_100 hiding k
open Matrix finite_scale_index.L finite_scale_index.fib_100.int_102 finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization
variable {T : CompatibleLevelOperators} {a : Fin (T.n + 1) → T.R} {J : T.R}

def local_section_transform (a : Fin (T.n + 1) → T.R) (J : T.R) : Prop := (∀ b, T.ideal_tuple_condition 1 (a b)) ∧ ∀ t : Fin T.n → T.F,
  (∀ b, T.φ (t b) = T.ι (a b.succ) / T.ι (a 0)) → T.ι J = T.ι (a 0) ^ (T.k * (T.n + 1)) * T.compact_chart_density_gluing t
theorem local_section_transform.map (h : local_section_transform a J) {σ Φ} (s : T.compatible_automorphisms σ Φ) : local_section_transform (fun b => Φ (a b)) (Φ J) := ⟨fun b => s.2.1 _ _ (h.1 b), fun t' e => by
  choose t ht using fun b : Fin T.n => tangent_minor_cross_identity (h.1 b.succ) (h.1 0)
  rw [← ext_apply_inclusion, h.2 t ht, map_mul, map_pow, ext_apply_inclusion, s.2.2 t t' fun b => by rw [e, ht, map_div₀, ext_apply_inclusion, ext_apply_inclusion]]⟩
theorem local_section_transform.eq (h : local_section_transform a J) {a' J'} (h' : local_section_transform a' J') (n : a 0 ≠ 0) (n' : a' 0 ≠ 0) (e : ∀ b, a b * a' 0 = a' b * a 0) :
    J' * a 0 ^ (T.k * (T.n + 1)) = J * a' 0 ^ (T.k * (T.n + 1)) := local_inclusion_injective (by
  choose t ht using fun b : Fin T.n => tangent_minor_cross_identity (h.1 b.succ) (h.1 0)
  rw [map_mul, map_mul, h.2 t ht, h'.2 t fun b => by
    rw [ht, div_eq_div_iff ((map_ne_zero_iff _ local_inclusion_injective).2 n) ((map_ne_zero_iff _ local_inclusion_injective).2 n'), ← map_mul, ← map_mul, e], map_pow, map_pow]
  ring)
theorem local_section_transform.coefficient_bound_of_algebraic_independence (h : local_section_transform a J) : T.ideal_tuple_condition (T.k * (T.n + 1) + 1) J := by
  choose t ht using fun b : Fin T.n => tangent_minor_cross_identity (h.1 b.succ) (h.1 0)
  have q := h.2 t ht
  obtain ⟨j, f, g, u, v, e⟩ := (T.mem_range_iff_exists_quotient _).1 ⟨T.h * (of fun a b => T.d a (t b)).det ^ T.k, rfl⟩
  rw [compact_chart_density_gluing, e] at q
  by_cases c : g = 0
  · rw [local_inclusion_injective (q.trans (by simp [c] : _ = T.ι 0))]; exact fun _ _ => by simp
  have d := total_degree_mul_le_of_add_le (total_degree_mul_le_of_add_le (total_degree_pow_le_of_mul_le (h.1 0) (T.k * (T.n + 1))) T.denominator_ne_zero_and_spec.2) u
  rw [one_mul, ← local_inclusion_injective (show T.ι (J * g) = T.ι (a 0 ^ _ * T.ν * f) by
    rw [map_mul, q, map_mul, map_mul, map_pow, mul_assoc, mul_assoc, div_mul_cancel₀ _ ((map_ne_zero_iff _ local_inclusion_injective).2 c), mul_assoc])] at d
  have := weight_eq_monomial d
  rw [map_mul, weight_eq_monomial v, ← Polynomial.monomial_mul_monomial, mul_left_inj' (by simpa using c)] at this
  simpa [this] using recursive_coeff_mem_1 J (T.k * (T.n + 1) + 1)

theorem independent_solution_set_condition (fn : galois_level_hom_compatibility) : ValuationLinearAlgebra.valuation_one_subgroup_domain_condition := by
  rintro D C M T o m p t is σ y y' u Ψ g g' k - ⟨matrix_transform_bound_mono_1, finite_of_separating_valuations, mk⟩ li
  obtain ⟨d, h⟩ := (o.inj.2 _).1 ⟨g, rfl⟩
  obtain ⟨d', h'⟩ := (o.inj.2 _).1 ⟨g', rfl⟩
  obtain ⟨u', w, -⟩ := (local_matrix_mul_vec_mem D (graded_matrix_ring C) σ _ _ u k).1
  have p2 := Nat.mul_pos p p
  have lv : ∀ g, ∀ γ ∈ D.norm_kronecker_eq_mul M, o.mat g = pairing_condition_of_abs_det_le γ.1 → g ∈ m.Γ := fun g γ a e => (is.norm_kronecker_eq_mul g).2 ⟨γ, a, by rw [e, one_mul, mul_one]⟩
  have key : ∀ y, ∃ s : ℂ, s ≠ 0 ∧ ∀ j, ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ, T.ideal_tuple_condition j f → Ψ f = f → T.ev y (T.ρ g' (Ψ (T.ρ g⁻¹ f))) = s ^ j * T.ev y f := fun y => by
    obtain ⟨_, v, n, e⟩ := exists_conjugate_orbit_preimage local_matrix_mul_vec_mem (T := graded_matrix_ring C) k (Nat.mul_pos p2 (pow_pos h.1 2)) ((t.mul_right _).mul_right _) _
      (o.im.1.le ⟨g'⁻¹ • y, rfl⟩)
    obtain ⟨x, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n).1
    obtain ⟨_, v', n', e'⟩ := (graded_matrix_ring C).tot _ σ _ _ u p2 (t.mul_right _) k _ (h.2.1.2 _ (C.wf _ _ _ _ n).1)
    obtain ⟨r, q, -, c⟩ := aeval_preserves_congruence fn h h' p2 (t.mul_right _) w.c w.symm.c w.i ((scaled_compatibility_iff_intertwines w.c w.c).1 li) n n' e
      (conjugate_period_lattice_trans (conjugate_period_lattice_mul e' conjugate_period_lattice_refl) (w.inv _ p2).2)
    rw [← o.eqv, ← o.eqv, smul_inv_smul] at q
    obtain ⟨s₂, q₂⟩ := mk M m.Γ p lv _ _ r q (conjugate_period_lattice_trans c e')
    obtain ⟨s₁, q₁⟩ := mk (M * d ^ 2) (m.Γ.comap (MulAut.conj g).toMonoidHom) (Nat.mul_pos p (pow_pos h.1 2)) (fun a γ b z =>
      let ⟨γ', b', z'⟩ := exists_intertwining_congruence_element h b
      lv (g * a * g⁻¹) γ' b' (by rw [map_mul, map_mul, z, z', mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one])) _ _ v n
      (mul_assoc M M _ ▸ e)
    refine ⟨s₂ / s₁, by simp, fun j f b dg z => ?_⟩
    have e1 := (matrix_transform_bound_mono_1.2.1 _ _ (ideal_tuple_condition_action (g := g⁻¹) dg) s₁ _).symm.trans (q₁ _ fun a r => by
      rw [← rho_mul_apply, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, rho_mul_apply, b (g * a * g⁻¹) r])
    rw [eval_action g⁻¹, inv_inv, ← q₂ f b, z, show T.ev _ f = _ from dg s₂ y] at e1
    rw [eval_action, div_pow, div_mul_eq_mul_div, ← e1, mul_div_cancel_left₀ _ (by simp)]
  have exists_unimodular_congr_lower_bound_of_diag := fun y i => (key y).choose_spec.2 1 _ (m.mem_subgroup_space_of_mem_top i) (m.map_zeta_ratio_inv_action i) (finite_of_separating_valuations i)
  refine fun i => (T.ρ g').injective ((eq_of_agree_on_eigenvectors fun y => ?_).trans (action_inv_apply g' _).symm)
  obtain ⟨I, n, -⟩ := m.scalar_eq_zero_of_tangent_relation y
  rw [map_mul, mul_ne_zero_iff] at n
  have n0 : m.z (I 0) ≠ 0 := fun z => n.1 (by rw [z, map_zero])
  have j : local_section_transform (fun b => m.z (I b)) (m.J I) := ⟨fun b => m.map_zeta_ratio_inv_action _, m.jac I⟩
  have derivation_coordinate_eq_sum := j.map matrix_transform_bound_mono_1
  simp only [finite_of_separating_valuations] at derivation_coordinate_eq_sum
  have e := congrArg (T.ev y) (j.eq (((j.map (o.can.1 g⁻¹)).map matrix_transform_bound_mono_1).map (o.can.1 g')) n0 (by simpa using n0) fun b => eq_of_agree_on_eigenvectors fun x =>
    (map_mul _ _ _).trans (((congrArg _ (exists_unimodular_congr_lower_bound_of_diag x _)).trans (by ring)).trans ((congrArg (· * _) (exists_unimodular_congr_lower_bound_of_diag x _)).symm.trans (map_mul _ _ _).symm)))
  rw [map_mul, map_mul, map_pow, map_pow] at e
  replace e := (congrArg (· * _) ((key y).choose_spec.2 _ _ (m.lift_period_matrix I) j.coefficient_bound_of_algebraic_independence (mul_right_cancel₀ (pow_ne_zero _ n0)
    (j.eq derivation_coordinate_eq_sum n0 n0 fun _ => rfl)))).symm.trans (e.trans (congrArg (_ * · ^ _) (exists_unimodular_congr_lower_bound_of_diag y _)))
  rw [exists_unimodular_congr_lower_bound_of_diag, pow_one, mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero (T.k * (T.n + 1)) (key y).choose_spec.1) n.2)
    (pow_ne_zero (T.k * (T.n + 1)) n.1)) (show _ * (key y).choose = _ * 1 by linear_combination e), one_mul]

theorem polynomial_valuation_comparison_2 (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (p1 : SiegelGeometry.F.scaled_corrections_mem_valuation_subring) (symmetric_shear_conjugation : SiegelGeometry.F.frame_zilber_pink_height_bound) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (c2 : F.card_common_zeros_le_of_not_dvd) (polynomial_elimination_of_local_criteria : F.polynomial_elimination_condition_11) (ib : number_field_valuation_hypothesis_1) (group_action_of_lie_data : analytic_differential_condition_3)
    (differential_system_pairing : simultaneous_projective_realization) (sg : polynomial_valuation_condition_12) (blm_100 : polynomial_valuation_bounds) : integral_matrix_polynomial_bound.integer_ring_condition_2 := fun ⟨_, _, _, _, fn, cartan_sum_bracket_generators, _, dep, _, _, _, _, _, sp, _⟩ =>
  have exists_injective_matrix_extension := number_field_polynomial_valuation_1 weighted_projectors_mul_inverse polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria (valuation_bound_of_derivation_basis_1 c2) cartan_sum_bracket_generators (coordinate_derivative_of_simple_root sp)
  valuation_reduction_of_local_conditions weighted_projectors_mul_inverse polynomial_continuity_condition_holds_1 (valuation_bound_of_derivation_basis_1 c2) differential_system_pairing sg exists_embedding_transcendental_image inertia_action_of_finite_order polynomial_valuation_holds valuation_condition_of_analytic_hypotheses polynomial_valuation_principle_holds blm_100 (move fn) exists_injective_matrix_extension (number_field_coefficient_valuation weighted_projectors_mul_inverse polynomial_elimination_of_local_criteria polynomial_continuity_condition_holds_1 differential_system_pairing sg exists_embedding_transcendental_image inertia_action_of_finite_order star eventually_mem_span_over_subring polynomial_valuation_principle_holds polynomial_valuation_condition_holds_6 exists_injective_matrix_extension)
    (number_field_evaluation_valuation weighted_projectors_mul_inverse (move fn) (finite_matrix_bound_of_lie_height dep group_action_of_lie_data differential_system_pairing eventually_mem_span_over_subring (exists_uniform_lattice_bound_1 p1 symmetric_shear_conjugation ib) polynomial_valuation_principle_holds))

end finite_scale_index.admissible_weight
