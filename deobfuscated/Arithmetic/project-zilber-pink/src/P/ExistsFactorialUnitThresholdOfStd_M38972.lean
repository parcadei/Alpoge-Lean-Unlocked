import P.NaturalScalarFamilyCondition_M44486
import P.DefinableFormulaBlockMatrixData_M25579
import P.AevalPreservesCongruence_M95820
set_option autoImplicit false
noncomputable section

namespace finite_scale_index.idempotent_component_hom.Q
open Matrix finite_scale_index.Z.Ari_100
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition Eqv Ari_100)
open W (aeval_eq_zero_iff_of_prime_relation)
open finite_scale_index.fib_100 (conjugate_period_lattice_trans is_symm_congr conjugate_period_lattice_of_dvd_1 reverse_mul_congruent_one local_conjugacy_of_period_lattice)
variable {D : IsHypersurfacePresentation} {n p E N q : ℕ} {g : transform_compatible D.n ℚ} {A S : transform_compatible n ℚ}

theorem ideal_bound_of_field_conditions (h : D.Hom D g) (d : g.det ≠ 0) : D.OrderedFamilyIso D g := ordered_family_iso_of_lift d.isUnit h.1 h.2
theorem ideal_point_iff_norm_bounds : polynomial_ideal_point_set_condition q A ↔ 0 < q ∧ A.det ≠ 0 ∧ q • A ∈ matrix_degree_condition_1 n ∧ q • A⁻¹ ∈ matrix_degree_condition_1 n := by
  simp only [polynomial_ideal_point_set_condition, Nat.cast_smul_eq_nsmul]
  exact and_congr_right' (and_congr_right' ⟨fun ⟨a, b, x, y⟩ => ⟨⟨a, x⟩, b, y⟩, fun ⟨⟨a, x⟩, b, y⟩ => ⟨a, b, x, y⟩⟩)
theorem equiv_iff_entrywise_congruent : Eqv p N A 1 ↔ ∃ j : ℕ, ∃ S ∈ matrix_degree_condition_1 n, p ^ j • (A - 1) = N • S := by
  simp only [Eqv, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact exists_congr fun _ => ⟨fun ⟨a, x⟩ => ⟨_, ⟨a, rfl⟩, x⟩, fun ⟨_, ⟨a, e⟩, x⟩ => ⟨a, x.trans (congrArg _ e.symm)⟩⟩
theorem ordered_iso_of_subspace_divisor (h : g ∈ SubspaceDivisorData D p E N) : D.OrderedFamilyIso D g := ideal_bound_of_field_conditions h.1 h.2.1.choose_spec.2.2.1
theorem exists_factorial_unit_threshold_of_std (γ : matrix_transformation_group n) : inv_height_bound_iff_mul_mem γ ∈ matrix_degree_condition_1 n := ⟨γ.1, rfl⟩
theorem factor_mul_inv (γ : matrix_transformation_group n) : inv_height_bound_iff_mul_mem γ * inv_height_bound_iff_mul_mem γ⁻¹ = 1 := (map_mul (finite_type_countable_fibre_relations n) _ _).symm.trans ((congrArg _ γ.mul_inv).trans (map_one _))
theorem eventually_distance_bound_of_rationality (a : A ∈ matrix_degree_condition_1 n) (s : S ∈ matrix_degree_condition_1 n) (c : N.Coprime q) (e : q • A = N • S) : ∃ T ∈ matrix_degree_condition_1 n, A = N • T := by
  obtain ⟨x, y, h⟩ := Nat.isCoprime_iff_coprime.2 c
  refine ⟨_, add_mem (zsmul_mem a x) (zsmul_mem s y), ?_⟩
  rw [smul_add, smul_comm N y, ← e, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, mul_comm _ x, h, one_smul]
theorem divisor_data_mul_left_right {γ δ : matrix_transformation_group D.n} {M : ℕ} (a : γ ∈ D.norm_kronecker_eq_mul M) (b : δ ∈ D.norm_kronecker_eq_mul M) (c : γ * δ ∈ D.norm_kronecker_eq_mul N) (h : g ∈ SubspaceDivisorData D p E N) :
    inv_height_bound_iff_mul_mem γ * g * inv_height_bound_iff_mul_mem δ ∈ SubspaceDivisorData D p E N := by
  have i := ordered_family_iso_mul_1 (ordered_family_iso_mul_1 (congruence_subgroup_decomposition a) (ordered_iso_of_subspace_divisor h)) (congruence_subgroup_decomposition b)
  obtain ⟨-, ⟨j, l, d⟩, e⟩ := h
  obtain ⟨q0, -, d1, d2⟩ := ideal_point_iff_norm_bounds.1 d
  obtain ⟨m, S, s, e⟩ := equiv_iff_entrywise_congruent.1 e
  obtain ⟨T, t, c⟩ := congruent_one_of_intertwining (exists_entry_sub_one_eq_mul c)
  replace c : inv_height_bound_iff_mul_mem γ * inv_height_bound_iff_mul_mem δ = 1 + N • T := (map_mul (finite_type_countable_fibre_relations _) _ _).symm.trans c
  refine ⟨i.2.2, ⟨j, l, ideal_point_iff_norm_bounds.2 ⟨q0, (is_unit_det_of_ordered_family_iso i).ne_zero, ?_, ?_⟩⟩, equiv_iff_entrywise_congruent.2 ⟨m, _, add_mem
    (mul_mem (mul_mem (exists_factorial_unit_threshold_of_std γ) s) (exists_factorial_unit_threshold_of_std δ)) (nsmul_mem t (p ^ m)), ?_⟩⟩
  · rw [← smul_mul_assoc, ← mul_smul_comm]
    exact mul_mem (mul_mem (exists_factorial_unit_threshold_of_std γ) d1) (exists_factorial_unit_threshold_of_std δ)
  · rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv (factor_mul_inv γ), inv_eq_right_inv (factor_mul_inv δ), ← mul_smul_comm,
      ← smul_mul_assoc]
    exact mul_mem (exists_factorial_unit_threshold_of_std _) (mul_mem d2 (exists_factorial_unit_threshold_of_std _))
  · rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← e, mul_smul_comm, smul_mul_assoc, smul_comm N, ← smul_add, mul_sub,
      sub_mul, mul_one, c]
    congr 1
    abel

theorem exists_multiple_of_eigenvalue_mem : polynomial_method_condition := by
  intro D p E N pp c
  classical
  refine ⟨fun g h γ a => ⟨divisor_data_mul_left_right a (inv_mem a) (by rw [mul_inv_cancel]; exact one_mem _) h, fun b => ?_⟩, ?_⟩
  · have := divisor_data_mul_left_right b (one_mem _) (by rwa [mul_one]) h
    rwa [show inv_height_bound_iff_mul_mem (1 : matrix_transformation_group D.n) = 1 from map_one (finite_type_countable_fibre_relations _), mul_one] at this
  rcases eq_or_ne E 0 with rfl | inverse_matrix_relations
  · exact ⟨∅, Nat.zero_le _, by simp, fun g ⟨_, ⟨j, l, _⟩, _⟩ => ((pow_pos pp.pos j).not_ge l).elim⟩
  obtain ⟨j, l, d⟩ : ∃ j, p ^ j ≤ E ∧ ∀ g ∈ SubspaceDivisorData D p E N, p ^ j • g ∈ matrix_degree_condition_1 _ ∧ ∃ B, finite_type_countable_fibre_relations _ B = p ^ j • g⁻¹ :=
    ⟨Nat.log p E, Nat.pow_log_le_self p inverse_matrix_relations, fun g ⟨_, ⟨j, l, d⟩, _⟩ => by
      obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le' (Nat.le_log_of_pow_le pp.one_lt l)
      rw [e, pow_add, mul_smul, mul_smul]
      exact ⟨nsmul_mem (ideal_point_iff_norm_bounds.1 d).2.2.1 _, nsmul_mem (ideal_point_iff_norm_bounds.1 d).2.2.2 _⟩⟩
  choose! d B hB using d
  have q0 := pow_pos pp.pos j
  haveI : NeZero (p ^ j * p ^ j) := ⟨by positivity⟩
  let κ := fun g => (B g).map (Int.castRingHom (ZMod (p ^ j * p ^ j)))
  refine ⟨(Finset.univ.filter fun b => ∃ g ∈ SubspaceDivisorData D p E N, κ g = b).image (Function.invFunOn κ (SubspaceDivisorData D p E N)),
    Finset.card_image_le.trans ((Finset.card_le_univ _).trans ?_), fun g h => ?_, fun g h => ?_⟩
  · rw [show Fintype.card (transform_compatible D.n (ZMod (p ^ j * p ^ j))) = ((p ^ j * p ^ j) ^ D.n) ^ D.n by
      simp [Matrix, ZMod.card], ← pow_mul, ← sq, ← sq, ← pow_mul (p ^ j)]
    exact Nat.pow_le_pow_left l _
  · obtain ⟨b, m, rfl⟩ := Finset.mem_image.1 h
    exact Function.invFunOn_mem (Finset.mem_filter.1 m).2
  obtain ⟨h₀, e⟩ := Function.invFunOn_pos (f := κ) ⟨g, h, rfl⟩
  refine Exists.imp (fun γ a => ⟨a.1, _, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, g, h, rfl⟩), a.2⟩)
    (?_ : ∃ γ ∈ D.norm_kronecker_eq_mul N, g = inv_height_bound_iff_mul_mem γ * Function.invFunOn κ (SubspaceDivisorData D p E N) (κ g))
  generalize Function.invFunOn κ (SubspaceDivisorData D p E N) (κ g) = g₀ at h₀ e
  obtain ⟨W, w, e⟩ := substitution_sub_one_radius.1 (local_conjugacy_of_period_lattice.2 e)
  rw [hB g h, hB g₀ h₀, mul_smul, ← smul_add] at e
  have u := is_unit_det_of_ordered_family_iso (ordered_iso_of_subspace_divisor h₀)
  obtain ⟨m, S, s, e1⟩ := equiv_iff_entrywise_congruent.1 h.2.2
  obtain ⟨m₀, S₀, s₀, e2⟩ := equiv_iff_entrywise_congruent.1 h₀.2.2
  obtain ⟨T, t, spe_100⟩ := eventually_distance_bound_of_rationality (A := g * g₀⁻¹ - 1) (q := p ^ m * p ^ m₀ * p ^ j) (by
      rw [eq_of_nsmul_eq_of_pos q0 e, mul_add, mul_nonsing_inv _ (is_unit_det_of_ordered_family_iso (ordered_iso_of_subspace_divisor h)), add_sub_cancel_left, mul_smul_comm, ← smul_mul_assoc]
      exact mul_mem (d g h) w) (mul_mem (sub_mem (nsmul_mem s (p ^ m₀)) (nsmul_mem s₀ (p ^ m))) ⟨_, hB g₀ h₀⟩)
    (by rw [← pow_add, ← pow_add]; exact c.pow_right _) (by
      rw [← smul_mul_assoc, smul_sub N, smul_comm N, smul_comm N, ← e1, ← e2, smul_comm (p ^ m₀), ← smul_sub, ← smul_sub,
        smul_smul, smul_mul_smul_comm, sub_sub_sub_cancel_right, sub_mul, mul_nonsing_inv _ u])
  obtain ⟨γ, a, b⟩ := exists_witness_of_equiv_pullbacks (ordered_family_iso_mul_1 (ordered_iso_of_subspace_divisor h) (ordered_family_iso_inv (ordered_iso_of_subspace_divisor h₀))) t (eq_add_of_sub_eq' spe_100)
  exact ⟨γ, a, by rw [b, nonsing_inv_mul_cancel_right _ _ u]⟩

theorem matrix_power_complexity_eq {R : Type} [Ring R] {a b u u' s t : R} (h : a = b * u + s) (h' : u * u' = 1 + t) : b = a * u' - s * u' - b * t := by
  rw [h, add_mul, mul_assoc, h']; noncomm_ring

theorem eventually_analytic_orbit_relation (pc : fib_100.joint_weight_filtration) (hk : fib_100.siegel_uniformization_of_galois_compatibility) : intermediate_field_matrix_condition_2 := by
  intro D C σ y u p E N _ ⟨is_compatible_lie_extension, integral_block_form, _⟩ mk α h
  obtain ⟨u', wf, mk', fl⟩ := (fib_100.local_matrix_mul_vec_mem D (fib_100.graded_matrix_ring C) σ y y u mk).1
  obtain ⟨x, v, m, c⟩ := ((C.lin N _ _ _ _ is_compatible_lie_extension integral_block_form mk').choose_spec.2 _ (h.1.2 y (C.wf _ _ _ _ mk).1)).1
  obtain ⟨β, i, ⟨d, A, B, d0, hA, hB, transcendence_basis_specialization_step⟩, rfl, -⟩ := hk D D _ _ _ α y y x u' v (pc D D C C) (ordered_iso_of_subspace_divisor h) mk' m
  refine ⟨β, ?_, (fl N is_compatible_lie_extension _ _).2 ⟨v, m, c⟩⟩
  obtain ⟨v', -, exists_uniform_adjoint_residual_bound⟩ := C.inv _ _ _ _ m
  obtain ⟨e, B', -, e0, hB', -⟩ := fib_100.exists_common_positive_denominator β⁻¹ 0
  have M0 : 0 < d * (N * e) := by positivity
  have exists_monic_division_degree_bound : N ∣ d * (N * e) := (dvd_mul_right N e).mul_left d
  obtain ⟨S, s, shifted_commutator_sandwich_eq_zero⟩ := substitution_sub_one_radius.1 (transcendence_basis_specialization_step _ M0)
  obtain ⟨T, t, mul_106⟩ := congruent_one_of_intertwining (wf.inv _ M0).1
  obtain ⟨T', t', ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := congruent_one_of_intertwining (reverse_mul_congruent_one (exists_uniform_adjoint_residual_bound _ M0))
  obtain ⟨W, w, scaled_product_le_scaled_sq⟩ := substitution_sub_one_radius.1 (conjugate_period_lattice_trans (is_symm_congr ((C.wf _ _ _ _ m).2.2.2.1 N _ M0 exists_monic_division_degree_bound)) (conjugate_period_lattice_trans c (wf.cyclotomic_exponents_compatible N _ M0 exists_monic_division_degree_bound).2))
  rw [Nat.cast_smul_eq_nsmul] at hA hB hB'
  rw [map_mul, map_mul, show finite_type_countable_fibre_relations _ A = _ from hA, show finite_type_countable_fibre_relations _ B = _ from hB, mul_smul_comm, smul_mul_assoc, mul_smul,
    ← smul_add] at shifted_commutator_sandwich_eq_zero
  replace shifted_commutator_sandwich_eq_zero := eq_of_nsmul_eq_of_pos d0 shifted_commutator_sandwich_eq_zero
  rw [map_mul] at mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have z := fun A : transform_compatible D.n ℤ => (finite_type_countable_fibre_relations D.n).mem_range_self A
  have evr_100 : d • β ∈ matrix_degree_condition_1 _ := ⟨B, hB⟩
  have blm_100 : e • β⁻¹ ∈ matrix_degree_condition_1 _ := ⟨B', hB'⟩
  have map_zeta_ratio_inv_action := z (u (d * (N * e)))
  have determinant_product_equations_of_fintype := z (u' (d * (N * e)))
  have unit_equation_ratio_height_le := z (v (d * (N * e)))
  have four_tuple_coordinates := z (v' (d * (N * e)))
  generalize finite_type_countable_fibre_relations _ (u _) = U at mul_106 map_zeta_ratio_inv_action
  generalize finite_type_countable_fibre_relations _ (u' _) = U' at shifted_commutator_sandwich_eq_zero mul_106 scaled_product_le_scaled_sq determinant_product_equations_of_fintype
  generalize finite_type_countable_fibre_relations _ (v _) = V at shifted_commutator_sandwich_eq_zero ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq unit_equation_ratio_height_le
  generalize finite_type_countable_fibre_relations _ (v' _) = V' at ad_mul_vec_eq_inclusion_mul_ad_mul_projection four_tuple_coordinates
  obtain ⟨R, r, f1⟩ : ∃ R ∈ matrix_degree_condition_1 D.n, β = V * α * U - N • R := ⟨_, nsmul_mem (add_mem (mul_mem s map_zeta_ratio_inv_action) (mul_mem evr_100 t)) e,
    (matrix_power_complexity_eq shifted_commutator_sandwich_eq_zero mul_106).trans (by simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, sub_sub, mul_comm d, mul_assoc N])⟩
  have transform_germ_index := is_unit_det_of_ordered_family_iso (ordered_iso_of_subspace_divisor h)
  obtain ⟨-, ⟨j, l, exi_145⟩, ev⟩ := h
  obtain ⟨q0, -, d1, d2⟩ := ideal_point_iff_norm_bounds.1 exi_145
  obtain ⟨m, Y, hY, ev⟩ := equiv_iff_entrywise_congruent.1 ev
  refine ⟨i.2.2, ⟨j, l, ideal_point_iff_norm_bounds.2 ⟨q0, (is_unit_det_of_ordered_family_iso i).ne_zero, ?_, ?_⟩⟩, equiv_iff_entrywise_congruent.2 ⟨m, _, add_mem (mul_mem (mul_mem unit_equation_ratio_height_le hY) map_zeta_ratio_inv_action)
    (nsmul_mem (sub_mem (add_mem (nsmul_mem t (d * e)) (mul_mem w map_zeta_ratio_inv_action)) r) (p ^ m)), ?_⟩⟩
  · rw [f1, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    exact sub_mem (mul_mem (mul_mem unit_equation_ratio_height_le d1) map_zeta_ratio_inv_action) (nsmul_mem (nsmul_mem r _) _)
  · have f2 : (U' + N • (e • β⁻¹ * S)) * α⁻¹ = β⁻¹ * V + 0 := by
      rw [add_zero, ← mul_nonsing_inv_cancel_right _ (β⁻¹ * V) transform_germ_index, mul_assoc β⁻¹, shifted_commutator_sandwich_eq_zero, mul_add,
        nonsing_inv_mul_cancel_left _ _ (is_unit_det_of_ordered_family_iso i), mul_smul_comm, mul_smul, smul_mul_assoc]
    have map_ring_bifiltration_exp_mul_exp : β⁻¹ * (d * (N * e)) • T' = (d * N) • (e • β⁻¹ * T') := by
      rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    have lie_bracket_matrix_intertwine := matrix_power_complexity_eq f2 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    rw [map_ring_bifiltration_exp_mul_exp, zero_mul, sub_zero] at lie_bracket_matrix_intertwine
    generalize e • β⁻¹ = Z at lie_bracket_matrix_intertwine blm_100
    rw [lie_bracket_matrix_intertwine, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    exact sub_mem (mul_mem (mul_mem (add_mem determinant_product_equations_of_fintype (nsmul_mem (mul_mem blm_100 s) _)) d2) four_tuple_coordinates) (nsmul_mem (nsmul_mem (mul_mem blm_100 t') _) _)
  · rw [smul_add N, ← smul_mul_assoc, ← mul_smul_comm, ← ev, mul_smul_comm, smul_mul_assoc, smul_comm N, ← smul_add, f1, mul_sub,
      sub_mul, mul_one, smul_sub N, smul_add N, smul_smul, mul_left_comm N, ← smul_mul_assoc, ← sub_eq_of_eq_add' scaled_product_le_scaled_sq,
      ← sub_eq_of_eq_add' mul_106, sub_mul]
    congr 1
    abel

end finite_scale_index.idempotent_component_hom.Q
