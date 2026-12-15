import P.DistLeOfRareResidueError_M72390

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.finite_place_chordal_distance_properties.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def exists_matrix_of_integral_pairing (τ : WittCoordinateLift g) : Submodule ℚ (upper_half_plane_relation g ℚ) where
  carrier := {x | complex_of_rooted_direction_system τ * toR x = toR x * complex_of_rooted_direction_system τ}
  add_mem' {a b} (ha : _ = _) (hb : _ = _) := show _ = _ by rw [to_real_add, mul_add, add_mul, ha, hb]
  zero_mem' := by simp [toR]
  smul_mem' c x (hx : _ = _) := show _ = _ by rw [to_real_rat_smul, mul_smul_comm, smul_mul_assoc, hx]

theorem inverse_product_iterate_bound (γ : GermExpressionBound g) : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)

theorem inverse_matrix_mul_self (γ : GermExpressionBound g) : exists_derivation_over_algebraic_extension γ⁻¹.1 = (exists_derivation_over_algebraic_extension γ.1)⁻¹ :=
  (inv_eq_left_inv (by rw [← germ_value_mul, inverse_product_iterate_bound, extension_map_one])).symm

theorem congruent_of_mul_modulus {N e : ℕ} {A B : upper_half_plane_relation g ℤ} (h : congruent_at_prime (e * N) A B) : congruent_at_prime N A B := fun i j =>
  (Int.natCast_dvd_natCast.2 (Dvd.intro_left e rfl)).trans (h i j)

theorem matrix_relation_of_modular_compatibility (h : elimination_zilber_pink_height_bound) {σ} {τ τ' : WittCoordinateLift g} {u} (m : GaloisLevelCompatibility σ τ τ' u) {φ : upper_half_plane_relation g ℤ} (hφ : exists_derivation_over_algebraic_extension φ ∈ exists_matrix_of_integral_pairing τ) :
    ∃ ψ, exists_derivation_over_algebraic_extension ψ ∈ exists_matrix_of_integral_pairing τ' ∧ ∀ N, 0 < N → congruent_at_prime N (u N * φ) (ψ * u N) := by
  obtain ⟨⟨u', -, hu⟩, h2⟩ := h g σ τ τ' u m
  obtain ⟨φ', ⟨D, A, B, hD, e1, e2, c⟩, h3⟩ := h2 _ hφ
  obtain rfl : A = (D : ℤ) • φ := integral_matrix_transform_injective (by rw [rational_matrix_int_smul, e1, Int.cast_natCast])
  obtain ⟨ψ, rfl⟩ := (ad_mul_vec_eq_zero_map (N := D) (A := B)).1 (by
    have h1 := congruent_iff_eq_add_smul.1 (hu D hD)
    have h2 := congruent_iff_eq_add_smul.1 (c D hD)
    rw [map_mul, map_one] at h1
    rw [map_mul, map_mul, ad_mul_vec_eq_zero_map.2 ⟨φ, rfl⟩, mul_zero] at h2
    rw [← mul_one (dist_le_of_rare_residue_error D B), ← mul_eq_one_comm.1 h1, ← mul_assoc, ← h2, zero_mul])
  rw [rational_matrix_int_smul, Int.cast_natCast] at e2
  obtain rfl := smul_right_injective _ (show (D : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hD.ne') e2
  refine ⟨ψ, h3, fun N hN => congruent_iff_eq_add_smul.2 ?_⟩
  have hp := Nat.mul_pos hD hN
  rw [map_mul, map_mul, congruent_iff_eq_add_smul.1 (m.cyclotomic_exponents_compatible N _ hp (Dvd.intro_left D rfl)), ← map_mul, ← map_mul]
  refine congruent_iff_eq_add_smul.1 fun i j => (mul_dvd_mul_iff_left (Int.natCast_ne_zero.2 hD.ne')).1 ?_
  have := c _ hp i j
  rwa [mul_smul_comm, smul_mul_assoc, ← smul_sub, Nat.cast_mul] at this

theorem mab_100 (h3 : period_coordinate_list) (com_109 : MatrixSubmoduleGeometry.matrix_submodule) (𝔫 : Lie g) (t : upper_half_plane_relation g ℤ) : ∃ e : ℕ, 0 < e ∧ ∀ N A, exists_derivation_over_algebraic_extension A ∈ 𝔫 →
    congruent_at_prime (e * N) (t * A) (A * t) → ∃ A₀, exists_derivation_over_algebraic_extension A₀ ∈ 𝔫 ∧ A₀ * t = t * A₀ ∧ congruent_at_prime N A A₀ := by
  classical
  obtain ⟨S, hS⟩ := ((h3 g).1 𝔫.toSubmodule).2
  choose m B hm hB using eval_weighted_homogeneous_scale (g := g)
  have shifted_commutator_sandwich_eq_zero : ∀ A, exists_derivation_over_algebraic_extension A ∈ 𝔫 ↔ ∀ b ∈ S, (B b * A).trace = 0 := fun A => (hS _).trans (forall₂_congr
    fun b _ => by
      rw [← Int.cast_eq_zero (α := ℚ), ← trace_extension, germ_value_mul, hB, smul_mul_assoc, trace_smul,
        smul_eq_zero_iff_right (hm b)])
  have mul_106 : ∀ (A : upper_half_plane_relation g ℤ) i j, ((single j i 1 * t - t * single j i 1) * A).trace =
      (t * A - A * t) i j := fun A i j => by rw [trace_commutator_mul, trace_single_mul, one_smul]
  obtain ⟨e, he, H⟩ := (com_109 (power_series_order_ideal g)).1 (S.image B ∪ Finset.univ.image fun p : power_series_order_ideal g × power_series_order_ideal g =>
    single p.2 p.1 1 * t - t * single p.2 p.1 1)
  simp only [Finset.forall_mem_union, Finset.forall_mem_image, mul_106] at H
  refine ⟨e, he, fun N A hA c => ?_⟩
  obtain ⟨A₀, ⟨h1, h2⟩, h3⟩ := H N A ⟨fun b hb => (shifted_commutator_sandwich_eq_zero A).1 hA b hb ▸ dvd_zero _,
    fun p _ => Nat.cast_mul (α := ℤ) e N ▸ c p.1 p.2⟩
  exact ⟨A₀, (shifted_commutator_sandwich_eq_zero A₀).2 h1, (sub_eq_zero.1 (Matrix.ext fun i j =>
    h2 (Finset.mem_univ (i, j)))).symm, h3⟩

theorem homogeneous_quotient_span_eq_iff (h2 : nondegenerate_matrix_conditions) (h3 : period_coordinate_list) (h5 : lie_trace_nondegeneracy) (hlo_156 : lie_normalizer_reduction_2) (h12 : continuous_polynomial_condition_36) (lift_compatibility_of_intertwining : elimination_zilber_pink_height_bound) (exists_alg_equiv_of_fixed_values : unlikely_intersection_height_bound_3)
    (com_109 : MatrixSubmoduleGeometry.matrix_submodule) (shifted_commutator_sandwich_eq_zero : coordinate_field) : adjoint_translation_formula := fun g σ τ τ₁ u 𝔫 t X m h dX hw p => by
  obtain ⟨h_arg_8307, h', c0, hr, -, -, c1⟩ := (exists_alg_equiv_of_fixed_values g σ τ τ u m).2 𝔫 h
  obtain ⟨τ₁', hw', v, m₁, c2⟩ := c1 τ₁ hw
  have curve_point_vanishing_of_fiber_hypotheses : FinitePrefixPermutation v (optional_place_transition 𝔫) (optional_place_transition h_arg_8307) := fun N hN A hA => by
    obtain ⟨γ, -, e1, e2⟩ := c2 N hN
    obtain ⟨B, hB, spe_100⟩ := c0 N hN A hA
    obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
    obtain ⟨𝔩, a3⟩ := a1 h_arg_8307
    obtain ⟨-, le_one_sub_inv_mul, -, iterate_two_pow_le_ack, -⟩ := (a2 _ _ a3).2.2 τ m.src
    refine ⟨γ.1 * B * γ⁻¹.1, ((hlo_156 g 𝔩 _).2 (le_one_sub_inv_mul h')).2.2 h_arg_8307 τ h'.1 (by
      rw [← iterate_two_pow_le_ack, ← funext ((h2 g).1 γ.1), e1]) (by
        rw [germ_value_mul, germ_value_mul, inverse_matrix_mul_self]; exact (a3 _).1 hB), congruent_iff_eq_add_smul.2 ?_⟩
    rw [map_mul, map_mul _ _ (v N), congruent_iff_eq_add_smul.1 e2, ← map_mul _ _ (γ.1 * u N), mul_assoc _ γ⁻¹.1,
      ← mul_assoc γ⁻¹.1, inverse_product_iterate_bound, one_mul, mul_assoc γ.1, map_mul, map_mul _ γ.1, ← congruent_iff_eq_add_smul.1 spe_100,
      map_mul, mul_assoc]
  obtain ⟨v', -, wed_100⟩ := (lift_compatibility_of_intertwining g σ τ₁ τ₁' v m₁).1
  obtain ⟨integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds⟩ := shifted_commutator_sandwich_eq_zero g v v' 𝔫 h_arg_8307 wed_100 curve_point_vanishing_of_fiber_hypotheses hr
  obtain ⟨D, hD⟩ := (h5 g h_arg_8307 τ h'.1).2.2.1
  obtain ⟨t', -, valuation_extension_of_approximation⟩ := matrix_relation_of_modular_compatibility lift_compatibility_of_intertwining m₁ (p.2 _ p.1 rfl)
  have ist_101 : ∀ N, 0 < N → dist_le_of_rare_residue_error N (v' N) * dist_le_of_rare_residue_error N (v N) = 1 := fun N hN => by
    rw [← map_mul, congruent_iff_eq_add_smul.1 (wed_100 N hN), map_one]
  have ite_101 := fun N hN => mul_eq_one_comm.1 (ist_101 N hN)
  have polynomial_reduction_of_finite_count := fun N hN => congruent_iff_eq_add_smul.1 (valuation_extension_of_approximation N hN)
  simp only [map_mul] at polynomial_reduction_of_finite_count
  refine ⟨h_arg_8307, t', τ₁', v, h', curve_point_bound_of_auxiliary_bounds X D dX hD, hw', m₁, ⟨(com_109 (power_series_order_ideal g)).2 h_arg_8307.toSubmodule t' fun N hN => ?_,
    fun A hA e => ?_⟩, sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (transfer_lie_bounds (wed_100 _ (Nat.succ_pos _))
      (valuation_extension_of_approximation _ (Nat.succ_pos _)) (congruent_iff_eq_add_smul.2 ?_)) (Nat.lt_succ_self _))⟩
  · obtain ⟨B, hB, e⟩ := curve_point_vanishing_of_fiber_hypotheses N hN t p.1
    refine ⟨B, hB, congruent_iff_eq_add_smul.2 ?_⟩
    rw [congruent_iff_eq_add_smul, map_mul, map_mul] at e
    linear_combination (norm := noncomm_ring) (e - polynomial_reduction_of_finite_count N hN) * dist_le_of_rare_residue_error N (v' N) -
      (dist_le_of_rare_residue_error N t' - dist_le_of_rare_residue_error N B) * ite_101 N hN
  · obtain ⟨c, A', hc, e1⟩ := eval_weighted_homogeneous_scale A
    refine ((exists_matrix_of_integral_pairing τ₁').smul_mem_iff hc).1 (e1 ▸ (com_109 (power_series_order_ideal g)).2 (exists_matrix_of_integral_pairing τ₁') A' fun N hN => ?_)
    obtain ⟨e, he, H⟩ := mab_100 h3 com_109 𝔫 t
    have hp := Nat.mul_pos he hN
    obtain ⟨B, hB, e2⟩ := integer_ring_criterion_of_saturation _ hp A' (e1 ▸ h_arg_8307.toSubmodule.smul_mem _ hA)
    obtain ⟨A₀, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := H N B hB (by
      have spe_100 := congrArg (dist_le_of_rare_residue_error (e * N)) (integral_matrix_transform_injective (A := A' * t') (B := t' * A') (by
        rw [germ_value_mul, germ_value_mul, e1, smul_mul_assoc, mul_smul_comm, ‹A * _ = _›]))
      have derivation_coordinate_eq_sum := ist_101 _ hp
      have deriv_eq_sub_base_value := ite_101 _ hp
      have tensor_valuation_bound := polynomial_reduction_of_finite_count _ hp
      simp only [congruent_iff_eq_add_smul, map_mul] at e2 spe_100 ⊢
      generalize dist_le_of_rare_residue_error (e * N) (v _) = a, dist_le_of_rare_residue_error (e * N) (v' _) = a', dist_le_of_rare_residue_error (e * N) t = s, dist_le_of_rare_residue_error (e * N) t' = s',
        dist_le_of_rare_residue_error (e * N) B = b, dist_le_of_rare_residue_error (e * N) A' = b' at *
      have f1 : b = a' * b' * a := by rw [e2, mul_assoc, derivation_coordinate_eq_sum, mul_one]
      have f2 : s = a' * s' * a := by rw [mul_assoc, ← tensor_valuation_bound, ← mul_assoc, derivation_coordinate_eq_sum, one_mul]
      rw [f1, f2]
      linear_combination (norm := noncomm_ring) a' * (s' * deriv_eq_sub_base_value * b' - b' * deriv_eq_sub_base_value * s' - spe_100) * a)
    obtain ⟨ψ, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := matrix_relation_of_modular_compatibility lift_compatibility_of_intertwining m₁ (p.2 _ n1 (by rw [← germ_value_mul, power_growth_estimate_of_le_pow, germ_value_mul]))
    refine ⟨ψ, bracket_quadratic_form_le, congruent_iff_eq_add_smul.2 ?_⟩
    have f1 := congruent_of_mul_modulus e2
    have f2 := congruent_of_mul_modulus (definable_formula_exists_arrays _ hp)
    have map_ring_bifiltration_exp_mul_exp := congruent_of_mul_modulus (wed_100 _ hp)
    simp only [congruent_iff_eq_add_smul, map_mul, map_one] at f1 f2 map_ring_bifiltration_exp_mul_exp polynomial_bound_by_sixth_power
    rw [← one_mul (dist_le_of_rare_residue_error N A'), ← mul_eq_one_comm.1 map_ring_bifiltration_exp_mul_exp, mul_assoc, f1, polynomial_bound_by_sixth_power, ← mul_assoc, f2, mul_assoc,
      mul_eq_one_comm.1 map_ring_bifiltration_exp_mul_exp, mul_one]
  · rw [map_mul, map_mul, ← mul_one (dist_le_of_rare_residue_error _ t'), ← ite_101 _ (Nat.succ_pos _), ← mul_assoc (dist_le_of_rare_residue_error _ t'),
      ← polynomial_reduction_of_finite_count _ (Nat.succ_pos _), ← mul_assoc, ← mul_assoc, ist_101 _ (Nat.succ_pos _), one_mul]

end SiegelGeometry.finite_place_chordal_distance_properties.T
