import P.LevelSubgroupOfMatrixAndPolynomial_M71871
import P.MemMatrixSpaceEval_M69345

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.finite_place_chordal_distance_properties
open Matrix Complex MatrixSubmoduleGeometry
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev pow_100 (N : ℕ) : upper_half_plane_relation g ℤ →+* upper_half_plane_relation g (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix

theorem congruent_iff_reduction_eq_1 {N : ℕ} {A B : upper_half_plane_relation g ℤ} : SiegelGeometry.congruent_at_prime N A B ↔ pow_100 N A = pow_100 N B := by
  rw [← Matrix.ext_iff]
  exact forall₂_congr fun i j => dvd_sub_comm.trans (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).symm

theorem congruent_of_dvd {N N' : ℕ} {A B : upper_half_plane_relation g ℤ} (d : N ∣ N') (h : SiegelGeometry.congruent_at_prime N' A B) : SiegelGeometry.congruent_at_prime N A B :=
  fun i j => (Int.natCast_dvd_natCast.2 d).trans (h i j)

theorem ex_int_div (k : ℤ) (z : ℂ) : ex (k / z) = ex (1 / z) ^ k := by
  rw [ex, ex, ← exp_int_mul]
  congr 1
  ring

theorem period_block_identities (E : upper_half_plane_relation g ℤ) (N : ℕ) (a b : power_series_order_ideal g → ℤ) :
    eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq N a) (exists_fraction_of_adjoin_eq N b) / 2) = ex (1 / (2 * N ^ 2 : ℕ)) ^ (a ⬝ᵥ E *ᵥ b) := by
  have : exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq N a) (exists_fraction_of_adjoin_eq N b) = (a ⬝ᵥ E *ᵥ b : ℤ) / N ^ 2 := by
    simp only [exists_integral_adjoint_separator, exists_fraction_of_adjoin_eq, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← ex_int_div, this, eval_product_coeff_relation, ex]
  congr 2
  push_cast
  ring

theorem period_action_zero (E : upper_half_plane_relation g ℤ) (N : ℕ) (θ : (power_series_order_ideal g → ℝ) → ℂ) : PeriodUniformization E (exists_fraction_of_adjoin_eq N 0) θ = θ := by
  ext p
  simp [PeriodUniformization, show exists_fraction_of_adjoin_eq N (0 : power_series_order_ideal g → ℤ) = 0 from funext fun i => by simp [exists_fraction_of_adjoin_eq], exists_integral_adjoint_separator, eval_product_coeff_relation]

theorem complex_series_rational_argument (d : integral_extension_condition_3) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) (N : ℕ) (a : power_series_order_ideal g → ℤ) :
    (exists_rational_intertwiner_of_weight_vanishing τ fun i => (a i : ℚ) / N) = complex_series_value τ (exists_fraction_of_adjoin_eq N a) := by
  rw [← ((d g).2 τ h).2]
  congr 1
  ext i
  simp [exists_fraction_of_adjoin_eq]

theorem theta_series_coordinate_formula (d : integral_extension_condition_3) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) (M : ℕ) (c : FiniteRelationWitnesses g M) :
    number_field_evaluation_estimate M τ c = complex_series_value τ (exists_fraction_of_adjoin_eq M fun i => (c i : ℕ)) := by
  rw [← complex_series_rational_argument d h, number_field_evaluation_estimate]
  simp

theorem lift_compatibility_of_intertwining (lie_normalizer_reduction_1 : lie_normalizer_reduction_2) (exists_alg_equiv_of_fixed_values : unlikely_intersection_height_bound_3) (d : integral_extension_condition_3) : assemble_complex_blocks := by
  intro g σ τ u N mk is_compatible_lie_extension
  refine ⟨⟨?_, fun a b => ?_⟩, fun 𝔩 hl => ?_⟩
  · obtain ⟨κ, -, h⟩ := mk.val
    exact ⟨κ, 0, fun a => by rw [period_action_zero, ← complex_series_rational_argument d mk.src, ← complex_series_rational_argument d mk.src, h N _ (by positivity) dvd_rfl]⟩
  · obtain ⟨k, h1, h2⟩ := mk.mul (2 * N ^ 2) (by positivity)
    obtain ⟨m, hm⟩ := congruent_iff_eq_add_smul.1 h2
    have z := ex_one_div_is_primitive_root (n := 2 * N ^ 2) (by positivity)
    rw [period_block_identities, period_block_identities, map_zpow₀, h1, ex_int_div, ← _root_.zpow_mul, ← vecMul_transpose (u _) a, ← dotProduct_mulVec,
      mulVec_mulVec, mulVec_mulVec, mul_neg, neg_mul, hm, neg_add, ← smul_neg, ← smul_neg, add_mulVec, smul_mulVec,
      smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, zpow_add₀ (z.ne_zero (by positivity)),
      smul_eq_mul, smul_eq_mul, _root_.zpow_mul _ (_ : ℕ), zpow_natCast, z.pow_eq_one, _root_.one_zpow, mul_one]
  · obtain ⟨h_arg_6425, t, coeff_add_2, fr, -, le, -⟩ := (exists_alg_equiv_of_fixed_values g σ τ τ u mk).2 𝔩 hl.1
    obtain rfl : h_arg_6425 = 𝔩 := LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq
      (((lie_normalizer_reduction_1 g h_arg_6425 τ).2 t).2.2 𝔩 τ hl.1.1 (hl.2.2 ▸ fun x hx =>
        ⟨hx.1, Submodule.span_mono (Set.image_mono (le hl.2.1)) hx.2⟩)) fr)
    exact coeff_add_2 N is_compatible_lie_extension

theorem pow_ratio_bounds_of_mul_eq (base : absolute_value_hypothesis) (a1 : unlikely_intersection_height_bound_2) (le_one_sub_inv_mul : height_condition) (d : integral_extension_condition_3) (c2 : automorphic_period_and_dual_lattice_laws) : extend_with_witnesses := by
  intro g
  refine backward_orbit_mono (polynomial_backward_orbit_and (base g 1 one_pos) (a1 g)) ?_
  rintro M hM ⟨⟨number_field_polynomial_data_2, 𝒯, B⟩, a1⟩ τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast ex_one_div_is_primitive_root (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (root_eq_zero_or_mem hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), ex_int_div] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : SiegelGeometry.congruent_at_prime (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, h_ne_zero_319, h⟩ := mk.val
  replace h : ∀ c, σ (number_field_evaluation_estimate M τ c) = κ * number_field_evaluation_estimate M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [period_action_zero] at p
    rw [theta_series_coordinate_formula d hk.1, theta_series_coordinate_formula d mk.tgt, ← complex_series_rational_argument d hk.1, h M _ (by positivity) dvd_rfl, complex_series_rational_argument d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := congruent_iff_eq_add_smul.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, dist_le_of_rare_residue_error, dist_le_of_rare_residue_error, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, adjoint_relation_of_local_coordinates⟩ := B.exists_bounded_eliminant_of_invariant_family τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 adjoint_relation_of_local_coordinates c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * number_field_evaluation_estimate M τ c₀ / σ (number_field_evaluation_estimate M τ c₀), div_ne_zero (mul_ne_zero h_ne_zero_319 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [tangent_minor_cross_identity, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have h_loc_13857 := (B.symplectic_phase_eq γ hγ).imp (congruent_of_dvd (number_field_polynomial_data_2.mul_left 2)) (congruent_of_dvd (number_field_polynomial_data_2.mul_left 2))
  have analytic_complexity_bound : 4 ∣ 2 * M ^ 2 := (number_field_polynomial_data_2.pow two_ne_zero).mul_left 2
  have u4 := (congruent_iff_reduction_eq_1.1 (mk.cyclotomic_exponents_compatible 4 _ (by positivity) analytic_complexity_bound)).trans (congruent_iff_reduction_eq_1.1 (congruent_of_dvd analytic_complexity_bound u1))
  refine ⟨_, (le_one_sub_inv_mul g).1 σ _ _ _ _ _ _ mk ((le_one_sub_inv_mul g).2 γ τ' mk.tgt h_loc_13857), ?_⟩
  simpa only [congruent_iff_reduction_eq_1, map_mul, u4, map_one, mul_one] using h_loc_13857

theorem symplectic_similitude_product_transport {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] {U V x x' y y' ω : Matrix n n R} {k : ℤ}
    (hω : ω * ω = -1) (hk : Uᵀ * ω * U = k • ω) (hV : V * U = 1) (hx : U * x = x' * U) (hy : U * y = y' * U) :
    (x'ᵀ * ω * y' * ω).trace = (xᵀ * ω * y * ω).trace := by
  have hU := mul_eq_one_comm.1 hV
  obtain rfl : U * x * V = x' := by rw [hx, mul_assoc, hU, mul_one]
  obtain rfl : U * y * V = y' := by rw [hy, mul_assoc, hU, mul_one]
  have e1 : k • V = -(ω * (Uᵀ * ω)) := by
    rw [← mul_one (Uᵀ * ω), ← hU, ← mul_assoc _ U, hk, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hω, neg_one_mul,
      smul_neg, neg_neg]
  have e2 : k • V * (ω * Vᵀ) = ω := by
    rw [e1, neg_mul, mul_assoc, mul_assoc, ← mul_assoc ω ω, hω, neg_one_mul, mul_neg, ← transpose_mul, hV,
      transpose_one, mul_neg, mul_one, neg_neg]
  calc _ = (Vᵀ * (xᵀ * (Uᵀ * ω * U) * y * (V * ω))).trace := by simp only [transpose_mul, mul_assoc]
    _ = (xᵀ * ω * y * (k • V * (ω * Vᵀ))).trace := by
      rw [trace_mul_comm, hk]
      simp only [mul_assoc, smul_mul_assoc, mul_smul_comm]
    _ = _ := by rw [e2]

theorem scaled_compatibility_congruence {u u' : ℕ → upper_half_plane_relation g ℤ} (cyclotomic_exponents_compatible : ∀ N N', 0 < N' → N ∣ N' → SiegelGeometry.congruent_at_prime N (u N) (u N'))
    (exists_uniform_adjoint_residual_bound : ∀ N, 0 < N → SiegelGeometry.congruent_at_prime N (u' N * u N) 1) {ψ : upper_half_plane_relation g ℤ} {φ : upper_half_plane_relation g ℚ} (h : ScaledFiltrationCompatibility u u (exists_derivation_over_algebraic_extension ψ) φ) :
    ∃ ψ', exists_derivation_over_algebraic_extension ψ' = φ ∧ ∀ N, 0 < N → SiegelGeometry.congruent_at_prime N (u N * ψ) (ψ' * u N) := by
  obtain ⟨D, A, B, padic_field_derivation, hA, hB, h⟩ := h
  obtain rfl : A = (D : ℤ) • ψ := representation_ext (hA.trans (matrix_cast_smul D ψ).symm)
  obtain ⟨m, rfl⟩ : ∃ m, B = (D : ℤ) • m := by
    have a := congruent_iff_reduction_eq_1.1 (h D padic_field_derivation)
    have b := mul_eq_one_comm.1 ((map_mul _ _ _).symm.trans ((congruent_iff_reduction_eq_1.1 (exists_uniform_adjoint_residual_bound D padic_field_derivation)).trans (map_one _)))
    have c : pow_100 D ((D : ℤ) • ψ) = pow_100 D 0 := congruent_iff_reduction_eq_1.1 (congruent_iff_eq_add_smul.2 ⟨ψ, (zero_add _).symm⟩)
    rw [map_mul, map_mul, c, map_zero, mul_zero] at a
    simpa using congruent_iff_eq_add_smul.1 (congruent_iff_reduction_eq_1.2 (show pow_100 D B = pow_100 D 0 by
      rw [← mul_one (pow_100 D B), ← b, ← mul_assoc, ← a, zero_mul, map_zero]))
  refine ⟨m, smul_right_injective _ (show (D : ℚ) ≠ 0 by positivity) ((matrix_cast_smul D m).symm.trans hB), fun N is_compatible_lie_extension => ?_⟩
  rw [congruent_iff_reduction_eq_1, map_mul, map_mul, congruent_iff_reduction_eq_1.1 (cyclotomic_exponents_compatible N (D * N) (by positivity) (dvd_mul_left _ _)), ← map_mul, ← map_mul,
    ← congruent_iff_reduction_eq_1]
  intro i j
  have := h (D * N) (by positivity) i j
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Nat.cast_mul] at this
  exact (mul_dvd_mul_iff_left (by positivity)).1 this

theorem neg_symplectic_trace_pos (l1 : coefficientNorm_1) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) {x : upper_half_plane_relation g ℤ} (c : complex_of_rooted_direction_system τ * exists_positive_trace_ratio (pairing_condition_of_abs_det_le x) = exists_positive_trace_ratio (pairing_condition_of_abs_det_le x) * complex_of_rooted_direction_system τ)
    (hx : x ≠ 0) : 0 < -(xᵀ * J _ ℤ * x * J _ ℤ).trace := by
  obtain ⟨sq, -, p, -⟩ := (l1 g).1 τ h
  have := trace_transpose_mul_pos_1 p p.inv fun h : exists_positive_trace_ratio (pairing_condition_of_abs_det_le x) = 0 => hx (representation_ext (mul_add_eq_iff_of_lt (h.trans (map_zero (rational_matrix_to_real_1.comp matrix_rat_cast)).symm)))
  have iq : (finite_type_of_open_fiber_point τ)⁻¹ = -(complex_of_rooted_direction_system τ * J _ ℝ) := inv_eq_right_inv (by
    rw [finite_type_of_open_fiber_point, neg_mul_neg, mul_assoc, ← mul_assoc (complex_of_rooted_direction_system τ), sq, neg_one_mul, mul_neg, J_squared, neg_neg])
  have sec_103 : exists_positive_trace_ratio (pairing_condition_of_abs_det_le (J (Fin g) ℤ)) = J _ ℝ := by
    ext (i | i) (j | j) <;> simp [exists_positive_trace_ratio, pairing_condition_of_abs_det_le, J, one_apply] <;> split_ifs <;> simp
  rw [iq, finite_type_of_open_fiber_point, mul_neg, mul_neg, neg_mul, neg_mul, neg_neg, mul_assoc _ _ (exists_positive_trace_ratio _), mul_assoc (J _ ℝ), c,
    mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (complex_of_rooted_direction_system τ), sq, neg_one_mul, mul_neg, mul_neg, mul_neg, trace_neg, ← sec_103,
    show (exists_positive_trace_ratio (pairing_condition_of_abs_det_le x))ᵀ = exists_positive_trace_ratio (pairing_condition_of_abs_det_le xᵀ) from rfl, ← matrix_transform_mul_1, ← matrix_transform_mul_1, ← matrix_transform_mul_1, ← coordinate_map_mul_vec, ← coordinate_map_mul_vec, ← coordinate_map_mul_vec, trace_pairing_cast,
    matrix_action_eq_arithmetic_action_2, ← mul_assoc, ← mul_assoc] at this
  exact_mod_cast this

theorem exists_ring_hom_extension_of_integral_injective {a b : ℤ} (h : ∀ n : ℕ, 0 < n → (a : ZMod n) = b) : a = b :=
  (sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1
    (h ((b - a).natAbs + 1) (by omega))) (by omega))).symm

theorem congruent_at_prime_intertwine {n : ℕ} {k : ℤ} {u v x x' y y' : upper_half_plane_relation g ℤ} (hk : SiegelGeometry.congruent_at_prime n (uᵀ * J _ ℤ * u) (k • J _ ℤ))
    (wed_100 : SiegelGeometry.congruent_at_prime n (v * u) 1) (hx : SiegelGeometry.congruent_at_prime n (u * x) (x' * u)) (hy : SiegelGeometry.congruent_at_prime n (u * y) (y' * u)) :
    (((x'ᵀ * J (Fin g) ℤ * y' * J (Fin g) ℤ).trace : ℤ) : ZMod n) = ((xᵀ * J (Fin g) ℤ * y * J (Fin g) ℤ).trace : ℤ) := by
  have t : ∀ x : upper_half_plane_relation g ℤ, ((x.trace : ℤ) : ZMod n) = (pow_100 n x).trace := fun x =>
    AddMonoidHom.map_trace (Int.castRingHom (ZMod n)) x
  have r : ∀ x : upper_half_plane_relation g ℤ, pow_100 n xᵀ = (pow_100 n x)ᵀ := fun _ => rfl
  simp only [congruent_iff_reduction_eq_1, t, r, map_mul, map_zsmul, map_one] at hk wed_100 hx hy ⊢
  exact symplectic_similitude_product_transport (by rw [← map_mul, J_squared, map_neg, map_one]) hk wed_100 hx hy

theorem prod_ratio_le_of_pointwise_le (l1 : coefficientNorm_1) (a3 : elimination_zilber_pink_height_bound) (pair_eq_code_of_equality : fixed_subfield) : weierstrass_series_ideal := by
  intro g σ τ u mk h4 N is_compatible_lie_extension ψ hψ
  obtain ⟨⟨u', -, exists_uniform_adjoint_residual_bound⟩, a3⟩ := a3 g σ τ τ u mk
  let A : AddSubgroup (upper_half_plane_relation g ℤ) := ((Subring.centralizer {complex_of_rooted_direction_system τ}).comap (rational_matrix_to_real_1.comp matrix_rat_cast)).toAddSubgroup
  have hA : ∀ x, x ∈ A ↔ complex_of_rooted_direction_system τ * exists_positive_trace_ratio (pairing_condition_of_abs_det_le x) = exists_positive_trace_ratio (pairing_condition_of_abs_det_le x) * complex_of_rooted_direction_system τ := fun x => forall_eq
  clear_value A
  have : ∀ x : A, ∃ y : A, ∀ N, 0 < N → SiegelGeometry.congruent_at_prime N (u N * x.1) (y.1 * u N) := fun x => by
    obtain ⟨φ, l, c⟩ := a3 _ ((hA x).1 x.2)
    obtain ⟨y, rfl, h⟩ := scaled_compatibility_congruence mk.cyclotomic_exponents_compatible exists_uniform_adjoint_residual_bound l
    exact ⟨⟨y, (hA y).2 c⟩, h⟩
  choose ρ hρ using this
  let B : A →+ A →+ ℤ := .mk' (fun x => .mk' (fun y => -(x.1ᵀ * J _ ℤ * y.1 * J _ ℤ).trace) fun y z => by
    rw [AddSubgroup.coe_add, mul_add, add_mul, trace_add, neg_add]) fun x z => AddMonoidHom.ext fun y => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, AddSubgroup.coe_add, transpose_add, add_mul,
        trace_add, neg_add]
  have := pair_eq_code_of_equality A B ρ (fun x y => congrArg Neg.neg ?_) (fun x hx => ?_) (fun x y => congrArg Neg.neg ?_) (fun x => ?_)
    ⟨ψ, (hA ψ).2 (by simpa using hψ)⟩
  · have e := hρ ⟨ψ, (hA ψ).2 (by simpa using hψ)⟩ N is_compatible_lie_extension
    rwa [this] at e
  · rw [← trace_transpose, transpose_mul, trace_mul_comm]
    simp [mul_assoc]
  · exact neg_symplectic_trace_pos l1 mk.src ((hA _).1 x.2) fun h => hx (Subtype.ext h)
  · refine exists_ring_hom_extension_of_integral_injective fun n n0 => ?_
    obtain ⟨k, -, hk⟩ := mk.mul n n0
    exact congruent_at_prime_intertwine hk (exists_uniform_adjoint_residual_bound n n0) (hρ x n n0) (hρ y n n0)
  · obtain ⟨m, hm⟩ := congruent_iff_eq_add_smul.1 (congruent_iff_reduction_eq_1.2 (show pow_100 4 (ρ x).1 = pow_100 4 x.1 by
      have := congruent_iff_reduction_eq_1.1 (hρ x 4 (by omega))
      obtain h | h := h4 <;> simpa only [map_mul, congruent_iff_reduction_eq_1.1 h, map_neg, map_one, one_mul, mul_one, neg_mul, mul_neg,
        neg_inj] using this.symm))
    have e : (ρ x - x).1 = 4 • m := (sub_eq_iff_eq_add'.2 hm).trans (natCast_zsmul m 4)
    refine ⟨⟨m, (hA m).2 ?_⟩, Subtype.ext e⟩
    have := (hA _).1 (ρ x - x).2
    rw [e, show exists_positive_trace_ratio (pairing_condition_of_abs_det_le (4 • m)) = 4 • exists_positive_trace_ratio (pairing_condition_of_abs_det_le m) from map_nsmul (rational_matrix_to_real_1.comp matrix_rat_cast) 4 m, ← Nat.cast_smul_eq_nsmul ℝ,
      mul_smul_comm, smul_mul_assoc] at this
    exact smul_right_injective _ (by simp) this

end SiegelGeometry.finite_place_chordal_distance_properties
