import P.EquivariantCoordinateAlgebra_M96394

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.finite_place_chordal_distance_properties
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem polynomial_backward_orbit_and {P Q : ℕ → Prop} (p : ThresholdIndexedPath P) (q : ThresholdIndexedPath Q) : ThresholdIndexedPath fun M => P M ∧ Q M := by
  obtain ⟨a, ha, p⟩ := p
  obtain ⟨b, hb, q⟩ := q
  exact ⟨a * b, by positivity, fun M h d =>
    ⟨p M h ((dvd_mul_right a b).trans d), q M h ((dvd_mul_left b a).trans d)⟩⟩

theorem backward_orbit_mono {P Q : ℕ → Prop} (p : ThresholdIndexedPath P) (h : ∀ M, 0 < M → P M → Q M) : ThresholdIndexedPath Q :=
  p.imp fun _ p => ⟨p.1, fun M a b => h M a (p.2 M a b)⟩

theorem add_le_pow_add_succ_1 {p x y : ℝ} (hp : 2 ≤ p) {a b : ℕ} (hx : x ≤ p ^ a) (hy : y ≤ p ^ b) :
    x + y ≤ p ^ (a + b + 1) := by
  have h1 : p ^ a ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : p ^ b ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : 0 < p ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem pow_le_pow_mul_of_le_pow_1 {p x : ℝ} (h : 0 ≤ x) {a : ℕ} (hx : x ≤ p ^ a) (c : ℕ) : x ^ c ≤ p ^ (a * c) :=
  (pow_le_pow_left₀ h hx c).trans_eq (pow_mul p a c).symm

theorem analytic_graph_vanishing : theta_field_of_admissible_even_system := by
  intro continuous_polynomial_of_lie_reduction local_valuation_bound_holds_2 pairing_bound_of_geometric_decay lt ht g
  refine backward_orbit_mono (polynomial_backward_orbit_and (pairing_bound_of_geometric_decay g) (polynomial_backward_orbit_and (lt g) (ht g))) ?_
  rintro M hM ⟨⟨c₁, pairing_bound_of_geometric_decay⟩, ⟨c₂, lt⟩, c₃, ht⟩
  have key : ∀ r : ℕ, ∃ b : ℕ, ∀ (τ : WittCoordinateLift g) k, GeneratedFunctionAlgebra M k τ → Module.finrank ℚ (subobject_of_weighted_submodule τ) < r →
      ∃ N, BoundedCoefficientFamily τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, ih⟩ := ih
      obtain ⟨b', hb⟩ := local_valuation_bound_holds_2.2 ((1 + c₃ + 1 + 1 + 1) * c₁ +
        (c₃ + (1 + (c₃ + 1 + 1) * c₂ + 1 + 1) * b + 1 + 1 + 1) * c₂)
      refine ⟨b', fun τ k hk hr => ?_⟩
      have e := (continuous_polynomial_of_lie_reduction g τ hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht τ k _ hk hN
      have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨𝔫, X, n0, valuation_eq_uniformizer_pow_2, nm, nn, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := pairing_bound_of_geometric_decay τ k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((pow_le_pow_mul_of_le_pow_1 (by positivity)
          (add_le_pow_add_succ_1 p2 (add_le_pow_add_succ_1 p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨τ₁, k₁, i₁, d₁, r₁, up⟩ := lt τ k 𝔫 X hk ((continuous_polynomial_of_lie_reduction g τ hk.1).2.2.2.2 𝔫 valuation_eq_uniformizer_pow_2 nm nn) nm n0 nd
        obtain ⟨N₁, c1, evr_100⟩ := ih τ₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (Module.finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (c₃ + 1 + 1) * c₂) := by
          refine (show _ ≤ (Module.finrank ℚ k : ℝ) * (X + 2) ^ c₂ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (pow_le_pow_mul_of_le_pow_1 (by positivity) (add_le_pow_add_succ_1 p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (Module.finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast evr_100).trans
          (pow_le_pow_mul_of_le_pow_1 (by positivity) (add_le_pow_add_succ_1 p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ c₂ by exact_mod_cast hN').trans ((pow_le_pow_mul_of_le_pow_1 (by positivity)
          (add_le_pow_add_succ_1 p2 (add_le_pow_add_succ_1 p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, key⟩ := key (Module.finrank ℚ (upper_half_plane_relation g ℚ) + 1)
  refine ⟨(8 * M ^ 2 + 2) ^ b, b, fun d τ hτ hd => ?_⟩
  obtain ⟨d0, k, hk, scaled_product_le⟩ := local_valuation_bound_holds_2.1 g M d τ hM hτ hd
  obtain ⟨N, ⟨𝔥, a, D⟩, hN⟩ := key τ k hk (Nat.lt_succ_of_le (Submodule.finrank_le (subobject_of_weighted_submodule τ).toSubmodule))
  refine ⟨𝔥, N, a.1, (continuous_polynomial_of_lie_reduction g τ hτ).2.1 𝔥 a, D, hN.trans ?_⟩
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b

theorem inverse_matrix_mul_self {g : ℕ} (γ : GermExpressionBound g) : exists_derivation_over_algebraic_extension γ⁻¹.1 * exists_derivation_over_algebraic_extension γ.1 = 1 :=
  ((Int.castRingHom ℚ).mapMatrix.map_mul _ _).symm.trans (by
    rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, map_one])

theorem inverse_action_action (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) {g : ℕ} (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : arithmeticAction_1 γ⁻¹.1 (arithmeticAction_1 γ.1 τ) = τ := by
  obtain ⟨l1, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr⟩ := exists_square_decomposition_of_quartic g
  rw [l1, l1, ← ((exists_affine_fourth_power_repr _ (exists_square_decomposition_of_quartic γ).1).2 τ h).2.2 _ (exists_square_decomposition_of_quartic γ⁻¹).1, inverse_matrix_mul_self, (exi_119 τ).1]

theorem ex_pow_eq_imaginary_unit {m : ℕ} (m0 : 0 < m) : ex (1 / (8 * ((4 * m : ℕ) : ℂ) ^ 2)) ^ (2 * (4 * m) ^ 2) = I := by
  have : (m : ℂ) ≠ 0 := by exact_mod_cast m0.ne'
  rw [ex, ← exp_nat_mul]
  convert exp_pi_div_two_mul_I using 2
  push_cast
  field_simp
  ring

theorem polynomial_growth_integrality_theorem : theta_system_admissibility_criterion := by
  intro base red exists_square_decomposition_of_quartic count_le_succ_height_mul_pi lie_normalizer_reduction_1 finite_bound_of_coefficient_norm d2 d0 d3 integral_polynomial_hypothesis_of_aux_conditions g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration continuous_polynomial_of_lie_reduction matrix_bound_of_auxiliary_estimates g
  obtain ⟨c, c0, red⟩ := red g
  refine backward_orbit_mono (polynomial_backward_orbit_and (base g c c0) (g1 g)) ?_
  rintro M hM ⟨⟨⟨m, rfl⟩, 𝒯, B⟩, g1⟩
  obtain ⟨C, polynomial_bound_of_joint_filtration⟩ := polynomial_bound_of_joint_filtration g _ c 𝒯 B c0
  obtain ⟨κ, matrix_bound_of_auxiliary_estimates⟩ := matrix_bound_of_auxiliary_estimates g c c0
  obtain ⟨a, integral_polynomial_hypothesis_of_aux_conditions⟩ := integral_polynomial_hypothesis_of_aux_conditions (power_series_order_ideal g)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|C| + (g + Fintype.card (power_series_order_ideal g))) (one_lt_two (α := ℝ))
  suffices h : ∀ (τ : WittCoordinateLift g) k η, Med_100 c τ → GeneratedFunctionAlgebra (4 * m) k τ → arithmetic_point_condition (4 * m) k τ η → ∃ N, BoundedCoefficientFamily τ N ∧
      (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ (((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ) by
    refine ⟨((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ, fun τ k η hk hh => ?_⟩
    obtain ⟨γ, hγ⟩ := red τ hk.1
    have t := (level_subgroup_of_matrix_and_polynomial g γ τ).2 _ c 𝒯 k B hM hk
    obtain ⟨N, cN, hN⟩ := h _ k η hγ t.1 (t.2 η hh)
    exact ⟨N, inverse_action_action exists_square_decomposition_of_quartic γ hk.1 ▸ (level_subgroup_of_matrix_and_polynomial g γ⁻¹ _).1 N cN, hN⟩
  intro τ k η hr hk hh
  have blo_104 := polynomial_bound_of_joint_filtration τ k η hr hk hh
  obtain ⟨eta_pos, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (continuous_polynomial_of_lie_reduction g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (count_le_succ_height_mul_pi g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (finite_bound_of_coefficient_norm g).2 τ hk.1
  have := hk.2.1
  have m0 : 0 < m := by omega
  have hI : I ∈ k := ex_pow_eq_imaginary_unit m0 ▸ pow_mem hk.2.2.1 _
  have D := d3 _ _ _ _ g k η ((d0 _ _ _ _ s s0).1 T) ((d0 _ _ (-complex_of_rooted_direction_system τ) _ s s0).2.1 g (d2 g τ hk.1)) hI eta_pos (fun c => by
    have : (s • complex_series_value τ) (MatrixSubmoduleGeometry.mat_110 c) = s * number_field_evaluation_estimate (4 * m) τ fun i => ⟨c i * (2 * m), by
        have := (c i).2
        nlinarith⟩ := by
      rw [number_field_evaluation_estimate, ← val, Pi.smul_apply, smul_eq_mul]
      congr 2
      ext i
      have : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
      simp only [MatrixSubmoduleGeometry.mat_110]
      push_cast
      field_simp
      ring
    rw [this]
    exact hs _)
  have t0 : (2 : ℂ) ^ g ≠ 0 := pow_ne_zero _ two_ne_zero
  have h_loc_19278 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η + 1 := by positivity
  obtain ⟨S, N, hN, bN⟩ := integral_polynomial_hypothesis_of_aux_conditions _ _ _ k _ (|C| * ((Module.finrank ℚ k + 1) * η + 1)) 𝔩 q
    ((d0 _ _ _ _ _ t0).1 ((d0 _ _ _ _ s s0).1 T)) D (finite_bound_of_coefficient_norm g).1 (by positivity)
    (fun i j => by
      rw [Matrix.neg_apply, abs_neg]
      exact (blo_104 i j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) x0))
    (fun A hA => ((lie_normalizer_reduction_1 g 𝔩 τ).2 hl.1).2.1 A hA)
    (fun x hx 𝔪 h => sInf_le (s := {𝔥 : Lie g | complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔥}) (neg_mem_iff.1 h) (hl.2.1 hx)) hq
    ((d0 _ _ (-complex_of_rooted_direction_system τ) _ _ t0).2.2 _ _ ((d0 _ _ (-complex_of_rooted_direction_system τ) _ s s0).2.2 _ _ fun σ hσ N is_compatible_lie_extension => by
      obtain ⟨u, mk, h4⟩ := g1 τ k σ hk hσ
      have exists_monic_division_degree_bound : (N : ℤ) ∣ ((2 * N ^ 2 : ℕ) : ℤ) := ⟨2 * N, by push_cast; ring⟩
      refine ⟨_, (lift_compatibility_of_intertwining g σ τ u N mk is_compatible_lie_extension).1, fun ψ h i j => exists_monic_division_degree_bound.trans (g2 g σ τ u mk h4 _ (by positivity) ψ h i j),
        fun x hx => ?_⟩
      exact ((lift_compatibility_of_intertwining g σ τ u _ mk (by positivity)).2 𝔩 hl x hx).imp fun y h => ⟨h.1, fun i j => exists_monic_division_degree_bound.trans (h.2 i j)⟩))
  obtain ⟨N', cN, hN'⟩ := matrix_bound_of_auxiliary_estimates 𝔩 τ N _ hr hl hN bN S
  refine ⟨N', cN, hN'.trans ?_⟩
  have p2 : 2 ≤ Module.finrank ℚ k + η + 2 := by linarith
  have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have valuation_bound_polynomial_eval : η ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have base_bound_of_witness : (Module.finrank ℚ k + 1) * η + 1 ≤ (Module.finrank ℚ k + η + 2) ^ 2 := by nlinarith
  generalize Module.finrank ℚ k + η + 2 = p at p2 pd valuation_bound_polynomial_eval base_bound_of_witness ⊢
  have p1 : 2 ≤ p ^ 1 := by simpa
  have exists_factorial_unit_bound : (2 : ℝ) ^ n ≤ p ^ n := pow_le_pow_left₀ (by norm_num) p2 n
  have symmetric_shear_conjugation : (0 : ℝ) ≤ g + Fintype.card (power_series_order_ideal g) := by positivity
  refine pow_le_pow_mul_of_le_pow_1 (by positivity) (add_le_pow_add_succ_1 p2 (pow_le_pow_mul_of_le_pow_1 (by positivity) (add_le_pow_add_succ_1 p2 (add_le_pow_add_succ_1 p2
    (add_le_pow_add_succ_1 p2 pd ?_) ?_) p1) _) p1) _
  · rw [add_assoc]
    exact add_le_pow_add_succ_1 p2 valuation_bound_polynomial_eval (by linarith [abs_nonneg C])
  · rw [pow_add]
    exact mul_le_mul (by linarith) base_bound_of_witness x0 (by positivity)

theorem abs_cast_sum_mul_le {κ : Type} [Fintype κ] {f : κ → ℤ} {b : ℤ} (h : ∀ i, |f i| ≤ b) :
    |∑ i, f i| ≤ Fintype.card κ * b :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun q _ => h q).trans_eq (by simp))

theorem trace_square_bound {g : ℕ} (v : HomogeneousDerivationPolynomial g ℤ) {b : ℤ} (wed_100 : ∀ p q, |v p q| ≤ b) :
    |(cont_diff_at_complex_linear_apply v (J (Fin g) ℤ) * cont_diff_at_complex_linear_apply v (J (Fin g) ℤ)).trace| ≤ Fintype.card (power_series_order_ideal g) ^ 6 * b ^ 2 := by
  have blo_104 : ∀ i j, |J (Fin g) ℤ i j| ≤ 1 := by
    rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have ht : ∀ i j, |cont_diff_at_complex_linear_apply v (J (Fin g) ℤ) i j| ≤ Fintype.card (power_series_order_ideal g × power_series_order_ideal g) * b := fun i j => by
    rw [cont_diff_at_complex_linear_apply, of_apply]
    refine abs_cast_sum_mul_le fun q => ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (blo_104 _ _)).trans (wed_100 _ _)
  generalize cont_diff_at_complex_linear_apply v (J (Fin g) ℤ) = t at ht
  simp only [Matrix.trace, diag_apply, mul_apply]
  refine (abs_cast_sum_mul_le fun i => abs_cast_sum_mul_le (b := (Fintype.card (power_series_order_ideal g × power_series_order_ideal g) * b) ^ 2) fun j => ?_).trans_eq ?_
  · rw [abs_mul, sq]
    exact mul_le_mul (ht i j) (ht j i) (abs_nonneg _) ((abs_nonneg _).trans (ht i j))
  · rw [Fintype.card_prod]
    push_cast
    ring

theorem elliptic_relation_descent {X A B C κ s : ℕ} (h : s ≤ (X + B * (A * X ^ 2) ^ 2 + 2) ^ κ) :
    C * s ≤ (X + 2) ^ (C + (B * A ^ 2 + 4 + 1) * κ) := by
  have k : ∀ n : ℕ, n < (X + 2) ^ n := fun n => Nat.lt_pow_self (by omega)
  rw [pow_add, pow_mul]
  refine Nat.mul_le_mul (k C).le (h.trans (Nat.pow_le_pow_left ?_ κ))
  have h1 : B * (A * X ^ 2) ^ 2 ≤ (X + 2) ^ (B * A ^ 2 + 4) := by
    rw [pow_add, show B * (A * X ^ 2) ^ 2 = B * A ^ 2 * X ^ 4 by ring]
    exact Nat.mul_le_mul (k _).le (Nat.pow_le_pow_left (by omega) 4)
  have h2 : X + 2 ≤ (X + 2) ^ (B * A ^ 2 + 4) := Nat.le_self_pow (by omega) _
  rw [pow_succ (X + 2)]
  nlinarith

theorem analytic_vanishing_condition_holds : analytic_vanishing_condition := by
  intro base red exists_square_decomposition_of_quartic lie_compatible_arithmetic_action lift_of_bounded_product g1 level_subgroup_of_matrix_and_polynomial t1 t2 matrix_submodule_bound_combined integral_base_of_positive_level valuation_of_lie_reduction_1 polynomial_criterion_of_valuation_reduction g
  obtain ⟨c, c0, red⟩ := red g
  refine backward_orbit_mono (polynomial_backward_orbit_and (base g c c0) (g1 g)) ?_
  rintro M hM ⟨⟨-, 𝒯, B⟩, g1⟩
  obtain ⟨C, lift_of_bounded_product⟩ := lift_of_bounded_product g c c0
  obtain ⟨A, hA⟩ := exists_nat_ge C
  obtain ⟨κ, matrix_submodule_bound_combined⟩ := matrix_submodule_bound_combined g c c0
  obtain ⟨C₄, integral_base_of_positive_level⟩ := integral_base_of_positive_level g M c 𝒯 B hM
  obtain ⟨κ', polynomial_criterion_of_valuation_reduction⟩ := polynomial_criterion_of_valuation_reduction g
  refine ⟨C₄ + (Fintype.card (power_series_order_ideal g) ^ 6 * A ^ 2 + 4 + 1) * κ + κ', fun τ₀ k h_arg_3991 X hk₀ h_lt_852 h_le_7118 sub_const_mul_ne_zero h_arg_8788 => ?_⟩
  obtain ⟨γ, hr⟩ := red τ₀ hk₀.1
  have hk := ((level_subgroup_of_matrix_and_polynomial g γ τ₀).2 M c 𝒯 k B hM hk₀).1
  obtain ⟨e1, e2, spe_100⟩ := lie_compatible_arithmetic_action g _ ((exists_square_decomposition_of_quartic g).2.1 γ).1
  obtain ⟨𝔫, exists_alg_equiv_of_fixed_values⟩ := e1 h_arg_3991
  have cm := (e2 τ₀ hk₀.1).1
  have inu_100 := ((spe_100 _ _ exists_alg_equiv_of_fixed_values).2.2 τ₀ hk₀.1).2.1 h_lt_852
  have de := (spe_100 _ _ exists_alg_equiv_of_fixed_values).2.1 γ rfl X h_arg_8788
  have exists_valuation_comparison_family := (spe_100 _ _ cm).1
  have fn := (spe_100 _ _ exists_alg_equiv_of_fixed_values).1
  rw [← (exists_square_decomposition_of_quartic g).1] at cm inu_100 exists_valuation_comparison_family
  have back := fun N h => inverse_action_action exists_square_decomposition_of_quartic γ hk₀.1 ▸ (level_subgroup_of_matrix_and_polynomial g γ⁻¹ (arithmeticAction_1 γ.1 τ₀)).1 N h
  have exists_uniform_adjoint_residual_bound : exists_derivation_over_algebraic_extension γ.1 * exists_derivation_over_algebraic_extension γ⁻¹.1 = 1 := mul_eq_one_comm.1 (inverse_matrix_mul_self γ)
  have le : 𝔫 ≤ subobject_of_weighted_submodule (arithmeticAction_1 γ.1 τ₀) := fun Y hY => by
    have e : exists_derivation_over_algebraic_extension γ.1 * (exists_derivation_over_algebraic_extension γ⁻¹.1 * Y * exists_derivation_over_algebraic_extension γ.1) * (exists_derivation_over_algebraic_extension γ.1)⁻¹ = Y := by
      rw [inv_eq_right_inv exists_uniform_adjoint_residual_bound, ← mul_assoc, ← mul_assoc, exists_uniform_adjoint_residual_bound, one_mul, mul_assoc, exists_uniform_adjoint_residual_bound, mul_one]
    exact e ▸ (cm _).1 (h_le_7118 ((exists_alg_equiv_of_fixed_values _).2 (e.symm ▸ hY)))
  have ne : 𝔫 ≠ ⊥ := by
    rintro rfl
    refine sub_const_mul_ne_zero (LieSubalgebra.toSubmodule_injective (Submodule.finrank_eq_zero.1 (fn.symm.trans ?_)))
    exact finrank_bot ℚ (upper_half_plane_relation g ℚ)
  generalize arithmeticAction_1 γ.1 τ₀ = τ at *
  obtain ⟨v, wed_100, complex_coordinate_components⟩ := lift_of_bounded_product 𝔫 τ X hr inu_100.1 de
  obtain ⟨τ₁, w, block_perturbation_estimate⟩ := t1 g 𝔫 τ X _ inu_100.1 de.1 (complex_coordinate_components _).1 (complex_coordinate_components _).2
  obtain ⟨S, cS, hS⟩ := matrix_submodule_bound_combined τ X (Fintype.card (power_series_order_ideal g) ^ 6 * (A * X ^ 2) ^ 2) hr
  have tr := trace_square_bound v (b := A * X ^ 2) fun p q => by
    exact_mod_cast (wed_100 p q).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  obtain ⟨k₁, i₁, d₁⟩ := integral_base_of_positive_level τ₁ k S hk.2.1 hk.2.2.1 fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk hσ
    obtain ⟨h_arg_8307, t', τ', u', a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := t2 g σ τ τ₁ u 𝔫 _ X mk inu_100 de w block_perturbation_estimate
    obtain ⟨δ, hδ⟩ := red τ' le_one_sub_inv_mul.tgt
    exact ⟨τ', u', δ, le_one_sub_inv_mul, hS h_arg_8307 t' τ' δ a1 a2 a3 iterate_two_pow_le_ack (by rw [iterate_ack_le_higher_ack]; exact_mod_cast tr) hδ⟩
  refine ⟨τ₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ ((elliptic_relation_descent cS).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))), exists_valuation_comparison_family ▸ Submodule.finrank_lt_finrank_of_lt
      (s := (subobject_of_weighted_submodule τ₁).toSubmodule) (t := (subobject_of_weighted_submodule τ).toSubmodule) (valuation_of_lie_reduction_1 g 𝔫 _ τ τ₁ inu_100 le ne w block_perturbation_estimate), fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := polynomial_criterion_of_valuation_reduction 𝔫 τ τ₁ X N₁ inu_100.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

end SiegelGeometry.finite_place_chordal_distance_properties
