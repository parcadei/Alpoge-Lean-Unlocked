import P.FlatUltrafilterModel_M36416
import P.FiniteSumRealBound_M53846

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimeSums.FlatUltrafilterModel
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws MetricCone

theorem quadratic_error_le_scaled_square (t X Y J c L : ℝ) (t1 : 1 ≤ t) (hX : 4 * t ^ 19 ≤ X) (h_mem_1528 : 0 ≤ Y) (hY : Y ≤ J)
    (blo_104 : 8 * t ^ 31 ≤ J) (hc0 : 0 ≤ c) (hc : c ≤ t ^ 2) (hL : X ≤ L) :
    2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) ≤ L ^ 2 * J / t ^ 17 := by
  have sum_vanishes_iff_on_uniqueness_sets : 0 < t := by linarith
  have h_lt_260 : 0 < t ^ 17 := pow_pos sum_vanishes_iff_on_uniqueness_sets 17
  have first_variable_not_mem_ideal : 0 ≤ X := le_trans (by positivity) hX
  have complex_block_matrix : 0 ≤ J := le_trans (by positivity) blo_104
  rw [le_div_iff₀ h_lt_260]
  have a1 : 2 * t ^ 19 * X * Y ≤ X * X * J / 2 := by
    have h1 : 2 * t ^ 19 * Y ≤ X / 2 * J := mul_le_mul (by linarith) hY h_mem_1528 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 first_variable_not_mem_ideal]
  have a2 : 4 * c * t ^ 29 * X * X ≤ X * X * J / 2 := by
    have h2 : 4 * c * t ^ 29 ≤ J / 2 := by
      have : c * t ^ 29 ≤ t ^ 2 * t ^ 29 := mul_le_mul_of_nonneg_right hc (by positivity)
      have e : t ^ 2 * t ^ 29 = t ^ 31 := by ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg first_variable_not_mem_ideal first_variable_not_mem_ideal)]
  have a3 : X * X ≤ L ^ 2 := by rw [sq]; exact mul_le_mul hL hL first_variable_not_mem_ideal (first_variable_not_mem_ideal.trans hL)
  calc 2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) * t ^ 17
        = 2 * t ^ 19 * X * Y + 4 * c * t ^ 29 * X * X := by ring
    _ ≤ X * X * J := by linarith
    _ ≤ L ^ 2 * J := mul_le_mul_of_nonneg_right a3 complex_block_matrix

theorem power_error_le_scaled_length (t L : ℝ) (k : ℕ) (h_loc_10824 : 20 ≤ t) (hk : 15 ≤ k) (hL : t ^ k * t ^ 5 ≤ L) :
    2 * t ^ 2 * (3 + 2 * t ^ k) ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by
  have sum_vanishes_iff_on_uniqueness_sets : 0 < t := by linarith
  have q : 0 ≤ 4 / t ^ 3 + 1 / t ^ 5 := by positivity
  have e : t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) = 4 * t ^ 2 * t ^ k + t ^ k := by
    field_simp
  have integer_matrix_certificate_spec : 6 * t ^ 2 ≤ t ^ k := by
    have h3 : t ^ 3 ≤ t ^ k := pow_le_pow_right₀ (by linarith) (by omega)
    have spe_100 : t ^ 3 = t * t ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_right h_loc_10824 (sq_nonneg t)]
  calc 2 * t ^ 2 * (3 + 2 * t ^ k) ≤ t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) := by rw [e]; nlinarith
    _ ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := mul_le_mul_of_nonneg_right hL q

theorem prime_residue_class_theorem : prime_congruence_of_residue_and_bounds := by
  intro h_loc_17340 h_loc_11844 h_loc_3918 int_109 hK A d n W 𝔖 h𝔖 hc
  have hB := W.contains_special_linear_2
  have h_loc_10824 : (20 : ℝ) ≤ W.t := by
    have h := hB.parameter_bounds_1.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    show (20 : ℝ) ≤ W.t
    linarith
  have t0 : 0 ≤ W.t := by linarith
  have t1 : 1 ≤ W.t := by linarith
  have tpos : 0 < W.t := by linarith
  have tb : W.t ^ (10 * (W.b + 30)) ≤ W.J := hB.scale_pow_le_3
  have symplectic_pairing_from_rows : ∀ i : ℕ, i ≤ 500 → W.t ^ i ≤ W.J := fun i hi =>
    (pow_le_pow_right₀ t1 (by have := hB.twenty_le_base; omega)).trans tb
  have h_loc_14508 : 0 < W.J := by have := hB.twenty_le_index; linarith
  have hJ1 : 1 ≤ W.J := by have := hB.twenty_le_index; linarith
  have h_loc_17909 : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) h_loc_10824 4
    have := symplectic_pairing_from_rows 4 (by norm_num)
    norm_num at h4 ⊢
    linarith
  have h_le_2093 : W.t ^ 2 ≤ 2 * W.J := by have := symplectic_pairing_from_rows 2 (by norm_num); linarith
  have h_le_2820 : W.t ^ 3 ≤ W.J := symplectic_pairing_from_rows 3 (by norm_num)
  have F : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.M.F) (B : Finset Nat.Primes), W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J →
      (A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y W.prime_power_level ∧ d.D y ≤ (1 + W.residue_constant_3) * ((j : ℕ) + 1) * exists_integral_lift_of_integer W.t W.Λ * z + W.prime_residue_constant_1 ∧
      (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * finite_place_sum_bound W.J + 2 * W.J ^ 4 ∧
      ∀ P ∈ ExplicitBounds_1.prime_window_1 W.J, P ∉ B → ∃ E, ExplicitBounds_1.modular_event_bound ((P : ℕ) ^ n) (fun _ : Unit => PrimeLocalAnalysis.sized_of_auxiliary_bounds z 0) E (W.J⁻¹ ^ 4) ∧
        dist (A.map_105 P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.residue_constant) := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := h_loc_11844 W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := h_loc_11844 W j (W.t ^ 2) le_rfl h_le_2093
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B h_mem_824 using F
  set Ball : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j with h_le_872
  have h_loc_9308 : (Ball.card : ℝ) ≤ (finite_place_sum_bound W.J : ℝ) / 50 + W.J ^ 5 := by
    set X : ℝ := 2 * W.t⁻¹ ^ 3 * finite_place_sum_bound W.J + 2 * W.J ^ 4 with hX
    have h1 : Ball.card ≤ ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
    have h2 : (((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ)) : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, X := by
      push_cast
      exact Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => (h_mem_824 z j (h𝔖 z hz)).2.2.2.1
    have h3 : (∑ z ∈ 𝔖, ∑ _j : Fin n, X) = (𝔖.card : ℝ) * n * X := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have height_affine_pair_le : W.t ^ 3 * W.t⁻¹ ^ 3 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ tpos.ne', one_pow]
    have h_le_863 : 0 ≤ W.t⁻¹ ^ 3 := pow_nonneg (inv_nonneg.2 t0) 3
    have e1 : (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ 1 / 100 := by
      calc (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ (W.t ^ 3 / 100) * W.t⁻¹ ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) h_le_863
        _ = (W.t ^ 3 * W.t⁻¹ ^ 3) / 100 := by ring
        _ = 1 / 100 := by rw [height_affine_pair_le]
    have h_loc_10918 : (n : ℝ) * 𝔖.card ≤ W.J / 100 := by linarith
    have e2 : (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) ≤ W.J / 100 * (2 * W.J ^ 4) :=
      mul_le_mul_of_nonneg_right h_loc_10918 (by positivity)
    have hP0 : (0 : ℝ) ≤ finite_place_sum_bound W.J := Nat.cast_nonneg _
    have spe_100 := mul_le_mul_of_nonneg_right e1 hP0
    have polynomial_matrix_identity_and_normalization : 0 ≤ W.J ^ 5 := by positivity
    calc (Ball.card : ℝ) ≤ (𝔖.card : ℝ) * n * X := by
          rw [← h3]; exact le_trans (by exact_mod_cast h1) h2
      _ = 2 * ((n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 * finite_place_sum_bound W.J) + (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) := by
          rw [hX]; ring
      _ ≤ (finite_place_sum_bound W.J : ℝ) / 50 + W.J ^ 5 := by nlinarith
  obtain ⟨hcard, h_mem_156⟩ := h_loc_17340 W.J h_loc_17909 Ball h_loc_9308
  have hsub : ∀ P ∈ ExplicitBounds_1.prime_window_1 W.J \ Ball, P ∈ ExplicitBounds_1.prime_window_1 W.J := fun P hP => (Finset.mem_sdiff.1 hP).1
  have hl : ((scale_index_1 W.b W.t : ℝ≥0) : ℝ) = ((scale_index_1 W.b W.t : ℕ) : ℝ) := NNReal.coe_natCast _
  have homogeneous_pred : W.t ^ W.b ≤ ((scale_index_1 W.b W.t : ℕ) : ℝ) := Nat.le_ceil _
  have hKW := hK W
  have c0 : 0 ≤ W.c₀ := W.hA.nonneg
  refine ⟨{
    combined_degree_bound_4 := W.c₀
    uniform_box_bounds_1 := W.hA
    finite_place_sum_bound := ExplicitBounds_1.prime_window_1 W.J \ Ball
    scale_power_ceiling := ⌈W.J ^ 10⌉₊
    log_scale := 11 * W.t
    member_conditions_eq := fun P hP => ⟨(h_mem_156 P (hsub P hP)).2.2.1, (h_mem_156 P (hsub P hP)).2.2.2.trans (by linarith [hB.derivation_bound_of_gauss_valuation])⟩
    lam := (scale_index_1 W.b W.t : ℝ≥0)
    κ := exists_integral_lift_of_integer W.t W.Λ
    κ₁ := frequency_weight_1 W.t W.Λ
    κ' := Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.t) W.Λ
    parameter_nonneg_4 := le_trans (by positivity) hKW.1
    prime_scale := W.prime_residue_constant_2
    exists_nonsingular_derivative_matrix := W.ζ
    weight_eq := W.ζ'
    local_bound := fun P hP => (int_109 W P (hsub P hP)).1
    local_estimate := by
      intro P hP
      exact (int_109 W P (hsub P hP)).2.2.2
    isExact := fun P hP => (int_109 W P (hsub P hP)).2.1
    local_bound_1 := by
      intro P hP
      exact (int_109 W P (hsub P hP)).2.2.1
    prime_sum_term := W.ultrafilter_residue_scale
    stable_lift_of_fibre_and_high := by
      intro P hP
      exact (h_loc_3918 W).1 P (hsub P hP)
    sizes := 𝔖
    nonneg_of_sq_le := fun z hz => le_trans (pow_nonneg t0 2) (h𝔖 z hz).1
    characteristic_vector := W.prime_power_level
    finite_prime_scale := W.residue_constant_3
    prime_sum_constant_1 := W.prime_residue_constant_1
    prime_quadratic_power_scale := W.residue_constant
    weight_eq_inv_scale_pow := W.J⁻¹ ^ 4
    lift := y
    lift_spec := by
      intro z hz j
      obtain ⟨h1, h2, h3, -, h5⟩ := h_mem_824 z j (h𝔖 z hz)
      refine ⟨h1, h2, h3, fun P hP => h5 P (hsub P hP) fun h_loc_24806 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, h_loc_24806⟩⟩
    unimodular_lift_bound_2 := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    height_error_term := W.J ^ 3
    η := W.J⁻¹ ^ 2
    le_floor_1 := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    inv_sq_pos := pow_pos (inv_pos.2 h_loc_14508) 2 }, ?_, rfl, rfl, rfl, rfl⟩
  refine
    { prime_card_lower_bound := hcard
      membership_witness_eq := fun P hP => ⟨(h_mem_156 P (hsub P hP)).1, (h_mem_156 P (hsub P hP)).2.1⟩
      scale_power_ceiling := Nat.le_ceil _
      log_scale := rfl
      combined_degree_bound_4 := hB.parameter_bounds_1.2.2
      lam := ?_
      int_to_lex_product := ?_
      prime_scale := ?_
      prime_sum_term := ?_
      characteristic_vector := Nat.floor_le (pow_nonneg t0 _)
      finite_prime_scale := rfl
      prime_sum_constant_1 := ?_
      prime_quadratic_power_scale := ?_
      weight_eq_inv_scale_pow := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      unimodular_lift_bound_2 := rfl
      height_error_term := rfl
      η := rfl }
  · show ((scale_index_1 W.b W.t : ℝ≥0) : ℝ) = ((⌈W.t ^ W.b⌉₊ : ℕ) : ℝ)
    rw [hl]
  · show ((scale_index_1 W.b W.t : ℝ≥0) : ℝ) ^ 2 / 3 ≤ exists_integral_lift_of_integer W.t W.Λ ∧ exists_integral_lift_of_integer W.t W.Λ ≤ Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.t) W.Λ ∧
      Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.t) W.Λ ≤ (1 + 3 / W.t ^ 2) * exists_integral_lift_of_integer W.t W.Λ ∧
      Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.t) W.Λ ≤ 2 / 5 * ((scale_index_1 W.b W.t : ℝ≥0) : ℝ) ^ 2
    rw [hl]
    exact hKW
  · show 0 ≤ W.prime_residue_constant_2 ∧ W.prime_residue_constant_2 ≤ √(2 * n) * ((scale_index_1 W.b W.t : ℝ≥0) : ℝ) / W.t ^ 2
    rw [hl]
    unfold FlatUltrafilterModel.prime_residue_constant_2 weight_pairing_of_twisted_conjugacy
    refine ⟨by positivity, le_of_eq ?_⟩
    show √(2 * n) * W.t⁻¹ ^ 2 * ((scale_index_1 W.b W.t : ℕ) : ℝ) =
      √(2 * n) * ((scale_index_1 W.b W.t : ℕ) : ℝ) / W.t ^ 2
    ring
  · intro k s hk hs0 hs
    show 0 ≤ W.ultrafilter_residue_scale k s ∧ W.ultrafilter_residue_scale k s ≤ n * ((scale_index_1 W.b W.t : ℝ≥0) : ℝ) ^ 2 / (2 * W.t ^ 2)
    rw [hl]
    exact (h_loc_3918 W).2 k s hk hs0 hs
  · show 0 ≤ W.prime_residue_constant_1 ∧ W.prime_residue_constant_1 ≤ ((scale_index_1 W.b W.t : ℝ≥0) : ℝ) ^ 2 * W.J / W.t ^ 17
    rw [hl]
    have eA : W.prime_residue_constant_1 = 2 * W.t ^ 2 * (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
      unfold FlatUltrafilterModel.prime_residue_constant_1
      ring
    rw [eA]
    refine ⟨by positivity, ?_⟩
    have hX : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
      have h_le_6587 : W.t ^ 20 ≤ W.t ^ W.b := pow_le_pow_right₀ t1 (by have := hB.twenty_le_base; omega)
      have h_loc_4145 := pow_nonneg t0 19
      calc 4 * W.t ^ 19 ≤ 20 * W.t ^ 19 := by linarith
        _ ≤ W.t * W.t ^ 19 := mul_le_mul_of_nonneg_right h_loc_10824 h_loc_4145
        _ = W.t ^ 20 := by ring
        _ ≤ W.t ^ W.b := h_le_6587
    have h_loc_275 : 8 * W.t ^ 31 ≤ W.J := by
      have h32 := symplectic_pairing_from_rows 32 (by norm_num)
      have h31 := pow_nonneg t0 31
      calc 8 * W.t ^ 31 ≤ 20 * W.t ^ 31 := by linarith
        _ ≤ W.t * W.t ^ 31 := mul_le_mul_of_nonneg_right h_loc_10824 h31
        _ = W.t ^ 32 := by ring
        _ ≤ W.J := h32
    exact quadratic_error_le_scaled_square W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ t1 hX (pow_nonneg t0 _) hB.pow_le_budget h_loc_275 c0 hB.parameter_bounds_1.2.2 homogeneous_pred
  · show W.residue_constant ≤ ((scale_index_1 W.b W.t : ℝ≥0) : ℝ) * (4 / W.t ^ 3 + 1 / W.t ^ 5)
    rw [hl]
    unfold FlatUltrafilterModel.residue_constant
    have h_le_8493 : 5 ≤ W.b := by have := hB.twenty_le_base; omega
    refine power_error_le_scaled_length W.t _ (W.b - 5) h_loc_10824 (by have := hB.twenty_le_base; omega) ?_
    rw [← pow_add, Nat.sub_add_cancel h_le_8493]
    exact homogeneous_pred

end w_arith.E.PrimeSums.FlatUltrafilterModel
