import P.ArithmeticComplexityBounds_M32193
import P.PrimeWindowBounds_M70215
import P.SixteenMulPowLe_M86499
import P.PrimeWindowBounds_M39810
import P.SmallErrorProductBound_M79145
import P.ModularFiniteSetEstimate_M63142

noncomputable section
namespace ExplicitBounds_1
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws MetricCone

def nonnegative_weight_condition_2 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : SubspaceScaleData d n)
  (𝔖 : Finset ℝ), (∀ z ∈ 𝔖, W.prime_family_weight_1 ^ 2 ≤ z ∧ z ≤ 2 * W.scale) →
  100 * (n : ℝ) * 𝔖.card ≤ W.prime_family_weight_1 ^ 3 →
  ∃ S : PrimeCutoffData d n, PrimeWindowBounds S W.index_2 W.scale W.prime_family_weight_1 ∧ S.sizes = 𝔖 ∧
    S.combined_degree_bound_4 = W.combined_degree_bound_4 ∧ S.exists_nonsingular_derivative_matrix = W.exists_nonsingular_derivative_matrix ∧ S.weight_eq = W.weight_eq

def finite_weight_condition_4 : Prop := prime_window_sdiff_card_and_member_bounds → prime_finset_estimate_7 → prime_finset_bound_condition →
  residue_finset_condition_2 → natural_number_bound_condition → nonnegative_weight_condition_2

private theorem quadratic_product_estimate {t X Y J c L : ℝ} (ht : 1 ≤ t) (hX : 4 * t ^ 19 ≤ X) (h_mem_1528 : 0 ≤ Y)
    (hY : Y ≤ J) (blo_104 : 8 * t ^ 31 ≤ J) (hc : c ≤ t ^ 2) (hL : X ≤ L) :
    2 * t ^ 2 * (X * Y + 2 * c * (X ^ 2 * t ^ 10)) ≤ L ^ 2 * J / t ^ 17 := by
  have h_loc_24386 : 0 ≤ X := le_trans (by positivity) hX
  have h_loc_16021 : 0 ≤ J := le_trans (by positivity) blo_104
  rw [le_div_iff₀ (by positivity)]
  have h1 : 2 * t ^ 19 * Y ≤ X / 2 * J := mul_le_mul (by linarith) hY h_mem_1528 (by linarith)
  have h2 : 4 * c * t ^ 29 ≤ J / 2 := by
    have : c * t ^ 29 ≤ t ^ 2 * t ^ 29 := mul_le_mul_of_nonneg_right hc (by positivity)
    linarith [show t ^ 2 * t ^ 29 = t ^ 31 by ring]
  have h3 : X ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ h_loc_24386 hL 2
  calc 2 * t ^ 2 * (X * Y + 2 * c * (X ^ 2 * t ^ 10)) * t ^ 17
        = X * (2 * t ^ 19 * Y) + X ^ 2 * (4 * c * t ^ 29) := by ring
    _ ≤ X * (X / 2 * J) + X ^ 2 * (J / 2) := by gcongr
    _ = X ^ 2 * J := by ring
    _ ≤ L ^ 2 * J := mul_le_mul_of_nonneg_right h3 h_loc_16021

private theorem power_sum_le_of_pow_le {t L : ℝ} {k : ℕ} (ht : 20 ≤ t) (hk : 15 ≤ k)
    (hL : t ^ k * t ^ 5 ≤ L) :
    2 * t ^ 2 * (3 + 2 * t ^ k) ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by
  have exc_101 : 0 < t := by linarith
  have h3 : t ^ 3 ≤ t ^ k := pow_le_pow_right₀ (by linarith) (by omega)
  have abv_100 : 6 * t ^ 2 ≤ t ^ k := by nlinarith [show t ^ 3 = t * t ^ 2 by ring, sq_nonneg t]
  calc 2 * t ^ 2 * (3 + 2 * t ^ k) ≤ 4 * t ^ 2 * t ^ k + t ^ k := by nlinarith
    _ = t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) := by field_simp
    _ ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by gcongr

theorem finite_weight_estimate_2 : finite_weight_condition_4 := by
  intro h_loc_17340 h_arg_3512 h_arg_14038 h_loc_2020 h_arg_13808 A d n W 𝔖 h𝔖 hcard
  have hL : PrimeSumParameters_2 n W.index_2 W.prime_index W.combined_degree_bound_4 W.scale W.prime_family_weight_1 :=
    W.fil_101
  have ht : (20 : ℝ) ≤ W.prime_family_weight_1 := by linarith [hL.parameter_bounds_1.2.1, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have mem_base_of_mem_dvr_localizations : 1 ≤ W.prime_family_weight_1 := by linarith
  have htJ : ∀ i ≤ 500, W.prime_family_weight_1 ^ i ≤ W.scale := fun i hi =>
    (pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by have := hL.twenty_le_base; omega)).trans hL.scale_pow_le_3
  have blo_104 : (361 : ℝ) ^ 2 ≤ W.scale := by
    nlinarith [pow_le_pow_left₀ (by norm_num) ht 4, htJ 4 (by norm_num)]
  have h_loc_16021 : 0 < W.scale := by linarith
  choose! y B hy using fun z (hz : z ∈ 𝔖) (j : Fin n) => h_arg_3512 W j z (h𝔖 z hz).1 (h𝔖 z hz).2
  set reduction_of_canonical_height_hypotheses := 𝔖.biUnion fun z => Finset.univ.biUnion fun j => B z j
  have h_loc_11503 : (reduction_of_canonical_height_hypotheses.card : ℝ) ≤ (finite_place_sum_bound W.scale : ℝ) / 50 + W.scale ^ 5 := by
    set X := 2 * W.prime_family_weight_1⁻¹ ^ 3 * finite_place_sum_bound W.scale + 2 * W.scale ^ 4
    have h1 : (reduction_of_canonical_height_hypotheses.card : ℝ) ≤ 𝔖.card * n * X := by
      calc (reduction_of_canonical_height_hypotheses.card : ℝ) ≤ ∑ z ∈ 𝔖, ∑ j, ((B z j).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
        _ ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, X :=
            Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => (hy z hz j).2.2.2.1
        _ = 𝔖.card * n * X := by simp [mul_assoc]
    have hm : (n : ℝ) * 𝔖.card * W.prime_family_weight_1⁻¹ ^ 3 ≤ 1 / 100 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have h_loc_10918 : (n : ℝ) * 𝔖.card ≤ W.scale / 100 := by linarith [htJ 3 (by norm_num)]
    have hP : (0 : ℝ) ≤ finite_place_sum_bound W.scale := Nat.cast_nonneg _
    calc (reduction_of_canonical_height_hypotheses.card : ℝ) ≤ 𝔖.card * n * X := h1
      _ = 2 * ((n * 𝔖.card * W.prime_family_weight_1⁻¹ ^ 3) * finite_place_sum_bound W.scale) +
          2 * ((n * 𝔖.card) * W.scale ^ 4) := by ring
      _ ≤ 2 * (1 / 100 * finite_place_sum_bound W.scale) + 2 * (W.scale / 100 * W.scale ^ 4) := by gcongr
      _ ≤ (finite_place_sum_bound W.scale : ℝ) / 50 + W.scale ^ 5 := by nlinarith [pow_pos h_loc_16021 5]
  obtain ⟨h_loc_2935, h_mem_156⟩ := h_loc_17340 W.scale blo_104 reduction_of_canonical_height_hypotheses h_loc_11503
  have mem : ∀ P ∈ prime_window_1 W.scale \ reduction_of_canonical_height_hypotheses, P ∈ prime_window_1 W.scale :=
    fun P hP => (Finset.mem_sdiff.1 hP).1
  have hK := h_arg_13808 W
  have homogeneous_pred : W.prime_family_weight_1 ^ W.index_2 ≤ (scale_index_1 W.index_2 W.scale : ℝ) := Nat.le_ceil _
  refine ⟨{
    combined_degree_bound_4 := W.combined_degree_bound_4
    uniform_box_bounds_1 := W.uniform_box_bounds_1
    finite_place_sum_bound := prime_window_1 W.scale \ reduction_of_canonical_height_hypotheses
    scale_power_ceiling := ⌈W.scale ^ 10⌉₊
    log_scale := 11 * W.prime_family_weight_1
    member_conditions_eq := fun P hP => ⟨(h_mem_156 P (mem P hP)).2.2.1, (h_mem_156 P (mem P hP)).2.2.2⟩
    lam := scale_index_1 W.index_2 W.scale
    κ := exists_integral_lift_of_integer W.scale W.prime_window_values
    κ₁ := frequency_weight_1 W.scale W.prime_window_values
    κ' := Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.scale) W.prime_window_values
    parameter_nonneg_4 := le_trans (by positivity) hK.1
    prime_scale := W.prime_scale
    exists_nonsingular_derivative_matrix := W.exists_nonsingular_derivative_matrix
    weight_eq := W.weight_eq
    local_bound := fun P hP => (h_loc_2020 W P (mem P hP)).1
    local_estimate := fun P hP => (h_loc_2020 W P (mem P hP)).2.2.2
    isExact := fun P hP => (h_loc_2020 W P (mem P hP)).2.1
    local_bound_1 := fun P hP => (h_loc_2020 W P (mem P hP)).2.2.1
    prime_sum_term := W.prime_sum_term
    stable_lift_of_fibre_and_high := fun P hP => (h_arg_14038 W).1 P (mem P hP)
    sizes := 𝔖
    nonneg_of_sq_le := fun z hz => (sq_nonneg _).trans (h𝔖 z hz).1
    characteristic_vector := W.characteristic_vector
    finite_prime_scale := W.finite_prime_scale
    prime_sum_constant_1 := W.prime_sum_constant_1
    prime_quadratic_power_scale := W.prime_quadratic_power_scale
    weight_eq_inv_scale_pow := W.scale⁻¹ ^ 4
    lift := y
    lift_spec := fun z hz j => by
      obtain ⟨h1, h2, h3, -, h5⟩ := hy z hz j
      refine ⟨h1, h2, h3, fun P hP => h5 P (mem P hP) fun h_loc_24806 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, h_loc_24806⟩⟩
    unimodular_lift_bound_2 := ⌊W.scale ^ (1 / 4 : ℝ)⌋₊
    height_error_term := W.scale ^ 3
    η := W.scale⁻¹ ^ 2
    le_floor_1 := Nat.le_floor <| by
      rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith) (by norm_num)
    inv_sq_pos := by positivity }, ?_, rfl, rfl, rfl, rfl⟩
  refine
    { prime_card_lower_bound := h_loc_2935
      membership_witness_eq := fun P hP => ⟨(h_mem_156 P (mem P hP)).1, (h_mem_156 P (mem P hP)).2.1⟩
      scale_power_ceiling := Nat.le_ceil _
      log_scale := rfl
      combined_degree_bound_4 := hL.parameter_bounds_1.2.2
      lam := NNReal.coe_natCast _
      int_to_lex_product := by dsimp only; exact_mod_cast hK
      prime_scale := ?_
      prime_sum_term := fun k s hk hs0 hs => by dsimp only; exact_mod_cast (h_arg_14038 W).2 k s hk hs0 hs
      characteristic_vector := Nat.floor_le (by positivity)
      finite_prime_scale := rfl
      prime_sum_constant_1 := ?_
      prime_quadratic_power_scale := ?_
      weight_eq_inv_scale_pow := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      unimodular_lift_bound_2 := rfl
      height_error_term := rfl
      η := rfl }
  · simp only [SubspaceScaleData.prime_scale, weight_pairing_of_twisted_conjugacy, NNReal.coe_natCast, SubspaceScaleData.prime_family_weight_1]
    exact ⟨by positivity, le_of_eq (by ring)⟩
  · simp only [SubspaceScaleData.prime_sum_constant_1, NNReal.coe_natCast]
    have h0 := W.uniform_box_bounds_1.nonneg
    refine ⟨by positivity, ?_⟩
    have hX : 4 * W.prime_family_weight_1 ^ 19 ≤ W.prime_family_weight_1 ^ W.index_2 := by
      calc 4 * W.prime_family_weight_1 ^ 19 ≤ W.prime_family_weight_1 * W.prime_family_weight_1 ^ 19 := by gcongr; linarith
        _ = W.prime_family_weight_1 ^ 20 := by ring
        _ ≤ W.prime_family_weight_1 ^ W.index_2 := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations hL.twenty_le_base
    have h_loc_9582 : 8 * W.prime_family_weight_1 ^ 31 ≤ W.scale := by
      calc 8 * W.prime_family_weight_1 ^ 31 ≤ W.prime_family_weight_1 * W.prime_family_weight_1 ^ 31 := by gcongr; linarith
        _ = W.prime_family_weight_1 ^ 32 := by ring
        _ ≤ W.scale := htJ 32 (by norm_num)
    convert quadratic_product_estimate mem_base_of_mem_dvr_localizations hX (by positivity) hL.pow_le_budget h_loc_9582 hL.parameter_bounds_1.2.2 homogeneous_pred
      using 2
    ring
  · simp only [SubspaceScaleData.prime_quadratic_power_scale, NNReal.coe_natCast]
    have hb := hL.twenty_le_base
    refine power_sum_le_of_pow_le ht (by omega) ?_
    rwa [← pow_add, Nat.sub_add_cancel (by omega)]

theorem finite_set_selection : nonnegative_weight_condition_2 :=
  finite_weight_estimate_2 (finite_prime_estimate finite_prime_comparison)
    (prime_set_selection prime_set_bound_2) (prime_set_comparison prime_finset_bound_holds)
    modular_finite_set_estimate natural_number_bound_holds

end ExplicitBounds_1
