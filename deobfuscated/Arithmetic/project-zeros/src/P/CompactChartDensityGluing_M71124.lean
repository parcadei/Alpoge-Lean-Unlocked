module

public import P.CurvePointBoundOfAuxiliaryBounds_M61071

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FiniteFamily_1

variable {V : Val} {DifferentialGeneratingSystem : Frame} {x c c₂ C C' T h i₀ i₁ v₀ K n : ℕ}

def compact_chart_density_gluing (W k : ℕ) : ℕ := W * 2 ^ (2 * k) * (k + 1)

def IterateUpperBound (V : Val) (DifferentialGeneratingSystem : Frame) (T h i₀ i₁ K b μ e A E D k₀ W₀ v₁ : ℕ) : Prop :=
  ∀ i W k, i₀ ≤ i → k₀ < k → k ≤ T → W₀ ≤ W → v₁ ≤ compact_chart_density_gluing W k → D * compact_chart_density_gluing W k ≤ 2 ^ T →
    ∃ W', W ≤ W' ∧ compact_chart_density_gluing W k ≤ compact_chart_density_gluing W' (k / μ) ∧ 2 * compact_chart_density_gluing W' (k / μ) ≤ A * compact_chart_density_gluing W k ∧
      ∀ p : FiniteCountingParameters, i + (p.f670928 + E) ≤ i₁ → finite_size_condition_1 DifferentialGeneratingSystem T h (i + e) p W' (2 ^ (2 * (k / μ))) (b * (k / μ)) →
        finite_size_condition_1 DifferentialGeneratingSystem T h i (p + bilinear_operation_bound K E (D * compact_chart_density_gluing W k)) W (2 ^ (2 * k)) (b * k)

lemma coprime_log_growth_estimate {γ L k k' : ℕ} (h_ne_zero_397 : 0 < γ) (h_loc_19327 : 0 < L) (h : L * γ ≤ 2 ^ k') (hk : k' ≤ k) :
    ∃ B G, 0 < B ∧ 0 < G ∧ L * 2 ^ k' ≤ B ∧ γ * B ≤ 2 ^ (2 * k') ∧
      G * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) ∧ 4 * 2 ^ (2 * k) ≤ G * (γ * B) ∧
      G * (γ * B) ≤ 8 * 2 ^ (2 * k) := by
  have hM : γ ≤ 2 ^ (2 * k') := (Nat.le_mul_of_pos_left γ h_loc_19327).trans
    (h.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have e : 2 ^ (2 * (k - k') + 3) * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) := by
    rw [← pow_add, show 2 * (k - k') + 3 + 2 * k' = 2 * k + 3 by omega, pow_add]; ring
  have hb : γ ≤ γ * (2 ^ (2 * k') / γ) := Nat.le_mul_of_pos_right γ (Nat.div_pos hM h_ne_zero_397)
  have hm := Nat.div_add_mod (2 ^ (2 * k')) γ
  have hl := Nat.mod_lt (2 ^ (2 * k')) h_ne_zero_397
  have hd := Nat.mul_div_le (2 ^ (2 * k')) γ
  refine ⟨2 ^ (2 * k') / γ, 2 ^ (2 * (k - k') + 3), Nat.div_pos hM h_ne_zero_397, by positivity,
    (Nat.le_div_iff_mul_le h_ne_zero_397).2 ?_, hd, e, ?_, ?_⟩
  · rw [two_mul, pow_add]; linarith [Nat.mul_le_mul_left (2 ^ k') h]
  · nlinarith [Nat.mul_le_mul_left (2 ^ (2 * (k - k') + 3))
      (show 2 ^ (2 * k') ≤ 2 * (γ * (2 ^ (2 * k') / γ)) by linarith)]
  · rw [← e]; exact Nat.mul_le_mul_left _ hd

def finite_configuration_bound_2 (C μ : ℕ) : ℕ := 2 * μ * curve_point_bound_of_auxiliary_bounds C + 1

lemma auxiliary_scale_bounds_1 {μ X k k' : ℕ} (mu_ne_zero : 0 < μ) (com_109 : 0 < k') (h1 : μ * k' ≤ k) (h2 : k ≤ 2 * μ * k')
    (hX : (4 * curve_point_bound_of_auxiliary_bounds C + 2) * μ ≤ X) : curve_point_bound_of_auxiliary_bounds C * k + 1 ≤ finite_configuration_bound_2 C μ * k' ∧
      finite_configuration_bound_2 C μ * k' + curve_point_bound_of_auxiliary_bounds C * k + 1 ≤ X * k' ∧
      finite_configuration_bound_2 C μ * (k' + 1) ≤ 2 * (2 * curve_point_bound_of_auxiliary_bounds C + 1) * (k + 1) := by
  unfold finite_configuration_bound_2
  generalize curve_point_bound_of_auxiliary_bounds C = c at *
  have le_one_sub_inv_mul : μ ≤ μ * k' := Nat.le_mul_of_pos_right μ com_109
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.mul_le_mul_left c h1, Nat.mul_le_mul_left c h2,
    Nat.mul_le_mul_right k' hX, Nat.mul_le_mul_left c (le_one_sub_inv_mul.trans h1)]

set_option maxHeartbeats 1000000 in
lemma hom_congruence_of_trace_nondegenerate (H : weighted_norm_bound_descent x c c₂ C) (H' : WronskianValuationBounds x C C') (E : frame_parameter_condition V DifferentialGeneratingSystem x C T h i₀ i₁ v₀ K n)
    (c1 : 1 ≤ c) (complex_of_rooted_direction_system : c ≤ x) (xC : x ≤ C) (h_arg_3446 : 1 ≤ c₂) {r μ l w₀ Λ κ k₀ W₀ v₁ : ℕ} (tendsto_inv_pow_at_top_zero : 0 < r)
    (mu_ne_zero : 0 < μ) (hX : (4 * curve_point_bound_of_auxiliary_bounds C + 2) * μ ≤ x ^ r) (hl : Nat.log 2 T + 3 ≤ l) (hn : n ∣ w₀)
    (hw₀ : C' * (7 * T) ^ 5 ≤ w₀) (hT₀ : T ≤ w₀) (hΛ : eta_100 (x ^ l * w₀ * (x ^ r * (curve_point_bound_of_auxiliary_bounds C * T))) ≤ Λ)
    (hκ : κ * μ ≤ k₀) (h_le_1469 : n ≤ κ) (h_loc_17468 : r * C + 1 ≤ κ)
    (h_le_4497 : finite_configuration_bound_2 C μ * (4 * (x ^ l * w₀) * c₂ ^ r) ≤ 2 ^ κ) (hW₁ : 2 ^ (T / 2 + C) ≤ W₀)
    (hW₂ : 2 ^ (T / 2 + C') ≤ W₀) (hv₁ : (C' + 1) * v₀ ≤ v₁) :
    IterateUpperBound V DifferentialGeneratingSystem T h i₀ i₁ K (curve_point_bound_of_auxiliary_bounds C) μ (3 * r) (32 * (2 * curve_point_bound_of_auxiliary_bounds C + 1) * c ^ r) (3 * r + 3 * l)
      ((r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * (8 * finite_configuration_bound_2 C μ * x ^ r * curve_point_bound_of_auxiliary_bounds C)) k₀ W₀ v₁ := by
  intro i W k hi hk h_mem_1543 hW wed_100 hD
  have n0 := E.2.2.2.1
  have K0 := E.2.2.2.2.2.1
  have h_loc_20097 := E.2.2.1
  have x0 : 0 < x := by omega
  have ValuationPullbackBounds := Nat.pow_le_pow_left complex_of_rooted_direction_system r
  have h_lt_488 : 0 < c ^ r := pow_pos (by omega) r
  have rational_matrix_subspace_power_bounds : 0 < c₂ ^ r := pow_pos (by omega) r
  have h_le_320 : 60 ≤ curve_point_bound_of_auxiliary_bounds C := by unfold curve_point_bound_of_auxiliary_bounds; omega
  have h_loc_22879 : 0 < Λ := (one_le_ratio_multiplier _).trans hΛ
  obtain ⟨k', hk'⟩ : ∃ k', k / μ = k' := ⟨_, rfl⟩
  rw [hk']
  have h_le_7841 : μ * k' ≤ k := hk' ▸ Nat.mul_div_le k μ
  have valuation_condition_of_analytic_hypotheses : k < μ * (k' + 1) := hk' ▸ Nat.lt_mul_div_succ k mu_ne_zero
  have h_loc_22636 : κ ≤ k' := hk' ▸ (Nat.le_div_iff_mul_le mu_ne_zero).2 (by omega)
  have h_le_515 : k' ≤ k := hk' ▸ Nat.div_le_self k μ
  have com_109 : 0 < k' := by omega
  have hμ1 : μ ≤ μ * k' := Nat.le_mul_of_pos_right μ com_109
  obtain ⟨L1, L2, period_coordinate_list⟩ := auxiliary_scale_bounds_1 (C := C) (X := x ^ r) mu_ne_zero com_109 h_le_7841 (by linarith) hX
  obtain ⟨w, h_loc_16518, h_loc_7837, h_loc_23529, h_le_3285, hwc⟩ :=
    auxiliary_lie_span_bound (C := C) (r := r) n0 (by omega : n ≤ k') (by omega)
  set L := finite_configuration_bound_2 C μ with hL
  have h_loc_19327 : 0 < L := by rw [hL]; unfold finite_configuration_bound_2; omega
  have h_ne_zero_720 : 0 < x ^ l * w₀ := by have := Nat.le_mul_of_pos_left w₀ (pow_pos x0 l); omega
  obtain ⟨B, G, constantZero_1, period_function_space, h_loc_12512, h_mem_1969, hG, continuous_matrix_eq, differential_eq⟩ := coprime_log_growth_estimate (γ := 4 * (x ^ l * w₀) * c₂ ^ r)
    (L := L) (Nat.mul_pos (by omega) rational_matrix_subspace_power_bounds) h_loc_19327 (h_le_4497.trans (Nat.pow_le_pow_right (by norm_num) h_loc_22636)) h_le_515
  obtain ⟨R, hR⟩ : ∃ R, 8 * L * x ^ r * curve_point_bound_of_auxiliary_bounds C * compact_chart_density_gluing W k = R := ⟨_, rfl⟩
  rw [mul_assoc _ (8 * L * x ^ r * curve_point_bound_of_auxiliary_bounds C), hR] at hD ⊢
  have h_loc_21788 : k + 1 ≤ L * k' := by have := Nat.mul_le_mul_right k h_le_320; omega
  have h_mem_1890 : w ≤ curve_point_bound_of_auxiliary_bounds C * T := by have := Nat.mul_le_mul_left (curve_point_bound_of_auxiliary_bounds C) (h_le_515.trans h_mem_1543); omega
  have hv₀ : (C' + 1) * v₀ ≤ compact_chart_density_gluing W k := hv₁.trans wed_100
  have hvol : compact_chart_density_gluing W k ≤ W * (L * w) * (G * (4 * (x ^ l * w₀) * c₂ ^ r * B)) := by
    have := Nat.mul_le_mul_left W (Nat.mul_le_mul (h_loc_21788.trans (Nat.mul_le_mul_left L h_le_3285))
      (show 2 ^ (2 * k) ≤ G * (4 * (x ^ l * w₀) * c₂ ^ r * B) by omega))
    unfold compact_chart_density_gluing; linarith
  have h_le_3523 : W * L * (G * (4 * (x ^ l * w₀) * c₂ ^ r * B)) * (x ^ r * w) ≤ R := by
    have := Nat.mul_le_mul_left (curve_point_bound_of_auxiliary_bounds C) (show k' ≤ k + 1 by omega)
    have := Nat.mul_le_mul_left (W * L * x ^ r)
      (Nat.mul_le_mul (show w ≤ curve_point_bound_of_auxiliary_bounds C * (k + 1) by omega) differential_eq)
    rw [← hR]; unfold compact_chart_density_gluing; linarith
  have det_eq_weight_two_minor : x ^ r * w + 4 * k' + (2 * k + 3) ≤ 2 * (x ^ r * w) := by
    have := Nat.mul_le_mul_left (x ^ r) h_le_3285; have := Nat.mul_le_mul_right k h_le_320; omega
  have int_109 : c₂ ^ r * G * (2 * B) ≤ 4 * 2 ^ (2 * k) := by
    linarith [Nat.mul_le_mul_left (c₂ ^ r * G * B) (show 1 ≤ x ^ l * w₀ by omega)]
  have h_loc_9582 : 2 ^ (2 * k + 3) = 8 * 2 ^ (2 * k) := by rw [pow_add]; ring
  have h_le_5375 := Nat.le_mul_of_pos_right (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) h_loc_22879
  have hXC : C ≤ (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ := by
    have := Nat.le_mul_of_pos_left C tendsto_inv_pow_at_top_zero; omega
  have h_le_1532 : 2 * C' ≤ (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ := by
    have := Nat.le_mul_of_pos_right (2 * C') (show 0 < l by omega); omega
  have h_loc_14091 := Nat.mul_le_mul_right v₀ (show C' ≤ C' + 1 by omega)
  have hxv := Nat.le_mul_of_pos_left (W * (L * w) * (G * (4 * (x ^ l * w₀) * c₂ ^ r * B)))
    (pow_pos x0 r)
  have h_loc_20317 := Nat.mul_le_mul_left (8 * (W * L * curve_point_bound_of_auxiliary_bounds C * 2 ^ (2 * k)))
    (Nat.mul_le_mul ValuationPullbackBounds (show k' ≤ k + 1 by omega))
  have h_le_3210 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 * k' ≤ 4 * k' by omega)
  have h_le_3293 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 * k + 3 ≤ 3 * T by omega)
  have hsA := Nat.mul_le_mul_left (10 ^ 8 * W * (c₂ ^ r * G * (2 * B) * (x ^ l * w₀)))
    (Nat.mul_le_mul (show L + 1 ≤ 2 * L by omega) det_eq_weight_two_minor)
  have h_le_6884 := Nat.mul_le_mul_left (10 * L * W * (c₂ ^ r * G * (2 * B) * (x ^ l * w₀))) det_eq_weight_two_minor
  have e1 : c ^ r * (W * L * G) * 2 ^ (2 * k') * (k' + 1) =
      8 * 2 ^ (2 * k) * (c ^ r * W * L * (k' + 1)) := by rw [← hG]; ring
  have e2 : c ^ r * (W * L * G) * 2 ^ (2 * k') * (curve_point_bound_of_auxiliary_bounds C * k') =
      8 * 2 ^ (2 * k) * (c ^ r * W * L * (curve_point_bound_of_auxiliary_bounds C * k')) := by rw [← hG]; ring
  have hle (q : FiniteCountingParameters) : q.Le q := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  refine ⟨c ^ r * (W * L * G), ?_, ?_, ?_, fun p hp PolarizedPeriodData => ?_⟩
  · linarith [Nat.le_mul_of_pos_left (W * L * G) h_lt_488,
      Nat.le_mul_of_pos_right W (Nat.mul_pos h_loc_19327 period_function_space)]
  · have := Nat.le_mul_of_pos_left (L * (k' + 1)) h_lt_488
    have := Nat.mul_le_mul_left L (show k' ≤ k' + 1 by omega)
    have := Nat.mul_le_mul_left (W * 2 ^ (2 * k))
      (show k + 1 ≤ 8 * (c ^ r * (L * (k' + 1))) by omega)
    unfold compact_chart_density_gluing; rw [e1]; linarith
  · have := Nat.mul_le_mul_left (16 * c ^ r * (W * 2 ^ (2 * k))) period_coordinate_list
    unfold compact_chart_density_gluing; rw [e1]; linarith
  have S := counting_bound_of_dvd H E c1 complex_of_rooted_direction_system xC h_arg_3446 (U := W * L * G) (N := 2 * (2 * B * (x ^ l * w₀))) h_loc_16518 h_loc_7837
    h_loc_23529 hwc hi (by omega) (by linarith)
    (by linarith [Nat.le_mul_of_pos_right W (Nat.mul_pos h_loc_19327 period_function_space)])
    (by linarith [Nat.mul_le_mul constantZero_1 (hT₀.trans (Nat.le_mul_of_pos_left w₀ (pow_pos x0 l)))])
    (by have := Nat.le_mul_of_pos_left v₀ (Nat.succ_pos C'); linarith)
    (by linarith) (by rw [e2, ← hR]; unfold compact_chart_density_gluing; linarith)
    ((Nat.mul_le_mul_right R hXC).trans hD)
    ((ratio_multiplier_mono ((Nat.mul_le_mul_left _ h_mem_1890).trans (Nat.le_mul_of_pos_left _ h_ne_zero_720))).trans hΛ) PolarizedPeriodData
  have has_normalized_inverse_data := wronskian_counting_estimate H' E (i := i + (p.f670928 + 3 * r)) (W := W * L)
    (N := 2 * (c₂ ^ r * G * (2 * B)))
    (τ := 2 * k + 3) (w := w₀ * (x ^ r * w)) (R := R) (by omega) (by omega) hl (by positivity)
    (by omega) (by omega) x0 (hn.mul_right _)
    (hw₀.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos x0 r) (by omega))))
    (hW₂.trans (hW.trans (Nat.le_mul_of_pos_right W h_loc_19327))) (by linarith) (by linarith)
    (le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_right R h_le_1532).trans hD))
    ((ratio_multiplier_mono ((mul_assoc _ _ _).symm.le.trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h_mem_1890)))).trans hΛ)
  have Rx := finite_family_parameter_bound (G := c₂ ^ r * G) (β := x ^ l * w₀) (L := L) (B := B) (n := 2 * B) (d := k')
    (τ₁ := 4 * k') (τ₂ := 2 * k + 3) (s := 2 * 10 ^ 8 * R) (a := 10 * R) (b := x ^ r * w)
    (b' := curve_point_bound_of_auxiliary_bounds C * k) (N := 2 ^ (2 * k)) (W := W) (p := p + bilinear_operation_bound K (3 * r) ((r * C + 2) * Λ * R))
    (q := bilinear_operation_bound K (3 * l) (2 * C' * l * Λ * R)) (Nat.mul_pos rational_matrix_subspace_power_bounds period_function_space) h_ne_zero_720 constantZero_1 (by linarith) L1
    (L2.trans (Nat.mul_le_mul_left _ h_le_3285)) (by omega)
    (by linarith [Nat.mul_le_mul_left (4 * B * (x ^ l * w₀)) rational_matrix_subspace_power_bounds, Nat.zero_le (B * (x ^ l * w₀))])
    (int_109.trans (by rw [h_loc_9582]; omega))
    (by linarith) (by linarith)
    (weighted_norm_bound.mono S (hle _) (flat_on_subinterval E.1 hi (by simp only [component_add, bilinear_operation_bound]; omega))
      (le_of_eq (by ring)) le_rfl le_rfl le_rfl)
    (weighted_norm_bound.mono has_normalized_inverse_data (hle _) (flat_on_subinterval E.1 (by simp only [component_add, bilinear_operation_bound]; omega)
      (by simp only [component_add, bilinear_operation_bound]; omega))
      le_rfl (le_of_eq (by ring)) le_rfl (mul_assoc _ _ _).le)
    (flat_on_subinterval E.1 hi (by simp only [component_add, bilinear_operation_bound]; omega))
  refine finite_size_condition_1.mono Rx ?_ (flat_on_subinterval E.1 hi (by simp only [component_add, bilinear_operation_bound]; omega)) le_rfl le_rfl le_rfl
  have := Nat.le_mul_of_pos_left R (Nat.mul_pos K0 h_loc_22879)
  simp only [FiniteCountingParameters.Le, component_add, cm_add, lower_sum_add, alpha_add, upper_sum_add, bilinear_operation_bound]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [Nat.zero_le (Λ * R)]

end FiniteFamily_1
end
end Ari_102.PolynomialEliminationData
