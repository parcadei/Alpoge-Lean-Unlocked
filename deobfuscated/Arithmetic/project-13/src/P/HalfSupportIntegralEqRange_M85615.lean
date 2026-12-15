module

public import P.Core_M09523
public import P.UltrametricThetaTorsionCriterion_M02369
import P.BlockAngleWeightLeMax_M07535

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
open Flat (half_support_integral)
variable {V V' : Type} [Fintype V] [Fintype V']

theorem half_support_integral_eq_range (y : V → double_block_equiv) : half_support_integral y = witt_lift_binary_variable_weight (Set.range y) := by
  simp only [half_support_integral, witt_lift_binary_variable_weight, FiniteIntegration_1.support_range_eq_sup]

theorem weight_add_size_eq_integral (y : V → double_block_equiv) : configuration_weight_1 y + configuration_size y = half_support_integral y := by
  have hc := FiniteIntegration_1.continuous_range_criterion y
  rw [half_support_integral_eq_range, configuration_weight_1, configuration_size, witt_lift_binary_variable_weight, ← add_div,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

section sets
variable {K K' : Set double_block_equiv}

theorem continuous_of_bounded_set (hK : Bornology.IsBounded K) : Continuous (ultrametric_theta_torsion_criterion K) := FiniteIntegration_1.continuous_of_bounded_set hK

theorem singleton_content_eq_zero (p : double_block_equiv) : witt_lift_binary_variable_weight {p} = 0 := by
  simp only [witt_lift_binary_variable_weight, FiniteIntegration_1.theta_support_singleton, FiniteIntegration_1.integral_block_angle_weight_2, zero_div]

private theorem universal_witt_lift_empty : witt_lift_binary_variable_weight ∅ = 0 := by simp [witt_lift_binary_variable_weight, FiniteIntegration_1.torsion_function_empty]

private theorem diameter_mono_of_bounded (h : K ⊆ K') (eva_108 : K.Nonempty) (hK' : Bornology.IsBounded K') :
    witt_lift_binary_variable_weight K ≤ witt_lift_binary_variable_weight K' := by
  simpa using FiniteIntegration_1.support_integral_le_add_pi_mul (hK'.subset h) hK' 0 0 fun θ => by
    simpa [FiniteIntegration_1.block_angle_weight_zero] using FiniteIntegration_1.ultrametric_theta_criterion_mono h eva_108 hK' θ

theorem bounded_set_functional_nonneg (hK : Bornology.IsBounded K) : 0 ≤ witt_lift_binary_variable_weight K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact universal_witt_lift_empty.ge
  · exact singleton_content_eq_zero p ▸ diameter_mono_of_bounded (Set.singleton_subset_iff.2 hp) (Set.singleton_nonempty p) hK

theorem bounded_set_bound_mono (h : K ⊆ K') (hK' : Bornology.IsBounded K') : witt_lift_binary_variable_weight K ≤ witt_lift_binary_variable_weight K' := by
  rcases K.eq_empty_or_nonempty with rfl | eva_108
  · exact universal_witt_lift_empty ▸ bounded_set_functional_nonneg hK'
  · exact diameter_mono_of_bounded h eva_108 hK'

theorem width_convex_hull (hK : Bornology.IsBounded K) : witt_lift_binary_variable_weight (convexHull ℝ K) = witt_lift_binary_variable_weight K := by
  rw [witt_lift_binary_variable_weight, witt_lift_binary_variable_weight, FiniteIntegration_1.theta_support_convex_hull hK]

private theorem diameter_pair_eq_dist (p q : double_block_equiv) : witt_lift_binary_variable_weight (Set.range ![p, q]) = dist p q := by
  simp only [witt_lift_binary_variable_weight, FiniteIntegration_1.pair_angle_weight_eq_max, FiniteIntegration_1.integral_max_block_angle_eq_twice_dist]
  ring

theorem dist_le_set_bound (hK : Bornology.IsBounded K) {p q : double_block_equiv} (hp : p ∈ K) (hq : q ∈ K) : dist p q ≤ witt_lift_binary_variable_weight K := by
  rw [← diameter_pair_eq_dist]
  refine bounded_set_bound_mono ?_ hK
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [hp, hq]

open Pointwise in
theorem universal_witt_lift_add (hK : Bornology.IsBounded K) (hK' : Bornology.IsBounded K') (h : K.Nonempty) (h' : K'.Nonempty) :
    witt_lift_binary_variable_weight (K + K') = witt_lift_binary_variable_weight K + witt_lift_binary_variable_weight K' := by
  simp only [witt_lift_binary_variable_weight, FiniteIntegration_1.theta_criterion_add hK hK' h h']
  rw [intervalIntegral.integral_add ((continuous_of_bounded_set hK).intervalIntegrable _ _)
    ((continuous_of_bounded_set hK').intervalIntegrable _ _), add_div]

open Pointwise in
theorem bounded_set_functional_smul (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0 ≤ t) : witt_lift_binary_variable_weight (t • K) = t * witt_lift_binary_variable_weight K := by
  have _ := hK
  simp only [witt_lift_binary_variable_weight, FiniteIntegration_1.theta_support_smul K ht, intervalIntegral.integral_const_mul, mul_div_assoc]

theorem width_le_add_pi_mul (hK' : Bornology.IsBounded K') {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ) :
    witt_lift_binary_variable_weight K ≤ witt_lift_binary_variable_weight K' + Real.pi * δ := by
  rcases K.eq_empty_or_nonempty with rfl | eva_108
  · exact universal_witt_lift_empty ▸ add_nonneg (bounded_set_functional_nonneg hK') (mul_nonneg Real.pi_pos.le hδ)
  have hK : Bornology.IsBounded K := (hK'.cthickening (δ := δ)).subset fun p hp =>
    let ⟨q, hq, hpq⟩ := h p hp
    Metric.mem_cthickening_of_dist_le p q δ K' hq hpq
  refine FiniteIntegration_1.support_integral_le_add_pi_mul hK hK' 0 δ fun θ => FiniteIntegration_1.torsion_bound_of_weight_bound eva_108 fun p hp => ?_
  obtain ⟨q, hq, hpq⟩ := h p hp
  rw [FiniteIntegration_1.block_angle_weight_zero]
  linarith [FiniteIntegration_1.block_angle_weight_le_add_dist_1 θ p q, FiniteIntegration_1.theta_value_le_uniform_bound hK' hq θ]

theorem exists_finite_approximation (hK : Bornology.IsBounded K) (eva_108 : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset double_block_equiv, S.Nonempty ∧ (S : Set double_block_equiv) ⊆ K ∧ witt_lift_binary_variable_weight K - ε ≤ witt_lift_binary_variable_weight S := by
  have denominator_mul_height_le_prod : TotallyBounded K := hK.isCompact_closure.totallyBounded.subset subset_closure
  have hδ : 0 < ε / Real.pi := div_pos hε Real.pi_pos
  obtain ⟨S, hSK, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded denominator_mul_height_le_prod _ hδ
  have h_loc_19040 : ∀ p ∈ K, ∃ q ∈ S, dist p q ≤ ε / Real.pi := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcover hp)
    exact ⟨q, hq, (Metric.mem_ball.1 hpq).le⟩
  lift S to Finset double_block_equiv using hfin
  obtain ⟨p, hp⟩ := eva_108
  obtain ⟨q, hq, -⟩ := h_loc_19040 p hp
  refine ⟨S, ⟨q, hq⟩, hSK, ?_⟩
  have h := width_le_add_pi_mul S.finite_toSet.isBounded hδ.le h_loc_19040
  rw [mul_div_cancel₀ _ Real.pi_ne_zero] at h
  linarith

end sets

theorem half_support_integral_nonneg (y : V → double_block_equiv) : 0 ≤ half_support_integral y := half_support_integral_eq_range y ▸ bounded_set_functional_nonneg (FiniteIntegration_1.is_bounded_range_block y)

theorem half_support_integral_mono (y : V → double_block_equiv) (y' : V' → double_block_equiv) (h : ∀ v, y v ∈ convexHull ℝ (Set.range y')) :
    half_support_integral y ≤ half_support_integral y' := by
  rw [half_support_integral_eq_range, half_support_integral_eq_range, ← width_convex_hull (FiniteIntegration_1.is_bounded_range_block y')]
  exact bounded_set_bound_mono (Set.range_subset_iff.2 h) (isBounded_convexHull.2 (FiniteIntegration_1.is_bounded_range_block y'))

theorem half_support_integral_eq_of_range (y : V → double_block_equiv) (y' : V' → double_block_equiv) (h : Set.range y = Set.range y') : half_support_integral y = half_support_integral y' := by
  rw [half_support_integral_eq_range, half_support_integral_eq_range, h]

theorem half_support_integral_smul (y : V → double_block_equiv) {t : ℝ} (ht : 0 ≤ t) : half_support_integral (fun v => t • y v) = t * half_support_integral y := by
  rw [half_support_integral_eq_range, half_support_integral_eq_range, ← bounded_set_functional_smul (FiniteIntegration_1.is_bounded_range_block y) ht, Set.smul_set_range]

theorem half_support_integral_translate (y : V → double_block_equiv) (c : double_block_equiv) : half_support_integral (fun v => y v + c) = half_support_integral y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact half_support_integral_eq_of_range _ _ (by rw [Set.range_eq_empty, Set.range_eq_empty])
  simp only [half_support_integral_eq_range, witt_lift_binary_variable_weight, FiniteIntegration_1.torsion_function_translate]
  rw [intervalIntegral.integral_add ((FiniteIntegration_1.continuous_range_criterion y).intervalIntegrable _ _)
    ((FiniteIntegration_1.continuous_block_parameter c).intervalIntegrable _ _), FiniteIntegration_1.integral_block_angle_weight_2, add_zero]

theorem half_support_integral_const (p : double_block_equiv) : half_support_integral (fun _ : V => p) = 0 := by
  refine le_antisymm ?_ (half_support_integral_nonneg _)
  rw [half_support_integral_eq_range, ← singleton_content_eq_zero p]
  exact bounded_set_bound_mono Set.range_const_subset Bornology.isBounded_singleton

theorem half_support_integral_le_add_pi_mul (y y' : V → double_block_equiv) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ v, dist (y v) (y' v) ≤ δ) :
    half_support_integral y ≤ half_support_integral y' + Real.pi * δ := by
  rw [half_support_integral_eq_range, half_support_integral_eq_range]
  refine width_le_add_pi_mul (FiniteIntegration_1.is_bounded_range_block y') hδ ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨y' v, ⟨v, rfl⟩, h v⟩

theorem half_support_integral_pair (p q : double_block_equiv) : half_support_integral ![p, q] = dist p q := by rw [half_support_integral_eq_range, diameter_pair_eq_dist]

theorem half_support_eq_half_perimeter (p q r : double_block_equiv) : half_support_integral ![p, q, r] = (dist p q + dist q r + dist r p) / 2 := by
  have hint : ∀ d : double_block_equiv, IntervalIntegrable (fun θ => |block_angle_weight θ d|) MeasureTheory.volume 0 (0 + Real.pi) :=
    fun d => (FiniteIntegration_1.continuous_block_parameter d).abs.intervalIntegrable _ _
  have h := FiniteIntegration_1.theta_weight_antipodal_bound (FiniteIntegration_1.is_bounded_range_block ![p, q, r])
  simp only [FiniteIntegration_1.triangle_weight_eq_half_perimeter] at h
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add ((hint _).add (hint _)) (hint _),
    intervalIntegral.integral_add (hint _) (hint _), FiniteIntegration_1.integral_abs_block_angle, FiniteIntegration_1.integral_abs_block_angle,
    FiniteIntegration_1.integral_abs_block_angle] at h
  rw [half_support_integral_eq_range, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith

private theorem dist_mk_mk (a b c d : ℝ) : dist (!₂[a, b] : double_block_equiv) !₂[c, d] = √((d - b) ^ 2 + (a - c) ^ 2) := by
  rw [dist_eq_norm, FiniteIntegration_1.norm_eq_sqrt_sum_sq]
  congr 1
  simp; ring

theorem half_support_integral_trapezoid {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (hL : 0 ≤ L) :
    half_support_integral ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] =
      ((a' - a) + (c' - c) + √(L ^ 2 + (a - c) ^ 2) + √(L ^ 2 + (a' - c') ^ 2)) / 2 := by
  have _ := hL
  have hπ := Real.pi_pos
  have h := FiniteIntegration_1.twice_support_integral_eq_sum (FiniteIntegration_1.is_bounded_range_block ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) (-(Real.pi / 2))
  rw [FiniteIntegration_1.interval_integral_congr (by linarith) fun θ hθ => FiniteIntegration_1.rectangle_weight_right (L := L) ha hc
      (Real.cos_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩),
    FiniteIntegration_1.interval_integral_congr (by linarith) fun θ hθ => FiniteIntegration_1.rectangle_weight_left (L := L) ha hc
      (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])),
    FiniteIntegration_1.angle_weight_identity, FiniteIntegration_1.angle_weight_identity, dist_mk_mk, dist_mk_mk, Real.sin_add_pi, Real.cos_add_pi] at h
  simp only [Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two, sub_zero,
    Matrix.cons_val_zero] at h
  rw [half_support_integral_eq_range]
  linarith

theorem square_root_quartic_bounds {L x : ℝ} (hL : 0 < L) :
    L + x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) ≤ √(L ^ 2 + x ^ 2) ∧ √(L ^ 2 + x ^ 2) ≤ L + x ^ 2 / (2 * L) := by
  obtain ⟨s, hs⟩ : ∃ s, √(L ^ 2 + x ^ 2) = L + s := ⟨√(L ^ 2 + x ^ 2) - L, by ring⟩
  have hs0 : 0 ≤ s := by
    have : L ≤ √(L ^ 2 + x ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg x])
    linarith
  have hx : x ^ 2 = 2 * L * s + s ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ L ^ 2 + x ^ 2)
    rw [hs] at this
    linarith
  have height_ratio_le : x ^ 2 / (2 * L) = s + s ^ 2 / (2 * L) := by rw [hx]; field_simp
  have h_mem_588 : 0 ≤ s ^ 2 / (2 * L) := by positivity
  have h_loc_2432 : x ^ 4 / (8 * L ^ 3) = (x ^ 2 / (2 * L)) ^ 2 / (2 * L) := by field_simp; ring
  have hsq : s ^ 2 / (2 * L) ≤ (x ^ 2 / (2 * L)) ^ 2 / (2 * L) := by
    gcongr
    linarith
  rw [hs, h_loc_2432]
  constructor <;> linarith

theorem coordinate_le_configuration_weight (k : V → double_block_equiv) (i : V) : k i 1 ≤ configuration_weight_1 k := by
  have h := FiniteIntegration_1.interval_integral_mono_on Real.pi_pos.le (FiniteIntegration_1.continuous_block_parameter (k i)) (FiniteIntegration_1.continuous_range_criterion k)
    fun θ _ => FiniteIntegration_1.le_range_theta_bound k i θ
  rw [FiniteIntegration_1.integral_block_angle_weight] at h
  unfold configuration_weight_1
  linarith

theorem neg_coordinate_le_configuration_size (k : V → double_block_equiv) (i : V) : -k i 1 ≤ configuration_size k := by
  have h := FiniteIntegration_1.interval_integral_mono_on (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
    (FiniteIntegration_1.continuous_block_parameter (k i)) (FiniteIntegration_1.continuous_range_criterion k) fun θ _ => FiniteIntegration_1.le_range_theta_bound k i θ
  rw [FiniteIntegration_1.integral_block_angle_second_half] at h
  unfold configuration_size
  linarith

theorem configuration_weight_translate [Nonempty V] (k : V → double_block_equiv) (c : double_block_equiv) : configuration_weight_1 (fun v => k v + c) = configuration_weight_1 k + c 1 := by
  simp only [configuration_weight_1, FiniteIntegration_1.torsion_function_translate]
  rw [intervalIntegral.integral_add ((FiniteIntegration_1.continuous_range_criterion k).intervalIntegrable _ _)
    ((FiniteIntegration_1.continuous_block_parameter c).intervalIntegrable _ _), FiniteIntegration_1.integral_block_angle_weight]
  ring

theorem configuration_weight_pair (k : V → double_block_equiv) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') :
    half_support_integral (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = configuration_weight_1 k + d + (a' - a) / 2 := by
  have hπ := Real.pi_pos
  have idempotent_1 : a ≤ a' := (h ha.choose).1.trans (h ha.choose).2.1
  have height_linear_forms_le : configuration_weight_1 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = configuration_weight_1 k := by
    rw [configuration_weight_1, configuration_weight_1, FiniteIntegration_1.interval_integral_congr hπ.le fun θ hθ => FiniteIntegration_1.weight_eq_base_of_lower_extension k (fun i => (h i).2.2) ha ha'
      (Real.sin_nonneg_of_mem_Icc hθ)]
  have hei_109 : configuration_size (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = d + (a' - a) / 2 := by
    have h_mem_2166 : ∀ θ ∈ Set.Icc Real.pi (Real.pi + Real.pi), Real.sin θ ≤ 0 := fun θ hθ => by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - Real.pi) (by linarith [hθ.1]) (by linarith [hθ.2])
      rwa [Real.sin_sub_pi, neg_nonneg] at this
    rw [configuration_size, two_mul Real.pi, FiniteIntegration_1.interval_integral_congr (by linarith) fun θ hθ => FiniteIntegration_1.weight_eq_lower_pair_max k h (h_mem_2166 θ hθ),
      FiniteIntegration_1.angle_weight_identity, dist_mk_mk, sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs,
      abs_of_nonpos (sub_nonpos.2 idempotent_1)]
    simp; ring
  rw [← weight_add_size_eq_integral, height_linear_forms_le, hei_109, add_assoc]

theorem half_support_small_insert (base : V → double_block_equiv) (k : V' → double_block_equiv) {ϖ Y H δ : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hb : ∀ v, base v 1 = 0 ∧ -ϖ ≤ base v 0 ∧ base v 0 ≤ Y) (h0 : ∃ i, k i = 0)
    (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) :
    half_support_integral (fun o : Option V => o.elim !₂[0, H] base) + configuration_weight_1 k - δ * (Y / H) ^ 2 - δ * (ϖ / H) ≤
      half_support_integral (Sum.elim base fun i => !₂[0, H] + k i) := by
  have eva_108 : Nonempty V' := ⟨h0.choose⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hk h0.choose).2
  have hπ := Real.pi_div_two_pos
  have hmono := FiniteIntegration_1.base_weight_le_translated_union base k !₂[0, H] h0
  set A : Option V → double_block_equiv := fun o => o.elim !₂[0, H] base with hA
  set B : V ⊕ V' → double_block_equiv := Sum.elim base fun i => !₂[0, H] + k i with hB
  set f : ℝ → ℝ := fun θ => ultrametric_theta_torsion_criterion (Set.range B) θ - ultrametric_theta_torsion_criterion (Set.range A) θ - ultrametric_theta_torsion_criterion (Set.range k) θ with hf
  have h_loc_24499 := FiniteIntegration_1.continuous_range_criterion A
  have h_loc_13642 := FiniteIntegration_1.continuous_range_criterion B
  have h_loc_24255 := FiniteIntegration_1.continuous_range_criterion k
  have hcf : Continuous f := (h_loc_13642.fun_sub h_loc_24499).fun_sub h_loc_24255
  set φ := min (Y / H) (Real.pi / 2) with hφ
  set ψ := min (ϖ / H) (Real.pi / 2) with hψ
  have h_le_170 : 0 ≤ φ := le_min (div_nonneg hY hH.le) hπ.le
  have h_ne_zero_999 : 0 ≤ ψ := le_min (div_nonneg hϖ hH.le) hπ.le
  have hφ1 : φ ≤ Y / H := min_le_left _ _
  have h_loc_9372 : ψ ≤ ϖ / H := min_le_left _ _
  have hφ2 : φ ≤ Real.pi / 2 := min_le_right _ _
  have h_loc_2490 : ψ ≤ Real.pi / 2 := min_le_right _ _
  have h_loc_13748 := FiniteIntegration_1.interval_length_mul_le_integral (c := -(δ * (Y / H))) h_le_170 hcf fun θ hθ => by
    linarith [hmono θ, FiniteIntegration_1.weight_le_of_small_angle hk hθ.1 (hθ.2.trans hφ1) (hθ.2.trans hφ2)]
  have exists_siegel_transform := FiniteIntegration_1.interval_length_mul_le_integral (a := φ) (b := Real.pi - ψ) (c := 0) (by linarith) hcf fun θ hθ => by
    linarith [FiniteIntegration_1.translated_weight_le_union base k !₂[0, H] fun v => FiniteIntegration_1.angle_weight_le_vertical hH hϖ hY (hb v) hθ.1 hθ.2]
  have h_loc_21133 := FiniteIntegration_1.interval_length_mul_le_integral (a := Real.pi - ψ) (b := Real.pi) (c := -δ) (by linarith) hcf fun θ _ => by
    linarith [hmono θ, FiniteIntegration_1.weight_le_of_norm_le (fun i => (hk i).2) θ]
  have hsum : ∫ θ in (0 : ℝ)..Real.pi, f θ = 2 * (configuration_weight_1 B - configuration_weight_1 A - configuration_weight_1 k) := by
    rw [intervalIntegral.integral_sub ((h_loc_13642.fun_sub h_loc_24499).intervalIntegrable _ _) (h_loc_24255.intervalIntegrable _ _),
      intervalIntegral.integral_sub (h_loc_13642.intervalIntegrable _ _) (h_loc_24499.intervalIntegrable _ _), configuration_weight_1, configuration_weight_1, configuration_weight_1]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable 0 φ) (hcf.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable φ (Real.pi - ψ))
      (hcf.intervalIntegrable _ _)] at hsum
  have hei_109 : configuration_size A ≤ configuration_size B :=
    div_le_div_of_nonneg_right (FiniteIntegration_1.interval_integral_mono_on (by linarith) h_loc_24499 h_loc_13642 fun θ _ => hmono θ) zero_le_two
  have e1 : φ * (δ * (Y / H)) ≤ Y / H * (δ * (Y / H)) :=
    mul_le_mul_of_nonneg_right hφ1 (mul_nonneg hδ (h_le_170.trans hφ1))
  have e2 : ψ * δ ≤ ϖ / H * δ := mul_le_mul_of_nonneg_right h_loc_9372 hδ
  have spe_100 : 0 ≤ φ * (δ * (Y / H)) := mul_nonneg h_le_170 (mul_nonneg hδ (h_le_170.trans hφ1))
  have finite_prime_condition_of_max_valuation_diff : 0 ≤ ψ * δ := mul_nonneg h_ne_zero_999 hδ
  rw [← weight_add_size_eq_integral, ← weight_add_size_eq_integral]
  linarith

theorem half_support_insert_bound (y : V → double_block_equiv) {u v : V} {H : ℝ} (hu : y u = 0) (wed_100 : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : double_block_equiv) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) :
    half_support_integral (fun o : Option V => o.elim b y) - half_support_integral y = half_support_integral ![0, !₂[0, H], b] - H := by
  have h_le_937 : half_support_integral ![0, !₂[0, H]] = H := by
    rw [half_support_integral_pair, dist_zero_left, FiniteIntegration_1.norm_eq_sqrt_sum_sq]
    simpa using Real.sqrt_sq (hb.2.1.trans hb.2.2)
  have h := FiniteIntegration_1.weight_option_extension y hu wed_100 hy b hb
  conv_rhs => enter [2]; rw [← h_le_937]
  simp only [half_support_integral_eq_range]
  exact le_antisymm
    (FiniteIntegration_1.witt_lift_difference_le (FiniteIntegration_1.is_bounded_range_block _) (FiniteIntegration_1.is_bounded_range_block _) (FiniteIntegration_1.is_bounded_range_block _)
      (FiniteIntegration_1.is_bounded_range_block _) fun θ => (h θ).le)
    (FiniteIntegration_1.witt_lift_difference_le (FiniteIntegration_1.is_bounded_range_block _) (FiniteIntegration_1.is_bounded_range_block _) (FiniteIntegration_1.is_bounded_range_block _)
      (FiniteIntegration_1.is_bounded_range_block _) fun θ => (h θ).ge)

theorem exists_integral_flat_reindex (F : Flat) (h : F.finsupp_integer_weight_compatibility) : ∃ G : Flat, G.finsupp_integer_weight_compatibility ∧
    ∀ x : IsCompatibleSplitIndex double_block_equiv, G.val x = F.val { x with y := fun v => !₂[x.y v 0, -x.y v 1] } := by
  let σ : double_block_equiv → double_block_equiv := fun p => !₂[p 0, -p 1]
  have hdist : ∀ p q, dist (σ p) (σ q) = dist p q := fun p q => by
    rw [dist_mk_mk, dist_eq_norm, FiniteIntegration_1.norm_eq_sqrt_sum_sq, PiLp.sub_apply, PiLp.sub_apply]
    congr 1
    ring
  have aeval_smul_of_homogeneous_2 : ∀ (t : ℝ) p, σ (t • p) = t • σ p := fun t p => by
    ext i
    fin_cases i <;> simp [σ]
  refine ⟨⟨F.toMonotoneTensorFunctional.exi_108 σ, fun p q => by rw [MonotoneTensorFunctional.pullback_distance, F.distance_eq_dist, hdist]⟩, fun x t ht => ?_, fun _ => rfl⟩
  have hx := h { x with y := fun v => σ (x.y v) } t ht
  simp only [← aeval_smul_of_homogeneous_2] at hx
  exact hx

end Ari_102.FiniteConfigurations
