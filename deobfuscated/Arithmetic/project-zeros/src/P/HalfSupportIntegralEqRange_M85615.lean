module

public import P.Core_M09523
public import P.UltrametricThetaTorsionCriterion_M02369
import P.BlockAngleWeightLeMax_M07535

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
open Flat (half_support_integral)
open FiniteIntegration_1 hiding continuous_of_bounded_set
variable {V V' : Type} [Fintype V] [Fintype V']

theorem half_support_integral_eq_range (y : V → double_block_equiv) : half_support_integral y = witt_lift_binary_variable_weight (Set.range y) := by
  simp only [Flat.half_support_integral, witt_lift_binary_variable_weight, support_range_eq_sup]

section sets
variable {K K' : Set double_block_equiv}

theorem continuous_of_bounded_set (hK : Bornology.IsBounded K) : Continuous (ultrametric_theta_torsion_criterion K) :=
  FiniteIntegration_1.continuous_of_bounded_set hK

theorem singleton_content_eq_zero (p : double_block_equiv) : witt_lift_binary_variable_weight {p} = 0 := by
  simp only [witt_lift_binary_variable_weight, theta_support_singleton, integral_block_angle_weight_2, zero_div]

private theorem universal_witt_lift_empty : witt_lift_binary_variable_weight ∅ = 0 := by simp [witt_lift_binary_variable_weight, torsion_function_empty]

private theorem diameter_mono_of_bounded (h : K ⊆ K') (eva_108 : K.Nonempty)
    (hK' : Bornology.IsBounded K') : witt_lift_binary_variable_weight K ≤ witt_lift_binary_variable_weight K' := by
  simpa using support_integral_le_add_pi_mul (hK'.subset h) hK' 0 0 fun θ => by
    simpa [block_angle_weight_zero] using ultrametric_theta_criterion_mono h eva_108 hK' θ

theorem bounded_set_functional_nonneg (hK : Bornology.IsBounded K) : 0 ≤ witt_lift_binary_variable_weight K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact universal_witt_lift_empty.ge
  · exact (singleton_content_eq_zero p).ge.trans (diameter_mono_of_bounded (by simpa using hp) ⟨p, rfl⟩ hK)

theorem bounded_set_bound_mono (h : K ⊆ K') (hK' : Bornology.IsBounded K') : witt_lift_binary_variable_weight K ≤ witt_lift_binary_variable_weight K' := by
  rcases K.eq_empty_or_nonempty with rfl | eva_108
  · exact universal_witt_lift_empty.le.trans (bounded_set_functional_nonneg hK')
  · exact diameter_mono_of_bounded h eva_108 hK'

theorem width_convex_hull (hK : Bornology.IsBounded K) : witt_lift_binary_variable_weight (convexHull ℝ K) = witt_lift_binary_variable_weight K := by
  rw [witt_lift_binary_variable_weight, witt_lift_binary_variable_weight, theta_support_convex_hull hK]

private theorem diameter_pair_eq_dist (p q : double_block_equiv) : witt_lift_binary_variable_weight (Set.range ![p, q]) = dist p q := by
  simp only [witt_lift_binary_variable_weight, pair_angle_weight_eq_max, integral_max_block_angle_eq_twice_dist]; ring

theorem dist_le_set_bound (hK : Bornology.IsBounded K) {p q : double_block_equiv} (hp : p ∈ K) (hq : q ∈ K) :
    dist p q ≤ witt_lift_binary_variable_weight K := by
  rw [← diameter_pair_eq_dist]
  exact bounded_set_bound_mono (Set.range_subset_iff.2 fun i => by fin_cases i <;> simpa) hK

open Pointwise in
theorem universal_witt_lift_add (hK : Bornology.IsBounded K) (hK' : Bornology.IsBounded K') (h : K.Nonempty)
    (h' : K'.Nonempty) : witt_lift_binary_variable_weight (K + K') = witt_lift_binary_variable_weight K + witt_lift_binary_variable_weight K' := by
  simp only [witt_lift_binary_variable_weight, theta_criterion_add hK hK' h h']
  rw [intervalIntegral.integral_add ((continuous_of_bounded_set hK).intervalIntegrable _ _)
    ((continuous_of_bounded_set hK').intervalIntegrable _ _), add_div]

open Pointwise in
theorem bounded_set_functional_smul (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0 ≤ t) : witt_lift_binary_variable_weight (t • K) = t * witt_lift_binary_variable_weight K := by
  simp only [witt_lift_binary_variable_weight, theta_support_smul K ht, intervalIntegral.integral_const_mul]; ring

theorem width_le_add_pi_mul (hK' : Bornology.IsBounded K') {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ) : witt_lift_binary_variable_weight K ≤ witt_lift_binary_variable_weight K' + Real.pi * δ := by
  rcases K.eq_empty_or_nonempty with rfl | eva_108
  · rw [universal_witt_lift_empty]; exact add_nonneg (bounded_set_functional_nonneg hK') (mul_nonneg Real.pi_pos.le hδ)
  have hK : Bornology.IsBounded K := hK'.cthickening.subset fun p hp =>
    let ⟨q, hq, hd⟩ := h p hp; Metric.mem_cthickening_of_dist_le p q δ K' hq hd
  refine support_integral_le_add_pi_mul hK hK' 0 δ fun θ => torsion_bound_of_weight_bound eva_108 fun p hp => ?_
  obtain ⟨q, hq, hd⟩ := h p hp
  linarith [block_angle_weight_le_add_dist_1 θ p q, theta_value_le_uniform_bound hK' hq θ, block_angle_weight_zero θ]

theorem exists_finite_approximation (hK : Bornology.IsBounded K) (eva_108 : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset double_block_equiv, S.Nonempty ∧ (S : Set double_block_equiv) ⊆ K ∧ witt_lift_binary_variable_weight K - ε ≤ witt_lift_binary_variable_weight S := by
  obtain ⟨t, backward_orbit_weight_2, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded
    (hK.isCompact_closure.totallyBounded.subset subset_closure) (ε / Real.pi) (by positivity)
  have mab_100 : ∀ p ∈ K, ∃ q ∈ (htf.toFinset : Set double_block_equiv), dist p q ≤ ε / Real.pi := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov hp)
    exact ⟨q, by simpa using hq, (Metric.mem_ball.1 hpq).le⟩
  obtain ⟨p, hp⟩ := eva_108
  refine ⟨htf.toFinset, ?_, by simpa using backward_orbit_weight_2, ?_⟩
  · obtain ⟨q, hq, -⟩ := mab_100 p hp
    exact ⟨q, by simpa using hq⟩
  · have := width_le_add_pi_mul (Finset.finite_toSet _).isBounded (by positivity) mab_100
    have e : Real.pi * (ε / Real.pi) = ε := by field_simp
    linarith

end sets

theorem weight_add_size_eq_integral (y : V → double_block_equiv) : configuration_weight_1 y + configuration_size y = half_support_integral y := by
  rw [half_support_integral_eq_range, witt_lift_binary_variable_weight, configuration_weight_1, configuration_size, ← add_div, intervalIntegral.integral_add_adjacent_intervals] <;>
    exact (continuous_range_criterion y).intervalIntegrable _ _

theorem half_support_integral_nonneg (y : V → double_block_equiv) : 0 ≤ half_support_integral y := by
  rw [half_support_integral_eq_range]; exact bounded_set_functional_nonneg (is_bounded_range_block y)

theorem half_support_integral_mono (y : V → double_block_equiv) (y' : V' → double_block_equiv)
    (h : ∀ v, y v ∈ convexHull ℝ (Set.range y')) : half_support_integral y ≤ half_support_integral y' := by
  rw [half_support_integral_eq_range, half_support_integral_eq_range, ← width_convex_hull (is_bounded_range_block y')]
  exact bounded_set_bound_mono (Set.range_subset_iff.2 h) (isBounded_convexHull.2 (is_bounded_range_block y'))

theorem half_support_integral_eq_of_range (y : V → double_block_equiv) (y' : V' → double_block_equiv) (h : Set.range y = Set.range y') :
    half_support_integral y = half_support_integral y' := by
  rw [half_support_integral_eq_range, half_support_integral_eq_range, h]

theorem half_support_integral_smul (y : V → double_block_equiv) {t : ℝ} (ht : 0 ≤ t) : half_support_integral (fun v => t • y v) = t * half_support_integral y := by
  rw [half_support_integral_eq_range, half_support_integral_eq_range, ← bounded_set_functional_smul (is_bounded_range_block y) ht, Set.smul_set_range]

theorem half_support_integral_translate (y : V → double_block_equiv) (c : double_block_equiv) : half_support_integral (fun v => y v + c) = half_support_integral y := by
  cases isEmpty_or_nonempty V
  · exact congrArg half_support_integral (funext fun v => isEmptyElim v)
  rw [half_support_integral_eq_range, half_support_integral_eq_range, witt_lift_binary_variable_weight, witt_lift_binary_variable_weight]
  simp only [torsion_function_translate]
  rw [intervalIntegral.integral_add ((continuous_range_criterion y).intervalIntegrable _ _)
    ((continuous_block_parameter c).intervalIntegrable _ _), integral_block_angle_weight_2, add_zero]

theorem half_support_integral_const (p : double_block_equiv) : half_support_integral (fun _ : V => p) = 0 := by
  cases isEmpty_or_nonempty V
  · rw [half_support_integral_eq_range, Set.range_eq_empty, universal_witt_lift_empty]
  · rw [half_support_integral_eq_range, Set.range_const, singleton_content_eq_zero]

theorem half_support_integral_le_add_pi_mul (y y' : V → double_block_equiv) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ v, dist (y v) (y' v) ≤ δ) :
    half_support_integral y ≤ half_support_integral y' + Real.pi * δ := by
  rw [half_support_integral_eq_range, half_support_integral_eq_range]
  exact width_le_add_pi_mul (is_bounded_range_block y') hδ (by rintro _ ⟨v, rfl⟩; exact ⟨y' v, ⟨v, rfl⟩, h v⟩)

theorem half_support_integral_pair (p q : double_block_equiv) : half_support_integral ![p, q] = dist p q := by rw [half_support_integral_eq_range, diameter_pair_eq_dist]

theorem half_support_eq_half_perimeter (p q r : double_block_equiv) : half_support_integral ![p, q, r] = (dist p q + dist q r + dist r p) / 2 := by
  have hc : ∀ d, Continuous fun θ => |block_angle_weight θ d| := fun d => (continuous_block_parameter d).abs
  have h2 := theta_weight_antipodal_bound (is_bounded_range_block ![p, q, r])
  simp only [triangle_weight_eq_half_perimeter] at h2
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add, intervalIntegral.integral_add,
    integral_abs_block_angle, integral_abs_block_angle, integral_abs_block_angle] at h2
  · rw [half_support_integral_eq_range, dist_eq_norm, dist_eq_norm, dist_eq_norm]; linarith
  all_goals first
    | exact ((hc _).add (hc _)).intervalIntegrable _ _
    | exact (hc _).intervalIntegrable _ _

private theorem dist_mk_mk (a b c d : ℝ) :
    dist (!₂[a, b] : double_block_equiv) !₂[c, d] = √((d - b) ^ 2 + (a - c) ^ 2) := by
  rw [dist_eq_norm, norm_eq_sqrt_sum_sq]; congr 1; simp; ring

theorem half_support_integral_trapezoid {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (hL : 0 ≤ L) :
    half_support_integral ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] =
      ((a' - a) + (c' - c) + √(L ^ 2 + (a - c) ^ 2) + √(L ^ 2 + (a' - c') ^ 2)) / 2 := by
  have h2 := twice_support_integral_eq_sum (is_bounded_range_block ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]])
    (-(Real.pi / 2))
  rw [interval_integral_congr (b := -(Real.pi / 2) + Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => rectangle_weight_right ha hc
        (Real.cos_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩),
    interval_integral_congr (b := -(Real.pi / 2) + Real.pi + Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => rectangle_weight_left ha hc
        (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])),
    angle_weight_identity, angle_weight_identity, dist_mk_mk, dist_mk_mk,
    show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at h2
  rw [half_support_integral_eq_range]; simp at h2 ⊢; linarith

theorem square_root_quartic_bounds {L x : ℝ} (hL : 0 < L) :
    L + x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) ≤ √(L ^ 2 + x ^ 2) ∧
      √(L ^ 2 + x ^ 2) ≤ L + x ^ 2 / (2 * L) := by
  set r := √(L ^ 2 + x ^ 2)
  have hsq : r ^ 2 = L ^ 2 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hs : 0 ≤ r - L := by nlinarith [Real.sqrt_nonneg (L ^ 2 + x ^ 2), sq_nonneg x]
  have hx : x ^ 2 = 2 * L * (r - L) + (r - L) ^ 2 := by linear_combination -hsq
  constructor
  · have e : x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) =
        (r - L) - (r - L) ^ 3 / (2 * L ^ 2) - (r - L) ^ 4 / (8 * L ^ 3) := by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx]; field_simp; ring
    have : 0 ≤ (r - L) ^ 3 / (2 * L ^ 2) := by positivity
    have : 0 ≤ (r - L) ^ 4 / (8 * L ^ 3) := by positivity
    linarith
  · have : r - L ≤ x ^ 2 / (2 * L) := by
      rw [le_div_iff₀ (by positivity), hx]; nlinarith [sq_nonneg (r - L)]
    linarith

theorem coordinate_le_configuration_weight (k : V → double_block_equiv) (i : V) : k i 1 ≤ configuration_weight_1 k := by
  have := interval_integral_mono_on Real.pi_pos.le (continuous_block_parameter (k i)) (continuous_range_criterion k)
    fun θ _ => le_range_theta_bound k i θ
  rw [integral_block_angle_weight] at this
  rw [configuration_weight_1]; linarith

theorem neg_coordinate_le_configuration_size (k : V → double_block_equiv) (i : V) : -k i 1 ≤ configuration_size k := by
  have := interval_integral_mono_on (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
    (continuous_block_parameter (k i))
    (continuous_range_criterion k) fun θ _ => le_range_theta_bound k i θ
  rw [integral_block_angle_second_half] at this
  rw [configuration_size]; linarith

theorem configuration_weight_translate [Nonempty V] (k : V → double_block_equiv) (c : double_block_equiv) :
    configuration_weight_1 (fun v => k v + c) = configuration_weight_1 k + c 1 := by
  simp only [configuration_weight_1, torsion_function_translate]
  rw [intervalIntegral.integral_add ((continuous_range_criterion k).intervalIntegrable _ _)
    ((continuous_block_parameter c).intervalIntegrable _ _), integral_block_angle_weight]; ring

theorem configuration_weight_pair (k : V → double_block_equiv) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (ha : ∃ i, k i 0 = a) (ha' : ∃ i, k i 0 = a') :
    half_support_integral (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = configuration_weight_1 k + d + (a' - a) / 2 := by
  obtain ⟨i, hi⟩ := ha
  have idempotent_1 : a ≤ a' := hi ▸ (h i).2.1
  have height_linear_forms_le : configuration_weight_1 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = configuration_weight_1 k := by
    rw [configuration_weight_1, configuration_weight_1, interval_integral_congr Real.pi_pos.le fun θ hθ => weight_eq_base_of_lower_extension k
      (fun i => (h i).2.2) ⟨i, hi⟩ ha' (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
  have hei_109 : configuration_size (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = d + (a' - a) / 2 := by
    rw [configuration_size, interval_integral_congr (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => weight_eq_lower_pair_max k h (by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hθ.1) (by linarith [hθ.2])
        rw [Real.sin_sub_pi] at this; linarith),
      two_mul, angle_weight_identity, dist_mk_mk]
    simp [Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 idempotent_1)]; ring
  rw [← weight_add_size_eq_integral, height_linear_forms_le, hei_109]; ring

theorem half_support_small_insert (base : V → double_block_equiv) (k : V' → double_block_equiv) {ϖ Y H δ : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ)
    (hY : 0 ≤ Y) (hb : ∀ v, base v 1 = 0 ∧ -ϖ ≤ base v 0 ∧ base v 0 ≤ Y) (h0 : ∃ i, k i = 0)
    (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) :
    half_support_integral (fun o : Option V => o.elim !₂[0, H] base) + configuration_weight_1 k - δ * (Y / H) ^ 2 - δ * (ϖ / H) ≤
      half_support_integral (Sum.elim base fun i => !₂[0, H] + k i) := by
  obtain ⟨i0, mul_vec_mem_kernel⟩ := h0
  have : Nonempty V' := ⟨i0⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (mul_vec_mem_kernel ▸ (hk i0).2)
  set A := fun o : Option V => o.elim !₂[0, H] base
  set B := Sum.elim base fun i => !₂[0, H] + k i
  set φ := min (Y / H) (Real.pi / 2)
  set ψ := min (ϖ / H) (Real.pi / 2)
  have hφ : 0 ≤ φ := le_min (by positivity) (by positivity)
  have hψ : 0 ≤ ψ := le_min (by positivity) (by positivity)
  have hφψ : φ ≤ Real.pi - ψ := by
    linarith [min_le_right (Y / H) (Real.pi / 2), min_le_right (ϖ / H) (Real.pi / 2)]
  have mono := base_weight_le_translated_union base k !₂[0, H] ⟨i0, mul_vec_mem_kernel⟩
  let f θ := ultrametric_theta_torsion_criterion (Set.range B) θ - ultrametric_theta_torsion_criterion (Set.range A) θ - ultrametric_theta_torsion_criterion (Set.range k) θ
  have hf : Continuous f := ((continuous_range_criterion B).sub (continuous_range_criterion A)).sub
    (continuous_range_criterion k)
  have ist_101 := interval_length_mul_le_integral hφ hf fun θ hθ => show -(δ * (Y / H)) ≤ f θ by
    linarith [mono θ, weight_le_of_small_angle hk hθ.1 (hθ.2.trans (min_le_left _ _))
      (hθ.2.trans (min_le_right _ _))]
  have ite_101 := interval_length_mul_le_integral hφψ hf fun θ hθ => show 0 ≤ f θ by
    linarith [translated_weight_le_union base k !₂[0, H] (θ := θ) fun v =>
      angle_weight_le_vertical hH hϖ hY (hb v) hθ.1 hθ.2]
  have ite_102 := interval_length_mul_le_integral (by linarith : Real.pi - ψ ≤ Real.pi) hf fun θ _ =>
    show -δ ≤ f θ by linarith [mono θ, weight_le_of_norm_le (fun i => (hk i).2) θ]
  have hi : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b := fun a b =>
    hf.intervalIntegrable a b
  have total : ∫ θ in (0)..Real.pi, f θ = 2 * (configuration_weight_1 B - configuration_weight_1 A - configuration_weight_1 k) := by
    simp only [f, configuration_weight_1]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub] <;> first
      | exact (continuous_range_criterion _).intervalIntegrable _ _
      | exact ((continuous_range_criterion _).sub (continuous_range_criterion _)).intervalIntegrable _ _
      | ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 φ) (hi φ Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals (hi φ (Real.pi - ψ)) (hi _ Real.pi)] at total
  have low : configuration_size A ≤ configuration_size B := by
    rw [configuration_size, configuration_size]; gcongr
    exact interval_integral_mono_on (by linarith [Real.pi_pos]) (continuous_range_criterion A)
      (continuous_range_criterion B) fun θ _ => mono θ
  have e1 : φ * (δ * (Y / H)) ≤ δ * (Y / H) ^ 2 := by
    nlinarith [min_le_left (Y / H) (Real.pi / 2), mul_nonneg hδ (div_nonneg hY hH.le)]
  have e2 : ψ * δ ≤ δ * (ϖ / H) := by nlinarith [min_le_left (ϖ / H) (Real.pi / 2)]
  rw [← weight_add_size_eq_integral A, ← weight_add_size_eq_integral B]
  nlinarith

theorem half_support_insert_bound (y : V → double_block_equiv) {u v : V} {H : ℝ} (hu : y u = 0) (wed_100 : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : double_block_equiv) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) :
    half_support_integral (fun o : Option V => o.elim b y) - half_support_integral y = half_support_integral ![0, !₂[0, H], b] - H := by
  have e := weight_option_extension y hu wed_100 hy b hb
  have key := le_antisymm
    (witt_lift_difference_le (is_bounded_range_block _) (is_bounded_range_block _) (is_bounded_range_block _)
      (is_bounded_range_block _) fun θ => (e θ).le)
    (witt_lift_difference_le (is_bounded_range_block _) (is_bounded_range_block _) (is_bounded_range_block _)
      (is_bounded_range_block _) fun θ => (e θ).ge)
  have hH : 0 ≤ H := by simpa [wed_100] using (hy v).2.1
  have hE : half_support_integral ![(0 : double_block_equiv), !₂[0, H]] = H := by
    rw [half_support_integral_pair, dist_comm, dist_zero_right, norm_eq_sqrt_sum_sq]; simp [Real.sqrt_sq hH]
  rw [half_support_integral_eq_range, half_support_integral_eq_range, half_support_integral_eq_range, key, ← half_support_integral_eq_range ![(0 : double_block_equiv), !₂[0, H]], hE]

theorem exists_integral_flat_reindex (F : Flat) (h : F.finsupp_integer_weight_compatibility) : ∃ G : Flat, G.finsupp_integer_weight_compatibility ∧
    ∀ x : IsCompatibleSplitIndex double_block_equiv, G.val x = F.val { x with y := fun v => !₂[x.y v 0, -x.y v 1] } := by
  let r : double_block_equiv → double_block_equiv := fun p => !₂[p 0, -p 1]
  have hr : ∀ p q, dist (r p) (r q) = dist p q := fun p q => by
    rw [dist_mk_mk, dist_eq_norm, norm_eq_sqrt_sum_sq]; congr 1; simp; ring
  have hs : ∀ (t : ℝ) (p : double_block_equiv), r (t • p) = t • r p := fun t p => by
    ext i; fin_cases i <;> simp [r]
  refine ⟨⟨F.toMonotoneTensorFunctional.exi_108 r, fun p q => by rw [MonotoneTensorFunctional.pullback_distance, F.distance_eq_dist, hr]⟩, fun x t ht => ?_,
    fun x => rfl⟩
  change F.val _ = t * F.val _
  simp only [Function.comp_def, hs]
  exact h { x with y := fun v => r (x.y v) } t ht

end Ari_102.FiniteConfigurations
