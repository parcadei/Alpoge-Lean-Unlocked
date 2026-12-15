module

public import P.BlockInclusionsTransposeRecover_M76324

@[expose] public section

open Finset Real
noncomputable section
namespace Ari_102.transcendental_curve_parameter_spec.finite_norm_estimate
open FiniteConfigurations FiniteConfigurations.FiniteIntegration_1
variable {V : Type} [Fintype V] [Nonempty V]

private theorem absolute_increment_le_total_variation (g : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    |g b - g a| ≤ ∑ k ∈ range b, |g (k + 1) - g k| - ∑ k ∈ range a, |g (k + 1) - g k| := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    rw [sum_range_succ]
    linarith [abs_sub_le (g (b + 1)) (g b) (g a)]

theorem twice_abs_sub_le_cyclic_variation (g : ℕ → ℝ) {n i j : ℕ} (hn : g n = g 0) (hi : i ≤ n)
    (hj : j ≤ n) :
    2 * |g i - g j| ≤ ∑ k ∈ range n, |g (k + 1) - g k| := by
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm]; exact this hj hi (by omega)
  have h1 := absolute_increment_le_total_variation g (Nat.zero_le i)
  have h2 := absolute_increment_le_total_variation g hij
  have h3 := absolute_increment_le_total_variation g hj
  rw [range_zero, sum_empty, sub_zero] at h1
  rw [hn] at h3
  linarith [abs_sub_le (g i) (g 0) (g j), abs_sub_comm (g i) (g j)]

def uniform_number_field_property_2 (y : V → double_block_equiv) (θ : ℝ) (p : double_block_equiv) : Prop := p ∈ Set.range y ∧ ∀ v, block_angle_weight θ (y v) ≤ block_angle_weight θ p

omit [Fintype V] [Nonempty V] in
theorem uniform_number_field_property_2.le {y : V → double_block_equiv} {θ θ' : ℝ} {p q : double_block_equiv} (hp : uniform_number_field_property_2 y θ p) (hq : uniform_number_field_property_2 y θ' q) :
    block_angle_weight θ q ≤ block_angle_weight θ p := by
  obtain ⟨v, rfl⟩ := hq.1
  exact hp.2 v

theorem uniform_number_field_property_2.maximizing_selection_attains {y : V → double_block_equiv} {θ : ℝ} {p : double_block_equiv} (hp : uniform_number_field_property_2 y θ p) :
    ultrametric_theta_torsion_criterion (Set.range y) θ = block_angle_weight θ p := by
  obtain ⟨v, rfl⟩ := hp.1
  exact le_antisymm (range_bound_le hp.2) (le_range_theta_bound y v θ)

theorem exists_translate_dist_sq (y : V → double_block_equiv) : ∃ P : ℝ → double_block_equiv, (∀ θ, uniform_number_field_property_2 y θ (P θ)) ∧ P (2 * π) = P 0 := by
  choose v wed_100 using fun f : double_block_equiv → ℝ => Finite.exists_max (f ∘ y)
  have h : block_angle_weight (2 * π) = block_angle_weight 0 := by funext p; simp [block_angle_weight]
  exact ⟨fun θ => y (v (block_angle_weight θ)), fun θ => ⟨⟨_, rfl⟩, wed_100 (block_angle_weight θ)⟩, congrArg (y ∘ v) h⟩

omit [Fintype V] [Nonempty V] in
theorem uniform_number_field_property_2.dist_le_of_approximates_linear {y : V → double_block_equiv} {φ a b : ℝ} {p q : double_block_equiv} (hp : uniform_number_field_property_2 y a p) (hq : uniform_number_field_property_2 y b q) (ha : φ ≤ a)
    (hab : a < b)
    (hb : b ≤ φ + π) : block_angle_weight φ q ≤ block_angle_weight φ p := by
  rcases ha.eq_or_lt with rfl | ha
  · exact hp.le hq
  have h1 := hp.le hq
  have h2 := hq.le hp
  have s1 := sin_pos_of_pos_of_lt_pi (sub_pos.2 hab) (by linarith)
  have s2 : 0 ≤ sin (b - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have mul_vec_eq_zero_of_det_ne_zero : 0 ≤ sin (a - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have key : sin (b - a) * (block_angle_weight φ q - block_angle_weight φ p) =
      sin (b - φ) * (block_angle_weight a q - block_angle_weight a p) - sin (a - φ) * (block_angle_weight b q - block_angle_weight b p) := by
    simp only [block_angle_weight, sin_sub]; ring
  nlinarith [mul_nonneg s2 (sub_nonneg.2 h1), mul_nonneg mul_vec_eq_zero_of_det_ne_zero (sub_nonneg.2 h2)]

private def exists_uniform_bound_of_induction (f : ℝ → ℝ) (φ M m θ : ℝ) : ℝ :=
  if θ ≤ φ then f θ else if θ ≤ φ + π then 2 * M - f θ else 2 * M + 2 * m + f θ

omit [Nonempty V] in
private theorem projection_sub_le_variation {y : V → double_block_equiv} {P : ℝ → double_block_equiv} (hP : ∀ θ, uniform_number_field_property_2 y θ (P θ)) {φ a b : ℝ}
    (hφ : φ ∈ Set.Ico 0 π) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * π) :
    |block_angle_weight φ (P b) - block_angle_weight φ (P a)| ≤
      exists_uniform_bound_of_induction (fun θ => block_angle_weight φ (P θ)) φ (ultrametric_theta_torsion_criterion (Set.range y) φ) (ultrametric_theta_torsion_criterion (Set.range y) (φ + π)) b -
      exists_uniform_bound_of_induction (fun θ => block_angle_weight φ (P θ)) φ (ultrametric_theta_torsion_criterion (Set.range y) φ) (ultrametric_theta_torsion_criterion (Set.range y) (φ + π)) a := by
  have hM : ∀ θ, block_angle_weight φ (P θ) ≤ ultrametric_theta_torsion_criterion (Set.range y) φ ∧
      -block_angle_weight φ (P θ) ≤ ultrametric_theta_torsion_criterion (Set.range y) (φ + π) := fun θ => by
    obtain ⟨v, wed_100⟩ := (hP θ).1
    rw [← wed_100, ← angle_weight_add_pi]; exact ⟨le_range_theta_bound y v φ, le_range_theta_bound y v _⟩
  have hsub : ∀ p, block_angle_weight (φ - π) p = -block_angle_weight φ p := fun p => by
    have := angle_weight_add_pi (φ - π) p; rw [sub_add_cancel] at this; linarith
  have exists_exp_decay : b ≤ φ → block_angle_weight φ (P a) ≤ block_angle_weight φ (P b) := fun h => by
    have := uniform_number_field_property_2.dist_le_of_approximates_linear (φ := φ - π) (hP a) (hP b) (by linarith [hφ.2]) hab (by linarith)
    rw [hsub, hsub] at this; linarith
  have down : φ < a → b ≤ φ + π → block_angle_weight φ (P b) ≤ block_angle_weight φ (P a) := fun h h' =>
    uniform_number_field_property_2.dist_le_of_approximates_linear (hP a) (hP b) h.le hab h'
  have valuation_sum_mul_le_1 : φ + π < a → block_angle_weight φ (P a) ≤ block_angle_weight φ (P b) := fun h => by
    have := uniform_number_field_property_2.dist_le_of_approximates_linear (φ := φ + π) (hP a) (hP b) h.le hab (by linarith [hφ.1])
    rw [angle_weight_add_pi, angle_weight_add_pi] at this; linarith
  obtain ⟨harnack_imaginary_part, polynomial_differentiation⟩ := hM a
  obtain ⟨hb1, hb2⟩ := hM b
  simp only [exists_uniform_bound_of_induction]
  rw [abs_le]
  rcases le_or_gt b φ with h1 | h1
  · rw [if_pos h1, if_pos (hab.le.trans h1)]; constructor <;> linarith [exists_exp_decay h1]
  rcases le_or_gt a φ with h2 | h2
  · rw [if_neg (not_le.2 h1), if_pos h2]; split_ifs <;> constructor <;> linarith
  rw [if_neg (not_le.2 h1), if_neg (not_le.2 h2)]
  rcases le_or_gt b (φ + π) with h3 | h3
  · rw [if_pos h3, if_pos (hab.le.trans h3)]; constructor <;> linarith [down h2 h3]
  rw [if_neg (not_le.2 h3)]
  rcases le_or_gt a (φ + π) with h4 | h4
  · rw [if_pos h4]; constructor <;> linarith
  · rw [if_neg (not_le.2 h4)]; constructor <;> linarith [valuation_sum_mul_le_1 h4]

omit [Nonempty V] in
theorem sum_projected_increments_le {y : V → double_block_equiv} {P : ℝ → double_block_equiv} (hP : ∀ θ, uniform_number_field_property_2 y θ (P θ))
    (hP0 : P (2 * π) = P 0) {n : ℕ}
    {t : ℕ → ℝ} (ht : StrictMono t) (h0 : t 0 = 0) (hn : t n = 2 * π) (φ : ℝ) :
    ∑ i ∈ range n, |block_angle_weight φ (P (t (i + 1)) - P (t i))| ≤
      2 * (ultrametric_theta_torsion_criterion (Set.range y) φ + ultrametric_theta_torsion_criterion (Set.range y) (φ + π)) := by
  have hper : Function.Periodic (fun φ => ∑ i ∈ range n, |block_angle_weight φ (P (t (i + 1)) - P (t i))| -
      2 * (ultrametric_theta_torsion_criterion (Set.range y) φ + ultrametric_theta_torsion_criterion (Set.range y) (φ + π))) π := fun φ => by
    simp only [angle_weight_add_pi, abs_neg, add_assoc, ← two_mul, theta_torsion_periodic (Set.range y) φ]; ring
  rw [← sub_nonpos]
  obtain ⟨φ, hφ, e⟩ := hper.exists_mem_Ico₀ pi_pos φ
  refine e.trans_le (sub_nonpos.2 ?_)
  set C := exists_uniform_bound_of_induction (fun θ => block_angle_weight φ (P θ)) φ (ultrametric_theta_torsion_criterion (Set.range y) φ) (ultrametric_theta_torsion_criterion (Set.range y) (φ + π))
    with hC
  calc _ ≤ ∑ i ∈ range n, (C (t (i + 1)) - C (t i)) := sum_le_sum fun i hi => by
        rw [block_angle_weight_sub]
        exact projection_sub_le_variation hP hφ (h0 ▸ ht.monotone i.zero_le) (ht i.lt_succ_self)
          (hn ▸ ht.monotone (mem_range.1 hi))
    _ = C (t n) - C (t 0) := sum_range_sub (fun i => C (t i)) n
    _ = _ := by
        rw [hn, h0, hC]
        simp only [exists_uniform_bound_of_induction]
        rw [if_neg (show ¬ 2 * π ≤ φ by linarith [hφ.2, pi_pos]),
          if_neg (show ¬ 2 * π ≤ φ + π by linarith [hφ.2]), if_pos hφ.1, hP0]
        ring

private theorem integral_polynomial_extension_lemma {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * π)) :
    ∃ i ≤ n, dist θ (i * (2 * π / n)) ≤ 2 * π / n := by
  have hα : 0 < 2 * π / n := div_pos two_pi_pos (Nat.cast_pos.2 hn)
  refine ⟨⌊θ / (2 * π / n)⌋₊, Nat.floor_le_of_le ?_, ?_⟩
  · rw [div_le_iff₀ hα]
    have : (n : ℝ) * (2 * π / n) = 2 * π := by field_simp
    linarith [hθ.2]
  have h1 := Nat.floor_le (div_nonneg hθ.1 hα.le)
  have h2 := Nat.lt_floor_add_one (θ / (2 * π / n))
  rw [le_div_iff₀ hα] at h1
  rw [div_lt_iff₀ hα] at h2
  rw [Real.dist_eq, abs_le]; constructor <;> nlinarith

theorem exists_angle_approximation (y : V → double_block_equiv) {η : ℝ} (hη : 0 < η) : ∃ (n : ℕ) (p : ℕ → double_block_equiv), p n = p 0 ∧
    (∀ φ, ∑ i ∈ range n, |block_angle_weight φ (p (i + 1) - p i)| ≤
      2 * (ultrametric_theta_torsion_criterion (Set.range y) φ + ultrametric_theta_torsion_criterion (Set.range y) (φ + π))) ∧
    ∀ θ, ∃ i ≤ n, ultrametric_theta_torsion_criterion (Set.range y) θ ≤ block_angle_weight θ (p i) + η := by
  obtain ⟨R, hR, hy⟩ := (is_bounded_range_block y).exists_pos_norm_le
  obtain ⟨P, hP, hP0⟩ := exists_translate_dist_sq y
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * R * (2 * π) / η)
  have form_nonneg_of_mem : (0 : ℝ) < n := (div_pos (by positivity) hη).trans hn
  set α := 2 * π / n with h_arg_3426
  have hα : 0 < α := div_pos two_pi_pos form_nonneg_of_mem
  have hnα : (n : ℝ) * α = 2 * π := by rw [h_arg_3426]; field_simp
  have hR' : 4 * R * α < η := by
    rw [div_lt_iff₀ hη] at hn
    have := congrArg (4 * R * ·) hnα
    nlinarith
  refine ⟨n, fun i => P (i * α), by simp [hnα, hP0], fun φ => ?_, fun θ => ?_⟩
  · exact sum_projected_increments_le hP hP0 (t := fun i => i * α)
      (fun a b h => mul_lt_mul_of_pos_right (Nat.cast_lt.2 h) hα) (by simp) hnα φ
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos θ 0
  rw [zero_add] at hk
  obtain ⟨i, hi, hd⟩ := integral_polynomial_extension_lemma (Nat.cast_pos.1 form_nonneg_of_mem) hk
  rw [← h_arg_3426] at hd
  have e : ∀ q, block_angle_weight θ q = block_angle_weight (θ - k • (2 * π)) q := fun q => by
    simp [block_angle_weight, zsmul_eq_mul, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  refine ⟨i, hi, range_bound_le fun v => ?_⟩
  simp only [e]
  have h1 := block_angle_weight_le_add_dist (θ - k • (2 * π)) (i * α) (y v)
  have h2 := block_angle_weight_le_add_dist (i * α) (θ - k • (2 * π)) (P (i * α))
  rw [dist_comm] at h2
  have h3 := (hP (i * α)).2 v
  have has_matrix_derivative_at_ratio := dist_nonneg (x := θ - k • (2 * π)) (y := (i : ℝ) * α)
  linarith [mul_le_mul (hy _ ⟨v, rfl⟩) hd has_matrix_derivative_at_ratio hR.le, mul_le_mul (hy _ (hP (i * α)).1) hd has_matrix_derivative_at_ratio hR.le]

end Ari_102.transcendental_curve_parameter_spec.finite_norm_estimate
