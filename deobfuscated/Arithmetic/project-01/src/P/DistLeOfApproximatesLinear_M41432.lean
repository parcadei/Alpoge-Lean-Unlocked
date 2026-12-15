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

theorem twice_abs_sub_le_cyclic_variation (g : ℕ → ℝ) {n i j : ℕ} (hn : g n = g 0) (hi : i ≤ n) (hj : j ≤ n) :
    2 * |g i - g j| ≤ ∑ k ∈ range n, |g (k + 1) - g k| := by
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm]
    exact this hj hi (le_of_not_ge hij)
  have h1 := absolute_increment_le_total_variation g (Nat.zero_le i)
  have h2 := absolute_increment_le_total_variation g hij
  have h3 := absolute_increment_le_total_variation g hj
  have h4 := abs_sub_le (g i) (g 0) (g j)
  rw [hn] at h3
  rw [abs_sub_comm] at h2
  rw [sum_range_zero] at h1
  linarith

def uniform_number_field_property_2 (y : V → double_block_equiv) (θ : ℝ) (p : double_block_equiv) : Prop := p ∈ Set.range y ∧ ∀ v, block_angle_weight θ (y v) ≤ block_angle_weight θ p

omit [Fintype V] [Nonempty V] in
theorem uniform_number_field_property_2.le {y : V → double_block_equiv} {θ θ' : ℝ} {p q : double_block_equiv} (hp : uniform_number_field_property_2 y θ p) (hq : uniform_number_field_property_2 y θ' q) :
    block_angle_weight θ q ≤ block_angle_weight θ p := by
  obtain ⟨⟨v, rfl⟩, -⟩ := hq
  exact hp.2 v

theorem uniform_number_field_property_2.maximizing_selection_attains {y : V → double_block_equiv} {θ : ℝ} {p : double_block_equiv} (hp : uniform_number_field_property_2 y θ p) : ultrametric_theta_torsion_criterion (Set.range y) θ = block_angle_weight θ p :=
  le_antisymm (range_bound_le hp.2) (theta_value_le_uniform_bound (is_bounded_range_block y) hp.1 θ)

theorem exists_translate_dist_sq (y : V → double_block_equiv) : ∃ P : ℝ → double_block_equiv, (∀ θ, uniform_number_field_property_2 y θ (P θ)) ∧ P (2 * π) = P 0 := by
  choose pick h_mem_2091 using fun g : double_block_equiv → ℝ => Finite.exists_max fun v => g (y v)
  refine ⟨fun θ => y (pick (block_angle_weight θ)), fun θ => ⟨⟨_, rfl⟩, h_mem_2091 _⟩, ?_⟩
  have : block_angle_weight (2 * π) = block_angle_weight 0 := by
    funext p
    simp [block_angle_weight]
  simp only [this]

private theorem sin_sub_mul_angle_weight (φ a b : ℝ) (e : double_block_equiv) :
    sin (b - a) * block_angle_weight φ e = sin (b - φ) * block_angle_weight a e - sin (a - φ) * block_angle_weight b e := by
  simp only [block_angle_weight, sin_sub]
  ring

omit [Fintype V] [Nonempty V] in
theorem uniform_number_field_property_2.dist_le_of_approximates_linear {y : V → double_block_equiv} {φ a b : ℝ} {p q : double_block_equiv} (hp : uniform_number_field_property_2 y a p) (hq : uniform_number_field_property_2 y b q) (ha : φ ≤ a) (hab : a < b)
    (hb : b ≤ φ + π) : block_angle_weight φ q ≤ block_angle_weight φ p := by
  rcases ha.eq_or_lt with rfl | ha'
  · exact hp.le hq
  have hpos : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1 : 0 ≤ sin (b - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h2 : 0 ≤ sin (a - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h3 : block_angle_weight a (q - p) ≤ 0 := by rw [block_angle_weight_sub]; linarith [hp.le hq]
  have h4 : 0 ≤ block_angle_weight b (q - p) := by rw [block_angle_weight_sub]; linarith [hq.le hp]
  have h5 : sin (b - a) * block_angle_weight φ (q - p) ≤ 0 := by
    rw [sin_sub_mul_angle_weight]
    linarith [mul_nonpos_of_nonneg_of_nonpos h1 h3, mul_nonneg h2 h4]
  have abv_100 := nonpos_of_mul_nonpos_right h5 hpos
  rw [block_angle_weight_sub] at abv_100
  linarith

private def exists_uniform_bound_of_induction (f : ℝ → ℝ) (φ M m θ : ℝ) : ℝ :=
  if θ ≤ φ then f θ else if θ ≤ φ + π then 2 * M - f θ else 2 * M + 2 * m + f θ

omit [Nonempty V] in
private theorem projection_sub_le_variation {y : V → double_block_equiv} {P : ℝ → double_block_equiv} (hP : ∀ θ, uniform_number_field_property_2 y θ (P θ)) {φ a b : ℝ}
    (hφ : φ ∈ Set.Ico 0 π) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * π) :
    |block_angle_weight φ (P b) - block_angle_weight φ (P a)| ≤
      exists_uniform_bound_of_induction (fun θ => block_angle_weight φ (P θ)) φ (ultrametric_theta_torsion_criterion (Set.range y) φ) (ultrametric_theta_torsion_criterion (Set.range y) (φ + π)) b -
      exists_uniform_bound_of_induction (fun θ => block_angle_weight φ (P θ)) φ (ultrametric_theta_torsion_criterion (Set.range y) φ) (ultrametric_theta_torsion_criterion (Set.range y) (φ + π)) a := by
  have hM : ∀ θ, block_angle_weight φ (P θ) ≤ ultrametric_theta_torsion_criterion (Set.range y) φ := fun θ => theta_value_le_uniform_bound (is_bounded_range_block y) (hP θ).1 φ
  have hm : ∀ θ, -block_angle_weight φ (P θ) ≤ ultrametric_theta_torsion_criterion (Set.range y) (φ + π) := fun θ =>
    angle_weight_add_pi φ (P θ) ▸ theta_value_le_uniform_bound (is_bounded_range_block y) (hP θ).1 (φ + π)
  have exists_exp_decay : b ≤ φ → block_angle_weight φ (P a) ≤ block_angle_weight φ (P b) := fun h => by
    have := (hP a).dist_le_of_approximates_linear (φ := φ - π) (hP b) (by linarith [hφ.2]) hab (by linarith)
    have e := fun p => angle_weight_add_pi (φ - π) p
    rw [sub_add_cancel] at e
    rw [e, e]
    linarith
  have down : φ < a → b ≤ φ + π → block_angle_weight φ (P b) ≤ block_angle_weight φ (P a) := fun h h' => (hP a).dist_le_of_approximates_linear (hP b) h.le hab h'
  have valuation_sum_mul_le_1 : φ + π < a → block_angle_weight φ (P a) ≤ block_angle_weight φ (P b) := fun h => by
    have := (hP a).dist_le_of_approximates_linear (φ := φ + π) (hP b) h.le hab (by linarith [hφ.1])
    rw [angle_weight_add_pi, angle_weight_add_pi] at this
    linarith
  have := hM a; have := hM b; have := hm a; have := hm b
  rw [abs_le]
  simp only [exists_uniform_bound_of_induction]
  by_cases h1 : b ≤ φ
  · have := exists_exp_decay h1
    rw [ite_eq_left h1, ite_eq_left (hab.le.trans h1)]
    constructor <;> linarith
  by_cases h2 : b ≤ φ + π
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (hab.le.trans h2)]
    split_ifs with h3
    · constructor <;> linarith
    · have := down (not_le.1 h3) h2
      constructor <;> linarith
  rw [ite_eq_right h1, ite_eq_right h2]
  split_ifs with h3 h4
  · constructor <;> linarith
  · constructor <;> linarith
  · have := valuation_sum_mul_le_1 (not_le.1 h4)
    constructor <;> linarith

omit [Nonempty V] in
theorem sum_projected_increments_le {y : V → double_block_equiv} {P : ℝ → double_block_equiv} (hP : ∀ θ, uniform_number_field_property_2 y θ (P θ)) (hP0 : P (2 * π) = P 0) {n : ℕ}
    {t : ℕ → ℝ} (ht : StrictMono t) (h0 : t 0 = 0) (hn : t n = 2 * π) (φ : ℝ) :
    ∑ i ∈ range n, |block_angle_weight φ (P (t (i + 1)) - P (t i))| ≤
      2 * (ultrametric_theta_torsion_criterion (Set.range y) φ + ultrametric_theta_torsion_criterion (Set.range y) (φ + π)) := by
  have hper : Function.Periodic (fun φ => 2 * (ultrametric_theta_torsion_criterion (Set.range y) φ + ultrametric_theta_torsion_criterion (Set.range y) (φ + π)) -
      ∑ i ∈ range n, |block_angle_weight φ (P (t (i + 1)) - P (t i))|) π := fun φ => by
    simp only [angle_weight_add_pi, abs_neg]
    rw [add_assoc φ, ← two_mul π, theta_torsion_periodic, add_comm (ultrametric_theta_torsion_criterion _ φ)]
  obtain ⟨ψ, hψ, e⟩ := hper.exists_mem_Ico₀ pi_pos φ
  rw [← sub_nonneg, e, sub_nonneg]
  set G := exists_uniform_bound_of_induction (fun θ => block_angle_weight ψ (P θ)) ψ (ultrametric_theta_torsion_criterion (Set.range y) ψ) (ultrametric_theta_torsion_criterion (Set.range y) (ψ + π)) with hG
  calc ∑ i ∈ range n, |block_angle_weight ψ (P (t (i + 1)) - P (t i))|
      ≤ ∑ i ∈ range n, (G (t (i + 1)) - G (t i)) := sum_le_sum fun i hi => by
        rw [block_angle_weight_sub]
        exact projection_sub_le_variation hP hψ (h0 ▸ ht.monotone (Nat.zero_le i)) (ht (Nat.lt_succ_self i))
          (hn ▸ ht.monotone (mem_range.1 hi))
    _ = G (2 * π) - G 0 := by rw [sum_range_sub fun i => G (t i), h0, hn]
    _ = _ := by
        simp only [hG, exists_uniform_bound_of_induction]
        rw [ite_eq_left hψ.1, ite_eq_right (by linarith [hψ.2, pi_pos]), ite_eq_right (by linarith [hψ.2]), hP0]
        ring

private theorem integral_polynomial_extension_lemma {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * π)) :
    ∃ i ≤ n, dist θ (i * (2 * π / n)) ≤ 2 * π / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hα : 0 < 2 * π / n := div_pos two_pi_pos hn'
  have hq : 0 ≤ θ / (2 * π / n) := div_nonneg hθ.1 hα.le
  refine ⟨⌊θ / (2 * π / n)⌋₊, Nat.floor_le_of_le ?_, ?_⟩
  · rw [div_le_iff₀ hα, mul_div_cancel₀ _ hn'.ne']
    exact hθ.2.le
  · have h1 := (le_div_iff₀ hα).1 (Nat.floor_le hq)
    have h2 := (div_lt_iff₀ hα).1 (Nat.lt_floor_add_one (θ / (2 * π / n)))
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

theorem exists_angle_approximation (y : V → double_block_equiv) {η : ℝ} (hη : 0 < η) : ∃ (n : ℕ) (p : ℕ → double_block_equiv), p n = p 0 ∧
    (∀ φ, ∑ i ∈ range n, |block_angle_weight φ (p (i + 1) - p i)| ≤ 2 * (ultrametric_theta_torsion_criterion (Set.range y) φ + ultrametric_theta_torsion_criterion (Set.range y) (φ + π))) ∧
    ∀ θ, ∃ i ≤ n, ultrametric_theta_torsion_criterion (Set.range y) θ ≤ block_angle_weight θ (p i) + η := by
  obtain ⟨P, hP, hP0⟩ := exists_translate_dist_sq y
  obtain ⟨R, hlo_118, hR⟩ := (is_bounded_range_block y).exists_pos_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * R * (2 * π) / η)
  have hn' : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hα : 0 < 2 * π / n := div_pos two_pi_pos hn'
  have product_index_transfer : (n : ℝ) * (2 * π / n) = 2 * π := mul_div_cancel₀ _ hn'.ne'
  have h_loc_18716 : 4 * R * (2 * π / n) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ hn', mul_comm η, ← div_le_iff₀ hη]
    exact hn.le
  refine ⟨n, fun i => P (i * (2 * π / n)), by simp [product_index_transfer, hP0], ?_, fun θ => ?_⟩
  · exact sum_projected_increments_le hP hP0 (t := fun i => i * (2 * π / n))
      (fun i j hij => mul_lt_mul_of_pos_right (Nat.cast_lt.2 hij) hα) (by simp) product_index_transfer
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos θ 0
  rw [zero_add] at hk
  have complex_function_pairing : ∀ q, block_angle_weight θ q = block_angle_weight (θ - k • (2 * π)) q := fun q => by
    simp only [block_angle_weight, zsmul_eq_mul, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  obtain ⟨i, hi, hd⟩ := integral_polynomial_extension_lemma (Nat.cast_pos.1 hn') hk
  have homogeneous_component_mem_move : ∀ q ∈ Set.range y, 2 * ‖q‖ * dist (θ - k • (2 * π)) (i * (2 * π / n)) ≤ 2 * R * (2 * π / n) :=
    fun q hq => mul_le_mul (by linarith [hR q hq]) hd dist_nonneg (by positivity)
  refine ⟨i, hi, range_bound_le fun v => ?_⟩
  have h1 := block_angle_weight_le_add_dist (θ - k • (2 * π)) (i * (2 * π / n)) (y v)
  have h2 := block_angle_weight_le_add_dist (i * (2 * π / n)) (θ - k • (2 * π)) (P (i * (2 * π / n)))
  rw [dist_comm] at h2
  rw [complex_function_pairing, complex_function_pairing]
  linarith [(hP (i * (2 * π / n))).2 v, homogeneous_component_mem_move _ ⟨v, rfl⟩, homogeneous_component_mem_move _ (hP (i * (2 * π / n))).1]

end Ari_102.transcendental_curve_parameter_spec.finite_norm_estimate
