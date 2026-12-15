module

public import P.DegreeBoundOfCoordinatesMem_M44989

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

structure DivergentUltrafilterScale where
  𝒰 : Ultrafilter ℕ
  le : (𝒰 : Filter ℕ) ≤ atTop
  u : ℕ → ℝ
  tendsto_div_zero_of_mul_lt_denominator : Tendsto u 𝒰 atTop

def rational_approximation (u ϑ : ℝ) : ℚ := if 0 ≤ ϑ then ⌈Real.exp (ϑ * u)⌉ else (⌈Real.exp (-ϑ * u)⌉ : ℚ)⁻¹

namespace MatrixMeasures

theorem ceil_exp_pos (x : ℝ) : (0 : ℚ) < ⌈Real.exp x⌉ := by
  exact_mod_cast Int.ceil_pos.2 (Real.exp_pos x)

theorem rational_approximation_pos (u ϑ : ℝ) : 0 < rational_approximation u ϑ := by
  unfold rational_approximation
  split_ifs
  exacts [ceil_exp_pos _, inv_pos.2 (ceil_exp_pos _)]

theorem abs_log_ceil_exp_sub_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (⌈Real.exp x⌉ : ℤ) - x| ≤ Real.log 2 := by
  have hle : Real.exp x ≤ (⌈Real.exp x⌉ : ℝ) := Int.le_ceil _
  have lo := Real.log_le_log (Real.exp_pos x) hle
  have hi := Real.log_le_log ((Real.exp_pos x).trans_le hle) (y := 2 * Real.exp x)
    (by linarith [Int.ceil_lt_add_one (Real.exp x), Real.one_le_exp hx])
  rw [Real.log_exp] at lo
  rw [Real.log_mul two_ne_zero (Real.exp_ne_zero x), Real.log_exp] at hi
  rw [abs_le]
  constructor <;> linarith [Real.log_pos one_lt_two]

theorem log_rational_approximation_bound {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) :
    |Real.log (rational_approximation u ϑ) - ϑ * u| ≤ Real.log 2 := by
  unfold rational_approximation
  split_ifs with h
  · rw [Rat.cast_intCast]
    exact abs_log_ceil_exp_sub_le (mul_nonneg h hu)
  · rw [Rat.cast_inv, Rat.cast_intCast, Real.log_inv, ← abs_neg]
    convert abs_log_ceil_exp_sub_le (x := -ϑ * u) (by nlinarith) using 2
    ring

variable {σ : DivergentUltrafilterScale}

theorem eventually_scale_bounds (σ : DivergentUltrafilterScale) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J :=
  σ.tendsto_div_zero_of_mul_lt_denominator.eventually_gt_atTop 0

theorem eventually_le_scaled_sequence (σ : DivergentUltrafilterScale) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ ε * σ.u J :=
  (σ.tendsto_div_zero_of_mul_lt_denominator.eventually_ge_atTop (C / ε)).mono fun J blo_104 => by
    rw [div_le_iff₀ hε] at blo_104
    linarith

def scale_comparison_1 (σ : DivergentUltrafilterScale) (f g : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + ε * σ.u J

section scale_comparison_1
variable {f g h : ℕ → ℝ} {a b : ℝ}

theorem scale_comparison_1.cancel_nonzero_differentiable_factor {K : ℝ} (hK : 0 < K)
    (H : ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + K * (ε * σ.u J)) :
    scale_comparison_1 σ f g := by
  intro ε hε
  filter_upwards [H (ε / K) (div_pos hε hK)] with J blo_104
  have e : K * (ε / K * σ.u J) = ε * σ.u J := by field_simp
  linarith

theorem scale_comparison_1.trans (h₁ : scale_comparison_1 σ f g) (h₂ : scale_comparison_1 σ g h) : scale_comparison_1 σ f h := by
  intro ε hε
  filter_upwards [h₁ (ε / 2) (half_pos hε), h₂ (ε / 2) (half_pos hε)] with J a b
  linarith

theorem scale_comparison_1.height_lower_bound_matrix_log (H : scale_comparison_1 σ f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J / σ.u J ≤ g J / σ.u J + ε := by
  filter_upwards [H ε hε, eventually_scale_bounds σ] with J h hu
  rw [div_add' _ _ _ hu.ne']
  exact div_le_div_of_nonneg_right h hu.le

theorem scale_comparison_1.limit_le_add_card_mul (H : scale_comparison_1 σ f g) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 b)) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto hf (hg.add_const ε) (H.height_lower_bound_matrix_log hε)

theorem tendsto_normalized_ultralimit_1 (h₁ : scale_comparison_1 σ f g) (h₂ : scale_comparison_1 σ g h)
    (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hh : Tendsto (fun J => h J / σ.u J) σ.𝒰 (𝓝 b)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 (exists_pointwise_ultrafilter_limit σ.𝒰 fun J => g J / σ.u J)) := by
  refine tendsto_ultrafilter_of_bounded_1 σ.𝒰 (C := |a| + |b| + 2) ?_
  filter_upwards [h₁.height_lower_bound_matrix_log one_pos, h₂.height_lower_bound_matrix_log one_pos,
    hf.eventually (eventually_gt_nhds (sub_one_lt a)),
    hh.eventually (eventually_lt_nhds (lt_add_one b))] with J x y z w
  rw [abs_le]
  constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]

theorem tendsto_div_of_comparison (h₁ : scale_comparison_1 σ f g) (h₂ : scale_comparison_1 σ g f)
    (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a) := by
  have hg := tendsto_normalized_ultralimit_1 h₁ h₂ hf hf
  rwa [le_antisymm (h₂.limit_le_add_card_mul hg hf) (h₁.limit_le_add_card_mul hf hg)] at hg

theorem tendsto_mul_scale_div_scale (σ : DivergentUltrafilterScale) (a : ℝ) : Tendsto (fun J => a * σ.u J / σ.u J) σ.𝒰 (𝓝 a) :=
  tendsto_const_nhds.congr' ((eventually_scale_bounds σ).mono fun J blo_104 => by
    show a = a * σ.u J / σ.u J
    rw [mul_div_assoc, div_self blo_104.ne', mul_one])

theorem tendsto_log_approximation_ratio (σ : DivergentUltrafilterScale) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (rational_approximation (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  have hb : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |Real.log (rational_approximation (σ.u J) ϑ) - ϑ * σ.u J| ≤ Real.log 2 :=
    (eventually_scale_bounds σ).mono fun J blo_104 => log_rational_approximation_bound blo_104.le ϑ
  refine tendsto_div_of_comparison (f := fun J => ϑ * σ.u J) ?_ ?_ (tendsto_mul_scale_div_scale σ ϑ)
  all_goals
    intro ε hε
    filter_upwards [hb, eventually_le_scaled_sequence σ (Real.log 2) hε] with J h₁ h₂
    linarith [(abs_le.1 h₁).1, (abs_le.1 h₁).2]

end scale_comparison_1

def is_scale_bounded_sequence (σ : DivergentUltrafilterScale) (m : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

section is_scale_bounded_sequence
variable {m m' : ℕ → ℕ}

theorem scale_bounded_const (σ : DivergentUltrafilterScale) (k : ℕ) : is_scale_bounded_sequence σ fun _ => k :=
  ⟨(k : ℝ) ^ 3, (σ.tendsto_div_zero_of_mul_lt_denominator.eventually_ge_atTop 1).mono fun _ blo_104 =>
    le_mul_of_one_le_right (by positivity) blo_104⟩

theorem is_scale_bounded_sequence.add (h : is_scale_bounded_sequence σ m) (h' : is_scale_bounded_sequence σ m') : is_scale_bounded_sequence σ fun J => m J + m' J := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h₁ h₂
  have ha : (0 : ℝ) ≤ m J := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ m' J := Nat.cast_nonneg _
  push_cast
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg ((m J : ℝ) - m' J))]

theorem is_scale_bounded_sequence.pol_100 {κ : Type} (s : Finset κ) {m : κ → ℕ → ℕ} (h : ∀ i, is_scale_bounded_sequence σ (m i)) :
    is_scale_bounded_sequence σ fun J => ∑ i ∈ s, m i J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using scale_bounded_const σ 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem integral_growth_cubic_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ m : ℕ, m * scaled_observable_preserves_invariant_tensors m ≤ δ * (m : ℝ) ^ 3 + C := by
  set L := |Real.log (4 / δ)|
  set a := 4 * L / (3 * δ) with ha
  have hL : 0 ≤ L := abs_nonneg _
  have ha0 : 0 ≤ a := by positivity
  have h_le_3234 : L = 3 * δ * a / 4 := by rw [ha]; field_simp
  refine ⟨δ * a ^ 3 / 4, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, scaled_observable_preserves_invariant_tensors, zero_mul]
    positivity
  have hx : (0 : ℝ) < m := by exact_mod_cast hm
  have exh_100 : Real.log (2 * m) ≤ δ * m / 2 + 3 * δ * a / 4 := by
    have h2 : (2 * m : ℝ) = (δ * m / 2) * (4 / δ) := by field_simp; ring
    rw [h2, Real.log_mul (by positivity) (by positivity), ← h_le_3234]
    linarith [Real.log_le_sub_one_of_pos (show 0 < δ * m / 2 by positivity),
      le_abs_self (Real.log (4 / δ))]
  have key : 0 ≤ δ / 2 * ((m : ℝ) - a) ^ 2 * (m + a / 2) := by positivity
  unfold scaled_observable_preserves_invariant_tensors
  nlinarith [mul_le_mul_of_nonneg_left exh_100 (by positivity : (0 : ℝ) ≤ m * m)]

theorem is_scale_bounded_sequence.scale_comparison_mul_reciprocal (h : is_scale_bounded_sequence σ m) : scale_comparison_1 σ (fun J => m J * scaled_observable_preserves_invariant_tensors (m J)) fun _ => 0 := by
  obtain ⟨c, hc⟩ := h
  have hc' : (0 : ℝ) < max c 1 := one_pos.trans_le (le_max_right _ _)
  refine scale_comparison_1.cancel_nonzero_differentiable_factor (mul_pos two_pos hc') fun ε hε => ?_
  obtain ⟨C, hC⟩ := integral_growth_cubic_bound hε
  filter_upwards [hc, eventually_scale_bounds σ, eventually_le_scaled_sequence σ C (mul_pos hc' hε)] with J h₁ h₂ h₃
  linarith [hC (m J), mul_le_mul_of_nonneg_left h₁ hε.le,
    mul_le_mul_of_nonneg_right (le_max_left c 1) (mul_pos hε h₂).le]

private theorem reciprocal_integral_bound (m : ℕ) : m * Real.log 2 ≤ scaled_observable_preserves_invariant_tensors m ∧ scaled_observable_preserves_invariant_tensors m ≤ m * scaled_observable_preserves_invariant_tensors m := by
  unfold scaled_observable_preserves_invariant_tensors
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h
  have := Real.log_le_log two_pos (by linarith : (2 : ℝ) ≤ 2 * m)
  exact ⟨mul_le_mul_of_nonneg_left this (by positivity),
    le_mul_of_one_le_left (mul_nonneg (by positivity) ((Real.log_pos one_lt_two).le.trans this)) hm⟩

theorem is_scale_bounded_sequence.log_bound_of_le_sq (h : is_scale_bounded_sequence σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), scaled_observable_preserves_invariant_tensors (m J) ≤ ε * σ.u J := by
  filter_upwards [h.scale_comparison_mul_reciprocal ε hε] with J h₁
  linarith [(reciprocal_integral_bound (m J)).2]

theorem is_scale_bounded_sequence.valuation_le_of_comap_le_pow (h : is_scale_bounded_sequence σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ≤ Real.exp (ε * σ.u J) := by
  have h2 := Real.log_pos one_lt_two
  filter_upwards [h.log_bound_of_le_sq (mul_pos hε h2)] with J blo_104
  have : (m J : ℝ) ≤ ε * σ.u J := by nlinarith [(reciprocal_integral_bound (m J)).1]
  linarith [Real.add_one_le_exp (ε * σ.u J)]

end is_scale_bounded_sequence

def ultrafilter_scale_approximation (σ : DivergentUltrafilterScale) (a : ℝ) (c : ℕ → ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), |(c J : ℝ)| ≤ Real.exp ((a + ε) * σ.u J)
def matrix_sequence_bound_1 (σ : DivergentUltrafilterScale) (a : ℝ) {ι κ : ℕ → Type} (g : ∀ J, Matrix (κ J) (ι J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), rational_matrix_height_bound (g J) (Real.exp ((a + ε) * σ.u J))

section matrix_sequence_bound_1
variable {ι ι' κ κ' μ : ℕ → Type} {a b : ℝ} {c c' : ℕ → ℚ} {g g' : ∀ J, Matrix (κ J) (ι J) ℚ}

theorem eventually_le_exp_scale (σ : DivergentUltrafilterScale) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ Real.exp (ε * σ.u J) :=
  (eventually_le_scaled_sequence σ C hε).mono fun J blo_104 => by linarith [Real.add_one_le_exp (ε * σ.u J)]

theorem exp_half_error_mul (a b ε u : ℝ) :
    Real.exp ((a + ε / 2) * u) * Real.exp ((b + ε / 2) * u) = Real.exp ((a + b + ε) * u) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem constant_rational_scale (σ : DivergentUltrafilterScale) (x : ℚ) : ultrafilter_scale_approximation σ 0 fun _ => x := fun ε hε =>
  (eventually_le_exp_scale σ |(x : ℝ)| hε).mono fun J blo_104 => by rwa [zero_add]

theorem ultrafilter_scale_approximation.mul (h : ultrafilter_scale_approximation σ a c) (h' : ultrafilter_scale_approximation σ b c') :
    ultrafilter_scale_approximation σ (a + b) fun J => c J * c' J := by
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε)] with J h₁ h₂
  rw [Rat.cast_mul, abs_mul, ← exp_half_error_mul a b ε]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) (Real.exp_pos _).le

theorem growth_of_eventually_log_le (pos : ∀ J, 0 < c J)
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), Real.log (c J) ≤ a * σ.u J + Real.log 2) :
    ultrafilter_scale_approximation σ a c := by
  intro ε hε
  filter_upwards [h, eventually_le_scaled_sequence σ (Real.log 2) hε] with J h₁ h₂
  have hc : (0 : ℝ) < c J := by exact_mod_cast pos J
  rw [abs_of_pos hc, ← Real.exp_log hc]
  exact Real.exp_le_exp.2 (by linarith)

theorem rational_approximation_estimate (σ : DivergentUltrafilterScale) (ϑ : ℝ) : ultrafilter_scale_approximation σ ϑ fun J => rational_approximation (σ.u J) ϑ :=
  growth_of_eventually_log_le (fun _ => rational_approximation_pos _ _) ((eventually_scale_bounds σ).mono fun J blo_104 => by
    linarith [(abs_le.1 (log_rational_approximation_bound blo_104.le ϑ)).2])

theorem inverse_approximation_neg (σ : DivergentUltrafilterScale) (ϑ : ℝ) : ultrafilter_scale_approximation σ (-ϑ) fun J => (rational_approximation (σ.u J) ϑ)⁻¹ :=
  growth_of_eventually_log_le (fun _ => inv_pos.2 (rational_approximation_pos _ _)) ((eventually_scale_bounds σ).mono fun J blo_104 => by
    rw [Rat.cast_inv, Real.log_inv]
    linarith [(abs_le.1 (log_rational_approximation_bound blo_104.le ϑ)).1])

theorem matrix_sequence_bound_1.mono (h : matrix_sequence_bound_1 σ a g) (le : a ≤ b) : matrix_sequence_bound_1 σ b g := fun ε hε =>
  ((h ε hε).and (eventually_scale_bounds σ)).mono fun _ blo_104 k i =>
    (blo_104.1 k i).trans (Real.exp_le_exp.2 (by nlinarith [blo_104.2]))

theorem matrix_sequence_bound_of_height (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), rational_matrix_height_bound (g J) (Real.exp (a * σ.u J))) :
    matrix_sequence_bound_1 σ a g := fun ε hε => (h.and (eventually_scale_bounds σ)).mono fun _ blo_104 k i =>
  (blo_104.1 k i).trans (Real.exp_le_exp.2 (by nlinarith [blo_104.2]))

theorem matrix_bound_of_uniform_bound {C : ℝ} (h : ∀ J k i, |(g J k i : ℝ)| ≤ C) : matrix_sequence_bound_1 σ 0 g := by
  intro ε hε
  filter_upwards [eventually_le_exp_scale σ C hε] with J blo_104
  exact fun k i => (h J k i).trans (by rwa [zero_add])

theorem matrix_sequence_bound_zero : matrix_sequence_bound_1 σ a fun J => (0 : Matrix (κ J) (ι J) ℚ) :=
  fun _ _ => Eventually.of_forall fun _ _ _ => by simp [(Real.exp_pos _).le]

theorem matrix_sequence_bound_select (f : ∀ J, κ J → ι J) : matrix_sequence_bound_1 σ 0 fun J => complexity_select_option ℚ (f J) := by
  refine matrix_bound_of_uniform_bound (C := 1) fun J k i => ?_
  simp only [complexity_select_option]
  split_ifs <;> simp

theorem matrix_sequence_bound_const {ρ ρ' : Type} [Finite ρ] [Finite ρ'] (p : Matrix ρ' ρ ℚ) :
    matrix_sequence_bound_1 σ 0 fun _ => p := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun q : ρ' × ρ => |(p q.1 q.2 : ℝ)|).bddAbove
  exact matrix_bound_of_uniform_bound fun _ k i => hC ⟨(k, i), rfl⟩

theorem matrix_sequence_bound_1.matrix_bound_transpose (h : matrix_sequence_bound_1 σ a g) : matrix_sequence_bound_1 σ a fun J => (g J).transpose :=
  fun ε hε => (h ε hε).mono fun _ blo_104 k i => blo_104 i k

theorem matrix_sequence_bound_1.smul (hc : ultrafilter_scale_approximation σ a c) (h : matrix_sequence_bound_1 σ b g) : matrix_sequence_bound_1 σ (a + b) fun J => c J • g J := by
  intro ε hε
  filter_upwards [hc (ε / 2) (half_pos hε), h (ε / 2) (half_pos hε)] with J h₁ h₂
  intro k i
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul, ← exp_half_error_mul a b ε]
  exact mul_le_mul h₁ (h₂ k i) (abs_nonneg _) (Real.exp_pos _).le

theorem matrix_sequence_bound_1.add (h : matrix_sequence_bound_1 σ a g) (h' : matrix_sequence_bound_1 σ a g') : matrix_sequence_bound_1 σ a fun J => g J + g' J := by
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε),
    eventually_le_scaled_sequence σ (Real.log 2) (half_pos hε)] with J h₁ h₂ h₃ k i
  have := Real.exp_le_exp.2 (show Real.log 2 + (a + ε / 2) * σ.u J ≤ (a + ε) * σ.u J by linarith)
  rw [Real.exp_add, Real.exp_log two_pos] at this
  rw [Matrix.add_apply, Rat.cast_add]
  linarith [abs_add_le (g J k i : ℝ) (g' J k i), h₁ k i, h₂ k i]

theorem matrix_sequence_bound_1.mul [∀ J, Fintype (κ J)] (dist_segment_le_max : is_scale_bounded_sequence σ fun J => Fintype.card (κ J))
    {s : ∀ J, Matrix (μ J) (κ J) ℚ} (hs : matrix_sequence_bound_1 σ a s) (h : matrix_sequence_bound_1 σ b g) :
    matrix_sequence_bound_1 σ (a + b) fun J => s J * g J := by
  intro ε hε
  have h_le_1798 : 0 < ε / 3 := by positivity
  filter_upwards [hs (ε / 3) h_le_1798, h (ε / 3) h_le_1798, dist_segment_le_max.valuation_le_of_comap_le_pow h_le_1798] with J h₁ h₂ h₃
  intro k i
  set A := Real.exp ((a + ε / 3) * σ.u J) * Real.exp ((b + ε / 3) * σ.u J)
  rw [Matrix.mul_apply, Rat.cast_sum]
  calc _ ≤ ∑ j, |((s J k j * g J j i : ℚ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : κ J, A := Finset.sum_le_sum fun j _ => by
        rw [Rat.cast_mul, abs_mul]
        exact mul_le_mul (h₁ k j) (h₂ j i) (abs_nonneg _) (by positivity)
    _ ≤ Real.exp (ε / 3 * σ.u J) * A := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; gcongr
    _ = _ := by simp only [A, ← Real.exp_add]; congr 1; ring

theorem matrix_sequence_bound_1.matrix_bound_from_cols {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : matrix_sequence_bound_1 σ a g) (h' : matrix_sequence_bound_1 σ a g') :
    matrix_sequence_bound_1 σ a fun J => Matrix.fromCols (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J h₁ h₂
  rintro k (i | i)
  exacts [h₁ k i, h₂ k i]

theorem matrix_sequence_bound_1.finsum_sigma_of_finite_support {I : Type} [Finite I] {ι : I → ℕ → Type} {g : ∀ i J, Matrix (κ J) (ι i J) ℚ}
    (h : ∀ i, matrix_sequence_bound_1 σ a (g i)) :
    matrix_sequence_bound_1 σ a fun J => Matrix.of fun k (p : Σ i, ι i J) => g p.1 J k p.2 := by
  intro ε hε
  filter_upwards [Filter.eventually_all.2 fun i => h i ε hε] with J blo_104
  intro k p
  exact blo_104 p.1 k p.2

end matrix_sequence_bound_1

end MatrixMeasures
end Ari_102
