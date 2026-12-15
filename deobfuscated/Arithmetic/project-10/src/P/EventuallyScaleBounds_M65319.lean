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

theorem ceil_exp_pos (x : ℝ) : (0 : ℚ) < ⌈Real.exp x⌉ := by exact_mod_cast Int.ceil_pos.2 (Real.exp_pos x)

theorem rational_approximation_pos (u ϑ : ℝ) : 0 < rational_approximation u ϑ := by
  unfold rational_approximation
  split_ifs
  exacts [ceil_exp_pos _, inv_pos.2 (ceil_exp_pos _)]

theorem abs_log_ceil_exp_sub_le {x : ℝ} (hx : 0 ≤ x) : |Real.log (⌈Real.exp x⌉ : ℤ) - x| ≤ Real.log 2 := by
  have h₁ : Real.exp x ≤ (⌈Real.exp x⌉ : ℤ) := Int.le_ceil _
  have h₂ : ((⌈Real.exp x⌉ : ℤ) : ℝ) ≤ 2 * Real.exp x := by
    linarith [Int.ceil_lt_add_one (Real.exp x), Real.one_le_exp hx]
  have h₃ := Real.log_le_log (Real.exp_pos x) h₁
  have h₄ := Real.log_le_log ((Real.exp_pos x).trans_le h₁) h₂
  rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne'] at h₄
  rw [Real.log_exp] at h₃ h₄
  rw [abs_of_nonneg (sub_nonneg.2 h₃)]
  linarith

theorem log_rational_approximation_bound {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (rational_approximation u ϑ) - ϑ * u| ≤ Real.log 2 := by
  unfold rational_approximation
  split_ifs with h
  · simpa using abs_log_ceil_exp_sub_le (mul_nonneg h hu)
  · have := abs_log_ceil_exp_sub_le (mul_nonneg (neg_nonneg.2 (not_le.1 h).le) hu)
    rw [Rat.cast_inv, Real.log_inv, Rat.cast_intCast, ← abs_neg]
    convert this using 2
    ring

variable {σ : DivergentUltrafilterScale}

theorem eventually_scale_bounds (σ : DivergentUltrafilterScale) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J := σ.tendsto_div_zero_of_mul_lt_denominator.eventually_gt_atTop 0

theorem eventually_le_scaled_sequence (σ : DivergentUltrafilterScale) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ ε * σ.u J :=
  (σ.tendsto_div_zero_of_mul_lt_denominator.const_mul_atTop hε).eventually_ge_atTop C

def scale_comparison_1 (σ : DivergentUltrafilterScale) (f g : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + ε * σ.u J

section scale_comparison_1
variable {f g h : ℕ → ℝ} {a b : ℝ}

theorem scale_comparison_1.cancel_nonzero_differentiable_factor {K : ℝ} (hK : 0 < K) (H : ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + K * (ε * σ.u J)) :
    scale_comparison_1 σ f g := fun ε hε => (H (ε / K) (div_pos hε hK)).mono fun J blo_104 => by
  rwa [← mul_assoc, mul_div_cancel₀ _ hK.ne'] at blo_104

theorem scale_comparison_1.trans (h₁ : scale_comparison_1 σ f g) (h₂ : scale_comparison_1 σ g h) : scale_comparison_1 σ f h :=
  .cancel_nonzero_differentiable_factor two_pos fun ε hε => by
    filter_upwards [h₁ ε hε, h₂ ε hε] with J h₁ h₂
    linarith

theorem scale_comparison_1.height_lower_bound_matrix_log (H : scale_comparison_1 σ f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J / σ.u J ≤ g J / σ.u J + ε := by
  filter_upwards [H ε hε, eventually_scale_bounds σ] with J blo_104 pos
  rwa [div_add' _ _ _ pos.ne', div_le_div_iff_of_pos_right pos]

theorem scale_comparison_1.limit_le_add_card_mul (H : scale_comparison_1 σ f g) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 b)) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto hf (hg.add_const ε) (H.height_lower_bound_matrix_log hε)

theorem tendsto_normalized_ultralimit_1 (h₁ : scale_comparison_1 σ f g) (h₂ : scale_comparison_1 σ g h) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hh : Tendsto (fun J => h J / σ.u J) σ.𝒰 (𝓝 b)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 (exists_pointwise_ultrafilter_limit σ.𝒰 fun J => g J / σ.u J)) := by
  refine tendsto_ultrafilter_of_bounded_1 σ.𝒰 (C := |a| + |b| + 2) ?_
  filter_upwards [h₁.height_lower_bound_matrix_log one_pos, h₂.height_lower_bound_matrix_log one_pos, hf.eventually (lt_mem_nhds (sub_one_lt a)),
    hh.eventually (gt_mem_nhds (lt_add_one b))] with J h₁ h₂ h₃ h₄
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]

theorem tendsto_div_of_comparison (h₁ : scale_comparison_1 σ f g) (h₂ : scale_comparison_1 σ g f) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a) := by
  have hg := tendsto_normalized_ultralimit_1 h₁ h₂ hf hf
  rwa [le_antisymm (h₁.limit_le_add_card_mul hf hg) (h₂.limit_le_add_card_mul hg hf)]

theorem tendsto_mul_scale_div_scale (σ : DivergentUltrafilterScale) (a : ℝ) : Tendsto (fun J => a * σ.u J / σ.u J) σ.𝒰 (𝓝 a) :=
  tendsto_const_nhds.congr' ((eventually_scale_bounds σ).mono fun _ blo_104 => (mul_div_cancel_right₀ _ blo_104.ne').symm)

theorem tendsto_log_approximation_ratio (σ : DivergentUltrafilterScale) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (rational_approximation (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine tendsto_div_of_comparison (fun ε hε => ?_) (fun ε hε => ?_) (tendsto_mul_scale_div_scale σ ϑ) <;>
  filter_upwards [eventually_scale_bounds σ, eventually_le_scaled_sequence σ (Real.log 2) hε] with J pos blo_104 <;>
  linarith [abs_le.1 (log_rational_approximation_bound pos.le ϑ)]
end scale_comparison_1

def is_scale_bounded_sequence (σ : DivergentUltrafilterScale) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

section is_scale_bounded_sequence
variable {m m' : ℕ → ℕ}

theorem scale_bounded_const (σ : DivergentUltrafilterScale) (k : ℕ) : is_scale_bounded_sequence σ fun _ => k :=
  ⟨1, eventually_le_scaled_sequence σ _ one_pos⟩

theorem is_scale_bounded_sequence.add (h : is_scale_bounded_sequence σ m) (h' : is_scale_bounded_sequence σ m') : is_scale_bounded_sequence σ fun J => m J + m' J := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [h, h'] with J h h'
  have : ((m J : ℝ) + m' J) ^ 3 ≤ 4 * ((m J : ℝ) ^ 3 + (m' J : ℝ) ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)))
      (sq_nonneg ((m J : ℝ) - m' J))]
  push_cast
  linarith

theorem is_scale_bounded_sequence.pol_100 {κ : Type} (s : Finset κ) {m : κ → ℕ → ℕ} (h : ∀ i, is_scale_bounded_sequence σ (m i)) :
    is_scale_bounded_sequence σ fun J => ∑ i ∈ s, m i J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using scale_bounded_const σ 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem integral_growth_cubic_bound {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ m : ℕ, m * scaled_observable_preserves_invariant_tensors m ≤ δ * (m : ℝ) ^ 3 + C := by
  have lim : Tendsto (fun m : ℕ => Real.log (2 * m) / m) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).const_mul 2
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    simp only [Function.comp, id]
    rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((lim.eventually (gt_mem_nhds hδ)).and (eventually_gt_atTop 0))
  refine ⟨k * scaled_observable_preserves_invariant_tensors k, fun m => ?_⟩
  rcases le_total k m with h | h
  · have pos : (0 : ℝ) < m := by exact_mod_cast (hk m h).2
    have := mul_le_mul_of_nonneg_left ((div_lt_iff₀ pos).1 (hk m h).1).le (mul_pos pos pos).le
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (reciprocal_integral_bound_nonneg k)
    rw [scaled_observable_preserves_invariant_tensors]
    nlinarith
  · have : (m : ℝ) * scaled_observable_preserves_invariant_tensors m ≤ k * scaled_observable_preserves_invariant_tensors k :=
      mul_le_mul (by exact_mod_cast h) (integral_bound_mono_1 h) (reciprocal_integral_bound_nonneg m) (Nat.cast_nonneg k)
    have : 0 ≤ δ * (m : ℝ) ^ 3 := by positivity
    linarith

theorem is_scale_bounded_sequence.scale_comparison_mul_reciprocal (h : is_scale_bounded_sequence σ m) : scale_comparison_1 σ (fun J => m J * scaled_observable_preserves_invariant_tensors (m J)) fun _ => 0 := by
  obtain ⟨c, h⟩ := h
  refine .cancel_nonzero_differentiable_factor (K := |c| + 1) (by positivity) fun ε hε => ?_
  obtain ⟨C, hC⟩ := integral_growth_cubic_bound hε
  filter_upwards [h, eventually_scale_bounds σ, eventually_le_scaled_sequence σ C hε] with J blo_104 pos h_le_3681
  have := mul_le_mul_of_nonneg_left (blo_104.trans (mul_le_mul_of_nonneg_right (le_abs_self c) pos.le)) hε.le
  linarith [hC (m J)]

theorem is_scale_bounded_sequence.log_bound_of_le_sq (h : is_scale_bounded_sequence σ m) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), scaled_observable_preserves_invariant_tensors (m J) ≤ ε * σ.u J := by
  filter_upwards [h.scale_comparison_mul_reciprocal ε hε] with J blo_104
  refine le_trans ?_ (blo_104.trans_eq (zero_add _))
  rcases (m J).eq_zero_or_pos with e | pos
  · simp [e, scaled_observable_preserves_invariant_tensors]
  · exact le_mul_of_one_le_left (reciprocal_integral_bound_nonneg _) (by exact_mod_cast pos)

theorem is_scale_bounded_sequence.valuation_le_of_comap_le_pow (h : is_scale_bounded_sequence σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ≤ Real.exp (ε * σ.u J) := by
  filter_upwards [h.log_bound_of_le_sq hε, eventually_scale_bounds σ] with J blo_104 pos
  rcases (m J).eq_zero_or_pos with e | hm
  · rw [e, Nat.cast_zero]
    positivity
  · have hm : (1 : ℝ) ≤ m J := by exact_mod_cast hm
    rw [← Real.log_le_iff_le_exp (by linarith)]
    refine le_trans ((Real.log_le_log (y := 2 * m J) (by linarith) (by linarith)).trans ?_) blo_104
    exact le_mul_of_one_le_left (Real.log_nonneg (by linarith)) hm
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
  ring_nf

theorem constant_rational_scale (σ : DivergentUltrafilterScale) (x : ℚ) : ultrafilter_scale_approximation σ 0 fun _ => x := fun ε hε => by
  simpa using eventually_le_exp_scale σ _ hε

theorem ultrafilter_scale_approximation.mul (h : ultrafilter_scale_approximation σ a c) (h' : ultrafilter_scale_approximation σ b c') : ultrafilter_scale_approximation σ (a + b) fun J => c J * c' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with J h h'
  rw [Rat.cast_mul, abs_mul, ← exp_half_error_mul]
  gcongr

theorem growth_of_eventually_log_le (pos : ∀ J, 0 < c J) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), Real.log (c J) ≤ a * σ.u J + Real.log 2) :
    ultrafilter_scale_approximation σ a c := fun ε hε => by
  filter_upwards [h, eventually_le_scaled_sequence σ (Real.log 2) hε] with J h blo_104
  have : (0 : ℝ) < c J := by exact_mod_cast pos J
  rw [abs_of_pos this, ← Real.log_le_iff_le_exp this]
  linarith

theorem rational_approximation_estimate (σ : DivergentUltrafilterScale) (ϑ : ℝ) : ultrafilter_scale_approximation σ ϑ fun J => rational_approximation (σ.u J) ϑ :=
  growth_of_eventually_log_le (fun _ => rational_approximation_pos _ _) <| (eventually_scale_bounds σ).mono fun J blo_104 => by
    linarith [(abs_le.1 (log_rational_approximation_bound blo_104.le ϑ)).2]

theorem inverse_approximation_neg (σ : DivergentUltrafilterScale) (ϑ : ℝ) : ultrafilter_scale_approximation σ (-ϑ) fun J => (rational_approximation (σ.u J) ϑ)⁻¹ :=
  growth_of_eventually_log_le (fun _ => inv_pos.2 (rational_approximation_pos _ _)) <| (eventually_scale_bounds σ).mono fun J blo_104 => by
    rw [Rat.cast_inv, Real.log_inv]
    linarith [(abs_le.1 (log_rational_approximation_bound blo_104.le ϑ)).1]

theorem matrix_sequence_bound_1.mono (h : matrix_sequence_bound_1 σ a g) (le : a ≤ b) : matrix_sequence_bound_1 σ b g := fun ε hε => by
  filter_upwards [h ε hε, eventually_scale_bounds σ] with J h pos k i
  exact (h k i).trans (by gcongr)

theorem matrix_sequence_bound_of_height (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), rational_matrix_height_bound (g J) (Real.exp (a * σ.u J))) : matrix_sequence_bound_1 σ a g :=
  fun ε hε => by
    filter_upwards [h, eventually_scale_bounds σ] with J h pos k i
    exact (h k i).trans (by gcongr; linarith)

theorem matrix_bound_of_uniform_bound {C : ℝ} (h : ∀ J k i, |(g J k i : ℝ)| ≤ C) : matrix_sequence_bound_1 σ 0 g := fun ε hε => by
  filter_upwards [eventually_le_exp_scale σ C hε] with J blo_104 k i
  rw [zero_add]
  exact (h J k i).trans blo_104

theorem matrix_sequence_bound_zero : matrix_sequence_bound_1 σ a fun J => (0 : Matrix (κ J) (ι J) ℚ) :=
  fun _ _ => .of_forall fun _ _ _ => by simp [Real.exp_nonneg]

theorem matrix_sequence_bound_select (f : ∀ J, κ J → ι J) : matrix_sequence_bound_1 σ 0 fun J => complexity_select_option ℚ (f J) :=
  matrix_bound_of_uniform_bound (C := 1) fun J k i => by unfold complexity_select_option; split_ifs <;> simp

theorem matrix_sequence_bound_const {ρ ρ' : Type} [Finite ρ] [Finite ρ'] (p : Matrix ρ' ρ ℚ) : matrix_sequence_bound_1 σ 0 fun _ => p := by
  obtain ⟨C, hC⟩ := Finite.bddAbove_range fun q : ρ' × ρ => |(p q.1 q.2 : ℝ)|
  exact matrix_bound_of_uniform_bound fun _ k i => hC ⟨(k, i), rfl⟩

theorem matrix_sequence_bound_1.matrix_bound_transpose (h : matrix_sequence_bound_1 σ a g) : matrix_sequence_bound_1 σ a fun J => (g J).transpose :=
  fun ε hε => (h ε hε).mono fun _ blo_104 k i => blo_104 i k

theorem matrix_sequence_bound_1.smul (hc : ultrafilter_scale_approximation σ a c) (h : matrix_sequence_bound_1 σ b g) : matrix_sequence_bound_1 σ (a + b) fun J => c J • g J := fun ε hε => by
  filter_upwards [hc _ (half_pos hε), h _ (half_pos hε)] with J hc h k i
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul, ← exp_half_error_mul]
  exact mul_le_mul hc (h k i) (abs_nonneg _) (Real.exp_nonneg _)

theorem matrix_sequence_bound_1.add (h : matrix_sequence_bound_1 σ a g) (h' : matrix_sequence_bound_1 σ a g') : matrix_sequence_bound_1 σ a fun J => g J + g' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε), eventually_le_exp_scale σ 2 (half_pos hε)] with J h h' two k i
  have e := exp_half_error_mul a 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.add_apply, Rat.cast_add, ← e]
  have := mul_le_mul_of_nonneg_left two (Real.exp_nonneg ((a + ε / 2) * σ.u J))
  linarith [abs_add_le (g J k i : ℝ) (g' J k i), h k i, h' k i]

theorem matrix_sequence_bound_1.mul [∀ J, Fintype (κ J)] (dist_segment_le_max : is_scale_bounded_sequence σ fun J => Fintype.card (κ J)) {s : ∀ J, Matrix (μ J) (κ J) ℚ}
    (hs : matrix_sequence_bound_1 σ a s) (h : matrix_sequence_bound_1 σ b g) : matrix_sequence_bound_1 σ (a + b) fun J => s J * g J := fun ε hε => by
  have hε' := half_pos (half_pos hε)
  filter_upwards [hs _ hε', h _ hε', dist_segment_le_max.valuation_le_of_comap_le_pow (half_pos hε)] with J hs h hm k i
  have e := exp_half_error_mul (a + b) 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.mul_apply, Rat.cast_sum, ← e, mul_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (Real.exp ((a + b + ε / 2) * σ.u J)) fun j _ => ?_).trans ?_
  · rw [Rat.cast_mul, abs_mul, ← exp_half_error_mul]
    exact mul_le_mul (hs k j) (h j i) (abs_nonneg _) (Real.exp_nonneg _)
  · rw [nsmul_eq_mul, Finset.card_univ]
    gcongr

theorem matrix_sequence_bound_1.matrix_bound_from_cols {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : matrix_sequence_bound_1 σ a g) (h' : matrix_sequence_bound_1 σ a g') :
    matrix_sequence_bound_1 σ a fun J => Matrix.fromCols (g J) (g' J) := fun ε hε => by
  filter_upwards [h ε hε, h' ε hε] with J h h' k i
  cases i
  exacts [h _ _, h' _ _]

theorem matrix_sequence_bound_1.finsum_sigma_of_finite_support {I : Type} [Finite I] {ι : I → ℕ → Type} {g : ∀ i J, Matrix (κ J) (ι i J) ℚ}
    (h : ∀ i, matrix_sequence_bound_1 σ a (g i)) : matrix_sequence_bound_1 σ a fun J => Matrix.of fun k (p : Σ i, ι i J) => g p.1 J k p.2 :=
  fun ε hε => (eventually_all.2 fun i => h i ε hε).mono fun _ blo_104 k p => blo_104 p.1 k p.2
end matrix_sequence_bound_1

end MatrixMeasures
end Ari_102
