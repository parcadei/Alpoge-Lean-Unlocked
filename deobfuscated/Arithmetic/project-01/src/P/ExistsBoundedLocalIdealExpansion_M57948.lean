module

public import P.InfStepLeSumStep_M77897

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.weighted_atlas_transform.IntegrableFunctions_8
open MetricCone Mri_100
variable {L : Type*} [CompleteValuedLattice L] {z z' : Mri_100 L}

def filtration_integrability (z : Mri_100 L) : Prop := ∀ a, z.step a = z.step (⌈a⌉ : ℤ)

theorem filtration_integrability.exists_computable_growth_exponent (h : filtration_integrability z) {R : ℕ} (low : z.step (-R) = ⊤) (high : z.step (R + 1) = ⊥) :
    BoundedFiltration z R where
  low a ha := top_unique (low.ge.trans (z.anti ha))
  high a ha := by
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [h a]
    exact bot_unique ((z.anti (by exact_mod_cast this)).trans high.le)

theorem filtration_integrability.step_convolution_eq_integer_sup (h : filtration_integrability z) (h' : filtration_integrability z') (c : ℝ) :
    ⨆ a, z.step a ⊓ z'.step (c - a) = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  refine le_antisymm (iSup_le fun a => le_iSup_of_le ⌈a⌉ (inf_le_inf (h a).le ?_))
    (iSup_le fun a => le_iSup_of_le (a : ℝ) (inf_le_inf_left _ ?_))
  · have : ⌈c⌉ - ⌈a⌉ ≤ ⌈c - a⌉ := by
      have := Int.ceil_add_le (c - a) a
      rw [sub_add_cancel] at this
      linarith
    rw [h' (c - a)]
    exact z'.anti (Int.cast_le.2 this)
  · rw [h' (c - a), Int.ceil_sub_intCast]

theorem filtration_integrability.sum_step_eq_finset_sup (h : filtration_integrability z) (h' : filtration_integrability z') (c : ℝ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  rw [Mri_100.sum_step_eq_finset_sup]
  simp only [h.step_convolution_eq_integer_sup h']
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a => inf_le_inf_left _ (z'.anti ?_))
  · obtain ⟨c', low, high⟩ := exists_between (show (⌈c⌉ : ℝ) - 1 < c by linarith [Int.ceil_lt_add_one c])
    have sta_101 : ⌈c'⌉ = ⌈c⌉ := Int.ceil_eq_iff.2 ⟨low, high.le.trans (Int.le_ceil c)⟩
    exact iInf₂_le_of_le c' high (by rw [sta_101])
  · exact Int.cast_le.2 (sub_le_sub_right (Int.ceil_mono (le_of_lt hc')) a)

theorem filtration_integrability.box (h : filtration_integrability z) (h' : filtration_integrability z') : filtration_integrability (z ⊞₂ z') := fun c => by
  rw [h.sum_step_eq_finset_sup h', h.sum_step_eq_finset_sup h', Int.ceil_intCast]

theorem bounded_filtration_sum {R R' : ℝ} (h : BoundedFiltration z R) (h' : BoundedFiltration z' R') : BoundedFiltration (z ⊞₂ z') (R + R') where
  low c hc := by
    have := inf_step_le_sum_step_1 z z' (-R) (c + R)
    rwa [h.low _ le_rfl, h'.low _ (by linarith), inf_idem, top_le_iff, show -R + (c + R) = c by ring] at this
  high c hc := by
    obtain ⟨c', low, high⟩ := exists_between hc
    rw [Mri_100.sum_step_eq_finset_sup]
    refine bot_unique (iInf₂_le_of_le c' high (iSup_le fun a => ?_))
    rcases le_or_gt a R with ha | ha
    · rw [h'.high _ (by linarith), inf_bot_eq]
    · rw [h.high _ ha, bot_inf_eq]

private theorem ceil_ceil_div_nat (a : ℝ) {n : ℕ} (hn : 0 < n) : ⌈(⌈a⌉ : ℝ) / n⌉ = ⌈a / n⌉ := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ pos, div_le_iff₀ pos]
  exact_mod_cast Int.ceil_le (z := k * n)

theorem filtration_integrability.exists_bounded_local_ideal_expansion : filtration_integrability (0 : Mri_100 L) := fun a => by
  simp only [zero_step, Int.cast_nonpos, Int.ceil_nonpos]

theorem filtration_integrability.smul (h : filtration_integrability z) (n : ℕ) : filtration_integrability ((n : ℝ≥0) • z) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Nat.cast_zero, MetricCone.nnreal_zero_smul]
    exact filtration_integrability.exists_bounded_local_ideal_expansion
  · intro a
    have ne : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [smul_step_bounds ne, smul_step_bounds ne, h, h (_ / _), NNReal.coe_natCast, ceil_ceil_div_nat a hn]

theorem filtration_integrability.represents_ultralimit_scalar_action (h : filtration_integrability z) (q : ℤ) : filtration_integrability (z.represents_ultralimit_scalar_action q) := fun a => by
  rw [shift_step, shift_step, h, Int.ceil_sub_intCast, Int.cast_sub]

private theorem integral_eq_sum_of_steps {g : ℝ → ℝ} (hg : ∀ a, g a = g (⌈a⌉ : ℤ))
    (int : ∀ a b, IntervalIntegrable g volume a b) (m : ℤ) (n : ℕ) :
    ∫ a in (m - n : ℝ)..m, g a = ∑ i ∈ Finset.range n, g (m - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have le : (m - (n + 1 : ℕ) : ℝ) ≤ m - n := by push_cast; linarith
    have cell : EqOn g (fun _ => g (m - n)) (Ioc (m - (n + 1 : ℕ) : ℝ) (m - n)) := fun a ha => by
      have : ⌈a⌉ = m - n := Int.ceil_eq_iff.2 (by push_cast at ha ⊢; exact ⟨by linarith [ha.1], ha.2⟩)
      rw [hg a, this, Int.cast_sub, Int.cast_natCast]
    rw [Finset.sum_range_succ, ← ih, ← intervalIntegral.integral_add_adjacent_intervals (int _ (m - n)) (int _ _),
      add_comm, intervalIntegral.integral_of_le le, setIntegral_congr_fun measurableSet_Ioc cell,
      ← intervalIntegral.integral_of_le le]
    simp

theorem filtration_integrability.filtration_step_pairing_bound (h : filtration_integrability z) {R : ℕ} (hR : BoundedFiltration z R) (y : Mri_100 L) :
    matrix_family_bilinear_form z y = -R * y.mul_volume_ball_le_lintegral_of_circle_average + ∑ i ∈ Finset.range (2 * R), matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (z.step (R - i))) y := by
  have := integral_eq_sum_of_steps (g := fun a => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (z.step a)) y) (fun a => by rw [← h a])
    (interval_integrable_step_pairing z y) R (2 * R)
  rw [pairing_eq_integral_add_boundary R.cast_nonneg (hR.low _ le_rfl) hR.high, ← Int.cast_natCast R, ← this]
  congr 2
  push_cast
  ring

theorem filtration_integrability.bilinear_form_add_eq_sum (h : filtration_integrability z) {R : ℕ} (hR : BoundedFiltration z R) (S : L) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) z + R * val S = ∑ i ∈ Finset.range (2 * R), val (S ⊓ z.step (R - i)) := by
  simp only [matrix_family_pairing_comm (algebraic_independent_of_adjoin_eq_top S), h.filtration_step_pairing_bound hR, residual_total_eq_val, bilinear_residual_eq_val_inf, inf_comm S]
  ring

theorem filtration_integrability.projection_coloring_eq (h : filtration_integrability z) {R : ℕ} (hR : BoundedFiltration z R) :
    z.mul_volume_ball_le_lintegral_of_circle_average + R * paired_integrals_eq_diagonal L = ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
  simpa only [pairing_top_eq, top_inf_eq, paired_integrals_eq_diagonal] using h.bilinear_form_add_eq_sum hR ⊤

private theorem double_sum_min_eq_weighted_sum (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, f (min i k) =
    ∑ i ∈ Finset.range n, (2 * (n - i : ℝ) - 1) * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have col : ∑ i ∈ Finset.range n, f (min i n) = ∑ i ∈ Finset.range n, f i :=
      Finset.sum_congr rfl fun i hi => by rw [min_eq_left (Finset.mem_range.1 hi).le]
    have row : ∑ i ∈ Finset.range n, f (min n i) = ∑ i ∈ Finset.range n, f i := by simpa only [min_comm] using col
    have shift : ∑ i ∈ Finset.range n, (2 * ((n + 1 : ℕ) - i : ℝ) - 1) * f i =
        ∑ i ∈ Finset.range n, (2 * (n - i : ℝ) - 1) * f i + 2 * ∑ i ∈ Finset.range n, f i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, ih, col, row, shift, min_self]
    push_cast
    ring

theorem filtration_integrability.norm_sq_eq_step_sum (h : filtration_integrability z) {R : ℕ} (hR : BoundedFiltration z R) :
    isi_100 z ^ 2 = R ^ 2 * paired_integrals_eq_diagonal L + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) := by
  have meet : ∀ i k : ℕ, z.step (R - i) ⊓ z.step (R - k) = z.step (R - (min i k : ℕ)) := fun i k => by
    rcases le_total i k with hik | hik
    · rw [min_eq_left hik, inf_eq_left.2 (z.anti (sub_le_sub_left (Nat.cast_le.2 hik) _))]
    · rw [min_eq_right hik, inf_eq_right.2 (z.anti (sub_le_sub_left (Nat.cast_le.2 hik) _))]
  have linear_functional_bound_of_thresholds : ∀ i : ℕ, matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (z.step (R - i))) z =
      ∑ k ∈ Finset.range (2 * R), val (z.step (R - (min i k : ℕ))) - R * val (z.step (R - i)) := fun i => by
    simp only [← meet, ← h.bilinear_form_add_eq_sum hR, add_sub_cancel_right]
  have split : ∑ i ∈ Finset.range (2 * R), (2 * ((2 * R : ℕ) - i : ℝ) - 1) * val (z.step (R - i)) =
      ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) +
        2 * R * ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [← pairing_self_eq_norm_sq, h.filtration_step_pairing_bound hR]
  simp only [linear_functional_bound_of_thresholds, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [double_sum_min_eq_weighted_sum fun i => val (z.step (R - i)), split, ← h.projection_coloring_eq hR]
  ring

end Ari_102.weighted_atlas_transform.IntegrableFunctions_8
