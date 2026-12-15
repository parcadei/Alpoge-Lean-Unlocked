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

private theorem ceil_ceil_div_nat (a : ℝ) {n : ℕ} (hn : 0 < n) : ⌈(⌈a⌉ : ℝ) / n⌉ = ⌈a / n⌉ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine le_antisymm (Int.ceil_le.2 ((div_le_iff₀ hn').2 ?_)) (Int.ceil_mono (by gcongr; exact Int.le_ceil a))
  have : a ≤ ((⌈a / n⌉ * n : ℤ) : ℝ) := by push_cast; exact (div_le_iff₀ hn').1 (Int.le_ceil _)
  exact_mod_cast Int.ceil_le.2 this

private theorem integral_eq_sum_of_steps {g : ℝ → ℝ} (hg : ∀ a, g a = g (⌈a⌉ : ℤ))
    (int : ∀ a b, IntervalIntegrable g volume a b) (m : ℤ) (n : ℕ) :
    ∫ a in (m - n : ℝ)..m, g a = ∑ i ∈ Finset.range n, g (m - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : ∫ a in (m - (n + 1 : ℕ) : ℝ)..(m - n), g a = g (m - n) := by
      rw [intervalIntegral.integral_of_le (by push_cast; linarith),
        setIntegral_congr_fun measurableSet_Ioc (g := fun _ => g (m - n)) fun a ha => ?_]
      · rw [setIntegral_const, Real.volume_real_Ioc_of_le (by push_cast; linarith), smul_eq_mul]
        push_cast; ring
      · obtain ⟨h1, h2⟩ := ha; push_cast at h1
        rw [hg a, Int.ceil_eq_iff.2 (⟨by push_cast; linarith, by push_cast; linarith⟩ :
          ((m - n : ℤ) : ℝ) - 1 < a ∧ a ≤ ((m - n : ℤ) : ℝ))]
        push_cast; rfl
    rw [Finset.sum_range_succ, ← ih, ← step]
    exact (intervalIntegral.integral_add_adjacent_intervals (int _ _) (int _ _)).symm.trans (add_comm _ _)

private theorem double_sum_min_eq_weighted_sum (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, f (min i k) =
    ∑ i ∈ Finset.range n, (2 * (n - i : ℝ) - 1) * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∀ i ∈ Finset.range n, f (min i n) = f i := fun i hi => by rw [min_eq_left (Finset.mem_range.1 hi).le]
    have h2 : ∀ k ∈ Finset.range n, f (min n k) = f k := fun k hk => by rw [min_eq_right (Finset.mem_range.1 hk).le]
    have e : ∀ i ∈ Finset.range n,
        (2 * (((n + 1 : ℕ) : ℝ) - i) - 1) * f i = (2 * ((n : ℝ) - i) - 1) * f i + 2 * f i :=
      fun i _ => by push_cast; ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, min_self]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ih, Finset.sum_congr rfl e, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    push_cast; ring

theorem filtration_integrability.exists_computable_growth_exponent (h : filtration_integrability z) {R : ℕ} (low : z.step (-R) = ⊤) (high : z.step (R + 1) = ⊥) :
    BoundedFiltration z R where
  low a ha := by rw [← top_le_iff, ← low]; exact z.anti ha
  high a ha := by
    rw [h a, ← le_bot_iff, ← high]
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.add_one_le_of_lt (Int.lt_ceil.2 (by exact_mod_cast ha))
    exact z.anti (by exact_mod_cast this)

theorem filtration_integrability.step_convolution_eq_integer_sup (h : filtration_integrability z) (h' : filtration_integrability z') (c : ℝ) :
    ⨆ a, z.step a ⊓ z'.step (c - a) = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  refine le_antisymm (iSup_le fun a => le_iSup_of_le ⌈a⌉ ?_) (iSup_le fun n => le_iSup_of_le (n - ⌈c⌉ + c) ?_)
  · rw [h a, h' (c - a)]
    refine inf_le_inf_left _ (z'.anti ?_)
    have : ⌈c⌉ ≤ ⌈c - a⌉ + ⌈a⌉ := by simpa using Int.ceil_add_le (c - a) a
    exact_mod_cast (by omega : ⌈c⌉ - ⌈a⌉ ≤ ⌈c - a⌉)
  · refine inf_le_inf (z.anti (by linarith [Int.le_ceil c])) (le_of_eq ?_)
    congr 1; push_cast; ring

theorem filtration_integrability.sum_step_eq_finset_sup (h : filtration_integrability z) (h' : filtration_integrability z') (c : ℝ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  simp only [Mri_100.sum_step_eq_finset_sup, h.step_convolution_eq_integer_sup h']
  have lt := Int.ceil_lt_add_one c
  have le := Int.le_ceil c
  refine le_antisymm (iInf₂_le_of_le ((⌈c⌉ - 1 + c) / 2) (by simp only [mem_Iio]; linarith) (le_of_eq ?_))
    (le_iInf₂ fun c' hc => iSup_mono fun a => inf_le_inf_left _ (z'.anti ?_))
  · rw [(Int.ceil_eq_iff (z := ⌈c⌉)).2 ⟨by linarith, by linarith⟩]
  · exact_mod_cast Int.sub_le_sub_right (Int.ceil_mono (mem_Iio.1 hc).le) a

theorem filtration_integrability.box (h : filtration_integrability z) (h' : filtration_integrability z') : filtration_integrability (z ⊞₂ z') := fun c => by
  rw [h.sum_step_eq_finset_sup h', h.sum_step_eq_finset_sup h', Int.ceil_intCast]

theorem bounded_filtration_sum {R R' : ℝ} (h : BoundedFiltration z R) (h' : BoundedFiltration z' R') : BoundedFiltration (z ⊞₂ z') (R + R') where
  low a ha := by
    have := inf_step_le_sum_step_1 z z' (-R) (a + R)
    rwa [h.low (-R) le_rfl, h'.low (a + R) (by linarith), top_inf_eq, show -R + (a + R) = a by ring,
      top_le_iff] at this
  high a ha := by
    obtain ⟨c, hc, hca⟩ := exists_between ha
    refine le_bot_iff.1 ((Mri_100.sum_step_eq_finset_sup z z' a).le.trans (iInf₂_le_of_le c hca (iSup_le fun b => ?_)))
    rcases le_or_gt b R with hb | hb
    · simp [h'.high (c - b) (by linarith)]
    · simp [h.high b hb]

theorem filtration_integrability.exists_bounded_local_ideal_expansion : filtration_integrability (0 : Mri_100 L) := fun a => by
  simp only [Mri_100.zero_step, Int.cast_nonpos, Int.ceil_le, Int.cast_zero]

theorem filtration_integrability.smul (h : filtration_integrability z) (n : ℕ) : filtration_integrability ((n : ℝ≥0) • z) := fun a => by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using filtration_integrability.exists_bounded_local_ideal_expansion (L := L) a
  · have ht : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Mri_100.smul_step_bounds ht, Mri_100.smul_step_bounds ht, NNReal.coe_natCast, h (a / n), h ((⌈a⌉ : ℝ) / n), ceil_ceil_div_nat a hn]

theorem filtration_integrability.represents_ultralimit_scalar_action (h : filtration_integrability z) (q : ℤ) : filtration_integrability (z.represents_ultralimit_scalar_action q) := fun a => by
  simp only [shift_step]
  rw [h (a - q), h (⌈a⌉ - q), Int.ceil_sub_intCast, Int.ceil_sub_intCast, Int.ceil_intCast]

theorem filtration_integrability.filtration_step_pairing_bound (h : filtration_integrability z) {R : ℕ} (hR : BoundedFiltration z R) (y : Mri_100 L) :
    matrix_family_bilinear_form z y = -R * y.mul_volume_ball_le_lintegral_of_circle_average + ∑ i ∈ Finset.range (2 * R), matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (z.step (R - i))) y := by
  rw [pairing_eq_integral_add_boundary (Nat.cast_nonneg R) (hR.low _ le_rfl) hR.high y]
  have := integral_eq_sum_of_steps (g := fun a => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (z.step a)) y) (fun a => congrArg (fun S => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) y) (h a))
    (interval_integrable_step_pairing z y) R (2 * R)
  push_cast at this
  rw [show (R : ℝ) - 2 * R = -R by ring] at this
  rw [this]

theorem filtration_integrability.bilinear_form_add_eq_sum (h : filtration_integrability z) {R : ℕ} (hR : BoundedFiltration z R) (S : L) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) z + R * val S = ∑ i ∈ Finset.range (2 * R), val (S ⊓ z.step (R - i)) := by
  have e : ∀ i : ℕ, matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (z.step (R - i))) (algebraic_independent_of_adjoin_eq_top S) = val (S ⊓ z.step (R - i)) := fun i => by
    rw [bilinear_residual_eq_val_inf, inf_comm]
  rw [matrix_family_pairing_comm, h.filtration_step_pairing_bound hR, residual_total_eq_val]
  simp only [e]; ring

theorem filtration_integrability.projection_coloring_eq (h : filtration_integrability z) {R : ℕ} (hR : BoundedFiltration z R) :
    z.mul_volume_ball_le_lintegral_of_circle_average + R * paired_integrals_eq_diagonal L = ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
  simpa [residual_top, bilinear_form_const_left, paired_integrals_eq_diagonal] using h.bilinear_form_add_eq_sum hR ⊤

theorem filtration_integrability.norm_sq_eq_step_sum (h : filtration_integrability z) {R : ℕ} (hR : BoundedFiltration z R) :
    isi_100 z ^ 2 = R ^ 2 * paired_integrals_eq_diagonal L + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) := by
  have e : ∀ i : ℕ, matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (z.step (R - i))) z =
      ∑ k ∈ Finset.range (2 * R), val (z.step (R - min i k)) - R * val (z.step (R - i)) := fun i => by
    rw [eq_sub_iff_add_eq, h.bilinear_form_add_eq_sum hR]
    refine Finset.sum_congr rfl fun k _ => congrArg val ?_
    rcases le_total i k with hik | hik
    · have : (i : ℝ) ≤ k := by exact_mod_cast hik
      rw [min_eq_left hik, inf_eq_left.2 (z.anti (by linarith))]
    · have : (k : ℝ) ≤ i := by exact_mod_cast hik
      rw [min_eq_right hik, inf_eq_right.2 (z.anti (by linarith))]
  have key : ∑ i ∈ Finset.range (2 * R), (2 * (((2 * R : ℕ) : ℝ) - i) - 1) * val (z.step (R - i)) =
      ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) +
        2 * R * ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [← pairing_self_eq_norm_sq, h.filtration_step_pairing_bound hR, Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib,
    double_sum_min_eq_weighted_sum (fun i => val (z.step (R - i))), ← Finset.mul_sum]
  linear_combination key - (R : ℝ) * h.projection_coloring_eq hR

end Ari_102.weighted_atlas_transform.IntegrableFunctions_8
