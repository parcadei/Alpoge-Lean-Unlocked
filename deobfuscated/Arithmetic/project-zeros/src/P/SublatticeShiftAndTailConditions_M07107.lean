module

public import P.PairedIntegralsEqDiagonal_M45704
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition

open Real MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

noncomputable def truncated_integral_pairing (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f g : G → ℝ → ℝ) : ℝ :=
  ∑ p ∈ Finset.Iic ⌊rexp T⌋₊ with p.Prime ∧ K0 < p,
    ∑ j ∈ Finset.Icc 1 ⌊T / Real.log p⌋₊,
      Real.log p * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..T, f τ (u - j * Real.log p) * g (c ^ j * τ) u * rexp (-u)

theorem shifted_average_eq_diagonal_pairing (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f : G → ℝ → ℝ) :
    ExtendedRiemannHypothesis_1.shifted_function_average sh K0 T f = truncated_integral_pairing sh K0 T f f := rfl

def SublatticeShiftAndTailConditions (f : G → ℝ → ℝ) : Prop :=
  ∀ τ, Measurable (f τ) ∧ ∃ C : ℝ, ∀ u, |f τ u| ≤ C

theorem zero_mem_bounded_sum : SublatticeShiftAndTailConditions (0 : G → ℝ → ℝ) :=
  fun _ => ⟨measurable_const, 0, fun _ => by simp⟩

theorem SublatticeShiftAndTailConditions.add {f g : G → ℝ → ℝ} (hf : SublatticeShiftAndTailConditions f) (hg : SublatticeShiftAndTailConditions g) : SublatticeShiftAndTailConditions (f + g) := by
  intro τ
  obtain ⟨hf1, C, hC⟩ := hf τ
  obtain ⟨hg1, D, hD⟩ := hg τ
  refine ⟨hf1.add hg1, C + D, fun u => ?_⟩
  simp only [Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (hC u) (hD u))

theorem SublatticeShiftAndTailConditions.smul {f : G → ℝ → ℝ} (c : ℝ) (hf : SublatticeShiftAndTailConditions f) : SublatticeShiftAndTailConditions (c • f) := by
  intro τ
  obtain ⟨hf1, C, hC⟩ := hf τ
  refine ⟨hf1.const_mul c, |c| * C, fun u => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC u) (abs_nonneg c)

theorem bounded_sum_absolute_value_sum {ι : Type*} (s : Finset ι) (f : ι → G → ℝ → ℝ) (hf : ∀ i ∈ s, SublatticeShiftAndTailConditions (f i)) :
    SublatticeShiftAndTailConditions (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero_mem_bounded_sum : SublatticeShiftAndTailConditions (0 : G → ℝ → ℝ))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem interval_integrable_of_measurable_bounded_1 {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ}
    (hC : ∀ u, |h u| ≤ C) (a b : ℝ) : IntervalIntegrable h volume a b := by
  have hi : IntegrableOn h (Set.uIoc a b) volume := by
    refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne
      hm.aestronglyMeasurable ?_
    exact ae_of_all _ fun u => by simpa [Real.norm_eq_abs] using hC u
  exact (intervalIntegrable_iff).2 hi

theorem interval_integrable_shift_mul_exp_1 {f g : G → ℝ → ℝ} (hf : SublatticeShiftAndTailConditions f) (hg : SublatticeShiftAndTailConditions g) (τ τ' : G)
    (a T : ℝ) : IntervalIntegrable (fun u => f τ (u - a) * g τ' u * rexp (-u)) volume 0 T := by
  obtain ⟨hf1, C, hC⟩ := hf τ
  obtain ⟨hg1, D, hD⟩ := hg τ'
  have hm : Measurable (fun u => f τ (u - a) * g τ' u) := by fun_prop
  have h1 : IntervalIntegrable (fun u => f τ (u - a) * g τ' u) volume 0 T :=
    interval_integrable_of_measurable_bounded_1 hm (C := C * D) (fun u => by
      rw [abs_mul]
      exact mul_le_mul (hC _) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hC 0))) 0 T
  exact h1.mul_continuousOn (Real.continuous_exp.comp continuous_neg).continuousOn

theorem interval_integrable_mul_exp_neg_1 {f : G → ℝ → ℝ} (hf : SublatticeShiftAndTailConditions f) (τ : G) (T : ℝ) :
    IntervalIntegrable (fun u => f τ u * rexp (-u)) volume 0 T := by
  obtain ⟨hf1, C, hC⟩ := hf τ
  exact (interval_integrable_of_measurable_bounded_1 hf1 hC 0 T).mul_continuousOn
    (Real.continuous_exp.comp continuous_neg).continuousOn

theorem truncated_pairing_zero_left (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (g : G → ℝ → ℝ) :
    truncated_integral_pairing sh K0 T 0 g = 0 := by
  simp [truncated_integral_pairing]

theorem truncated_pairing_zero_right (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f : G → ℝ → ℝ) :
    truncated_integral_pairing sh K0 T f 0 = 0 := by
  simp [truncated_integral_pairing]

theorem truncated_pairing_add_left (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {f f' g : G → ℝ → ℝ}
    (hf : SublatticeShiftAndTailConditions f) (hf' : SublatticeShiftAndTailConditions f') (hg : SublatticeShiftAndTailConditions g) :
    truncated_integral_pairing sh K0 T (f + f') g = truncated_integral_pairing sh K0 T f g + truncated_integral_pairing sh K0 T f' g := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, (f + f') τ (u - a) * g τ' u * rexp (-u)) =
        (∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u)) +
          ∫ u in (0 : ℝ)..T, f' τ (u - a) * g τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_add (interval_integrable_shift_mul_exp_1 hf hg τ τ' a T)
      (interval_integrable_shift_mul_exp_1 hf' hg τ τ' a T)]
    congr 1
    funext u
    simp only [Pi.add_apply]
    ring
  simp only [truncated_integral_pairing, key, mul_add, Finset.sum_add_distrib]

theorem truncated_pairing_add_right (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {f g g' : G → ℝ → ℝ}
    (hf : SublatticeShiftAndTailConditions f) (hg : SublatticeShiftAndTailConditions g) (hg' : SublatticeShiftAndTailConditions g') :
    truncated_integral_pairing sh K0 T f (g + g') = truncated_integral_pairing sh K0 T f g + truncated_integral_pairing sh K0 T f g' := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, f τ (u - a) * (g + g') τ' u * rexp (-u)) =
        (∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u)) +
          ∫ u in (0 : ℝ)..T, f τ (u - a) * g' τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_add (interval_integrable_shift_mul_exp_1 hf hg τ τ' a T)
      (interval_integrable_shift_mul_exp_1 hf hg' τ τ' a T)]
    congr 1
    funext u
    simp only [Pi.add_apply]
    ring
  simp only [truncated_integral_pairing, key, mul_add, Finset.sum_add_distrib]

theorem truncated_pairing_sum_left (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {ι : Type*} (s : Finset ι)
    (f : ι → G → ℝ → ℝ) (hf : ∀ i ∈ s, SublatticeShiftAndTailConditions (f i)) {g : G → ℝ → ℝ} (hg : SublatticeShiftAndTailConditions g) :
    truncated_integral_pairing sh K0 T (∑ i ∈ s, f i) g = ∑ i ∈ s, truncated_integral_pairing sh K0 T (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [truncated_pairing_zero_left]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, SublatticeShiftAndTailConditions (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      truncated_pairing_add_left sh K0 T (hf a (Finset.mem_insert_self a s)) (bounded_sum_absolute_value_sum s f hs) hg, ih hs]

theorem truncated_pairing_sum_right (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {ι : Type*} (s : Finset ι)
    {f : G → ℝ → ℝ} (hf : SublatticeShiftAndTailConditions f) (g : ι → G → ℝ → ℝ) (hg : ∀ i ∈ s, SublatticeShiftAndTailConditions (g i)) :
    truncated_integral_pairing sh K0 T f (∑ i ∈ s, g i) = ∑ i ∈ s, truncated_integral_pairing sh K0 T f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [truncated_pairing_zero_right]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, SublatticeShiftAndTailConditions (g i) := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      truncated_pairing_add_right sh K0 T hf (hg a (Finset.mem_insert_self a s)) (bounded_sum_absolute_value_sum s g hs), ih hs]

theorem truncated_pairing_smul_left (sh : G → ℕ → ℝ) (K0 : ℕ) (T c : ℝ) (f g : G → ℝ → ℝ) :
    truncated_integral_pairing sh K0 T (c • f) g = c * truncated_integral_pairing sh K0 T f g := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, (c • f) τ (u - a) * g τ' u * rexp (-u)) =
        c * ∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [truncated_integral_pairing, key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun τ _ => by ring

theorem truncated_pairing_smul_right (sh : G → ℕ → ℝ) (K0 : ℕ) (T c : ℝ) (f g : G → ℝ → ℝ) :
    truncated_integral_pairing sh K0 T f (c • g) = c * truncated_integral_pairing sh K0 T f g := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, f τ (u - a) * (c • g) τ' u * rexp (-u)) =
        c * ∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [truncated_integral_pairing, key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun τ _ => by ring

theorem interval_log_integral_sum (T : ℝ) {ι : Type*} (s : Finset ι) (f : ι → G → ℝ → ℝ)
    (hf : ∀ i ∈ s, SublatticeShiftAndTailConditions (f i)) : interval_log_integral T (∑ i ∈ s, f i) = ∑ i ∈ s, interval_log_integral T (f i) := by
  unfold interval_log_integral
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← intervalIntegral.integral_finset_sum fun i hi => interval_integrable_mul_exp_neg_1 (hf i hi) τ T]
  congr 1
  funext u
  simp only [Finset.sum_apply, Finset.sum_mul]

theorem integral_comparison_of_nonneg (T : ℝ) {ι : Type*} (s : Finset ι) (f : ι → G → ℝ → ℝ)
    (hf : ∀ i ∈ s, SublatticeShiftAndTailConditions (f i)) : paired_integrals_eq_diagonal T (∑ i ∈ s, f i) = ∑ i ∈ s, paired_integrals_eq_diagonal T (f i) := by
  unfold paired_integrals_eq_diagonal
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← intervalIntegral.integral_finset_sum fun i hi =>
    (let h := hf i hi τ; interval_integrable_of_measurable_bounded_1 h.1 h.2.choose_spec 0 T)]
  congr 1
  funext u
  simp only [Finset.sum_apply]

theorem interval_log_integral_smul (T c : ℝ) (f : G → ℝ → ℝ) : interval_log_integral T (c • f) = c * interval_log_integral T f := by
  simp only [interval_log_integral, Pi.smul_apply, smul_eq_mul, mul_assoc, intervalIntegral.integral_const_mul,
    Finset.mul_sum]

theorem diagonal_pairing_smul (T c : ℝ) (f : G → ℝ → ℝ) : paired_integrals_eq_diagonal T (c • f) = c * paired_integrals_eq_diagonal T f := by
  simp only [paired_integrals_eq_diagonal, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul,
    Finset.mul_sum]

open scoped Classical in
noncomputable def indexed_sum_kernel {ι : Type*} (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (scaled_pair_sum : ι → G)
    (num start : ι → ℕ) (i : ι) : G → ℝ → ℝ :=
  fun τ u => if scaled_pair_sum i = τ then distance_sq_extrapolation_bound η (φ τ ⌊(start i : ℝ) * η⌋₊ (num i)) (start i) u else 0

theorem scaled_interval_sum_eq_sum_kernel {ι : Type*} [Fintype ι] (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ)
    (scaled_pair_sum : ι → G) (num start : ι → ℕ) :
    scaled_interval_sum η φ scaled_pair_sum num start = ∑ i, indexed_sum_kernel η φ scaled_pair_sum num start i := by
  classical
  funext τ u
  simp only [scaled_interval_sum, indexed_sum_kernel, Finset.sum_apply, Finset.sum_filter]

theorem measurable_distance_extrapolation (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (distance_sq_extrapolation_bound η ψ s) := by
  unfold distance_sq_extrapolation_bound
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  exact (measurable_from_nat (f := ψ)).comp
    (Nat.measurable_floor.comp ((measurable_id.sub_const _).div_const _))

theorem abs_extrapolation_le_sum {η : ℝ} {ψ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hψ : ∀ k, |ψ k| ≤ C) (s : ℕ)
    (u : ℝ) : |distance_sq_extrapolation_bound η ψ s u| ≤ C := by
  unfold distance_sq_extrapolation_bound
  split_ifs
  · exact hψ _
  · simpa using hC

theorem bounded_indexed_sum_kernel {ι : Type*} (η : ℝ) {φ : G → ℕ → ℕ → ℕ → ℝ}
    (hφ : ∀ τ b n k, |φ τ b n k| ≤ n) (scaled_pair_sum : ι → G) (num start : ι → ℕ) (i : ι) :
    SublatticeShiftAndTailConditions (indexed_sum_kernel η φ scaled_pair_sum num start i) := by
  classical
  intro τ
  refine ⟨?_, num i, fun u => ?_⟩
  · unfold indexed_sum_kernel
    split_ifs
    · exact measurable_distance_extrapolation _ _ _
    · exact measurable_const
  · unfold indexed_sum_kernel
    split_ifs
    · exact abs_extrapolation_le_sum (Nat.cast_nonneg _) (hφ _ _ _) _ _
    · simp

end ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition
