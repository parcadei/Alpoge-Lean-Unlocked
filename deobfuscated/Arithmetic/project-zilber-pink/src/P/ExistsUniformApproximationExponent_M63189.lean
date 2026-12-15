module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace complex_function_condition_2
variable {Ω α β : Type*} [Fintype Ω]
open Classical in
def thi_100 (p : Ω → Prop) : ℝ := (Finset.univ.filter p).card / Fintype.card Ω
open Classical in
def H (Y : Ω → α) : ℝ := ∑ a ∈ Finset.univ.image Y, Real.negMulLog (thi_100 fun ω => Y ω = a)
def joint_statistic (Y : Ω → α) (Z : Ω → β) : ℝ := H (fun ω => (Y ω, Z ω)) - H Z

section growth_duality_hypotheses_of_size_bounds

private theorem uniform_probability_eq_card_ratio (p : Ω → Prop) [DecidablePred p] :
    thi_100 p = (Finset.univ.filter p).card / Fintype.card Ω := by
  unfold thi_100; congr

private theorem frame_measure_nonneg (p : Ω → Prop) : 0 ≤ thi_100 p := by
  unfold thi_100; positivity

private theorem frame_matrix_value_le_one (p : Ω → Prop) : thi_100 p ≤ 1 := by
  unfold thi_100
  exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ _) (Nat.cast_nonneg _)

private theorem event_functional_mono {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : thi_100 p ≤ thi_100 q := by
  classical
  rw [uniform_probability_eq_card_ratio, uniform_probability_eq_card_ratio]
  gcongr
  exact h _

private theorem realization_order_pos {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < thi_100 p := by
  classical
  rw [uniform_probability_eq_card_ratio]
  apply div_pos
  · exact_mod_cast Finset.card_pos.2 ⟨ω, by simp [h]⟩
  · exact_mod_cast Fintype.card_pos_iff.2 ⟨ω⟩

private theorem fiber_mass_pos (Y : Ω → α) (ω : Ω) : 0 < thi_100 fun ω' => Y ω' = Y ω :=
  realization_order_pos (rfl : Y ω = Y ω)

private theorem probability_compl [Nonempty Ω] (p : Ω → Prop) : thi_100 (fun ω => ¬ p ω) = 1 - thi_100 p := by
  classical
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [uniform_probability_eq_card_ratio, uniform_probability_eq_card_ratio, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hc, ← Nat.cast_add,
    add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]

private theorem frame_predicate_rename {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (p : Ω → Prop) :
    thi_100 (fun ω' => p (e ω')) = thi_100 p := by
  classical
  rw [uniform_probability_eq_card_ratio, uniform_probability_eq_card_ratio, Fintype.card_congr e, ← Finset.sum_boole, ← Finset.sum_boole]
  rw [Equiv.sum_comp e (fun ω => if p ω then (1 : ℝ) else 0)]

private theorem average_eq_sum_over_fibers (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, thi_100 (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s) (g := Y)
    (fun ω _ => hs ω) (fun ω => g (Y ω)), Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [uniform_probability_eq_card_ratio, Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul]
  ring

private theorem average_ite_eq_weighted_sum (p : Ω → Prop) [DecidablePred p] (x y : ℝ) :
    (∑ ω, if p ω then x else y) / Fintype.card Ω = thi_100 p * x + thi_100 (fun ω => ¬ p ω) * y := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, uniform_probability_eq_card_ratio, uniform_probability_eq_card_ratio (fun ω => ¬ p ω),
    nsmul_eq_mul, nsmul_eq_mul]
  ring

private theorem average_const_1 [Nonempty Ω] (c : ℝ) : (∑ _ω : Ω, c) / Fintype.card Ω = c := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

private theorem projection_coloring_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    (∑ ω, f ω) / Fintype.card Ω ≤ (∑ ω, g ω) / Fintype.card Ω := by
  gcongr with ω
  exact h ω

private theorem sum_fiber_mass_le_one (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, thi_100 (fun ω => Y ω = a) ≤ 1 := by
  have h := average_eq_sum_over_fibers Y (fun _ => (1 : ℝ)) hs
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [← h]
  exact div_le_one_of_le₀ le_rfl (Nat.cast_nonneg _)

private theorem entropy_eq_average_neg_log (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (thi_100 fun ω' => Y ω' = Y ω)) / Fintype.card Ω := by
  classical
  rw [average_eq_sum_over_fibers Y (fun a => -Real.log (thi_100 fun ω' => Y ω' = a))
    (fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)), H]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.negMulLog]
  ring

private theorem entropy_empty [IsEmpty Ω] (Y : Ω → α) : H Y = 0 := by
  simp [H]

private theorem entropy_le_of_observable {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') :
    H Y ≤ H Z := by
  rw [entropy_eq_average_neg_log, entropy_eq_average_neg_log]
  apply projection_coloring_mono
  intro ω
  exact neg_le_neg (Real.log_le_log (fiber_mass_pos Z ω) (event_functional_mono fun ω' h_loc_10146 => h ω' ω h_loc_10146))

private theorem entropy_le_mean_neg_log (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω)) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a ≤ 1) :
    H Y ≤ (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω := by
  classical
  have ht : ∀ ω, Y ω ∈ Finset.univ.image Y :=
    fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  rw [average_eq_sum_over_fibers Y (fun a => -Real.log (q a)) ht, H]
  have key : ∀ a ∈ Finset.univ.image Y, Real.negMulLog (thi_100 fun ω => Y ω = a) +
      ((thi_100 fun ω => Y ω = a) - q a) ≤ (thi_100 fun ω => Y ω = a) * -Real.log (q a) := by
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 ha
    have hp := fiber_mass_pos Y ω
    have hl := Real.log_le_sub_one_of_pos (div_pos (hq ω) hp)
    rw [Real.log_div (hq ω).ne' hp.ne'] at hl
    have hm := mul_le_mul_of_nonneg_left hl hp.le
    have he : (thi_100 fun ω' => Y ω' = Y ω) * (q (Y ω) / (thi_100 fun ω' => Y ω' = Y ω) - 1) =
        q (Y ω) - thi_100 fun ω' => Y ω' = Y ω := by field_simp
    simp only [Real.negMulLog]
    linarith
  have hsum : ∑ a ∈ Finset.univ.image Y, q a ≤ ∑ a ∈ Finset.univ.image Y,
      thi_100 fun ω => Y ω = a := by
    rcases isEmpty_or_nonempty Ω with h_mem_2487 | h_mem_2487
    · simp
    have h := average_eq_sum_over_fibers Y (fun _ => (1 : ℝ)) ht
    have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_self hc] at h
    rw [← h]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a ha _ => h0 a ha) h1
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 ha
    exact hs ω
  have h2 := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h2
  linarith

private theorem joint_statistic_le_log_loss (Y : Ω → α) (Z : Ω → β) (r : α → β → ℝ)
    (hr : ∀ ω, 0 < r (Y ω) (Z ω)) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a b, 0 ≤ r a b)
    (h1 : ∀ b, ∑ a ∈ s, r a b ≤ 1) :
    joint_statistic Y Z ≤ (∑ ω, -Real.log (r (Y ω) (Z ω))) / Fintype.card Ω := by
  classical
  have int_109 : ∀ ω, Z ω ∈ Finset.univ.image Z :=
    fun ω => Finset.mem_image_of_mem Z (Finset.mem_univ ω)
  have hw : ∑ x ∈ s ×ˢ Finset.univ.image Z, (thi_100 fun ω => Z ω = x.2) * r x.1 x.2 ≤ 1 := by
    rw [Finset.sum_product_right]
    calc ∑ b ∈ Finset.univ.image Z, ∑ a ∈ s, (thi_100 fun ω => Z ω = b) * r a b
        = ∑ b ∈ Finset.univ.image Z, (thi_100 fun ω => Z ω = b) * ∑ a ∈ s, r a b := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ b ∈ Finset.univ.image Z, thi_100 fun ω => Z ω = b :=
          Finset.sum_le_sum fun b _ => mul_le_of_le_one_right (frame_measure_nonneg _) (h1 b)
      _ ≤ 1 := sum_fiber_mass_le_one Z int_109
  have hg := entropy_le_mean_neg_log (fun ω => (Y ω, Z ω)) (fun x => (thi_100 fun ω => Z ω = x.2) * r x.1 x.2)
    (fun ω => mul_pos (fiber_mass_pos Z ω) (hr ω)) (s ×ˢ Finset.univ.image Z)
    (fun ω => Finset.mem_product.2 ⟨hs ω, int_109 ω⟩) (fun x _ => mul_nonneg (frame_measure_nonneg _) (h0 _ _)) hw
  have e : ∀ ω, -Real.log ((thi_100 fun ω' => Z ω' = Z ω) * r (Y ω) (Z ω)) =
      -Real.log (thi_100 fun ω' => Z ω' = Z ω) + -Real.log (r (Y ω) (Z ω)) := fun ω => by
    rw [Real.log_mul (fiber_mass_pos Z ω).ne' (hr ω).ne']
    ring
  rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, add_div, ← entropy_eq_average_neg_log Z] at hg
  unfold joint_statistic
  linarith

private theorem fano_inequality (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) :
    joint_statistic Y Z ≤ Real.binEntropy (thi_100 fun ω => Y ω ≠ f (Z ω)) +
      (thi_100 fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := by
  classical
  rcases isEmpty_or_nonempty Ω with h_mem_2487 | h_mem_2487
  · simp [joint_statistic, entropy_empty, thi_100]
  have h_loc_16306 : Ω := h_mem_2487.some
  set ε := thi_100 fun ω => Y ω ≠ f (Z ω) with hε
  have aev_102 : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hs h_loc_16306⟩
  have hε0 : 0 ≤ ε := frame_measure_nonneg _
  have congruent_one_pow : ε ≤ 1 := frame_matrix_value_le_one _
  have hn : thi_100 (fun ω => ¬ Y ω = f (Z ω)) = ε := rfl
  have h_loc_2816 : thi_100 (fun ω => Y ω = f (Z ω)) = 1 - ε := by
    have := probability_compl (fun ω => Y ω = f (Z ω))
    rw [hn] at this
    linarith
  have hq : 0 ≤ ε / s.card := div_nonneg hε0 aev_102.le
  let r : α → β → ℝ := fun a b => if a = f b then 1 - ε else ε / s.card
  have hr : ∀ ω, 0 < r (Y ω) (Z ω) := by
    intro ω
    by_cases h : Y ω = f (Z ω)
    · simp only [r, h, ↓reduceIte]
      have := realization_order_pos (p := fun ω => Y ω = f (Z ω)) h
      linarith
    · simp only [r, h, ↓reduceIte]
      exact div_pos (realization_order_pos (p := fun ω => Y ω ≠ f (Z ω)) h) aev_102
  have h0 : ∀ a b, 0 ≤ r a b := by
    intro a b
    simp only [r]
    split_ifs <;> linarith
  have h1 : ∀ b, ∑ a ∈ s, r a b ≤ 1 := by
    intro b
    calc ∑ a ∈ s, r a b ≤ ∑ a ∈ s, ((if a = f b then 1 - ε else 0) + ε / s.card) :=
          Finset.sum_le_sum fun a _ => by simp only [r]; split_ifs <;> linarith
      _ = (if f b ∈ s then 1 - ε else 0) + ε := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul,
            mul_div_cancel₀ _ aev_102.ne']
      _ ≤ 1 := by split_ifs <;> linarith
  have hm := joint_statistic_le_log_loss Y Z r hr s hs h0 h1
  have e : ∀ ω, -Real.log (r (Y ω) (Z ω)) =
      if Y ω = f (Z ω) then -Real.log (1 - ε) else -Real.log (ε / s.card) := by
    intro ω
    simp only [r]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun ω _ => e ω, average_ite_eq_weighted_sum (fun ω => Y ω = f (Z ω)), h_loc_2816, hn] at hm
  refine hm.trans (le_of_eq ?_)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  by_cases hz : ε = 0
  · simp [hz]
  · rw [Real.log_div hz aev_102.ne']
    ring

private theorem entropy_le_log_card_of_forall_mem (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    H Y ≤ Real.log s.card := by
  rcases isEmpty_or_nonempty Ω with h_mem_2487 | h_mem_2487
  · rw [entropy_empty]
    exact Real.log_natCast_nonneg _
  have aev_102 : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hs h_mem_2487.some⟩
  have h := entropy_le_mean_neg_log Y (fun _ => 1 / (s.card : ℝ)) (fun _ => by positivity) s hs
    (fun _ _ => by positivity)
    (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel aev_102.ne']))
  rwa [average_const_1, one_div, Real.log_inv, neg_neg] at h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*} [∀ i, Fintype (Θ i)]

end growth_duality_hypotheses_of_size_bounds

theorem joint_statistic_le_entropy (Y : Ω → α) (Z : Ω → β) : joint_statistic Y Z ≤ H Y := by
  classical
  have hY : ∀ ω, Y ω ∈ Finset.univ.image Y :=
    fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  have h := joint_statistic_le_log_loss Y Z (fun a _ => thi_100 fun ω => Y ω = a) (fun ω => fiber_mass_pos Y ω) _ hY
    (fun _ _ => frame_measure_nonneg _) (fun _ => sum_fiber_mass_le_one Y hY)
  rwa [← entropy_eq_average_neg_log Y] at h
theorem exists_uniform_approximation_exponent [Fintype α] (Y : Ω → α) (Z : Ω → β) (f : β → α) :
    joint_statistic Y Z ≤ Real.binEntropy (thi_100 fun ω => Y ω ≠ f (Z ω)) +
      (thi_100 fun ω => Y ω ≠ f (Z ω)) * Real.log (Fintype.card α) := by
  have h := fano_inequality Y Z f Finset.univ fun _ => Finset.mem_univ _
  rwa [Finset.card_univ] at h
variable {γ : Type*}
theorem frame_weight_nonneg (p : Ω → Prop) : 0 ≤ thi_100 p := frame_measure_nonneg p
theorem event_weight_le_one (p : Ω → Prop) : thi_100 p ≤ 1 := frame_matrix_value_le_one p
theorem entropy_nonneg (Y : Ω → α) : 0 ≤ H Y := by
  unfold H
  exact Finset.sum_nonneg fun _ _ => Real.negMulLog_nonneg (frame_measure_nonneg _) (frame_matrix_value_le_one _)
theorem entropy_le_of_fiber_refinement {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') :
    H Y ≤ H Z := entropy_le_of_observable h
theorem entropy_eq_of_same_fibers {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' ↔ Y ω = Y ω') : H Y = H Z :=
  le_antisymm (entropy_le_of_observable fun ω ω' => (h ω ω').1) (entropy_le_of_observable fun ω ω' => (h ω ω').2)
theorem entropy_reindex_equiv {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (Y : Ω → α) : H (Y ∘ e) = H Y := by
  rw [entropy_eq_average_neg_log, entropy_eq_average_neg_log, Fintype.card_congr e, ← Equiv.sum_comp e]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  exact congrArg (fun t => -Real.log t) (frame_predicate_rename e fun x => Y x = Y (e ω))
theorem entropy_le_log_card_of_loc [Fintype α] (Y : Ω → α) : H Y ≤ Real.log (Fintype.card α) := by
  have h := entropy_le_log_card_of_forall_mem Y (s := Finset.univ) fun _ => Finset.mem_univ _
  rwa [Finset.card_univ] at h
theorem entropy_eq_average_neg_log_1 (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (thi_100 fun ω' => Y ω' = Y ω)) / Fintype.card Ω := entropy_eq_average_neg_log Y
theorem entropy_uniform [Fintype α] [Nonempty Ω] {Y : Ω → α}
    (h : ∀ a, thi_100 (fun ω => Y ω = a) = 1 / Fintype.card α) :
    H Y = Real.log (Fintype.card α) := by
  rw [entropy_eq_average_neg_log]
  simp_rw [h, one_div, Real.log_inv, neg_neg]
  exact average_const_1 _
theorem joint_entropy_le_add (Y : Ω → α) (Z : Ω → β) : H (fun ω => (Y ω, Z ω)) ≤ H Y + H Z := by
  have h := joint_statistic_le_entropy Y Z
  unfold joint_statistic at h
  linarith
theorem entropy_pair_eq_add_of_independent {Y : Ω → α} {Z : Ω → β} (h : ∀ a b, thi_100 (fun ω => Y ω = a ∧ Z ω = b) =
    thi_100 (fun ω => Y ω = a) * thi_100 fun ω => Z ω = b) : H (fun ω => (Y ω, Z ω)) = H Y + H Z := by
  rw [entropy_eq_average_neg_log, entropy_eq_average_neg_log Y, entropy_eq_average_neg_log Z, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  have e : (thi_100 fun ω' => (Y ω', Z ω') = (Y ω, Z ω)) =
      (thi_100 fun ω' => Y ω' = Y ω) * thi_100 fun ω' => Z ω' = Z ω := by
    rw [← h]
    simp only [Prod.mk.injEq]
  rw [e, Real.log_mul (fiber_mass_pos Y ω).ne' (fiber_mass_pos Z ω).ne']
  ring
theorem conditional_entropy_error_bound (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    joint_statistic Y Z ≤ Real.binEntropy (thi_100 fun ω => Y ω ≠ f (Z ω)) +
      (thi_100 fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := fano_inequality Y Z f s hs
end complex_function_condition_2

end Ari_102
