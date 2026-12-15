module
public import P.LogWeight_M04994

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.FiniteEnumeration_11
open Finset Real LogarithmicSums
open scoped Classical

variable {Ω β : Type}

theorem event_measure_partition (μ : AdicLiftingConditions Ω) (E F : Ω → Prop) :
    μ.analytic_component_size (fun ω => E ω ∧ F ω) + μ.analytic_component_size (fun ω => ¬ E ω ∧ F ω) = μ.analytic_component_size F := by
  unfold AdicLiftingConditions.analytic_component_size
  rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter F) E, Finset.filter_filter, Finset.filter_filter]
  congr 1 <;> congr 1 <;> ext ω <;> simp [and_comm]

theorem binary_joint_entropy (μ : AdicLiftingConditions Ω) (B : Ω → Prop) (Y : Ω → β) :
    μ.exists_uniform_residue_bound (fun ω => (B ω, Y ω)) = ∑ y ∈ μ.supp.image Y,
      (negMulLog (μ.analytic_component_size fun ω => B ω ∧ Y ω = y) + negMulLog (μ.analytic_component_size fun ω => ¬ B ω ∧ Y ω = y)) := by
  unfold AdicLiftingConditions.exists_uniform_residue_bound
  rw [Finset.sum_subset (s₂ := (Finset.univ : Finset Prop) ×ˢ μ.supp.image Y)]
  · rw [Finset.sum_product, Fintype.sum_Prop, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 2 <;> (unfold AdicLiftingConditions.analytic_component_size; congr 1; ext ω; simp [Prod.ext_iff])
  · intro p hp
    simp only [Finset.mem_image] at hp
    obtain ⟨ω, hω, rfl⟩ := hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨ω, hω, rfl⟩⟩
  · intro p _ hp
    have : (μ.analytic_component_size fun ω => (B ω, Y ω) = p) = 0 := by
      unfold AdicLiftingConditions.analytic_component_size
      refine Finset.sum_eq_zero fun ω hω => ?_
      simp only [Finset.mem_filter] at hω
      refine absurd ?_ hp
      rw [← hω.2]
      convert Finset.mem_image_of_mem (fun ω => (B ω, Y ω)) hω.1
    rw [this, negMulLog_zero]

theorem entropy_split_eq_bin_entropy (a m : ℝ) (ha : 0 ≤ a) (ham : a ≤ m) :
    negMulLog a + negMulLog (m - a) - negMulLog m = m * binEntropy (a / m) := by
  rcases eq_or_lt_of_le (ha.trans ham) with hm | hm
  · have : a = 0 := le_antisymm (hm ▸ ham) ha
    subst this; rw [← hm]; simp
  · have h1 : m * (a / m) = a := by field_simp
    have key : ∀ p : ℝ, negMulLog (m * p) + negMulLog (m - m * p) - negMulLog m =
        m * (negMulLog p + negMulLog (1 - p)) := by
      intro p
      rw [show m - m * p = m * (1 - p) by ring, negMulLog_mul, negMulLog_mul]
      ring
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← key, h1]

theorem conditional_probability_formula (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (B : Ω → Prop) (Y : Ω → β) :
    μ.joint_information B Y = ∑ y ∈ μ.supp.image Y, (μ.analytic_component_size fun ω => Y ω = y) *
      binEntropy ((μ.analytic_component_size fun ω => B ω ∧ Y ω = y) / μ.analytic_component_size fun ω => Y ω = y) := by
  unfold AdicLiftingConditions.joint_information
  rw [binary_joint_entropy]
  unfold AdicLiftingConditions.exists_uniform_residue_bound
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsplit := event_measure_partition μ B (fun ω => Y ω = y)
  have ha : 0 ≤ μ.analytic_component_size fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hb : 0 ≤ μ.analytic_component_size fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [← entropy_split_eq_bin_entropy _ _ ha (by linarith)]
  have : (μ.analytic_component_size fun ω => ¬ B ω ∧ Y ω = y) = (μ.analytic_component_size fun ω => Y ω = y) - μ.analytic_component_size fun ω => B ω ∧ Y ω = y := by
    linarith
  rw [this]

theorem sum_fiber_mass (μ : AdicLiftingConditions Ω) (E : Ω → Prop) (Y : Ω → β) :
    ∑ y ∈ μ.supp.image Y, μ.analytic_component_size (fun ω => E ω ∧ Y ω = y) = μ.analytic_component_size E := by
  unfold AdicLiftingConditions.analytic_component_size
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.mp hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Finset.filter_filter]

theorem log_weight_eq_add_neg_mul_log (p : ℝ) : log_weight p = p + negMulLog p := by
  simp only [log_weight, negMulLog]; ring

theorem le_log_weight {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : p ≤ log_weight p := by
  rw [log_weight_eq_add_neg_mul_log]; linarith [negMulLog_nonneg h0 h1]

theorem log_weight_le_one {p : ℝ} (h0 : 0 ≤ p) : log_weight p ≤ 1 := by
  rw [log_weight_eq_add_neg_mul_log]; linarith [negMulLog_le_one_sub_self h0]

theorem concave_log_weight : ConcaveOn ℝ (Set.Ici 0) log_weight := by
  have : log_weight = fun p => id p + negMulLog p := funext log_weight_eq_add_neg_mul_log
  rw [this]
  exact (concaveOn_id (convex_Ici 0)).add concaveOn_negMulLog

theorem log_weight_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    log_weight x ≤ log_weight y := by
  rcases eq_or_lt_of_le hy with rfl | hy1
  · exact (log_weight_le_one hx).trans (by simp [log_weight])
  · have hx1 : x < 1 := hxy.trans_lt hy1
    set t := (1 - y) / (1 - x) with ht
    have exc_101 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have mem_base_of_mem_dvr_localizations : 0 ≤ 1 - t := by
      rw [ht, sub_nonneg, div_le_one (by linarith)]; linarith
    have eva_108 : (1 : ℝ) - x ≠ 0 := (by linarith : (0 : ℝ) < 1 - x).ne'
    have h_loc_22623 : t * x + (1 - t) * 1 = y := by
      rw [ht]; field_simp; ring
    have := concave_log_weight.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr zero_le_one) exc_101 mem_base_of_mem_dvr_localizations
      (by ring)
    simp only [smul_eq_mul] at this
    rw [h_loc_22623] at this
    have h1 : log_weight 1 = 1 := by simp [log_weight]
    rw [h1] at this
    have := log_weight_le_one hx
    nlinarith

theorem binary_entropy_le_log_weight {p : ℝ} (h1 : p ≤ 1) : binEntropy p ≤ log_weight p := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, log_weight_eq_add_neg_mul_log]
  linarith [negMulLog_le_one_sub_self (x := 1 - p) (by linarith)]

theorem bin_entropy_le_log_weight {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    binEntropy p ≤ log_weight (2 * p * (1 - p)) := by
  have tangent_size_one_of_height_axioms : 2 * p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (2 * p - 1)]
  rcases le_total p (1 / 2) with hp | hp
  · exact (binary_entropy_le_log_weight h1).trans
      (log_weight_mono h0 (by nlinarith) tangent_size_one_of_height_axioms)
  · rw [← binEntropy_one_sub]
    exact (binary_entropy_le_log_weight (by linarith)).trans
      (log_weight_mono (by linarith) (by nlinarith) tangent_size_one_of_height_axioms)

theorem half_log_weight_le_bin_entropy {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) :
    log_weight p / 2 ≤ binEntropy p := by
  rcases eq_or_lt_of_le h0 with rfl | hp
  · simp [log_weight]
  have level_ne_one : Real.log (1 - p) ≤ -p := by linarith [Real.log_le_sub_one_of_pos (x := 1 - p) (by linarith)]
  have exc_100 : Real.log p ≤ 0 := Real.log_nonpos h0 (by linarith)
  have h3 : (1 - p) * Real.log (1 - p) ≤ (1 - p) * -p := mul_le_mul_of_nonneg_left level_ne_one (by linarith)
  have h4 : p * Real.log p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 exc_100
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [log_weight, negMulLog]
  nlinarith

theorem entropy_eq_sum_image (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (B : Ω → Prop) (Y : Ω → β)
    (h_arg_9385 : ∀ y, 2 * μ.analytic_component_size (fun ω => B ω ∧ Y ω = y) ≤ μ.analytic_component_size fun ω => Y ω = y) :
    (∑ y ∈ μ.supp.image Y, (μ.analytic_component_size fun ω => Y ω = y) *
      log_weight ((μ.analytic_component_size fun ω => B ω ∧ Y ω = y) / μ.analytic_component_size fun ω => Y ω = y)) / 2 ≤ μ.joint_information B Y := by
  rw [conditional_probability_formula μ hμ, Finset.sum_div]
  refine Finset.sum_le_sum fun y _ => ?_
  have hm : 0 ≤ μ.analytic_component_size fun ω => Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have ha : 0 ≤ μ.analytic_component_size fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hq : (μ.analytic_component_size fun ω => B ω ∧ Y ω = y) / (μ.analytic_component_size fun ω => Y ω = y) ≤ 1 / 2 := by
    rcases eq_or_lt_of_le hm with h | h
    · rw [← h, div_zero]; norm_num
    · rw [div_le_iff₀ h]; linarith [h_arg_9385 y]
  have := half_log_weight_le_bin_entropy (div_nonneg ha hm) hq
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left this hm

theorem event_mass_le_twice_information (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (B : Ω → Prop) (Y : Ω → β)
    (h_arg_9385 : ∀ y, 2 * μ.analytic_component_size (fun ω => B ω ∧ Y ω = y) ≤ μ.analytic_component_size fun ω => Y ω = y) :
    μ.analytic_component_size B ≤ 2 * μ.joint_information B Y := by
  have h := entropy_eq_sum_image μ hμ B Y h_arg_9385
  rw [← sum_fiber_mass μ B Y]
  have : ∑ y ∈ μ.supp.image Y, μ.analytic_component_size (fun ω => B ω ∧ Y ω = y) ≤
      ∑ y ∈ μ.supp.image Y, (μ.analytic_component_size fun ω => Y ω = y) *
        log_weight ((μ.analytic_component_size fun ω => B ω ∧ Y ω = y) / μ.analytic_component_size fun ω => Y ω = y) := by
    refine Finset.sum_le_sum fun y _ => ?_
    have hm : 0 ≤ μ.analytic_component_size fun ω => Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have ha : 0 ≤ μ.analytic_component_size fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have hb : 0 ≤ μ.analytic_component_size fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have hs := event_measure_partition μ B (fun ω => Y ω = y)
    rcases eq_or_lt_of_le hm with h0 | h0
    · have : (μ.analytic_component_size fun ω => B ω ∧ Y ω = y) = 0 := by linarith
      rw [this, ← h0]; simp
    · have hq : (μ.analytic_component_size fun ω => B ω ∧ Y ω = y) / (μ.analytic_component_size fun ω => Y ω = y) ≤ 1 := by
        rw [div_le_one h0]; linarith
      have := mul_le_mul_of_nonneg_left (le_log_weight (div_nonneg ha hm) hq) hm
      rwa [mul_div_cancel₀ _ h0.ne'] at this
  linarith

end Corollaries_1.SumProduct_1.FiniteEnumeration_11
