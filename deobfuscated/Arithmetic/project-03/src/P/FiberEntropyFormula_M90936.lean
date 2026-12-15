module
public import P.ExistsQuarticDuplicationMatrix_M46938

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1
open Finset Real
open scoped Classical

namespace AdicLiftingConditions
variable {Ω α β γ : Type}

private def fiber_weight_1 (μ : AdicLiftingConditions Ω) (X : Ω → α) (ω : Ω) : ℝ := μ.analytic_component_size fun ω' => X ω' = X ω

private lemma fiber_weight_eq_sum_ite (μ : AdicLiftingConditions Ω) (X : Ω → α) (ω : Ω) :
    fiber_weight_1 μ X ω = ∑ a ∈ μ.supp, if X a = X ω then μ.w a else 0 := by
  unfold fiber_weight_1 analytic_component_size
  rw [Finset.sum_filter]

private lemma fiber_entropy_formula (μ : AdicLiftingConditions Ω) (X : Ω → α) :
    μ.exists_uniform_residue_bound X = ∑ ω ∈ μ.supp, -(μ.w ω * log (fiber_weight_1 μ X ω)) := by
  unfold fiber_weight_1
  rw [← Finset.sum_fiberwise_of_maps_to (t := μ.supp.image X) (g := X)
    (fun ω hω => Finset.mem_image_of_mem X hω)]
  unfold exists_uniform_residue_bound
  refine Finset.sum_congr rfl fun x _ => ?_
  have : ∀ ω ∈ μ.supp.filter (fun ω => X ω = x),
      -(μ.w ω * log (μ.analytic_component_size fun ω' => X ω' = X ω)) =
        -(μ.w ω * log (μ.analytic_component_size fun ω' => X ω' = x)) := by
    intro ω hω
    rw [(Finset.mem_filter.1 hω).2]
  rw [Finset.sum_congr rfl this, negMulLog, analytic_component_size, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => by ring

private lemma weight_le_fiber_weight (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (X : Ω → α) {ω : Ω} (hω : ω ∈ μ.supp) :
    μ.w ω ≤ fiber_weight_1 μ X ω :=
  Finset.single_le_sum (f := μ.w) (fun ω' _ => hμ.1 ω') (Finset.mem_filter.2 ⟨hω, rfl⟩)

private lemma component_size_nonneg (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (E : Ω → Prop) : 0 ≤ μ.analytic_component_size E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private lemma fiber_weight_le_of_dependence (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) {X : Ω → α} {Y : Ω → β}
    (h : μ.observable_dependence Y X) {ω : Ω} (hω : ω ∈ μ.supp) : fiber_weight_1 μ Y ω ≤ fiber_weight_1 μ X ω := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ω' h_loc_10146 => ?_) fun ω' _ _ => hμ.1 ω'
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h_loc_10146
  exact Finset.mem_filter.2 ⟨h1, h ω' h1 ω hω h2⟩

private lemma residue_bound_congr (μ : AdicLiftingConditions Ω) {X : Ω → α} {Y : Ω → β}
    (h : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, X ω' = X ω ↔ Y ω' = Y ω) : μ.exists_uniform_residue_bound X = μ.exists_uniform_residue_bound Y := by
  rw [fiber_entropy_formula, fiber_entropy_formula]
  refine Finset.sum_congr rfl fun ω hω => ?_
  simp only [fiber_weight_1, analytic_component_size]
  rw [Finset.filter_congr fun ω' h_loc_10146 => h ω hω ω' h_loc_10146]

private lemma sum_fiber_probabilities (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (X : Ω → α) :
    ∑ x ∈ μ.supp.image X, μ.analytic_component_size (fun ω => X ω = x) = 1 := by
  unfold analytic_component_size
  rw [Finset.sum_fiberwise_of_maps_to (fun ω hω => Finset.mem_image_of_mem X hω), hμ.2]

private lemma entropy_le_log_card_image (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (X : Ω → α) :
    μ.exists_uniform_residue_bound X ≤ log #(μ.supp.image X) := by
  set t := μ.supp.image X
  have eva_108 : μ.supp.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hμ.2
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  have hn : (0 : ℝ) < #t := by exact_mod_cast (eva_108.image X).card_pos
  have hj := concaveOn_negMulLog.le_map_sum (t := t) (w := fun _ => 1 / (#t : ℝ))
    (p := fun x => μ.analytic_component_size fun ω => X ω = x) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
    (fun x _ => Set.mem_Ici.2 (component_size_nonneg μ hμ _))
  have hs : ∑ x ∈ t, μ.analytic_component_size (fun ω => X ω = x) = 1 := sum_fiber_probabilities μ hμ X
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  rw [hs, mul_one] at hj
  have hl : negMulLog (1 / (#t : ℝ)) = log #t / #t := by
    rw [negMulLog, one_div, log_inv]; ring
  rw [hl] at hj
  unfold exists_uniform_residue_bound
  have := mul_le_mul_of_nonneg_left hj hn.le
  rwa [← mul_assoc, mul_one_div_cancel hn.ne', one_mul, mul_div_cancel₀ _ hn.ne'] at this

private lemma joint_information_nonneg (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (X : Ω → α) (Y : Ω → β) :
    0 ≤ μ.joint_information X Y := by
  rw [joint_information, fiber_entropy_formula, fiber_entropy_formula, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun ω hω => ?_
  rcases (hμ.1 ω).eq_or_lt with h | h
  · rw [← h]; simp
  have h1 := h.trans_le (weight_le_fiber_weight μ hμ (fun ω => (X ω, Y ω)) hω)
  have h2 : fiber_weight_1 μ (fun ω => (X ω, Y ω)) ω ≤ fiber_weight_1 μ Y ω :=
    fiber_weight_le_of_dependence μ hμ (fun _ _ _ _ e => congrArg Prod.snd e) hω
  have := mul_le_mul_of_nonneg_left (log_le_log h1 h2) h.le
  linarith

private lemma sum_normalized_fiber_weight_le_one (μ : AdicLiftingConditions Ω) (X : Ω → α) (x : α) :
    ∑ ω ∈ μ.supp with X ω = x, μ.w ω / fiber_weight_1 μ X ω ≤ 1 := by
  have : ∀ ω ∈ μ.supp.filter (fun ω => X ω = x), μ.w ω / fiber_weight_1 μ X ω =
      μ.w ω / μ.analytic_component_size fun ω' => X ω' = x := by
    intro ω hω
    unfold fiber_weight_1
    rw [(Finset.mem_filter.1 hω).2]
  rw [Finset.sum_congr rfl this, ← Finset.sum_div]
  exact div_self_le_one (μ.analytic_component_size fun ω' => X ω' = x)

private lemma conditional_information_log_ratio (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (int_109 : μ.observable_dependence Z Y) :
    ∑ ω ∈ μ.supp, μ.w ω * (fiber_weight_1 μ (fun ω => (X ω, Y ω)) ω * fiber_weight_1 μ Z ω /
      (fiber_weight_1 μ Y ω * fiber_weight_1 μ (fun ω => (X ω, Z ω)) ω)) ≤ 1 := by
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ ω ∈ μ.supp, μ.w ω * (fiber_weight_1 μ (fun ω => (X ω, Y ω)) ω * fiber_weight_1 μ Z ω /
      (fiber_weight_1 μ Y ω * fiber_weight_1 μ (fun ω => (X ω, Z ω)) ω)) =
      ∑ a ∈ μ.supp, ∑ b ∈ μ.supp, if Y b = Y a then μ.w a / fiber_weight_1 μ Y a * μ.w b *
        (if (X ω, Z ω) = (X a, Z b) then μ.w ω / fiber_weight_1 μ (fun ω => (X ω, Z ω)) ω else 0) else 0 := by
    intro ω hω
    rw [fiber_weight_eq_sum_ite μ (fun ω => (X ω, Y ω)) ω, fiber_weight_eq_sum_ite μ Z ω, Finset.sum_mul_sum,
      Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    by_cases hc : X a = X ω ∧ Y a = Y ω ∧ Z b = Z ω
    · obtain ⟨hx, hy, hz⟩ := hc
      have hyb : Y b = Y a := (int_109 b hb ω hω hz).trans hy.symm
      have hp : fiber_weight_1 μ Y ω = fiber_weight_1 μ Y a := by unfold fiber_weight_1; rw [hy]
      rw [ite_eq_left (Prod.ext hx hy), ite_eq_left hz, ite_eq_left hyb, ite_eq_left (Prod.ext hx.symm hz.symm), hp]
      ring
    · have hL : ∀ c : ℝ, c = 0 → μ.w ω * (c / (fiber_weight_1 μ Y ω * fiber_weight_1 μ (fun ω => (X ω, Z ω)) ω)) = 0 :=
        fun c hc0 => by rw [hc0, zero_div, mul_zero]
      rw [hL _ (by
        by_cases h1 : (X a, Y a) = (X ω, Y ω)
        · have h2 : ¬ Z b = Z ω := fun h2 => hc ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, h2⟩
          rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul])]
      by_cases hyb : Y b = Y a
      · rw [ite_eq_left hyb, ite_eq_right (fun e => hc ⟨(congrArg Prod.fst e).symm,
          ((int_109 ω hω b hb (congrArg Prod.snd e)).trans hyb).symm, (congrArg Prod.snd e).symm⟩), mul_zero]
      · rw [ite_eq_right hyb]
  rw [Finset.sum_congr rfl parabolic_lie_automorphism_exp_of_nilpotent_ad, Finset.sum_comm]
  calc ∑ a ∈ μ.supp, ∑ ω ∈ μ.supp, ∑ b ∈ μ.supp, (if Y b = Y a then μ.w a / fiber_weight_1 μ Y a * μ.w b *
        (if (X ω, Z ω) = (X a, Z b) then μ.w ω / fiber_weight_1 μ (fun ω => (X ω, Z ω)) ω else 0) else 0)
      = ∑ a ∈ μ.supp, ∑ b ∈ μ.supp, ∑ ω ∈ μ.supp, (if Y b = Y a then μ.w a / fiber_weight_1 μ Y a * μ.w b *
        (if (X ω, Z ω) = (X a, Z b) then μ.w ω / fiber_weight_1 μ (fun ω => (X ω, Z ω)) ω else 0) else 0) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ ≤ ∑ a ∈ μ.supp, ∑ b ∈ μ.supp, (if Y b = Y a then μ.w a / fiber_weight_1 μ Y a * μ.w b else 0) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        by_cases hyb : Y b = Y a
        · simp only [ite_eq_left hyb]
          rw [← Finset.mul_sum, ← Finset.sum_filter]
          have hc : 0 ≤ μ.w a / fiber_weight_1 μ Y a * μ.w b :=
            mul_nonneg (div_nonneg (hμ.1 a) (component_size_nonneg μ hμ _)) (hμ.1 b)
          have h2 := mul_le_mul_of_nonneg_left
            (sum_normalized_fiber_weight_le_one μ (fun ω => (X ω, Z ω)) (X a, Z b)) hc
          rw [mul_one] at h2
          convert h2
        · simp only [ite_eq_right hyb, Finset.sum_const_zero, le_refl]
    _ ≤ ∑ a ∈ μ.supp, μ.w a := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        change μ.w a / fiber_weight_1 μ Y a * fiber_weight_1 μ Y a ≤ μ.w a
        by_cases hp0 : fiber_weight_1 μ Y a = 0
        · rw [hp0, mul_zero]; exact hμ.1 a
        · rw [div_mul_cancel₀ _ hp0]
    _ = 1 := hμ.2

private lemma joint_information_le_of_dependence (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (int_109 : μ.observable_dependence Z Y) : μ.joint_information X Z ≤ μ.joint_information X Y := by
  have hT := conditional_information_log_ratio μ hμ X Y Z int_109
  have key : ∀ ω ∈ μ.supp, μ.w ω * (1 - fiber_weight_1 μ (fun ω => (X ω, Y ω)) ω * fiber_weight_1 μ Z ω /
      (fiber_weight_1 μ Y ω * fiber_weight_1 μ (fun ω => (X ω, Z ω)) ω)) ≤
      μ.w ω * (log (fiber_weight_1 μ Y ω) + log (fiber_weight_1 μ (fun ω => (X ω, Z ω)) ω) -
        log (fiber_weight_1 μ (fun ω => (X ω, Y ω)) ω) - log (fiber_weight_1 μ Z ω)) := by
    intro ω hω
    rcases (hμ.1 ω).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    have p1 := h.trans_le (weight_le_fiber_weight μ hμ (fun ω => (X ω, Y ω)) hω)
    have p2 := h.trans_le (weight_le_fiber_weight μ hμ Z hω)
    have projection_eq_of_bracket_eq_zero := h.trans_le (weight_le_fiber_weight μ hμ Y hω)
    have transpose_mul_form_eq_form_mul := h.trans_le (weight_le_fiber_weight μ hμ (fun ω => (X ω, Z ω)) hω)
    refine mul_le_mul_of_nonneg_left ?_ h.le
    have hu := one_sub_inv_le_log_of_pos (x := fiber_weight_1 μ Y ω * fiber_weight_1 μ (fun ω => (X ω, Z ω)) ω /
      (fiber_weight_1 μ (fun ω => (X ω, Y ω)) ω * fiber_weight_1 μ Z ω)) (by positivity)
    rw [log_div (by positivity) (by positivity), log_mul projection_eq_of_bracket_eq_zero.ne' transpose_mul_form_eq_form_mul.ne', log_mul p1.ne' p2.ne', inv_div] at hu
    linarith
  rw [joint_information, joint_information, fiber_entropy_formula, fiber_entropy_formula, fiber_entropy_formula, fiber_entropy_formula]
  have hs := Finset.sum_le_sum key
  simp only [mul_sub, mul_add, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hs
  simp only [Finset.sum_neg_distrib]
  rw [hμ.2] at hs
  linarith

end AdicLiftingConditions

open AdicLiftingConditions in
theorem dedekind_field_condition_holds_3 : number_field_arithmetic_condition_2 := by
  intro Ω α β γ μ X Y Z hμ
  have hXY : μ.joint_information X Y ≤ μ.exists_uniform_residue_bound X := by
    have h := joint_information_le_of_dependence μ hμ X (fun _ => ()) Y (fun _ _ _ _ _ => rfl)
    have e1 : μ.exists_uniform_residue_bound (fun ω => (X ω, ())) = μ.exists_uniform_residue_bound X :=
      residue_bound_congr μ fun ω _ ω' _ => by simp
    have e2 : μ.exists_uniform_residue_bound (fun _ : Ω => ()) = 0 := by
      rw [fiber_entropy_formula]
      refine Finset.sum_eq_zero fun ω _ => ?_
      have : fiber_weight_1 μ (fun _ : Ω => ()) ω = 1 := by
        unfold fiber_weight_1 analytic_component_size
        simp [hμ.2]
      rw [this, log_one, mul_zero, neg_zero]
    simp only [joint_information] at h ⊢
    rwa [e1, e2, sub_zero] at h
  refine ⟨joint_information_nonneg μ hμ X Y, hXY, entropy_le_log_card_image μ hμ X, joint_information_le_of_dependence μ hμ X Y Z, ?_, ?_⟩
  · intro h
    rw [joint_information, sub_eq_zero]
    refine residue_bound_congr μ fun ω hω ω' h_loc_10146 => ⟨fun e => congrArg Prod.snd e, fun e => ?_⟩
    exact Prod.ext (h ω' h_loc_10146 ω hω e) e
  · have e1 : μ.exists_uniform_residue_bound (fun ω => ((X ω, Z ω), Y ω)) = μ.exists_uniform_residue_bound (fun ω => (X ω, (Y ω, Z ω))) :=
      residue_bound_congr μ fun ω _ ω' _ => by simp only [Prod.mk.injEq]; tauto
    have e2 : μ.exists_uniform_residue_bound (fun ω => (Z ω, Y ω)) = μ.exists_uniform_residue_bound (fun ω => (Y ω, Z ω)) :=
      residue_bound_congr μ fun ω _ ω' _ => by simp only [Prod.mk.injEq]; tauto
    simp only [joint_information, e1, e2]
    ring

end Corollaries_1.SumProduct_1
