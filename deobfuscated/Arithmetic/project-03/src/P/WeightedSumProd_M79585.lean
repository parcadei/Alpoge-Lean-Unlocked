module
public import P.ExistsQuarticDuplicationMatrix_M46938
public import P.ExistsResidueVectorOfNonzero_M81364

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1
open Finset Real AdicLiftingConditions.FiniteLogSums_4 AdicLiftingConditions.FiniteRealSums_2
open scoped Classical

private theorem adic_lifting_property_prod {Ω₁ Ω₂ : Type} {μ₁ : AdicLiftingConditions Ω₁} {μ₂ : AdicLiftingConditions Ω₂} (h₁ : μ₁.adic_lifting_property) (h₂ : μ₂.adic_lifting_property) :
    (μ₁.witt_filtration_finset_prod μ₂).adic_lifting_property := by
  refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
  simp only [AdicLiftingConditions.witt_filtration_finset_prod]
  rw [Finset.sum_product, ← h₁.2]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [← Finset.mul_sum, h₂.2, mul_one]

private theorem weighted_sum_prod {Ω₁ Ω₂ : Type} (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) :
    ∑ ω ∈ (μ₁.witt_filtration_finset_prod μ₂).supp, (μ₁.witt_filtration_finset_prod μ₂).w ω * (f ω.1 * g ω.2) =
      (∑ a ∈ μ₁.supp, μ₁.w a * f a) * (∑ b ∈ μ₂.supp, μ₂.w b * g b) := by
  simp only [AdicLiftingConditions.witt_filtration_finset_prod]
  rw [Finset.sum_product, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem neg_log_one_sub_le_twice {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : -Real.log (1 - t) ≤ 2 * t := by
  have hpos : 0 < 1 - t := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
  rw [Real.log_inv] at hl
  have hi : (1 - t)⁻¹ ≤ 1 + 2 * t := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith
  linarith

private theorem self_le_neg_log_one_sub {t : ℝ} (h : t < 1) : t ≤ -Real.log (1 - t) := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 - t by linarith)
  linarith

private theorem exp_neg_le_inv {t : ℝ} (ht : 0 < t) : Real.exp (-t) ≤ 1 / t := by
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le ht (by linarith [Real.add_one_le_exp t])

private def translated_pair_weight {G : Type} [AddCommGroup G] (δ u v : ℝ) (m₁ m₂ : G) (c₁ c₂ : G → ℝ) (s g : G) : ℝ :=
  if ¬ u ≤ δ then c₂ (s - g)
  else if ¬ v ≤ δ then c₁ g
  else if s = m₁ + m₂ then (if g = m₁ then 1 - (u + v) else (u + v) * c₁ g)
  else if g = s - m₂ then 1 / 3 else if g = m₁ then 1 / 3 else c₁ g / 3

section Kernel
variable {G : Type} [AddCommGroup G] {δ u v : ℝ} {m₁ m₂ : G} {c₁ c₂ : G → ℝ}

private theorem convolution_weight_nonneg (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (wed_100 : 0 ≤ v) (hc₁ : ∀ g, 0 ≤ c₁ g)
    (hc₂ : ∀ g, 0 ≤ c₂ g) (s g : G) : 0 ≤ translated_pair_weight δ u v m₁ m₂ c₁ c₂ s g := by
  unfold translated_pair_weight
  split_ifs <;> first | exact hc₁ _ | exact hc₂ _ | exact div_nonneg (hc₁ _) (by norm_num) | linarith | exact mul_nonneg (by linarith) (hc₁ _)

private theorem sum_convolution_weights_le_one (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (wed_100 : 0 ≤ v) (hc₁ : ∀ g, 0 ≤ c₁ g)
    (hs₁ : ∀ T : Finset G, ∑ g ∈ T, c₁ g ≤ 1) (hs₂ : ∀ T : Finset G, ∑ g ∈ T, c₂ g ≤ 1)
    (s : G) (T : Finset G) : ∑ g ∈ T, translated_pair_weight δ u v m₁ m₂ c₁ c₂ s g ≤ 1 := by
  unfold translated_pair_weight
  by_cases hu' : u ≤ δ
  swap
  · simp only [hu', not_false_eq_true, ite_true]
    rw [← Finset.sum_image (f := c₂) (s := T) (g := fun g => s - g) (fun a _ b _ h => sub_right_injective h)]
    exact hs₂ _
  simp only [hu', not_true_eq_false, ite_false]
  by_cases hv' : v ≤ δ
  swap
  · simp only [hv', not_false_eq_true, ite_true]
    exact hs₁ T
  simp only [hv', not_true_eq_false, ite_false]
  have h1 := hs₁ T
  have hsum : ∑ g ∈ T, c₁ g * (u + v) ≤ u + v := by
    rw [← Finset.sum_mul]; nlinarith
  split_ifs with hs
  · calc ∑ g ∈ T, (if g = m₁ then 1 - (u + v) else (u + v) * c₁ g)
        ≤ ∑ g ∈ T, ((if g = m₁ then 1 - (u + v) else 0) + c₁ g * (u + v)) := by
          refine Finset.sum_le_sum fun g _ => ?_
          split_ifs
          · nlinarith [hc₁ g]
          · linarith [mul_comm (u + v) (c₁ g)]
      _ ≤ 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          split_ifs <;> linarith
  · calc ∑ g ∈ T, (if g = s - m₂ then 1 / 3 else if g = m₁ then 1 / 3 else c₁ g / 3)
        ≤ ∑ g ∈ T, ((if g = s - m₂ then 1 / 3 else 0) + (if g = m₁ then 1 / 3 else 0) + c₁ g / 3) := by
          refine Finset.sum_le_sum fun g _ => ?_
          have := hc₁ g
          split_ifs <;> linarith
      _ ≤ 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
            ← Finset.sum_div]
          split_ifs <;> linarith

private theorem convolution_weight_pos (hδ : δ ≤ 1 / 4) (wed_100 : 0 ≤ v) {g y : G} (hg : 0 < c₁ g) (hy : 0 < c₂ y)
    (hgu : g ≠ m₁ → c₁ g ≤ u) : 0 < translated_pair_weight δ u v m₁ m₂ c₁ c₂ (g + y) g := by
  unfold translated_pair_weight
  split_ifs with h1 h2 h3 h4 h5 abv_100
  all_goals first
    | (rw [add_sub_cancel_left]; exact hy)
    | exact hg
    | linarith
    | exact mul_pos (by linarith [hgu ‹¬g = m₁›]) hg

end Kernel

section Kernel
variable {G : Type} [AddCommGroup G] {δ u v : ℝ} {m₁ m₂ : G} {c₁ c₂ : G → ℝ}

private theorem neg_log_convolution_weight_le (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (wed_100 : 0 ≤ v) {g y : G}
    (hg : 0 < c₁ g) (hg1 : c₁ g ≤ 1) (hy : 0 < c₂ y) (hy1 : c₂ y ≤ 1) (hgu : g ≠ m₁ → c₁ g ≤ u) :
    -Real.log (translated_pair_weight δ u v m₁ m₂ c₁ c₂ (g + y) g) ≤
      (if u ≤ δ then 0 else 1) * -Real.log (c₂ y) + -Real.log (c₁ g) * (if v ≤ δ then 0 else 1) +
      ((if u ≤ δ then 2 * u else 0) + Real.log 3 * (if u ≤ δ ∧ g ≠ m₁ then 1 else 0)) * 1 +
      1 * ((if v ≤ δ then 2 * v else 0) + Real.log 3 * (if v ≤ δ ∧ y ≠ m₂ then 1 else 0)) +
      2 * -Real.log (c₁ g) * (if v ≤ δ ∧ y ≠ m₂ then 1 else 0) := by
  have l1 : 0 ≤ -Real.log (c₁ g) := by have := Real.log_nonpos hg.le hg1; linarith
  have exists_square_decomposition_of_quartic : 0 ≤ -Real.log (c₂ y) := by have := Real.log_nonpos hy.le hy1; linarith
  have exi_119 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h_loc_22444 : -Real.log (1 / 3) = Real.log 3 := by rw [one_div, Real.log_inv, neg_neg]
  unfold translated_pair_weight
  by_cases hu' : u ≤ δ
  swap
  · simp only [hu', not_false_eq_true, ite_true, ite_false, add_sub_cancel_left, false_and]
    split_ifs <;> nlinarith
  by_cases hv' : v ≤ δ
  swap
  · simp only [hu', hv', not_true_eq_false, not_false_eq_true, ite_true, ite_false, false_and]
    split_ifs <;> nlinarith
  simp only [hu', hv', not_true_eq_false, ite_true, ite_false, true_and]
  by_cases hs : g + y = m₁ + m₂
  · simp only [hs, ite_true]
    by_cases hgm : g = m₁
    · have h_loc_22616 : y = m₂ := by rw [hgm] at hs; exact add_left_cancel hs
      simp only [hgm, h_loc_22616, ite_true, ne_eq, not_true_eq_false, ite_false]
      have := neg_log_one_sub_le_twice              (add_nonneg hu wed_100) (by linarith)
      nlinarith
    · have h_loc_22616 : y ≠ m₂ := fun h => hgm (add_right_cancel (h ▸ hs))
      simp only [hgm, h_loc_22616, ite_false, ne_eq, not_false_eq_true, ite_true]
      have hcu := hgu hgm
      have hτ : 0 < u + v := by linarith
      rw [Real.log_mul hτ.ne' hg.ne']
      have := Real.log_le_log hg (show c₁ g ≤ u + v by linarith)
      nlinarith
  · simp only [hs, ite_false]
    by_cases h5 : g = g + y - m₂
    · have h_loc_22616 : y = m₂ := by
        have h' : y - m₂ = 0 := by
          calc y - m₂ = (g + y - m₂) - g := by abel
            _ = 0 := by rw [← h5, sub_self]
        exact sub_eq_zero.mp h'
      have hgm : g ≠ m₁ := fun h => hs (by rw [h, h_loc_22616])
      simp only [← h5, ite_true, hgm, ne_eq, not_false_eq_true]
      rw [h_loc_22444]
      split_ifs
      nlinarith
    · have h_loc_22616 : y ≠ m₂ := fun h => h5 (by rw [h]; abel)
      simp only [h5, h_loc_22616, ite_false, ne_eq, not_false_eq_true, ite_true]
      by_cases hgm : g = m₁
      · simp only [hgm, ite_true, not_true_eq_false, ite_false]
        rw [h_loc_22444]
        rw [hgm] at l1
        nlinarith
      · simp only [hgm, ite_false, not_false_eq_true, ite_true]
        rw [Real.log_div hg.ne' (by norm_num)]
        nlinarith

end Kernel

private theorem entropy_error_bound {ε L δ H₁ H₂ p₁ p₂ q₁ q₂ : ℝ} (h_le_1705 : L * ε = 7) (hL : 1 ≤ L) (prime_bound_le : 0 < δ)
    (hδ1 : δ ≤ 1) (hδ2 : δ ^ 2 ≤ ε / 14) (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (hs : H₁ + H₂ < δ ^ 3)
    (hp₁ : L * p₁ ≤ H₁) (hp₂ : L * p₂ ≤ H₂) (hq₁ : δ * q₁ ≤ H₁) (hq₂ : δ * q₂ ≤ H₂) (h_loc_12824 : 0 ≤ p₁)
    (h_le_5549 : 0 ≤ p₂) :
    q₁ * H₂ + H₁ * q₂ + (2 + Real.log 3) * p₁ + (2 + Real.log 3) * p₂ + 2 * H₁ * p₂ ≤ ε * (H₁ + H₂) := by
  have exi_119 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have h_le_1939 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  set S := H₁ + H₂ with hS
  have hS0 : 0 ≤ S := by linarith
  have h_le_1512 : δ ^ 3 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
  have e1 : δ * (q₁ * H₂ + H₁ * q₂) ≤ 2 * H₁ * H₂ := by nlinarith
  have e2 : 2 * H₁ * H₂ ≤ S * δ ^ 3 / 2 := by nlinarith [sq_nonneg (H₁ - H₂)]
  have spe_100 : q₁ * H₂ + H₁ * q₂ ≤ S * δ ^ 2 / 2 := by
    refine le_of_mul_le_mul_left ?_ prime_bound_le
    nlinarith
  have finite_prime_condition_of_max_valuation_diff : 7 * (p₁ + p₂) ≤ S * ε := by nlinarith
  have integral_polynomial_hypothesis_of_aux_conditions : p₂ ≤ H₂ := by nlinarith
  have eval_zero_combination_eq_sq : 2 * H₁ * p₂ ≤ S * δ ^ 2 / 2 := by nlinarith
  have h_loc_14860 : (2 + Real.log 3) * p₁ + (2 + Real.log 3) * p₂ ≤ 4 * (p₁ + p₂) := by nlinarith
  nlinarith

private theorem weighted_indicator_sum_eq_mass {Ω : Type} (μ : AdicLiftingConditions Ω) (E : Ω → Prop) :
    ∑ ω ∈ μ.supp, μ.w ω * (if E ω then 1 else 0) = μ.analytic_component_size E := by
  rw [AdicLiftingConditions.analytic_component_size, Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp


private theorem product_weighted_sum_expansion {Ω₁ Ω₂ : Type} {μ₁ : AdicLiftingConditions Ω₁} {μ₂ : AdicLiftingConditions Ω₂} (h₁ : μ₁.adic_lifting_property) (h₂ : μ₂.adic_lifting_property)
    (F₁ h_loc_15835 A₁ : Ω₁ → ℝ) (h_loc_17773 F₂ A₂ E₂ : Ω₂ → ℝ) :
    ∑ ω ∈ (μ₁.witt_filtration_finset_prod μ₂).supp, (μ₁.witt_filtration_finset_prod μ₂).w ω *
      (F₁ ω.1 * h_loc_17773 ω.2 + h_loc_15835 ω.1 * F₂ ω.2 + A₁ ω.1 + A₂ ω.2 + 2 * h_loc_15835 ω.1 * E₂ ω.2) =
    (∑ a ∈ μ₁.supp, μ₁.w a * F₁ a) * (∑ b ∈ μ₂.supp, μ₂.w b * h_loc_17773 b) +
      (∑ a ∈ μ₁.supp, μ₁.w a * h_loc_15835 a) * (∑ b ∈ μ₂.supp, μ₂.w b * F₂ b) + ∑ a ∈ μ₁.supp, μ₁.w a * A₁ a +
      ∑ b ∈ μ₂.supp, μ₂.w b * A₂ b + 2 * (∑ a ∈ μ₁.supp, μ₁.w a * h_loc_15835 a) * (∑ b ∈ μ₂.supp, μ₂.w b * E₂ b) := by
  have e1 := weighted_sum_prod μ₁ μ₂ F₁ h_loc_17773
  have e2 := weighted_sum_prod μ₁ μ₂ h_loc_15835 F₂
  have spe_100 := weighted_sum_prod μ₁ μ₂ A₁ (fun _ => 1)
  have finite_prime_condition_of_max_valuation_diff := weighted_sum_prod μ₁ μ₂ (fun _ => 1) A₂
  have integral_polynomial_hypothesis_of_aux_conditions := weighted_sum_prod μ₁ μ₂ h_loc_15835 E₂
  simp only [mul_one, one_mul, h₁.2, h₂.2] at spe_100 finite_prime_condition_of_max_valuation_diff
  rw [← e1, ← e2, ← spe_100, ← finite_prime_condition_of_max_valuation_diff, mul_assoc, ← integral_polynomial_hypothesis_of_aux_conditions, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

section Side
variable {Ω α G : Type} [Nonempty G] (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (x : Ω → G) (al : Ω → α) {L δ : ℝ}
include hμ

private theorem error_mass_le_joint_information (hδ : δ = Real.exp (-L)) :
    L * ∑ a ∈ μ.supp, μ.w a * (if exists_residue_vector_of_nonzero μ x al (al a) ≤ δ ∧ x a ≠ conditional_representative μ x al (al a) then 1 else 0) ≤
      μ.joint_information x al := by
  rw [conditional_probability_eq_ratio μ hμ.1, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rcases (hμ.1 a).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have hc := joint_mass_pos μ hμ x al ha h0
  have hlo_200 : 0 ≤ -Real.log (conditional_weight μ x al (x a) (al a)) := by
    have := Real.log_nonpos hc.le (weight_mem_unit_interval μ hμ x al _ _).2; linarith
  unfold conditional_weight at hc hlo_200
  split_ifs with hE
  · have hcu := point_mass_le_marginal μ hμ x al hE.2
    unfold conditional_weight at hcu
    have exh_100 := Real.log_le_log hc (hcu.trans hE.1)
    rw [hδ, Real.log_exp] at exh_100
    nlinarith
  · nlinarith

private theorem tail_mass_le_joint_information :
    δ * ∑ a ∈ μ.supp, μ.w a * (if exists_residue_vector_of_nonzero μ x al (al a) ≤ δ then 0 else 1) ≤ μ.joint_information x al := by
  rw [conditional_probability_eq_ratio μ hμ.1, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rcases (hμ.1 a).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have hc := joint_mass_pos μ hμ x al ha h0
  have hlo_200 : 0 ≤ -Real.log (conditional_weight μ x al (x a) (al a)) := by
    have := Real.log_nonpos hc.le (weight_mem_unit_interval μ hμ x al _ _).2; linarith
  have commute_adjoin_of_commute_pow := conditional_weight_le_one_sub_max μ x al ha
  unfold conditional_weight at hc hlo_200 commute_adjoin_of_commute_pow
  split_ifs with hF
  · nlinarith
  · have hu1 : exists_residue_vector_of_nonzero μ x al (al a) < 1 := by linarith
    have h1 := self_le_neg_log_one_sub hu1
    have h2 := Real.log_le_log hc commute_adjoin_of_commute_pow
    nlinarith

private theorem weighted_error_sum_eq :
    ∑ a ∈ μ.supp, μ.w a * ((if exists_residue_vector_of_nonzero μ x al (al a) ≤ δ then 2 * exists_residue_vector_of_nonzero μ x al (al a) else 0) +
      Real.log 3 * (if exists_residue_vector_of_nonzero μ x al (al a) ≤ δ ∧ x a ≠ conditional_representative μ x al (al a) then 1 else 0)) =
    (2 + Real.log 3) *
      ∑ a ∈ μ.supp, μ.w a * (if exists_residue_vector_of_nonzero μ x al (al a) ≤ δ ∧ x a ≠ conditional_representative μ x al (al a) then 1 else 0) := by
  have h := sum_exception_indicator_eq_mass μ hμ x al (fun a => exists_residue_vector_of_nonzero μ x al a ≤ δ)
  rw [← weighted_indicator_sum_eq_mass] at h
  have h2 : ∑ a ∈ μ.supp, μ.w a * (if exists_residue_vector_of_nonzero μ x al (al a) ≤ δ then 2 * exists_residue_vector_of_nonzero μ x al (al a) else 0) =
      2 * ∑ a ∈ μ.supp, μ.w a * (if exists_residue_vector_of_nonzero μ x al (al a) ≤ δ then exists_residue_vector_of_nonzero μ x al (al a) else 0) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h2, h]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

end Side

private theorem conditional_sum_entropy_bound {Ω₁ Ω₂ G α β : Type} [AddCommGroup G] {ε : ℝ} (hε0 : 0 < ε) (congruent_one_pow : ε ≤ 1)
    (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β)
    (h₁ : μ₁.adic_lifting_property) (h₂ : μ₂.adic_lifting_property) (hH₁ : 0 ≤ μ₁.joint_information x al) (hH₂ : 0 ≤ μ₂.joint_information y be)
    (hs : μ₁.joint_information x al + μ₂.joint_information y be < Real.exp (-21 / ε)) :
    (μ₁.witt_filtration_finset_prod μ₂).joint_information (fun ω => x ω.1) (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) ≤
      ε * (μ₁.joint_information x al + μ₂.joint_information y be) := by
  obtain ⟨L, h_loc_21268⟩ : ∃ L : ℝ, L = 7 / ε := ⟨_, rfl⟩
  obtain ⟨δ, h_arg_13908⟩ : ∃ δ : ℝ, δ = Real.exp (-L) := ⟨_, rfl⟩
  have padic_lie_comparison_2 : 7 ≤ L := by rw [h_loc_21268, le_div_iff₀ hε0]; linarith
  have h_le_1705 : L * ε = 7 := by rw [h_loc_21268]; field_simp
  have prime_bound_le : 0 < δ := h_arg_13908 ▸ Real.exp_pos _
  have hδ1 : δ ≤ 1 / 4 := by
    have := exp_neg_le_inv (show (0 : ℝ) < L by linarith)
    have : 1 / L ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) padic_lie_comparison_2
    rw [h_arg_13908]; linarith
  have h_le_1512 : Real.exp (-21 / ε) = δ ^ 3 := by
    rw [h_arg_13908, ← Real.exp_nat_mul]; congr 1; rw [h_loc_21268]; push_cast; ring
  have hδ2 : δ ^ 2 ≤ ε / 14 := by
    have h2 : δ ^ 2 = Real.exp (-(2 * L)) := by rw [h_arg_13908, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2]
    have := exp_neg_le_inv (show (0 : ℝ) < 2 * L by linarith)
    have : 1 / (2 * L) = ε / 14 := by rw [h_loc_21268]; field_simp; ring
    linarith
  have hc₁ := weight_mem_unit_interval μ₁ h₁ x al
  have hc₂ := weight_mem_unit_interval μ₂ h₂ y be
  have hu : ∀ a, 0 ≤ exists_residue_vector_of_nonzero μ₁ x al a := fun a => by have := (hc₁ (conditional_representative μ₁ x al a) a).2; unfold exists_residue_vector_of_nonzero; linarith
  have wed_100 : ∀ b, 0 ≤ exists_residue_vector_of_nonzero μ₂ y be b := fun b => by have := (hc₂ (conditional_representative μ₂ y be b) b).2; unfold exists_residue_vector_of_nonzero; linarith
  have hw : ∀ ω ∈ (μ₁.witt_filtration_finset_prod μ₂).supp, 0 < (μ₁.witt_filtration_finset_prod μ₂).w ω →
      ω.1 ∈ μ₁.supp ∧ ω.2 ∈ μ₂.supp ∧ 0 < μ₁.w ω.1 ∧ 0 < μ₂.w ω.2 := by
    intro ω hω hpos
    simp only [AdicLiftingConditions.witt_filtration_finset_prod, Finset.mem_product] at hω hpos
    refine ⟨hω.1, hω.2, lt_of_le_of_ne (h₁.1 _) fun h => ?_, lt_of_le_of_ne (h₂.1 _) fun h => ?_⟩ <;>
      rw [← h] at hpos <;> simp at hpos
  have hG := joint_information_le_log_bound (μ₁.witt_filtration_finset_prod μ₂) (adic_lifting_property_prod h₁ h₂) (fun ω => x ω.1)
    (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2))
    (fun g p => translated_pair_weight δ (exists_residue_vector_of_nonzero μ₁ x al p.1) (exists_residue_vector_of_nonzero μ₂ y be p.2.1) (conditional_representative μ₁ x al p.1) (conditional_representative μ₂ y be p.2.1)
      (fun g => conditional_weight μ₁ x al g p.1) (fun h => conditional_weight μ₂ y be h p.2.1) p.2.2 g)
    (fun g p => convolution_weight_nonneg hδ1 (hu _) (wed_100 _) (fun g => (hc₁ g _).1) (fun g => (hc₂ g _).1) _ _)
    (fun p => sum_convolution_weights_le_one hδ1 (hu _) (wed_100 _) (fun g => (hc₁ g _).1)
      (fun T => sum_point_mass_le_one μ₁ h₁ x al T _) (fun T => sum_point_mass_le_one μ₂ h₂ y be T _) _ _)
    (fun ω hω hpos => by
      obtain ⟨h1, h2, hw1, exists_norm_reduction⟩ := hw ω hω hpos
      exact convolution_weight_pos hδ1 (wed_100 _) (joint_mass_pos μ₁ h₁ x al h1 hw1) (joint_mass_pos μ₂ h₂ y be h2 exists_norm_reduction)
        (fun eva_108 => point_mass_le_marginal μ₁ h₁ x al eva_108))
  obtain ⟨h_loc_15835, hℓ₁⟩ : ∃ f : Ω₁ → ℝ, f = fun a => -Real.log (conditional_weight μ₁ x al (x a) (al a)) := ⟨_, rfl⟩
  obtain ⟨h_loc_17773, hℓ₂⟩ : ∃ f : Ω₂ → ℝ, f = fun b => -Real.log (conditional_weight μ₂ y be (y b) (be b)) := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ f : Ω₁ → ℝ, f = fun a => if exists_residue_vector_of_nonzero μ₁ x al (al a) ≤ δ then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ f : Ω₂ → ℝ, f = fun b => if exists_residue_vector_of_nonzero μ₂ y be (be b) ≤ δ then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨E₁, h_loc_9427⟩ : ∃ f : Ω₁ → ℝ,
      f = fun a => if exists_residue_vector_of_nonzero μ₁ x al (al a) ≤ δ ∧ x a ≠ conditional_representative μ₁ x al (al a) then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨E₂, h_loc_11752⟩ : ∃ f : Ω₂ → ℝ,
      f = fun b => if exists_residue_vector_of_nonzero μ₂ y be (be b) ≤ δ ∧ y b ≠ conditional_representative μ₂ y be (be b) then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ f : Ω₁ → ℝ, f = fun a =>
      (if exists_residue_vector_of_nonzero μ₁ x al (al a) ≤ δ then 2 * exists_residue_vector_of_nonzero μ₁ x al (al a) else 0) + Real.log 3 * E₁ a := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ f : Ω₂ → ℝ, f = fun b =>
      (if exists_residue_vector_of_nonzero μ₂ y be (be b) ≤ δ then 2 * exists_residue_vector_of_nonzero μ₂ y be (be b) else 0) + Real.log 3 * E₂ b := ⟨_, rfl⟩
  refine hG.trans ((Finset.sum_le_sum (g := fun ω : Ω₁ × Ω₂ => (μ₁.witt_filtration_finset_prod μ₂).w ω *
      (F₁ ω.1 * h_loc_17773 ω.2 + h_loc_15835 ω.1 * F₂ ω.2 + A₁ ω.1 + A₂ ω.2 + 2 * h_loc_15835 ω.1 * E₂ ω.2)) fun ω hω => ?_).trans ?_)
  · rcases ((adic_lifting_property_prod h₁ h₂).1 ω).eq_or_lt with h0 | h0
    · simp only [← h0, zero_mul, le_refl]
    obtain ⟨h1, h2, hw1, exists_norm_reduction⟩ := hw ω hω h0
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    have := neg_log_convolution_weight_le hδ1 (hu _) (wed_100 _) (joint_mass_pos μ₁ h₁ x al h1 hw1) (hc₁ _ _).2
      (joint_mass_pos μ₂ h₂ y be h2 exists_norm_reduction) (hc₂ _ _).2 (fun eva_108 => point_mass_le_marginal μ₁ h₁ x al eva_108)
      (δ := δ) (m₁ := conditional_representative μ₁ x al (al ω.1)) (m₂ := conditional_representative μ₂ y be (be ω.2)) (u := exists_residue_vector_of_nonzero μ₁ x al (al ω.1))
      (v := exists_residue_vector_of_nonzero μ₂ y be (be ω.2)) (c₁ := fun g => conditional_weight μ₁ x al g (al ω.1))
      (c₂ := fun h => conditional_weight μ₂ y be h (be ω.2)) (g := x ω.1) (y := y ω.2)
    subst hℓ₁ hℓ₂ hF₁ hF₂ h_loc_9427 h_loc_11752 hA₁ hA₂
    simp only [mul_one, one_mul] at this
    exact this
  · rw [product_weighted_sum_expansion h₁ h₂]
    have hp₁ := error_mass_le_joint_information μ₁ h₁ x al h_arg_13908
    have hp₂ := error_mass_le_joint_information μ₂ h₂ y be h_arg_13908
    have hq₁ := tail_mass_le_joint_information (δ := δ) μ₁ h₁ x al
    have hq₂ := tail_mass_le_joint_information (δ := δ) μ₂ h₂ y be
    have h_loc_17338 := weighted_error_sum_eq (δ := δ) μ₁ h₁ x al
    have h_loc_18244 := weighted_error_sum_eq (δ := δ) μ₂ h₂ y be
    have h_loc_20656 := (conditional_probability_eq_ratio μ₁ h₁.1 x al).symm
    have h_loc_7816 := (conditional_probability_eq_ratio μ₂ h₂.1 y be).symm
    have h_loc_12824 : 0 ≤ ∑ a ∈ μ₁.supp, μ₁.w a * E₁ a :=
      Finset.sum_nonneg fun a _ => mul_nonneg (h₁.1 a) (by rw [h_loc_9427]; dsimp only; split_ifs <;> norm_num)
    have h_le_5549 : 0 ≤ ∑ b ∈ μ₂.supp, μ₂.w b * E₂ b :=
      Finset.sum_nonneg fun b _ => mul_nonneg (h₂.1 b) (by rw [h_loc_11752]; dsimp only; split_ifs <;> norm_num)
    subst hℓ₁ hℓ₂ hF₁ hF₂ h_loc_9427 h_loc_11752 hA₁ hA₂
    unfold conditional_weight at *
    rw [h_loc_17338, h_loc_18244, h_loc_20656, h_loc_7816]
    have key := entropy_error_bound h_le_1705 (by linarith) prime_bound_le (by linarith) hδ2 hH₁ hH₂ (h_le_1512 ▸ hs) hp₁ hp₂ hq₁ hq₂
      h_loc_12824 h_le_5549
    linarith

theorem finite_log_sum_bound_1 : dedekind_norm_condition_15 := by
  intro polynomial_integrality_principle ε hε0 congruent_one_pow Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW hs
  have hmono := (polynomial_integrality_principle (μ₁.witt_filtration_finset_prod μ₂) (fun ω => x ω.1) (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) W
    (adic_lifting_property_prod h₁ h₂)).2.2.2.1 hW
  exact hmono.trans
    (conditional_sum_entropy_bound hε0 congruent_one_pow μ₁ μ₂ x al y be h₁ h₂ (polynomial_integrality_principle μ₁ x al al h₁).1 (polynomial_integrality_principle μ₂ y be be h₂).1 hs)

end Corollaries_1.SumProduct_1
