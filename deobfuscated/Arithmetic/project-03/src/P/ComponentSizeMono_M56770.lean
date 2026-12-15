module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M77800

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.FinsetUnion
open Finset
open scoped Classical

variable {Ω α γ : Type}

private lemma component_size_nonneg {μ : AdicLiftingConditions Ω} (hμ : μ.adic_lifting_property) (E : Ω → Prop) : 0 ≤ μ.analytic_component_size E :=
  sum_nonneg fun ω _ => hμ.1 ω

private lemma component_size_mono_2 {μ : AdicLiftingConditions Ω} (hμ : μ.adic_lifting_property) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.analytic_component_size E ≤ μ.analytic_component_size F :=
  sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun ω _ hω => h ω hω) fun ω _ _ => hμ.1 ω

private lemma component_size_eq_sum_ite (μ : AdicLiftingConditions Ω) (E : Ω → Prop) :
    μ.analytic_component_size E = ∑ ω ∈ μ.supp, if E ω then μ.w ω else 0 := by
  simp [AdicLiftingConditions.analytic_component_size, sum_filter]

private lemma event_probability_eq_sum_fibers (μ : AdicLiftingConditions Ω) (W : Ω → γ) (E : Ω → Prop) :
    μ.analytic_component_size E = ∑ w ∈ μ.supp.image W, μ.analytic_component_size (fun ω => W ω = w ∧ E ω) := by
  have is_unit_of_matrix_base_change : ∀ ω ∈ μ.supp.filter E, W ω ∈ μ.supp.image W :=
    fun ω hω => mem_image_of_mem W (mem_filter.1 hω).1
  unfold AdicLiftingConditions.analytic_component_size
  rw [← sum_fiberwise_of_maps_to is_unit_of_matrix_base_change]
  refine sum_congr rfl fun w _ => ?_
  rw [filter_filter]
  exact sum_congr (by ext ω; simp [and_comm]) fun _ _ => rfl

theorem sq_le_collision_mass (μ : AdicLiftingConditions Ω) (W : Ω → γ) (T : Ω → α) (τ : γ → α) (G : γ → Prop) {κ : ℝ}
    (hμ : μ.adic_lifting_property) (hκ : 0 ≤ κ) (h : κ ≤ μ.analytic_component_size fun ω => T ω = τ (W ω) ∧ G (W ω)) :
    κ ^ 2 ≤ (μ.nonempty_limit_model_reindex W).analytic_component_size fun x => T x.1 = T x.2 ∧ G (W x.1) := by
  set good : Ω → Prop := fun ω => T ω = τ (W ω) ∧ G (W ω) with hlo_168
  set p : γ → ℝ := fun w => μ.analytic_component_size fun ω => W ω = w with hp
  set a : γ → ℝ := fun w => μ.analytic_component_size fun ω => W ω = w ∧ good ω with ha
  set prime_degree_bounds_map_cast_int_matrix := μ.supp.image W with h_loc_2541
  have hsum : μ.analytic_component_size good = ∑ w ∈ prime_degree_bounds_map_cast_int_matrix, a w := event_probability_eq_sum_fibers μ W good
  have bounded_field_representation_one : ∑ w ∈ prime_degree_bounds_map_cast_int_matrix, p w = 1 := by
    have := event_probability_eq_sum_fibers μ W (fun _ => True)
    simp only [and_true] at this
    rw [← this]
    simpa [AdicLiftingConditions.analytic_component_size] using hμ.2
  have ha0 : ∀ w, 0 ≤ a w := fun w => component_size_nonneg hμ _
  have hap : ∀ w, a w ≤ p w := fun w => component_size_mono_2 hμ fun ω hω => hω.1
  have h_mem_832 : ∑ w ∈ prime_degree_bounds_map_cast_int_matrix, a w ^ 2 / p w ≤ (μ.nonempty_limit_model_reindex W).analytic_component_size fun x => T x.1 = T x.2 ∧ G (W x.1) := by
    have hsub : ∑ x ∈ (μ.supp ×ˢ μ.supp).filter (fun x => good x.1 ∧ good x.2 ∧ W x.1 = W x.2),
          μ.w x.1 * μ.w x.2 / p (W x.1) ≤ (μ.nonempty_limit_model_reindex W).analytic_component_size fun x => T x.1 = T x.2 ∧ G (W x.1) := by
      unfold AdicLiftingConditions.analytic_component_size AdicLiftingConditions.nonempty_limit_model_reindex
      simp only
      rw [filter_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro x hx
        simp only [mem_filter, hlo_168] at hx ⊢
        obtain ⟨hx0, ⟨h1, g1⟩, ⟨h2, _⟩, hW⟩ := hx
        exact ⟨hx0, hW, by rw [h1, h2, hW], g1⟩
      · intro x _ _
        exact div_nonneg (mul_nonneg (hμ.1 _) (hμ.1 _)) (component_size_nonneg hμ _)
    refine le_trans (le_of_eq ?_) hsub
    rw [sum_filter, sum_product]
    have combine_arithmetic_bounds : ∀ ω₁ ∈ μ.supp, (∑ ω₂ ∈ μ.supp, if good (ω₁, ω₂).1 ∧ good (ω₁, ω₂).2 ∧ W (ω₁, ω₂).1 = W (ω₁, ω₂).2
        then μ.w (ω₁, ω₂).1 * μ.w (ω₁, ω₂).2 / p (W (ω₁, ω₂).1) else 0)
        = if good ω₁ then μ.w ω₁ / p (W ω₁) * a (W ω₁) else 0 := by
      intro ω₁ _
      by_cases hg : good ω₁
      · simp only [hg, true_and, ite_true]
        rw [ha]
        dsimp only
        rw [component_size_eq_sum_ite, mul_sum]
        refine sum_congr rfl fun ω₂ _ => ?_
        by_cases h2 : good ω₂ ∧ W ω₁ = W ω₂
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true ⟨h2.2.symm, h2.1⟩)]
          ring
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
            ite_eq_right_of_eq_false _ _ (eq_false fun h' => h2 ⟨h'.2, h'.1.symm⟩), mul_zero]
      · simp [hg]
    rw [sum_congr rfl combine_arithmetic_bounds]
    have is_unit_of_matrix_base_change : ∀ ω ∈ μ.supp, W ω ∈ prime_degree_bounds_map_cast_int_matrix := fun ω hω => mem_image_of_mem W hω
    rw [← sum_fiberwise_of_maps_to is_unit_of_matrix_base_change]
    refine sum_congr rfl fun w _ => ?_
    have hlo_133 : ∀ ω ∈ μ.supp.filter (fun ω => W ω = w),
        (if good ω then μ.w ω / p (W ω) * a (W ω) else 0) = (if good ω then μ.w ω else 0) * (a w / p w) := by
      intro ω hω
      have hw := (mem_filter.1 hω).2
      split_ifs
      · rw [hw]
        ring
      · ring
    rw [sum_congr rfl hlo_133, ← sum_mul]
    have period_pairing_add_left_1 : ∑ ω ∈ μ.supp.filter (fun ω => W ω = w), (if good ω then μ.w ω else 0) = a w := by
      rw [sum_filter, ha]
      dsimp only
      rw [component_size_eq_sum_ite]
      refine sum_congr rfl fun ω _ => ?_
      by_cases h1 : W ω = w <;> by_cases h2 : good ω <;> simp [h1, h2]
    rw [period_pairing_add_left_1]
    ring
  set S := prime_degree_bounds_map_cast_int_matrix.filter fun w => 0 < p w with hS
  have house_zero_2 : ∀ w ∈ prime_degree_bounds_map_cast_int_matrix, w ∉ S → a w = 0 := by
    intro w hw h_loc_23872
    have hlo_148 : p w ≤ 0 := by
      by_contra hc
      exact h_loc_23872 (mem_filter.2 ⟨hw, lt_of_not_ge hc⟩)
    exact le_antisymm ((hap w).trans hlo_148) (ha0 w)
  have h_loc_5342 : ∑ w ∈ prime_degree_bounds_map_cast_int_matrix, a w = ∑ w ∈ S, a w := by
    rw [hS, sum_filter]
    refine sum_congr rfl fun w hw => ?_
    split_ifs with hlo_148
    · rfl
    · exact house_zero_2 w hw (fun h_loc_23872 => hlo_148 (mem_filter.1 h_loc_23872).2)
  have h_le_8408 : ∑ w ∈ S, a w ^ 2 / p w ≤ ∑ w ∈ prime_degree_bounds_map_cast_int_matrix, a w ^ 2 / p w :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => div_nonneg (sq_nonneg _) (component_size_nonneg hμ _)
  have hpS : ∑ w ∈ S, p w ≤ 1 := bounded_field_representation_one ▸
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => component_size_nonneg hμ _
  have h_loc_18710 : κ ≤ ∑ w ∈ S, a w := h.trans (hsum.trans h_loc_5342).le
  have hcs : (∑ w ∈ S, a w) ^ 2 ≤ ∑ w ∈ S, a w ^ 2 / p w := by
    rcases S.eq_empty_or_nonempty with h_loc_16074 | h_loc_22759
    · simp [h_loc_16074]
    have hpos : 0 < ∑ w ∈ S, p w := sum_pos (fun w hw => (mem_filter.1 hw).2) h_loc_22759
    have := sq_sum_div_le_sum_sq_div S a (g := p) fun w hw => (mem_filter.1 hw).2
    calc (∑ w ∈ S, a w) ^ 2 ≤ (∑ w ∈ S, a w) ^ 2 / ∑ w ∈ S, p w :=
          le_div_self (sq_nonneg _) hpos hpS
      _ ≤ _ := this
  calc κ ^ 2 ≤ (∑ w ∈ S, a w) ^ 2 := pow_le_pow_left₀ hκ h_loc_18710 2
    _ ≤ _ := hcs.trans (h_le_8408.trans h_mem_832)

end Corollaries_1.SumProduct_1.FinsetUnion
