module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M77800

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.FinsetFamily
open Finset
open scoped Classical

variable {Ω₁ Ω₂ h_arg_3901 γ : Type}

theorem sum_support_prod_reindex (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset h_arg_3901) (W : Ω₁ × Ω₂ → γ)
    (f : (Ω₁ × Ω₂ × h_arg_3901) × (Ω₁ × Ω₂ × h_arg_3901) → ℝ) :
    ∑ x ∈ ((AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C)).nonempty_limit_model_reindex fun ω => W (ω.1, ω.2.1)).supp, f x =
      ∑ p ∈ ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => W p.1 = W p.2), ∑ c ∈ C, ∑ c' ∈ C,
        f ((p.1.1, p.1.2, c), (p.2.1, p.2.2, c')) := by
  have hr : (∑ p ∈ ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => W p.1 = W p.2), ∑ c ∈ C, ∑ c' ∈ C,
        f ((p.1.1, p.1.2, c), (p.2.1, p.2.2, c'))) =
      ∑ y ∈ ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => W p.1 = W p.2) ×ˢ (C ×ˢ C),
        f ((y.1.1.1, y.1.1.2, y.2.1), (y.1.2.1, y.1.2.2, y.2.2)) := by
    rw [sum_product]
    exact sum_congr rfl fun p _ => by rw [sum_product]
  rw [hr]
  refine sum_nbij' (fun x => (((x.1.1, x.1.2.1), (x.2.1, x.2.2.1)), (x.1.2.2, x.2.2.2)))
    (fun y => ((y.1.1.1, y.1.1.2, y.2.1), (y.1.2.1, y.1.2.2, y.2.2))) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)
  · intro x hx
    simp only [AdicLiftingConditions.nonempty_limit_model_reindex, AdicLiftingConditions.exists_uniform_eventual_bound, mem_filter, mem_product] at hx ⊢
    tauto
  · intro y hy
    simp only [AdicLiftingConditions.nonempty_limit_model_reindex, AdicLiftingConditions.exists_uniform_eventual_bound, mem_filter, mem_product] at hy ⊢
    tauto

theorem good_fiber_mass_bound (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset h_arg_3901) (W : Ω₁ × Ω₂ → γ)
    (G : Ω₁ → Ω₂ → Ω₁ → Ω₂ → Prop) (H : Ω₁ → h_arg_3901 → Prop) (good : Ω₁ → Prop)
    (hlo_168 : ∀ a, good a → (#C : ℝ) ≤ 2 * #(C.filter (H a))) :
    ((AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C)).nonempty_limit_model_reindex fun ω => W (ω.1, ω.2.1)).analytic_component_size
        (fun x => G x.1.1 x.1.2.1 x.2.1 x.2.2.1 ∧ good x.1.1) ≤
      2 * ((AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C)).nonempty_limit_model_reindex fun ω => W (ω.1, ω.2.1)).analytic_component_size
        (fun x => G x.1.1 x.1.2.1 x.2.1 x.2.2.1 ∧ H x.1.1 x.1.2.2) := by
  set ν := (AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C)).nonempty_limit_model_reindex fun ω => W (ω.1, ω.2.1) with hν
  set wt : Ω₁ × Ω₂ → ℝ := fun p => (1 / #(A ×ˢ B ×ˢ C) * (1 / #(A ×ˢ B ×ˢ C))) /
    (AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C)).analytic_component_size (fun ω => W (ω.1, ω.2.1) = W p) with hwt
  have h_le_1465 : ∀ p, 0 ≤ wt p := fun p => div_nonneg (by positivity)
    (sum_nonneg fun _ _ => by simp only [AdicLiftingConditions.exists_uniform_eventual_bound]; positivity)
  have hw : ∀ x, ν.w x = wt (x.1.1, x.1.2.1) := fun x => rfl
  have h_loc_7596 : ∀ E : (Ω₁ × Ω₂ × h_arg_3901) × (Ω₁ × Ω₂ × h_arg_3901) → Prop, ν.analytic_component_size E =
      ∑ p ∈ ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => W p.1 = W p.2), ∑ c ∈ C, ∑ c' ∈ C,
        if E ((p.1.1, p.1.2, c), (p.2.1, p.2.2, c')) then wt p.1 else 0 := by
    intro E
    rw [AdicLiftingConditions.analytic_component_size, sum_filter, hν, sum_support_prod_reindex]
    rfl
  rw [h_loc_7596, h_loc_7596, mul_sum]
  refine sum_le_sum fun p _ => ?_
  dsimp only
  by_cases hG : G p.1.1 p.1.2 p.2.1 p.2.2
  · by_cases hg : good p.1.1
    · simp only [hG, hg, true_and, and_self, ite_true, sum_const, nsmul_eq_mul]
      rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
      have := hlo_168 _ hg
      have h0 := h_le_1465 p.1
      have hc : (0 : ℝ) ≤ #C := by positivity
      nlinarith [mul_nonneg hc h0]
    · simp only [hG, hg, and_false, ite_false, sum_const_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> simp [h_le_1465])
  · simp [hG]

end Corollaries_1.SumProduct_1.FinsetFamily
