import P.Core_M30414

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Val

open Polynomial
open scoped NNReal

namespace AbsoluteValueValuation

variable {k : Type} [Field k] (β : Valuation k ℝ≥0)

def induced_absolute_value : AbsoluteValue k ℝ where
  toFun a := (β a : ℝ)
  map_mul' a b := by simp
  nonneg' a := NNReal.coe_nonneg _
  eq_zero' a := by simp
  add_le' a b := by
    have h : β (a + b) ≤ max (β a) (β b) := β.map_add a b
    have h' : (β (a + b) : ℝ) ≤ max (β a : ℝ) (β b : ℝ) := by exact_mod_cast h
    exact h'.trans (max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

theorem abs_val_eq_coe (a : k) : induced_absolute_value β a = (β a : ℝ) := rfl

theorem is_nonarchimedean_induced_abs : IsNonarchimedean (induced_absolute_value β) := by
  intro a b
  simp only [abs_val_eq_coe]
  exact_mod_cast β.map_add a b

theorem analytic_span_criterion (p : k[X]) (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    pow_dvd_of_mem_sup_span (hom_100 β) p c ρ = (taylor c p).gaussNorm (induced_absolute_value β) ρ := by
  unfold pow_dvd_of_mem_sup_span
  apply le_antisymm
  · exact ciSup_le fun j => (taylor c p).le_gaussNorm (induced_absolute_value β) hρ j
  · obtain ⟨i, hi⟩ := (taylor c p).exists_eq_gaussNorm (induced_absolute_value β) ρ
    rw [hi]
    refine le_ciSup (f := fun j => hom_100 β ((taylor c p).coeff j) * ρ ^ j)
      ⟨(taylor c p).gaussNorm (induced_absolute_value β) ρ, ?_⟩ i
    rintro _ ⟨j, rfl⟩
    exact (taylor c p).le_gaussNorm (induced_absolute_value β) hρ j

theorem nat_cast_le_one_of_nonarchimedean_2 (n : ℕ) : β (n : k) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact β.map_add_le ih (by simp)

theorem taylor_derivative (c : k) (p : k[X]) : taylor c (derivative p) = derivative (taylor c p) := by
  simp [taylor_apply, derivative_comp]

theorem exp_bound_of_scale_separation (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : k[X]) (j : ℕ) :
    β ((taylor c p).coeff j) * ρ ^ j ≤ pow_dvd_of_mem_sup_span (hom_100 β) p c ρ := by
  rw [analytic_span_criterion β p c hρ]
  exact (taylor c p).le_gaussNorm (induced_absolute_value β) hρ j

theorem exists_strip_exp_power (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : k[X]) :
    ∃ j, pow_dvd_of_mem_sup_span (hom_100 β) p c ρ = β ((taylor c p).coeff j) * ρ ^ j := by
  rw [analytic_span_criterion β p c hρ]
  exact (taylor c p).exists_eq_gaussNorm (induced_absolute_value β) ρ

end AbsoluteValueValuation

open AbsoluteValueValuation in
theorem absolute_value_valuation_criterion_4 : valuation_absolute_value_compatibility := by
  intro k _ β c ρ hρ
  have h0 : (0 : ℝ) ≤ ρ := hρ.le
  refine ⟨exp_bound_of_scale_separation β c h0, exists_strip_exp_power β c h0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [analytic_span_criterion β p c h0, gaussNorm_eq_zero_iff _ _ (fun x hx => by simpa [abs_val_eq_coe] using hx) hρ,
      taylor_eq_zero]
  · intro p q
    rw [analytic_span_criterion β _ c h0, analytic_span_criterion β p c h0, analytic_span_criterion β q c h0, map_add]
    exact isNonarchimedean_gaussNorm _ (is_nonarchimedean_induced_abs β) h0 _ _
  · intro p q
    rw [analytic_span_criterion β _ c h0, analytic_span_criterion β p c h0, analytic_span_criterion β q c h0, taylor_mul]
    exact gaussNorm_mul (is_nonarchimedean_induced_abs β) hρ _ _
  · intro a
    rw [analytic_span_criterion β _ c h0, taylor_C, gaussNorm_C, abs_val_eq_coe]
  · intro a
    have ht : taylor c (X - C a) = X + C (c - a) := by
      rw [map_sub, taylor_X, taylor_C, C_sub]; ring
    apply le_antisymm
    · obtain ⟨j, hj⟩ := exists_strip_exp_power β c h0 (X - C a)
      rw [hj, ht]
      rcases j with _ | _ | j
      · simp
      · simp
      · simp only [coeff_add, coeff_X, coeff_C]
        simp
    · apply max_le
      · have h1 := exp_bound_of_scale_separation β c h0 (X - C a) 1
        rw [ht] at h1
        simpa using h1
      · have h1 := exp_bound_of_scale_separation β c h0 (X - C a) 0
        rw [ht] at h1
        simpa using h1
  · intro p
    obtain ⟨j, hj⟩ := exists_strip_exp_power β c h0 (derivative p)
    rw [hj, taylor_derivative, coeff_derivative]
    calc (β ((taylor c p).coeff (j + 1) * ((j : k) + 1)) : ℝ) * ρ ^ j * ρ
        ≤ β ((taylor c p).coeff (j + 1)) * ρ ^ (j + 1) := by
          rw [pow_succ, ← mul_assoc, map_mul, NNReal.coe_mul]
          gcongr
          have := nat_cast_le_one_of_nonarchimedean_2 β (j + 1)
          push_cast at this
          calc (β ((taylor c p).coeff (j + 1)) : ℝ) * β ((j : k) + 1)
              ≤ β ((taylor c p).coeff (j + 1)) * 1 := by gcongr; exact_mod_cast this
            _ = _ := mul_one _
      _ ≤ pow_dvd_of_mem_sup_span (hom_100 β) p c ρ := exp_bound_of_scale_separation β c h0 p (j + 1)

end w_arith.ValuedFieldExtensions_5.Val
