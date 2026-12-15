module
public import P.LogResidueNormNonneg_M68802

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.valuation_criterion_reduction
open NumberField Module TopologicalSpace ProperIntegralVariety

private theorem exists_finite_support_partition {α : Type*} {l n : α → ℝ} (hl : l.support.Finite)
    (hn : ∀ w, 0 ≤ n w) (p q : α → Prop) (hpq : ∀ w, q w ↔ ¬ p w) :
    ∃ T₁ T : Finset α, (∀ w ∈ T₁, p w) ∧
      ∑ᶠ w, l w - ∑ᶠ (w : α) (_ : q w), min (l w) (n w) ≤
        ∑ w ∈ T, (l w - n w) + ∑ w ∈ T₁, n w := by
  classical
  set s := hl.toFinset with hs
  refine ⟨s.filter p, s.filter (fun w => p w ∨ n w < l w),
    fun w hw => (Finset.mem_filter.1 hw).2, ?_⟩
  have h₁ : ∑ᶠ w, l w = ∑ w ∈ s, l w :=
    finsum_eq_sum_of_support_subset l hl.coe_toFinset.superset
  have h₂ : ∑ᶠ (w : α) (_ : q w), min (l w) (n w) =
      ∑ w ∈ s, if q w then min (l w) (n w) else 0 := by
    rw [← finsum_eq_sum_of_support_subset]
    · exact finsum_congr fun w => finsum_eq_if
    · intro w hw
      rw [hs, Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro h0
      apply hw
      simp [h0, min_eq_left (hn w)]
  rw [h₁, h₂, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hp : p w
  · have hq : ¬ q w := fun h => (hpq w).1 h hp
    simp only [hp, hq, true_or, ite_true, ite_false]
    linarith
  · have hq : q w := (hpq w).2 hp
    by_cases hlt : n w < l w
    · simp only [hp, hq, hlt, or_true, ite_true, ite_false, min_eq_right hlt.le]
      linarith
    · simp only [hp, hq, hlt, or_false, ite_true, ite_false, min_eq_left (not_lt.1 hlt)]
      linarith

theorem number_field_finset_reduction_1 (hW : finite_support_of_divisor_place_condition) (hU : local_number_field_condition) (hS : fiber_sum_absolute_value_condition)
    (h : finite_arithmetic_condition_2) : finite_arithmetic_bound := by
  intro k _ _ V K D A hK hD hA r ε hε
  obtain ⟨Z₀, h_le_8020, H⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) r ε hε
  obtain ⟨Z, int_109, h_arg_7786, analytic_continuity_21⟩ := exists_proper_closed_superset hU D Z₀ h_le_8020
  refine ⟨Z, int_109, fun S h_loc_24946 number_field_log_bound legendre_parameter h_loc_4966 h_le_8600 h_loc_10252 => ?_⟩
  obtain ⟨C₀, hC₀⟩ := H h_loc_24946 legendre_parameter (fun _ => number_field_log_bound) h_loc_4966 h_loc_10252 (fun _ => h_le_8600)
  obtain ⟨C, hC⟩ := hS k S
  refine ⟨C₀ + max C 0, fun F _ _ _ hr P hP => ?_⟩
  have hfin := hW k V D number_field_log_bound h_le_8600 F P fun hx => hP (analytic_continuity_21 hx)
  obtain ⟨T₁, T, hT₁, hle⟩ :=
    exists_finite_support_partition (n := fun w : Place_1 F => w.log_residue_norm) hfin log_residue_norm_nonneg
      (fun w => ∃ v ∈ S, w.height_one_prime_extension_condition v) (fun w => ∀ v ∈ S, ¬ w.height_one_prime_extension_condition v) fun w => by simp
  have hT := hC₀ F hr P (fun hx => hP (h_arg_7786 hx)) T fun _ => 0
  simp only [Finset.sum_coe_sort T (fun w => number_field_log_bound F P w - w.log_residue_norm)] at hT
  have h_loc_16785 := hC F T₁ hT₁
  have hd : (0 : ℝ) ≤ finrank k F := Nat.cast_nonneg _
  have hsub := div_le_div_of_nonneg_right hle hd
  rw [sub_div, add_div] at hsub
  have h_loc_23298 : (∑ w ∈ T₁, w.log_residue_norm) / finrank k F ≤ max C 0 :=
    div_le_of_le_mul₀ hd (le_max_right _ _)
      (h_loc_16785.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd))
  change h_loc_24946.height_1 P + (∑ᶠ w, number_field_log_bound F P w) / finrank k F ≤
    (∑ᶠ (w : Place_1 F) (_ : ∀ v ∈ S, ¬ w.height_one_prime_extension_condition v), min (number_field_log_bound F P w) w.log_residue_norm) / finrank k F +
      relative_discriminant_height k F + ε * legendre_parameter.height_1 P + (C₀ + max C 0)
  linarith

end w_arith.MonotoneChainCompleteness.valuation_criterion_reduction
