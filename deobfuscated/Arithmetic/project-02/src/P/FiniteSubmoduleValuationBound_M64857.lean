import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem finite_submodule_valuation_bound_1 : polynomial_norm_condition := by
  intro hR hG hP L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β hβ h1 hd a a' i r e c ha ha' hl
  obtain ⟨φ, hφ, eva_108⟩ := hP L Ω F t ht hg X b S M hM hB (a + a' + i) (fun β' => if β' = β then i else 0) r e
    (by omega) hl.span hl.on fun v wed_100 => by
      have : ∑ β' ∈ S.level_seven_fiber_relations with β'.1 = v, ((if β' = β then i else 0 : ℕ) : ℤ) ≤ i := by
        push_cast
        rw [Finset.sum_ite_eq']
        split_ifs <;> omega
      have hi : (0 : ℤ) ≤ i := by positivity
      nlinarith
  let ψ : Fin i → Fin r := fun N => φ ⟨(β, N.1 + 1), hβ, by simp⟩
  have hψ : Function.Injective ψ := fun N N' h => by
    have := congrArg (fun p => p.1.2) (hφ h)
    exact Fin.ext (by simpa using this)
  have red := (hR L Ω F t ht hg X b S M hM).2 (a + a' + i) β.1
  have local_exponent_sum_sub_correction : ∀ N, (4 * i - a - a' : ℝ) * M.value_direct_sum_ge_log_card β / 2 ≤ eta_100 (b.1 (c (ψ N))) := fun N => by
    obtain ⟨s, hs, h⟩ := hl.lead (ψ N)
    have hm : e (ψ N) ∈ X.R (a + a' + i) 0 := hl.span ▸ Submodule.subset_span ⟨_, rfl⟩
    have hle := ((red.2.2.2.1 (by omega)).2 _ hm).trans (valuation_basis_eq_one hl.on _).le
    exact hG L Ω F t ht hg X b S M hM hB β hβ h1 hd a a' i ha ha' s hs _ _ (hl.size _).1 h
      ((red.2.2.1 _ hle).1 (eva_108 ⟨(β, N.1 + 1), hβ, by simp⟩).1)
  calc (i : ℝ) * ((4 * i - a - a') * M.value_direct_sum_ge_log_card β / 2) = ∑ _N : Fin i, (4 * i - a - a' : ℝ) * M.value_direct_sum_ge_log_card β / 2 := by simp
    _ ≤ ∑ N, eta_100 (b.1 (c (ψ N))) := Finset.sum_le_sum fun N _ => local_exponent_sum_sub_correction N
    _ = ∑ l ∈ Finset.univ.map ⟨ψ, hψ⟩, eta_100 (b.1 (c l)) := by simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ => subspace_measure_nonneg_1 (hl.size l).2

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
