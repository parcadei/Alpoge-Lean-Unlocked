module
public import P.FilteredFinsetCondition_M01028

public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

theorem finite_filter_condition_1 : filter_cardinality_condition := by
  intro h_loc_22908 m hm
  obtain ⟨i, hi, has_fderiv_at_im_of_has_deriv_at, hsq⟩ : ∃ i, 1 ≤ i ∧ i ≤ m ∧ Squarefree (m + i) := by
    by_contra h
    push Not at h
    exact lt_irrefl m (h_loc_22908 m m hm h)
  have hmem : i ∈ {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)} := ⟨hi, hsq⟩
  unfold prime_cutoff_1
  exact ⟨(Nat.sInf_mem ⟨i, hmem⟩).1, (Nat.sInf_le hmem).trans has_fderiv_at_im_of_has_deriv_at⟩

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
