module
public import P.LocallyPrincipalModAevalKer_M64792

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.local_relation_bound

open MvPolynomial

theorem total_degree_pderiv_add_one_le {σ : Type} (f : MvPolynomial σ ℚ) (j : σ) (hD : f.totalDegree ≠ 0) :
    (pderiv j f).totalDegree + 1 ≤ f.totalDegree := by
  have hle : (pderiv j f).totalDegree ≤ f.totalDegree - 1 := by
    refine Finset.sup_le fun m' hm' => ?_
    show (m'.sum fun _ e => e) ≤ _
    have hc : f.coeff (m' + Finsupp.single j 1) ≠ 0 := by
      have := mem_support_iff.1 hm'
      rw [coeff_pderiv] at this
      exact left_ne_zero_of_mul this
    have := le_totalDegree (mem_support_iff.2 hc)
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
    omega
  omega

public theorem polynomial_auxiliary_condition_3 : exists_not_dvd_pderiv_of_prime_2 := by
  intro σ f hf
  classical
  have eq_zero_of_rat_mul_integral : f ≠ 0 := hf.ne_zero
  have hD : f.totalDegree ≠ 0 := by
    intro h
    rw [totalDegree_eq_zero_iff_eq_C] at h
    apply hf.not_unit
    rw [h]
    refine (isUnit_iff_ne_zero.2 fun hc => eq_zero_of_rat_mul_integral ?_).map C
    rw [h, hc, map_zero]
  have eva_108 : f.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, support_eq_empty])
  obtain ⟨m, hm, h_le_3673⟩ := Finset.exists_mem_eq_sup f.support eva_108 (fun s => s.sum fun _ e => e)
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hD (by rw [totalDegree, h_le_3673]; simp)
  obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hm0 (Finsupp.ext h)
  refine ⟨j, fun ⟨g, hg⟩ => ?_⟩
  have hcoeff : (pderiv j f).coeff (m - Finsupp.single j 1) ≠ 0 := by
    rw [coeff_pderiv, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj))]
    exact mul_ne_zero (mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _)
  have hp0 : pderiv j f ≠ 0 := fun h => hcoeff (by simp [h])
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact hp0 hg
  have h1 : (pderiv j f).totalDegree = f.totalDegree + g.totalDegree := by
    rw [hg, totalDegree_mul_of_isDomain eq_zero_of_rat_mul_integral hg0]
  have h2 := total_degree_pderiv_add_one_le f j hD
  omega

end w_arith.AbelianHeights_1.GradedOperatorExpansion.local_relation_bound
