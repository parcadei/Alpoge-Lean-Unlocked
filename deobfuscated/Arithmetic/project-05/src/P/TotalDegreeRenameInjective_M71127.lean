module
public import P.IdealHeightCondition_M76318
public import P.FinSuccEquivRenameSucc_M16573

@[expose] public section

noncomputable section

namespace Corollaries_1.power_nonresonance

open MvPolynomial

private theorem total_degree_rename_injective {σ τ : Type*} {f : σ → τ}
    (hf : Function.Injective f) (p : MvPolynomial σ ℤ) :
    p.totalDegree ≤ (rename f p).totalDegree := by
  classical
  refine Finset.sup_le fun s hs => ?_
  have hmem : s.mapDomain f ∈ (rename f p).support := by
    rw [mem_support_iff, coeff_rename_mapDomain f hf]
    exact mem_support_iff.mp hs
  have hsum : (s.mapDomain f).sum (fun _ e => e) = s.sum (fun _ e => e) :=
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
  rw [← hsum]
  exact le_totalDegree hmem

private theorem uniform_bound_rename_injective {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f)
    {p : MvPolynomial σ ℤ} {e H : ℕ} (h : UniformBasisBound e H (rename f p)) : UniformBasisBound e H p := by
  refine ⟨(total_degree_rename_injective hf p).trans h.1, fun s => ?_⟩
  rw [← coeff_rename_mapDomain f hf p s]
  exact h.2 _

theorem number_field_multivariate_estimate_3 : number_field_height_condition_35 := by
  intro hG n F e H hF hsize
  obtain ⟨c, F₁, h_mem_1416, hc, hF₁, hcop, hprim⟩ := primitive_polynomial_criterion n F hF
  have hF0 : F ≠ 0 := by
    rintro rfl
    rw [map_zero] at hF
    exact not_squarefree_zero hF
  refine ⟨c, F₁, h_mem_1416, hc, hF₁, hcop, hprim, ?_, ?_⟩
  · exact uniform_bound_rename_injective (Fin.succ_injective n)
      (hG (n + 1) F (rename Fin.succ c) F₁ e H h_mem_1416 hF0 hsize)
  · exact hG (n + 1) F F₁ (rename Fin.succ c) e H (h_mem_1416.trans (mul_comm _ _)) hF0 hsize

end Corollaries_1.power_nonresonance
