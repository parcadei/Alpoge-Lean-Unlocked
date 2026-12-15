module
public import P.MatrixSubstitution_M39432

@[expose] public section

noncomputable section

namespace w_arith.witt_homogeneous_certificate.operator_compatibility

open MvPolynomial

namespace mv_polynomial_degree_condition

theorem eq_const_of_homogeneous_zero {σ K : Type} [Field K] {f : MvPolynomial σ K} (hf : f.IsHomogeneous 0) :
    f = C (f.coeff 0) :=
  (totalDegree_eq_zero_iff_eq_C).mp (Nat.le_zero.mp (hf.totalDegree_le))

end mv_polynomial_degree_condition

theorem multivariate_degree_condition_13 : mv_polynomial_degree_condition := by
  intro q N ι K _ _ _ f hf hz g _
  have hc : ∀ a, f a = C ((f a).coeff 0) := fun a => mv_polynomial_degree_condition.eq_const_of_homogeneous_zero (hf a)
  obtain ⟨a, ha⟩ : ∃ a, (f a).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := hz (fun _ => 1) (fun a => by rw [hc a, h a]; simp)
    exact one_ne_zero (congrFun h1 0)
  have hu : IsUnit (f a) := by
    rw [hc a]
    exact ha.isUnit.map C
  have hmem : f a ∈ Ideal.span (Set.range f) := Ideal.subset_span (Set.mem_range_self a)
  rw [Ideal.eq_top_of_isUnit_mem _ hmem hu]
  exact Submodule.mem_top

end w_arith.witt_homogeneous_certificate.operator_compatibility
