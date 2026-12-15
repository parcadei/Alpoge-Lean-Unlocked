module

public import P.AdjointRelationOfTraceSqEq_M13756

public import P.FilterFamilyPointModification_M83911

public import P.GermRigidityOfLocalConstancy_M57263

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis.FiniteMeasureFamily

open MetricCone Had_100

section AdmissibleSubobjectAction

variable {K : Type} [Field K] {M : Fin_101.{0} K} {Γ : Type} [Group Γ]

def toF (a : AdmissibleSubobjectAction Γ M) : Fin_101.AdmissibleSubobjectAction Γ M := ⟨a.toAdmissibleSubobjectAction, a.eta_100⟩

def variety_top_form_model (a : Fin_101.AdmissibleSubobjectAction Γ M) : AdmissibleSubobjectAction Γ M := ⟨a.toAdmissibleSubobjectAction, a.eta_100⟩

end AdmissibleSubobjectAction

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)}

variable (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p))

theorem sum_over_projective_representatives (f : M.F → ℝ) :
    ∑ v ∈ C.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p), f (z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) = ∑ v ∈ C, f (z v) := by
  simp [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective _]

theorem ultrafilter_step_classification {I : Type} {𝒰 : Ultrafilter I} (D : I → M.DescendingFiltration) {N : Fin_101.{0} (padic_matrix_set_transform p)}
    (U : Fin_101.UltraproductQuotient 𝒰 (fun i => (D i).transfer_invariant_valuation_predicate) N) {V : M.F}
    (hD : ∀ i j, (D i).c j = ⊤ ∨ (D i).c j = ⊥ ∨ ∃ t, (D i).c j = V.step t)
    (h : matrix_family_bilinear_form V (real_place_factor p C z s) ≤ ∑ v ∈ C, matrix_family_bilinear_form V (z v)) :
    (U.siegel_value_le_of_polynomial_map fun i => (D i).siegel_value_le_of_polynomial_map).adjoint_sub_eq_smul_imaginary_unit (real_place_factor p C z s) =
      real_place_factor p C (fun v => (U.siegel_value_le_of_polynomial_map fun i => (D i).siegel_value_le_of_polynomial_map).adjoint_sub_eq_smul_imaginary_unit (z v)) s :=
  filtration_step_cases p _ _ _ D U hD (by rwa [sum_over_projective_representatives C z (matrix_family_bilinear_form V)])

theorem eventually_real_place_factor {I : Type} {𝒰 : Ultrafilter I} {P : I → Fin_101.{0} (padic_matrix_set_transform p)} {N : Fin_101.{0} (padic_matrix_set_transform p)}
    (U : Fin_101.UltraproductQuotient 𝒰 P N) (d : ∀ i, Fin_101.MeasurePreservingSubmoduleMap M (P i))
    (h : ∀ᶠ i in (𝒰 : Filter I), (d i).adjoint_sub_eq_smul_imaginary_unit (real_place_factor p C z s) = real_place_factor p C (fun v => (d i).adjoint_sub_eq_smul_imaginary_unit (z v)) s) :
    (U.siegel_value_le_of_polynomial_map d).adjoint_sub_eq_smul_imaginary_unit (real_place_factor p C z s) = real_place_factor p C (fun v => (U.siegel_value_le_of_polynomial_map d).adjoint_sub_eq_smul_imaginary_unit (z v)) s := by
  have hm (i) : (P i).paired_integrals_eq_diagonal ≤ M.paired_integrals_eq_diagonal := by
    unfold Fin_101.paired_integrals_eq_diagonal; rw [← (d i).top_valuation_decomposition, (d i).rank_transport_eq]
  rw [U.induced_map_apply, Fin_101.UltraproductQuotient.uniform_bound_of_projective_generators, (U.submodule_ultraproduct_quotient Unit).filter_value_congr h]; simp only [real_place_factor, U.induced_map_apply]
  exact (finite_modification_preserves_generators p _ _ U hm _ fun v _ => Fin_101.UltraproductQuotient.ultrafilter_family_apply d _).symm

end Ari_102.PrimeLocalAnalysis.FiniteMeasureFamily
