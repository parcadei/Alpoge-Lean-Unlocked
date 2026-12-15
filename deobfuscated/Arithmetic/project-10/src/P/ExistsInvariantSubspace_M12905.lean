module

public import P.AdjointRelationOfTraceSqEq_M13756
import P.SumOverProjectiveRepresentatives_M63016

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} {Γ : Type} [Group Γ]

theorem exists_invariant_subspace_1 (a : AdmissibleSubobjectAction Γ M) (V : M.F) (h : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit g V = V) :
    ∃ (N : Fin_101.{0} (padic_matrix_set_transform p)) (d : Fin_101.MeasurePreservingSubmoduleMap M N) (V' : N.F) (b : AdmissibleSubobjectAction Γ N), Fin_101.CompatibleMeasureSubspaces d V V' ∧
      (∀ g, b.adjoint_sub_eq_smul_imaginary_unit g V' = V') ∧
      (∀ g (ι : Type) [Fintype ι] (S : M.Sub ι), (b.hom g).app ι (d.transfer_invariant_valuation_predicate ι S) = d.transfer_invariant_valuation_predicate ι ((a.hom g).app ι S)) ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        matrix_family_bilinear_form V (real_place_factor p C z s) ≤ ∑ v ∈ C, matrix_family_bilinear_form V (z v) → d.adjoint_sub_eq_smul_imaginary_unit (real_place_factor p C z s) = real_place_factor p C (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) s := by
  obtain ⟨D, 𝒰, N, U, V', b, hD, -, transfer_invariant_valuation_predicate, modular_action_equivariance, fix, -⟩ := M.ultraproduct_valuation_transfer V (FiniteMeasureFamily.toF a) h
  exact ⟨N, _, V', FiniteMeasureFamily.variety_top_form_model b, transfer_invariant_valuation_predicate, fix, fun g ι _ S => (modular_action_equivariance g ι S).symm, fun C z s hz =>
    FiniteMeasureFamily.ultrafilter_step_classification C z s D U hD hz⟩
theorem bilinear_form_le_sum (V : M.F) :
    ∃ (N : Fin_101.{0} (padic_matrix_set_transform p)) (d : Fin_101.MeasurePreservingSubmoduleMap M N) (V' : N.F), Fin_101.CompatibleMeasureSubspaces d V V' ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        matrix_family_bilinear_form V (real_place_factor p C z s) ≤ ∑ v ∈ C, matrix_family_bilinear_form V (z v) → d.adjoint_sub_eq_smul_imaginary_unit (real_place_factor p C z s) = real_place_factor p C (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) s := by
  obtain ⟨N, d, V', -, transfer_invariant_valuation_predicate, -, -, bot⟩ := exists_invariant_subspace_1 (FiniteMeasureFamily.variety_top_form_model (Fin_101.AdmissibleSubobjectAction.triv Unit M)) V fun _ => rfl
  exact ⟨N, d, V', transfer_invariant_valuation_predicate, bot⟩

end Ari_102.PrimeLocalAnalysis
