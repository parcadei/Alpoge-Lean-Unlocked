module

public import P.MapSubSumZsmul_M48901
import P.MatrixActionSmul_M23618
import P.StepPairingEqIntegral_M95519

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureDistribution
open MetricCone Had_100
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : Fin_101.{0} K}
  {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
open EquivariantVectorCovectorFamily PrimeMeasureBounds_5
theorem matrix_family_pairing_nonneg {L : Type*} [CompleteValuedLattice L] {x y : Mri_100 L} (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (h : ∀ t, 0 ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (y.step t)) x) : 0 ≤ matrix_family_bilinear_form y x := by
  rw [Mri_100.integrable_and_pairing_eq_integral]
  exact integral_nonneg fun t => by simpa [hx] using h t
theorem exists_transport_graded_expansion (Q : GradedOperatorExpansion a) (i : AdmissibleActionHom a b) :
    ∃ Q' : GradedOperatorExpansion b, ∀ v, Q'.F v = i.adjoint_sub_eq_smul_imaginary_unit (Q.F v) :=
  ⟨⟨fun v => i.adjoint_sub_eq_smul_imaginary_unit (Q.F v), fun g d hd => by rw [← i.map_action_1, Q.equivariant_on_nonzero g d hd],
    fun c d hc => congrArg i.adjoint_sub_eq_smul_imaginary_unit (Q.map_smul_of_ne_zero c d hc), (cone_map_preserves_coordinate _ _ _).trans Q.mean,
    (map_preserves_bilinear_form_1 _ _ _ _).trans Q.residue_eq, by simp only [AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, ← map_binary_sum, Q.add_independent_shear_invariant]⟩, fun _ => rfl⟩
theorem exists_reindex_coordinate_functionals {v : finite_coordinate_space p} {ψ : CommonFormallyEtaleHypersurfaceChart p} (wed_100 : indexed_coordinate_functional p 1 v = 0) (hψ : etale_chart_condition p ψ)
    (h : ψ v = 1) :
    ∃ g : residue_linear_subgroup p, g.1 (e p 0) = v ∧ chart_action_reindex g (indexed_coordinate_functional p 0) = ψ ∧ chart_action_reindex g (indexed_coordinate_functional p 1) = indexed_coordinate_functional p 1 := by
  set u := e p 1 - ψ (e p 1) • v
  have h₁ : indexed_coordinate_functional p 1 u = 1 := by
    rw [map_sub, map_smul, wed_100, _root_.smul_zero, sub_zero]
    simp [e, indexed_coordinate_functional]
  have h₀ : ψ u = 0 := by simp [u, h]
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix ![v, u] ![ψ, indexed_coordinate_functional p 1]
    (Fin.forall_fin_two.2 ⟨hψ, coordinate_functional_condition 1⟩) (by simp [Fin.forall_fin_two, h, h₀, h₁, wed_100])
  exact ⟨g, (hg 0).1, (hg 0).2, (hg 1).2⟩
theorem weighted_condition_of_pairing_ne_zero (X : EquivariantVectorCovectorFamily a) {z : M.F}
    (hz : ∀ g, chart_action_reindex g (indexed_coordinate_functional p 1) = indexed_coordinate_functional p 1 → a.adjoint_sub_eq_smul_imaginary_unit g z = z)
    (h : X.local_height_condition_on_valuation_subring 0 z) {v ψ} (wed_100 : indexed_coordinate_functional p 1 v = 0) (hψ : etale_chart_condition p ψ) (h' : ψ v ≠ 0) :
    Mri_100.weighted_witt_matrix_condition (X.F v) (X.H ψ) z := by
  obtain ⟨g, hg₀, hg₁, hg⟩ :=
    exists_reindex_coordinate_functionals wed_100 (hψ.smul (inv_ne_zero h')) (inv_mul_cancel₀ h')
  rw [← X.h_smul _ ψ (inv_ne_zero h'), ← hg₁, ← hg₀, ← X.equivariant_on_nonzero g _ (exponent_ne_zero_1 0),
    ← X.dual_equivariant g _ (coordinate_functional_condition 0), ← hz g hg]
  exact (map_weighted_matrix_condition (a.hom g) (a.eta_100 g Unit)).2 h
theorem graded_expansion_fixed_at_basis (Q : GradedOperatorExpansion a) (g : residue_linear_subgroup p) (hg : chart_action_reindex g (indexed_coordinate_functional p 1) = indexed_coordinate_functional p 1) :
    (a.comp (local_component_lifting p)).adjoint_sub_eq_smul_imaginary_unit g (Q.F (e p 1)) = Q.F (e p 1) := by
  rw [AdmissibleSubobjectAction.filtration_map_comp, Q.equivariant_on_nonzero _ _ (exponent_ne_zero_1 1), ← coordinate_functional_eq_basis, chart_coordinate_action g (coordinate_functional_condition 1), hg]

end Ari_102.PrimeLocalAnalysis.PrimeMeasureDistribution
