module

public import P.NormKroneckerEqMul_M25147

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.ExtendedMeasureBounds
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [CompleteValuedLattice L]

theorem square_integrable_of_level_cells (C : Fin_102 Ω L) {g : Ω → ℝ} (hg : Measurable g) {x : Mri_100 L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a) : MemLp g 2 C.ν := by
  have law : x.exists_computable_theta_level = C.ν.map g := Mri_100.mee_100 x fun a => by
    rw [map_measureReal_apply hg measurableSet_Ici, ← h]
    exact (C.val_cell _ (hg measurableSet_Ici)).symm
  exact (law ▸ Mri_100.mem_lp_two_id x : MemLp (fun a : ℝ => a) 2 (C.ν.map g)).comp_of_map hg.aemeasurable

theorem exists_lp_representative_with_opposite_values (C : Fin_102 Ω L) {g : Ω → ℝ} (hg : Measurable g) {x x' : Mri_100 L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a ∧ C.cell {ω | a ≤ -g ω} = x'.step a) :
    ∃ f : Lp ℝ 2 C.ν, f =ᵐ[C.ν] g ∧ C.norm_kronecker_eq_mul f = x ∧ C.norm_kronecker_eq_mul (-f) = x' := by
  have mem := square_integrable_of_level_cells C hg fun a => (h a).1
  refine ⟨mem.toLp g, mem.coeFn_toLp, Mri_100.ext (funext fun a => ?_), Mri_100.ext (funext fun a => ?_)⟩
  · exact (C.coordinate_relation_bound _ hg mem.coeFn_toLp a).trans (h a).1
  · exact (C.coordinate_relation_bound _ hg.neg ((Lp.coeFn_neg _).trans mem.coeFn_toLp.neg) a).trans (h a).2

end Ari_102.ExtendedMeasureBounds
