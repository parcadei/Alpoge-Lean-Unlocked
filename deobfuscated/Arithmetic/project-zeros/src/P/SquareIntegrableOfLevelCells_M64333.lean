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
  have e : C.ν.map g = x.exists_computable_theta_level := by
    refine (Measure.ext_of_Ici _ _ fun a => ?_)
    rw [Measure.map_apply hg measurableSet_Ici]
    have h1 := C.val_cell {ω | a ≤ g ω} (measurableSet_le measurable_const hg)
    rw [h a, ← Mri_100.measure_ici_eq_step] at h1
    have h2 : g ⁻¹' Set.Ici a = {ω | a ≤ g ω} := rfl
    rw [h2]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1.symm
  have hm := Mri_100.mem_lp_two_id x
  rw [← e] at hm
  exact (memLp_map_measure_iff (g := fun a : ℝ => a) aestronglyMeasurable_id hg.aemeasurable).1 hm

theorem exists_lp_representative_with_opposite_values (C : Fin_102 Ω L) {g : Ω → ℝ} (hg : Measurable g) {x x' : Mri_100 L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a ∧ C.cell {ω | a ≤ -g ω} = x'.step a) :
    ∃ f : Lp ℝ 2 C.ν, f =ᵐ[C.ν] g ∧ C.norm_kronecker_eq_mul f = x ∧ C.norm_kronecker_eq_mul (-f) = x' := by
  have hL := square_integrable_of_level_cells C hg fun a => (h a).1
  refine ⟨hL.toLp g, hL.coeFn_toLp, ?_, ?_⟩
  · exact Mri_100.ext (funext fun a => (C.coordinate_relation_bound _ hg hL.coeFn_toLp a).trans (h a).1)
  · have hn : (-hL.toLp g : Lp ℝ 2 C.ν) =ᵐ[C.ν] fun ω => -g ω :=
      (Lp.coeFn_neg _).trans (hL.coeFn_toLp.mono fun ω hω => by simp [hω])
    exact Mri_100.ext (funext fun a => (C.coordinate_relation_bound _ hg.neg hn a).trans (h a).2)

end Ari_102.ExtendedMeasureBounds
