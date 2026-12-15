module
public import P.FixedSubspaceFamily_M16644

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace GaloisSubgroups
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def BoundedDescendingFiltration {M : Type*} [CompleteValuedLattice M] (x : Mri_100 M) (A : ℝ) : Prop :=
  (∀ a ≤ 0, x.step a = ⊤) ∧ ∀ a, A < a → x.step a = ⊥

theorem bounded_descending_filtration_zero {M : Type*} [CompleteValuedLattice M] : BoundedDescendingFiltration (0 : Mri_100 M) 0 := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [Mri_100.zero_step, if_pos ha]
  · rw [Mri_100.zero_step, if_neg (not_le.mpr ha)]

theorem filtration_smul_residual {M : Type*} [CompleteValuedLattice M] (c : ℝ≥0) (T : M) :
    BoundedDescendingFiltration (c • Mri_100.algebraic_independent_of_adjoin_eq_top T) (c : ℝ) := by
  by_cases hc : c = 0
  · subst hc
    rw [MetricCone.nnreal_zero_smul]
    simpa using (bounded_descending_filtration_zero : BoundedDescendingFiltration (0 : Mri_100 M) 0)
  · have hpos : (0 : ℝ) < c := lt_of_le_of_ne c.2 (fun h => hc (NNReal.coe_eq_zero.mp h.symm))
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [Mri_100.smul_step_bounds hc]
      exact Mri_100.step_eq_top_of_nonpos T (div_nonpos_of_nonpos_of_nonneg ha hpos.le)
    · rw [Mri_100.smul_step_bounds hc]
      exact Mri_100.step_eq_bot_of_one_lt T ((one_lt_div hpos).mpr ha)

theorem bounded_filtration_add {M : Type*} [CompleteValuedLattice M] {x y : Mri_100 M} {A B : ℝ} (hx : BoundedDescendingFiltration x A)
    (hy : BoundedDescendingFiltration y B) : BoundedDescendingFiltration (x ⊞₂ y) (A + B) := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · rw [Mri_100.sum_step_eq_finset_sup]
    refine le_antisymm le_top (le_iInf₂ fun c' hc' => ?_)
    have combined_constant_le : c' < c := hc'
    refine le_trans ?_ (le_iSup (fun a => x.step a ⊓ y.step (c' - a)) (c' / 2))
    rw [hx.1 _ (by linarith), hy.1 _ (by linarith), inf_top_eq]
  · rw [Mri_100.sum_step_eq_finset_sup]
    refine le_antisymm ?_ bot_le
    have hm : (A + B + c) / 2 ∈ Set.Iio c := by
      show (A + B + c) / 2 < c
      linarith
    refine le_trans (iInf₂_le ((A + B + c) / 2) hm) (iSup_le fun a => ?_)
    by_cases ha : A < a
    · rw [hx.2 a ha, bot_inf_eq]
    · rw [hy.2 _ (by linarith), inf_bot_eq]

theorem bounded_filtration_fold {M : Type*} [CompleteValuedLattice M] {ι : Type} (u : ι → Mri_100 M) (r : ι → ℝ)
    (hu : ∀ j, BoundedDescendingFiltration (u j) (r j)) (l : List ι) :
    BoundedDescendingFiltration ((l.map u).foldr (· ⊞₂ ·) 0) (l.map r).sum := by
  induction l with
  | nil => simpa using (bounded_descending_filtration_zero : BoundedDescendingFiltration (0 : Mri_100 M) 0)
  | cons j l ih =>
    simpa only [List.map_cons, List.foldr_cons, List.sum_cons] using bounded_filtration_add (hu j) ih

theorem bounded_filtration_weighted_sum {k : ℕ} (T : Fin k → h.W.M.Sub Unit) (c : Fin k → ℝ≥0) :
    (∀ a ≤ 0, (prime_power_fiber_scaling_finset_sum Finset.univ fun j => c j • Mri_100.algebraic_independent_of_adjoin_eq_top (T j)).step a = ⊤) ∧
      ∀ a, ∑ j, (c j : ℝ) < a → (prime_power_fiber_scaling_finset_sum Finset.univ fun j => c j • Mri_100.algebraic_independent_of_adjoin_eq_top (T j)).step a = ⊥ := by
  have key := bounded_filtration_fold (fun j => c j • Mri_100.algebraic_independent_of_adjoin_eq_top (T j)) (fun j => (c j : ℝ))
    (fun j => filtration_smul_residual (c j) (T j)) (Finset.univ : Finset (Fin k)).toList
  rw [Finset.sum_map_toList] at key
  exact key

end GaloisSubgroups

end com_125.Field
