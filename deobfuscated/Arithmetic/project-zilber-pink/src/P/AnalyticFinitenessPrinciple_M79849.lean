module

public import P.AnalyticMatrixBoundTransfer_M01925
import Mathlib.Analysis.Analytic.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Topology

public section

namespace w_arith.AbelianHeights_1

open MeasureTheory Filter

private lemma volume_zero_set_eq_zero {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ Set.univ) {x₀ : ℂ}
    (hx₀ : φ x₀ ≠ 0) : volume {x | φ x = 0} = 0 := by
  have h : φ ⁻¹' {0}ᶜ ∈ ae (volume.restrict Set.univ) :=
    ae_restrict_le_codiscreteWithin MeasurableSet.univ (hφ.preimage_zero_mem_codiscrete hx₀)
  rw [Measure.restrict_univ, mem_ae_iff] at h
  convert h using 2
  ext x
  simp

private lemma analytic_at_fin_cons {n : ℕ} (p : ℂ × (Fin n → ℂ)) :
    AnalyticAt ℂ (fun q : ℂ × (Fin n → ℂ) => (Fin.cons q.1 q.2 : Fin (n + 1) → ℂ)) p := by
  rw [analyticAt_pi_iff]
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · simpa using analyticAt_fst
  · simp only [Fin.cons_succ]
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) k).analyticAt
      p.2).comp analyticAt_snd

private lemma volume_zero_set_eq_zero_of_analytic_on_nhd : ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ), AnalyticOnNhd ℂ f Set.univ →
    (∃ z, f z ≠ 0) → volume {z | f z = 0} = 0
  | 0, f, _, ⟨z, hz⟩ => by
    have h : {z | f z = 0} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rwa [Subsingleton.elim y z]
    rw [h, measure_empty]
  | n + 1, f, hf, ⟨z, hz⟩ => by
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 with h_arg_13085
    have he : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ => ℂ) 0
    set F : ℂ × (Fin n → ℂ) → ℂ := fun p => f (Fin.cons p.1 p.2) with h_arg_6082
    have hFa : ∀ p, AnalyticAt ℂ F p := fun p => (hf _ trivial).comp (analytic_at_fin_cons p)
    have hsymm : ∀ p, e.symm p = Fin.cons p.1 p.2 := by
      intro p
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']
    have h_loc_4613 : {z | f z = 0} = e ⁻¹' {p | F p = 0} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, F, ← hsymm, e.symm_apply_apply]
    have hFc : Continuous F := continuous_iff_continuousAt.2 fun p => (hFa p).continuousAt
    have hmeas : MeasurableSet {p | F p = 0} := (isClosed_eq hFc continuous_const).measurableSet
    rw [h_loc_4613, he.measure_preimage hmeas.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.measure_prod_null hmeas]
    obtain ⟨x₀, w₀, rfl⟩ : ∃ x₀ w₀, z = Fin.cons x₀ w₀ :=
      ⟨z 0, Fin.tail z, (Fin.cons_self_tail z).symm⟩
    have h1 : volume {x | F (x, w₀) = 0} = 0 :=
      volume_zero_set_eq_zero (φ := fun x => F (x, w₀))
        (fun x _ => (hFa (x, w₀)).comp (f := fun y : ℂ => (y, w₀))
          (analyticAt_id.prod analyticAt_const)) (x₀ := x₀) hz
    have h2 : ∀ᵐ x : ℂ, F (x, w₀) ≠ 0 := ae_iff.2 (by simpa using h1)
    filter_upwards [h2] with x hx
    exact volume_zero_set_eq_zero_of_analytic_on_nhd n (fun w => F (x, w))
      (fun w _ => (hFa (x, w)).comp (analyticAt_const.prod analyticAt_id)) ⟨w₀, hx⟩

theorem analytic_finiteness_principle : analytic_number_field_condition_2 :=
  fun g f hf eva_108 => volume_zero_set_eq_zero_of_analytic_on_nhd g f hf eva_108

end w_arith.AbelianHeights_1
