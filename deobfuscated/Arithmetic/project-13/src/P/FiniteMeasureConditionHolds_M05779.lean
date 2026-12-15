import P.ResidueMeasureCondition_M94441
import P.MemBoxOfWeightGap_M66599
import P.BoundedAndZeroSmul_M44795

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RelationTerm
open Ari_102 Ari_102.number_field_zeta_condition w_arith.E

open Classical in
theorem map_integer_coordinates_eq_pi {τ : Type} [Fintype τ] {w : τ → ℝ}
    {E : characteristic_locus → ∀ β, valuation_extension_hypothesis_4.box (w β)}
    (hE : Ari_102.PrimeLocalAnalysis.siegel_uniformization_1 E) :
    IntegralFieldRealization.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => exists_threshold_for_log_bound (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := measurable_of_loc (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [valuation_extension_hypothesis_4.box_measure_singleton]
  by_cases hx : ∀ β, x β ∈ valuation_extension_hypothesis_4.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : IntegralFieldRealization.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

open Classical in
theorem finite_measure_condition_holds : residue_measure_condition_8 := by
  intro τ _ I w
  have : Nonempty (∀ β, valuation_extension_hypothesis_4.box (w β)) := ⟨fun β => ⟨0, valuation_extension_hypothesis_4.zero_mem_box_1 _⟩⟩
  obtain ⟨E, J, hd, hE, h_linIndep_45⟩ := Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting.exists_disjoint_uniformization_support (∀ β, valuation_extension_hypothesis_4.box (w β)) I
  refine ⟨fun β ω => (E ω β : ℤ), J, hd, fun β => ?_, map_integer_coordinates_eq_pi hE⟩
  intro ω ω' h
  exact congrArg (fun e => ((e β : valuation_extension_hypothesis_4.box (w β)) : ℤ)) (h_linIndep_45 h)

end w_arith.E.RelationTerm
