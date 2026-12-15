module
public import P.ExistsChartForParameterFiber_M91011

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_bound_6
open AbcStatement_1

theorem chart_element_mem_valuation_ring (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O) {a : P.K}
    (ha : a ∈ P.exists_chart_for_parameter_fiber b) : a ∈ O := by
  rw [Pair.exists_chart_for_parameter_fiber] at ha
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact hx i
  | algebraMap r => simpa using hQ r
  | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂

theorem exists_center_of_proper_1 (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O) :
    ∃ q : PrimeSpectrum (P.exists_chart_for_parameter_fiber b), ∀ s : P.exists_chart_for_parameter_fiber b, s ∉ q.asIdeal →
      O.valuation (s : P.K) = 1 := by
  let f : P.exists_chart_for_parameter_fiber b →+* O :=
    { toFun := fun s => ⟨s, chart_element_mem_valuation_ring P O b hQ hx s.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨⟨(IsLocalRing.maximalIdeal O).comap f, inferInstance⟩, fun s hs => ?_⟩
  have hu : IsUnit (f s) := IsLocalRing.notMem_maximalIdeal.mp hs
  exact (O.valuation_eq_one_iff (f s)).mp hu

end w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_bound_6
