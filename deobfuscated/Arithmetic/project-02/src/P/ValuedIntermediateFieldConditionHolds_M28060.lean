import P.PolynomialParameterBoundOfPowLe_M82316

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem period_pair_mul_constant {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}
    {ν : V → ℝ≥0} {W : Submodule Ω V} (h : PeriodPairCorrespondence b ν W) {c : Ω} (hc : c ≠ 0) :
    PeriodPairCorrespondence b (fun q => ν q * b c) W := by
  obtain ⟨r, e, hs, he⟩ := h
  refine ⟨r, fun j => c⁻¹ • e j, ?_, ?_⟩
  · rw [Set.range_smul, Submodule.span_smul_eq_of_isUnit _ _ (isUnit_iff_ne_zero.2 (inv_ne_zero hc)), hs]
  · intro a
    have hsum : ∑ i, a i • c⁻¹ • e i = ∑ i, (a i * c⁻¹) • e i :=
      Finset.sum_congr rfl fun i _ => smul_smul _ _ _
    show ν (∑ i, a i • c⁻¹ • e i) * b c = _
    rw [hsum, he, NNReal.finset_sup_mul]
    congr 1
    funext i
    rw [map_mul, mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, mul_one]

theorem period_pair_finset_product {Ω V ι : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}
    (hN : ValuedSubspaceAxioms Ω V V b) {W : Submodule Ω V} {T : Finset ι} (hT : T.Nonempty) (ν : ι → V → ℝ≥0)
    (h : ∀ i ∈ T, PeriodPairCorrespondence b (ν i) W) : PeriodPairCorrespondence b (fun q => T.sup fun i => ν i q) W := by
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a => exact (h a (Finset.mem_singleton_self a)).congr fun q _ => by simp
  | cons a s ha hs ih =>
    have hs' := hN.inter (ν a) (fun q => s.sup fun i => ν i q) W (h a (Finset.mem_cons_self a s))
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi))
    exact hs'.congr fun q _ => by rw [Finset.sup_cons]; rfl

theorem valued_intermediate_field_condition_holds : valued_intermediate_field_condition_13 := by
  intro hA h_loc_12504 h_loc_9872 L Ω F _ _ _ _ _ _ b S V hb hV s W hs hW
  have exists_map_of_projective_relations : V.NormalLevelSubgroup b := h_loc_9872 L Ω F b S V hb hV
  let T := Finset.univ.filter fun i => s i ≠ 0
  have hT : T.Nonempty := by
    by_contra h
    apply hs
    funext i
    by_contra hi
    exact h ⟨i, by simpa [T] using hi⟩
  have hi : ∀ i ∈ T, PeriodPairCorrespondence b (fun q => V.v i (q * s i)) W := by
    intro i h_mem_2404
    have hsi : s i ≠ 0 := (Finset.mem_filter.1 h_mem_2404).2
    obtain ⟨c, hc⟩ := (exists_map_of_projective_relations.valuation_condition_9 i).2 (s i)
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact hsi ((Valuation.zero_iff _).1 hc)
    have h1 : PeriodPairCorrespondence b (V.v i) W := h_loc_12504 L Ω F b hb (V.v i) (V.z i) (exists_map_of_projective_relations.integral_valuation_presentation i) W hW
    exact (period_pair_mul_constant h1 hc0).congr fun q _ => by simp only [map_mul, hc]
  refine (period_pair_finset_product (hA.norm Ω F F b) hT _ hi).congr fun q _ => ?_
  apply le_antisymm
  · exact Finset.sup_mono (Finset.filter_subset _ _)
  · refine Finset.sup_le fun i _ => ?_
    by_cases h : s i = 0
    · simp [h]
    · exact Finset.le_sup (f := fun i => V.v i (q * s i)) (by simp [T, h])

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
