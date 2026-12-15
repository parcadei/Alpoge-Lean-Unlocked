import P.GradedOperatorExpansion_M36065
import P.ExistsFiniteFiberOffExceptionalSet_M85140

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem real_valuation_condition_1 : split_place_condition := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM S' M' hM' π hπ
  have hV := hM.toCompatibleValuationReductions
  have hW := hM'.toCompatibleValuationReductions
  have A : ∀ i, ∃ φ : S.K i ≃ₐ[L] S'.K (π i), ∀ f, M.v i f ≤ 1 → M'.red (π i) f = φ (M.red i f) := by
    intro i
    choose g g1 g2 using hV.exists_at_valuation i
    have le : ∀ {f}, M.v i f ≤ 1 → M'.v (π i) f ≤ 1 := fun h => hπ i ▸ h
    have wd : ∀ f, M.v i f ≤ 1 → M'.red (π i) (g (M.red i f)) = M'.red (π i) f := fun f hf =>
      (hW.witt_reduction_eq_iff (le (g1 _)) (le hf)).mpr (hπ i ▸ (hV.witt_reduction_eq_iff (g1 _) hf).mp (g2 _))
    have algebraic_relation_of_cofinite_specializations : ∀ c, M'.red (π i) (g (algebraMap L _ c)) = algebraMap L _ c := fun c => by
      rw [← hV.map_algebra_map_eq_algebra_map_residue, wd _ ((hV.ext i _).le.trans (b.valuation_algebra_map_le_one c)), hW.map_algebra_map_eq_algebra_map_residue]
    let ψ : S.K i →ₐ[L] S'.K (π i) :=
      { toFun := fun y => M'.red (π i) (g y)
        map_one' := by simpa using algebraic_relation_of_cofinite_specializations 1
        map_zero' := by simpa using algebraic_relation_of_cofinite_specializations 0
        map_mul' := fun y y' => by
          rw [← hW.reduce_prime_pow_mul _ _ _ (le (g1 y)) (le (g1 y')), ← wd _ (hV.valuation_mul_le_one_1 (g1 y) (g1 y')),
            hV.reduce_prime_pow_mul _ _ _ (g1 y) (g1 y'), g2, g2]
        map_add' := fun y y' => by
          rw [← hW.residue_reduction_add _ _ _ (le (g1 y)) (le (g1 y')), ← wd _ (hV.valuation_add_le_one_1 (g1 y) (g1 y')),
            hV.residue_reduction_add _ _ _ (g1 y) (g1 y'), g2, g2]
        commutes' := algebraic_relation_of_cofinite_specializations }
    refine ⟨.ofBijective ψ ⟨ψ.toRingHom.injective, fun y => ?_⟩, fun f hf => (wd f hf).symm⟩
    obtain ⟨f, hf, rfl⟩ := hW.exists_at_valuation _ y
    exact ⟨M.red i f, wd f (hπ i ▸ hf)⟩
  choose φ hφ using A
  refine ⟨⟨π, φ⟩, rfl, hφ, .ofBijective _ ((K.skel L S).2.2.2.2.2.2 S' ⟨π, φ⟩).1, rfl,
    fun β => ⟨hπ β.1, fun f hf => ?_⟩⟩
  have := G.has_100.intermediate_algebra_condition _ _ _ ⟨(φ β.1).toRingEquiv, .refl L, (φ β.1).commutes⟩ β.2 (M.red β.1 f)
  exact ⟨(congrArg _ (hφ β.1 f hf)).trans this.1, (congrArg _ (hφ β.1 f hf)).trans this.2⟩

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
