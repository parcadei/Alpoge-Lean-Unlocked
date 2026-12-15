import P.ReductionAndAtlasHypotheses_M18148
import P.IsIntegralOfPrimeLocalTests_M92706

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1

theorem valuation_condition_of_reduction_atlas : ReductionAndAtlasHypotheses → valuation_mem_of_independent_linear_combination := by
  intro o k E _ _ _ _ _ p τ δ hb
  have _i : CharZero k := RingHom.charZero (algebraMap k ℂ)
  obtain ⟨L, _, _, _, _, j, top, ht⟩ := UniformBounds_1.GeneratedSubfields.exists_extension_of_transcendence_basis hb.basis ℂ
  have definable_formula_forall_of_reindex := UniformBounds_1.GeneratedSubfields.theta_congruence_of_odd_level j hb.basis top ht
  obtain ⟨δ', hδ⟩ := (o.smooth_hypersurface_condition_1 ℂ L).2.1 p _ definable_formula_forall_of_reindex
  refine ⟨L, inferInstance, inferInstance, j.toRingHom, δ',
    ⟨ValuationExtension_14.fg_of_adjoin_ratios_eq_top j hb.fg top, definable_formula_forall_of_reindex.isTranscendenceBasis_iff_isAlgebraic.2 (UniformBounds_1.GeneratedSubfields.hypersurface_bound_of_jacobian j hb.basis top), hδ⟩,
    fun c => (j.commutes c).trans (IsScalarTower.algebraMap_apply k ℂ L c), fun a x => ?_, top,
    fun x hx => ValuationExtension_14.exists_invertible_matrix_of_composition j hb.fg hb.basis definable_formula_forall_of_reindex top x hx, fun O hO => ?_⟩
  · let _i : Algebra E L := j.toRingHom.toAlgebra
    have _i : IsScalarTower k E L := .of_algebraMap_eq fun c => (j.commutes c).symm
    have h := ((o.smooth_hypersurface_condition_1 k L).2.2 E).2 p τ δ hb.basis hb.dual ((δ' a).restrictScalars k) x
    have h' : δ' a (j x) = ∑ b, j (δ b x) * δ' a ((j ∘ τ) b) := h
    simp only [hδ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h'
    exact h'
  · obtain ⟨O', h1, h2, h3⟩ := ValuationExtension_14.pow_dvd_of_mem_sup_span j (UniformBounds_1.GeneratedSubfields.cocharacter_injective (F := ℂ) ValuationExtension_14.mem_bot_of_is_algebraic j hb.basis definable_formula_forall_of_reindex) O hO
    refine ⟨O', h1, SetLike.ext fun x => ⟨fun hx => ?_, h2 x⟩, h3⟩
    refine h3 1 (fun _ => 1) (fun _ => x) (linearIndependent_unique_iff.2 one_ne_zero) ?_ 0
    rw [Fin.sum_univ_one, one_smul]
    exact hx

end ProjectiveVarieties_1
