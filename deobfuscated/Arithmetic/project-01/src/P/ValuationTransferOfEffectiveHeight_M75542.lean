import P.InseparableResidueComparison_M45289
import P.ExistsAdjoinCoeffsOfValuationCover_M19837

set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties_1.E
open PolynomialValuation_3
theorem valuation_transfer_of_effective_height : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → field_valuation_estimate := by
  intro _ _ s N c d e K L _ _ φ F mu
  refine ⟨fun Z ⟨h1, z, m, h2, h3, h4⟩ => ⟨fun α => ⟨_, h1 α, (coeff_map φ F α).symm⟩, fun t => φ ∘ z t, fun u t => φ (m u t),
    fun t => ⟨fun q => ⟨_, (h2 t).1 q, rfl⟩, fun u => ⟨_, (h2 t).2 u, rfl⟩⟩, weighted_evaluation_sum_delta.2 fun u r => (map_weighted_eval_sum_iff φ u r).2 (congrArg φ (weighted_evaluation_sum_delta.1 h3 u r)), fun l => ?_⟩,
    fun O Z sub ⟨h1, z, m, h2, h3, h4⟩ => ?_⟩
  · obtain ⟨q, a, b⟩ := h4 l
    exact ⟨fun j => map φ (q j), fun j => ⟨(Finset.sup_mono (support_map_subset φ (q j))).trans (a j).1, fun α => ⟨_, (a j).2 α, (coeff_map φ _ α).symm⟩⟩,
      (variable_pow_eq_sum_iff_map φ l e q).2 (congrArg (map φ) b)⟩
  let ψ : O →+* L := φ.comp O.subtype
  have inj : Function.Injective ψ := φ.injective.comp O.subtype_injective
  have exists_subst_hom_preserving_constant : Z ⊆ Set.range ψ := fun x a => (sub a).elim fun y b => ⟨⟨y, b.1⟩, b.2⟩
  obtain ⟨F₀, e0⟩ := uniform_points_of_dehomogenization_2 ψ fun α => exists_subst_hom_preserving_constant (h1 α)
  have e1 : map O.subtype F₀ = F := map_injective φ φ.injective ((map_map _ _ _).trans e0)
  choose z₀ specialize_integer_variables using fun t q => exists_subst_hom_preserving_constant ((h2 t).1 q)
  choose m₀ em using fun u t => exists_subst_hom_preserving_constant ((h2 t).2 u)
  obtain rfl : (fun t => ψ ∘ z₀ t) = z := funext₂ specialize_integer_variables
  obtain rfl : (fun u t => ψ (m₀ u t)) = m := funext₂ em
  rw [← e0] at h3 h4
  refine ⟨F₀, e1, finrank_add_one_of_cyclic_ker (z := z₀) (e := e) (fun α a => mu (e1 ▸ (support_map_of_injective F₀ O.subtype_injective).ge a)) fun l => ?_,
    exists_adjoin_coeffs_of_valuation_cover (z := z₀) (m := m₀) fun u r => inj ((map_weighted_eval_sum_iff ψ u r).1 (weighted_evaluation_sum_delta.1 h3 u r))⟩
  obtain ⟨q, a, b⟩ := h4 l
  choose q₀ eq using fun j => uniform_points_of_dehomogenization_2 ψ fun α => exists_subst_hom_preserving_constant ((a j).2 α)
  obtain rfl : (fun j => map ψ (q₀ j)) = q := funext eq
  exact ⟨q₀, map_injective ψ inj ((variable_pow_eq_sum_iff_map ψ l e q₀).1 b)⟩
end ProjectiveVarieties_1.E
