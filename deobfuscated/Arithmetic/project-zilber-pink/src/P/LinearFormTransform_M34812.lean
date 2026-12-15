module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.OnePointFactorNeZero_M86677
public import P.ExistsFiniteFiberOffExceptionalSet_M49581

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102
namespace GaloisEmbeddings
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem linear_form_transform {k : ℕ} (E : h.IntegralUnimodularLifts k) {x : L} (hp : E.uniform_polynomial_criterion (x, 1)) (j : ℕ) :
    E.map_111 (j + 1) ⊓ (⊥ : h.W.M.Sub Unit).exi_108 (weighted_atlas_transform.binary_monomial_row (x, (1 : L)) (j + 1)) =
      (E.map_111 j).map (weighted_atlas_transform.linear_form_mul_matrix (1 : L) (-x) j) := by
  have hp0 : ((x, (1 : L)) : L × L) ≠ 0 := by
    intro h0
    exact one_ne_zero (congrArg Prod.snd h0)
  have exists_det_difference_representation := weighted_atlas_transform.binary_monomial_bound_of_ne_zero (M := h.W.M) hp0 j
  have residue_pair_value_1 : E.uniform_polynomial_criterion (-x, -(1 : L)) := by
    refine ⟨fun h0 => one_ne_zero (neg_eq_zero.mp (congrArg Prod.snd h0)), fun v => ?_⟩
    have := hp.2 v
    simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, mul_neg, mul_one] at this ⊢
    rw [← neg_add]
    exact neg_ne_zero.mpr this
  have h_loc_22746 := E.toData_1.pullback_degree_filtration_eq (α := (1 : L)) (β := -x) (by simpa using residue_pair_value_1) j
  rw [exists_det_difference_representation, ← h_loc_22746]
  apply Subtype.ext
  change (E.map_111 (j + 1)).1 ⊓ Submodule.map _ ⊤ =
    Submodule.map _ (Submodule.comap _ (E.map_111 (j + 1)).1)
  rw [Submodule.map_comap_eq, Submodule.map_top, inf_comm]

end GaloisEmbeddings
end com_125.Field
