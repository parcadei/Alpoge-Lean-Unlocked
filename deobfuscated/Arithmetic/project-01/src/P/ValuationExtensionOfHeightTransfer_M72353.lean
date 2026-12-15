import P.InseparableResidueComparison_M45289
import P.PolynomialExpressionBoundMapOfMonomial_M20332

open MvPolynomial

namespace ProjectiveVarieties_1.E
open exists_local_siegel_curve_relations

theorem valuation_extension_of_height_transfer : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → intermediate_field_valuation_extension_condition_3 := by
  intro o _ N d k J _ _ _ _ G hG c
  refine ⟨fun s e x hx => ?_, fun h => ofl_100 fun x x0 hx => jacobian_minor_criterion_1 o.exists_nonsingular_derivative_matrix hx fun e => ?_⟩
  · obtain ⟨ι, κ, h, a, b⟩ := s k (RingHom.id k) x ⟨hx.1, fun f hf =>
      (show gen G ≤ RingHom.ker (eval x) from Ideal.span_le.2 (Set.range_subset_iff.2 hx.2)) hf⟩
    have b : eval x h * eval x (row_100 G ι κ) ≠ 0 := (map_mul (eval x) h _).symm.trans_ne b
    refine ⟨ι, κ, right_ne_zero_of_mul b, fun j => ?_⟩
    obtain ⟨q, p, z⟩ := exi_109 e x (fun i => (hG (ι i)).totalDegree_le) (hG j).totalDegree_le (a j) (left_ne_zero_of_mul b)
    exact ⟨q, fun i => ⟨p i, fun _ => trivial⟩, z⟩
  · obtain ⟨ι, κ, a, b⟩ := h e x ⟨x0, hx⟩
    exact ⟨ι, κ, a, fun j => (b j).imp fun _ => And.right⟩

end ProjectiveVarieties_1.E
