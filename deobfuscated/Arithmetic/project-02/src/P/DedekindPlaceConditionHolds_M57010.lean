import P.CoreHypotheses_M83913
import P.CoeffEqZeroOfDistinctOrders_M25320
import P.ExistsLaurentSpanningFamily_M86494

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization

open w_arith.PolynomialLinearAlgebra_1.Genus_1

theorem dedekind_place_condition_holds_1 : dedekind_place_condition_1 := by
  intro hS O K _ _ _ _ _ _ g C hg hC hy hf
  obtain ⟨h_loc_11950, weight_difference_bound⟩ := ValuedBasis_1.bounded_filtration_of_normalized_gap_basis hS C hg hC hy hf
  obtain ⟨Cb, h_loc_3918, h_loc_16255, h_arg_743⟩ :=
    (hS.polynomial_linear_independence (ResidueField O) g (NaturalValuation.valuation_reduction_in_tower C.ring)).1 h_loc_11950 weight_difference_bound
  obtain ⟨C', hC', -, h_loc_16034, hlift⟩ := ValuationLinearIndependence_1.residue_gap_basis_comparison hS C hg hC hy Cb h_loc_3918 h_loc_16255 h_arg_743
  choose y hlo_123 hyk using hlift
  have h_loc_16179 : ∀ j w, C'.c j w ∈ (algebraMap O K).range := fun j w =>
    ⟨(y j).coeff (w - j), by rw [FixedPairDecomposition.c, ← hlo_123]; rfl⟩
  obtain ⟨D, hD, h_arg_14212, -, -⟩ :=
    (hS.core_identity_2 K g C' hC').2.2.2.2.2.2 O (algebraMap O K) (IsFractionRing.injective O K) h_loc_16179
  refine ⟨D, hD, by rw [h_arg_14212]; exact h_loc_16034, ?_⟩
  have hDf : ∀ j, D.f j = y j := by
    intro j
    ext n
    apply IsFractionRing.injective O K
    have := congrArg (fun E : FixedPairDecomposition K g => (E.f j).coeff n) h_arg_14212
    simp only [FixedPairDecomposition.map] at this
    rw [← hlo_123 j] at this
    simpa using this
  intro j w hw
  have := h_loc_16255 j w hw
  simp only [FixedPairDecomposition.c, FixedPairDecomposition.map] at this ⊢
  rw [hDf j, hyk j]
  exact this

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
