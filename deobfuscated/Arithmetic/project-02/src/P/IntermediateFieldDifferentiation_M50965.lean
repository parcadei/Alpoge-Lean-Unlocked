import P.FinrankAdjoinLeCardOfGaloisLabels_M27274
import P.ExistsBoundedSeparatingInteger_M35704
import P.FiberSumEqBranchSum_M36755
import P.EventuallyExistsPairOverSameValue_M52306

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

theorem intermediate_field_differentiation : differential_extension_of_arithmetic_product := by
  intro hL hP hE hF hD hG B γ k d φ f u D β hB hk hφ hf he hN hdis
  obtain ⟨b, hb⟩ := (hF B γ k φ f hB hk hφ hf).1
  obtain ⟨Δ, x, H⟩ := exists_dual_tangent_polynomial hL hF hG hB hk hφ hf he hN hb
  obtain ⟨c, hc, hg⟩ := (hD B γ k φ f hB hk hφ hf).2.2.1 D b hdis hb
  refine and_assoc.1 ⟨?_, fun p hp p' hp' eva_108 h ε hε => H.toAnalyticGroupCoordinatesAtOne.eventually_exists_pair_over_same_value hp hp' eva_108 h hε⟩
  by_cases hβ : (u.F β).Separable
  · have hn := H.toAnalyticGroupCoordinatesAtOne.homogeneous_system_ncard hβ
    have hD0 : ¬ D.IsRoot β := fun h0 => hb.relation_pairing_ne_zero hk hn (by rw [hg β hn, h0.eq_zero, mul_zero])
    rw [hn, rootMultiplicity_eq_zero hD0, zero_add]
    exact ⟨H.analytic_order_of_separable hL hE hβ, rfl⟩
  · obtain ⟨ι, _, e, σ, r, hloc, h_loc_19016⟩ := H.exists_branch_with_analytic_order hL hE hβ
    rw [hloc.homogeneous_system_ncard H hL.germ_control_of_bounded_norm]
    exact ⟨h_loc_19016, hloc.root_multiplicity_and_fiber_card H hL.germ_control_of_bounded_norm hP.differential_matrix_condition_2 hc hg⟩

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
