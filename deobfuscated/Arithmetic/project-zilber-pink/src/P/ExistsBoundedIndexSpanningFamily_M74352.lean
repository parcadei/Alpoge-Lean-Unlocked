module
public import P.ArithmeticFunctionFamily_M65123
import P.ExistsDerivationOverAlgebraicExtension_M42796
import P.DependsOnSinglePrimeIndex_M11481
import P.ExistsUniformTraceBound_M17797

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone com_125.Field

namespace LocalVolume_4

theorem factorial_exp_bound_ne {a b l l' : ℕ} (h : l ≠ l') : sum_sq_norm_inner_matrix_mul_vec_eq a l ≠ sum_sq_norm_inner_matrix_mul_vec_eq b l' := by
  intro e
  have := congrArg Prod.snd e
  simp [sum_sq_norm_inner_matrix_mul_vec_eq] at this
  exact h this

def exi_200 (Y M : ℕ) : characteristic_locus → ZMod Y × ZMod M × ZMod M := exi_114 (exists_geometric_bound_of_generators Y 0) (exi_114 (exists_geometric_bound_of_generators M 1) (exists_geometric_bound_of_generators M 2))

theorem loc_bounded_spanning_family (Y M : ℕ) : Loc (exi_200 Y M) :=
  Loc.exi_114 ⟨_, ResidueSums.depends_on_single_prime_index Y 0⟩ (Loc.exi_114 ⟨_, ResidueSums.depends_on_single_prime_index M 1⟩ ⟨_, ResidueSums.depends_on_single_prime_index M 2⟩)

theorem two_le_integral_size_bound {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L) {Y N' : ℕ}
    (hY : 2 ≤ Y) (hN : 2 ≤ N') : 2 ≤ w.integral_size_bound Y N' := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card w.D = k + 1 := ⟨Fintype.card w.D - 1, by have := w.basis_card_pos; omega⟩
  unfold FlatUltrafilterModel.integral_size_bound
  rw [hk, pow_succ, mul_comm ((Y * N') ^ k) (Y * N'), mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < Y)]
  have : 1 ≤ (Y * N') ^ k := Nat.one_le_pow _ _ (by positivity)
  nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ : ℝ}

theorem auxiliary_observable_relation (T : w.PrimeIndexedIdealData ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    observable_relation (T.U β N') (exi_200 Y (w.integral_size_bound Y N')) := by
  intro o o' h
  have h0 : exists_geometric_bound_of_generators Y 0 o = exists_geometric_bound_of_generators Y 0 o' := congrArg Prod.fst h
  have h1 : exists_geometric_bound_of_generators (w.integral_size_bound Y N') 1 o = exists_geometric_bound_of_generators (w.integral_size_bound Y N') 1 o' := congrArg (fun x => x.2.1) h
  simp only [FlatUltrafilterModel.PrimeIndexedIdealData.U, FlatUltrafilterModel.PrimeIndexedIdealData.galois_coordinate_lift, FlatUltrafilterModel.conjugate_integer_family, h0, h1]

theorem auxiliary_observable_of_spanning_family (T : w.PrimeIndexedIdealData ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    observable_relation (T.U' β N') (exi_200 Y (w.integral_size_bound Y N')) := by
  intro o o' h
  have h0 : exists_geometric_bound_of_generators Y 0 o = exists_geometric_bound_of_generators Y 0 o' := congrArg Prod.fst h
  have h2 : exists_geometric_bound_of_generators (w.integral_size_bound Y N') 2 o = exists_geometric_bound_of_generators (w.integral_size_bound Y N') 2 o' := congrArg (fun x => x.2.2) h
  simp only [FlatUltrafilterModel.PrimeIndexedIdealData.U', FlatUltrafilterModel.PrimeIndexedIdealData.galois_residue_coordinates, FlatUltrafilterModel.conjugate_integer_family, h0, h2]

theorem arithmetic_family_observable (T : w.PrimeIndexedIdealData ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) :
    observable_relation (T.Ari_100 β N' l) (exi_200 Y (w.integral_size_bound Y N')) := by
  intro o o' h
  have hU := auxiliary_observable_relation T β N' o o' h
  have hU' := auxiliary_observable_of_spanning_family T β N' o o' h
  have h_loc_2056 : T.upper_half_plane_quadruple β N' o = T.upper_half_plane_quadruple β N' o' := by
    unfold FlatUltrafilterModel.PrimeIndexedIdealData.upper_half_plane_quadruple
    rw [hU, hU']
  simp only [FlatUltrafilterModel.PrimeIndexedIdealData.Ari_100, FlatUltrafilterModel.PrimeIndexedIdealData.galois_integral_coordinate, hU, hU', h_loc_2056]

end LocalVolume_4

end com_125.Field.Quantitative_1
