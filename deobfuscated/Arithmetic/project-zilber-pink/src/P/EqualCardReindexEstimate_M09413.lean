module
public import P.SubmoduleValueEqLimit_M62837
public import P.GeneratedSubspacesHeightComparison_M93467
public import P.ExistsMarkedCurveFamily_M13905

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis
namespace NumberFieldVolumes_2
open ArithmeticMeasures
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {k : ℕ}

theorem equal_card_reindex_estimate {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (hc : Fintype.card κ = Fintype.card κ') (ConvexEquivariantParametrization : Matrix κ' κ (𝓞 L))
    (hinj : Function.Injective (derivation_frame_base_change h.ω ConvexEquivariantParametrization).mulVec) {U : h.W.M.Sub Unit} (hU : h.W.GeneratedSublattice U) :
    h.finite_model_statistic ((int_102.Sub.pow κ U).map (toF ConvexEquivariantParametrization)) = h.finite_model_statistic (int_102.Sub.pow κ U) := by
  classical
  have hO : Function.Injective ConvexEquivariantParametrization.mulVec := by
    have key : ∀ (x : κ × h.D → ℤ) (p : κ' × h.D),
        (derivation_frame_base_change h.ω ConvexEquivariantParametrization).mulVec x p = h.ω.repr (ConvexEquivariantParametrization.mulVec (fun i => ∑ c, x (i, c) • h.ω c) p.1) p.2 := by
      intro x p
      simp only [Matrix.mulVec, dotProduct, derivation_frame_base_change, Fintype.sum_prod_type]
      rw [map_sum, Finsupp.finset_sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, map_sum, Finsupp.finset_sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    have hsum : ∀ y : κ → 𝓞 L, (fun i => ∑ c, (fun q : κ × h.D => h.ω.repr (y q.1) q.2) (i, c) • h.ω c) = y := by
      intro y
      funext i
      exact h.ω.sum_repr (y i)
    intro y z hyz
    have wed_100 : (derivation_frame_base_change h.ω ConvexEquivariantParametrization).mulVec (fun q : κ × h.D => h.ω.repr (y q.1) q.2) =
        (derivation_frame_base_change h.ω ConvexEquivariantParametrization).mulVec (fun q : κ × h.D => h.ω.repr (z q.1) q.2) := by
      funext p
      rw [key, key, hsum, hsum, hyz]
    have hv' := hinj wed_100
    funext i
    refine h.ω.repr.injective (Finsupp.ext fun c => ?_)
    exact congrFun hv' (i, c)
  let e : κ ≃ κ' := Fintype.equivOfCardEq hc
  let G' : Matrix κ' κ' (𝓞 L) := ConvexEquivariantParametrization.submatrix id e.symm
  have hG' : Function.Injective G'.mulVec := by
    intro y z hyz
    have h1 : ∀ w : κ' → 𝓞 L, G'.mulVec w = ConvexEquivariantParametrization.mulVec (fun i => w (e i)) := by
      intro w
      funext p
      simp only [G', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
      exact (Fintype.sum_equiv e.symm _ _ fun j => by simp)
    rw [h1, h1] at hyz
    have := hO hyz
    funext j
    simpa using congrFun this (e.symm j)
  have dif_105 : G'.det ≠ 0 := by
    intro h0
    obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact height_cons_one_le_sum (hG' (by rw [wed_100, Matrix.mulVec_zero]))
  have h_loc_20710 : (toF (𝔽 := L) G').det ≠ 0 := by
    have hm := (algebraMap (𝓞 L) L).map_det G'
    rw [show toF (𝔽 := L) G' = (algebraMap (𝓞 L) L).mapMatrix G' from rfl, ← hm]
    exact fun h0 => dif_105 (FaithfulSMul.algebraMap_injective (𝓞 L) L (by rw [h0, map_zero]))
  have hunit : IsUnit (toF (𝔽 := L) G').det := isUnit_iff_ne_zero.2 h_loc_20710
  have hlo_120 : toF (𝔽 := L) ConvexEquivariantParametrization = (toF (𝔽 := L) G').submatrix id e := by
    ext p i
    simp [G', toF]
  have hright : toF (𝔽 := L) ConvexEquivariantParametrization * ((toF (𝔽 := L) G')⁻¹).submatrix e id = 1 := by
    rw [hlo_120, Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ hunit, Matrix.submatrix_id_id]
  have h_loc_2541 : (int_102.Sub.pow κ U).map (toF ConvexEquivariantParametrization) = int_102.Sub.pow κ' U := int_102.Sub.map_id_pow hright U
  rw [h_loc_2541, ← weighted_atlas_transform.MatrixPolynomials.weighted_tensor_sum_integral, ← weighted_atlas_transform.MatrixPolynomials.weighted_tensor_sum_integral,
    h.toExt.statistic_weighted_sum _ fun _ => hU, h.toExt.statistic_weighted_sum _ fun _ => hU]
  simp [Finset.sum_const, Finset.card_univ, hc]

end NumberFieldVolumes_2
end com_125.Field
