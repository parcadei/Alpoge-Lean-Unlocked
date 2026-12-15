module
public import P.NumberFieldScalarExtension_M03944
public import P.DomainMul_M02695
public import P.ImageTopEqPower_M50779
public import P.GeodesicFunctionalEstimate_M58993
public import P.ExistsBoundAfterMatrixMap_M80787

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field
open Ari_102

namespace PrimeUnitGroups
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem extrapolation_le_uniform_bound (V : M.Sub Unit) (v : Unit → K) : V.homogeneous_gradient_estimate v ≤ V := by
  rw [int_102.Sub.le_iff_pointwise]
  intro x hx
  obtain ⟨w, hw, rfl⟩ := int_102.Sub.mem_scalar_family_iff.1 hx
  have h : (fun i : Unit => v i • w) = v () • fun _ : Unit => w := by
    funext i
    cases i
    rfl
  rw [h]
  exact V.1.smul_mem _ hw

theorem subspace_le_gradient_of_ne_zero (V : M.Sub Unit) {v : Unit → K} (wed_100 : v () ≠ 0) : V ≤ V.homogeneous_gradient_estimate v := by
  rw [int_102.Sub.le_iff_pointwise]
  intro x hx
  refine int_102.Sub.mem_scalar_family_iff.2 ⟨(v ())⁻¹ • x (), ?_, ?_⟩
  · have h : (fun _ : Unit => (v ())⁻¹ • x ()) = (v ())⁻¹ • x := by
      funext i
      cases i
      rfl
    rw [h]
    exact V.1.smul_mem _ hx
  · funext i
    cases i
    rw [smul_smul, mul_inv_cancel₀ wed_100, one_smul]

end PrimeUnitGroups

theorem exists_basis_image_ne_zero {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]
    (ω : Module.Basis D ℤ (𝓞 L)) {K : Type} [Field K] (f : 𝓞 L →+* K) : ∃ j, f (ω j) ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : f 1 = 0 := by
    rw [← ω.sum_repr 1, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, h j, smul_zero]
  have h2 := map_one f
  rw [h1] at h2
  exact zero_ne_one h2

namespace NumberFieldScalarExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : DenseRationalPlaceSystem} (chart_linear_comp_eq_transition : NumberFieldScalarExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* prime_field_alg_closure P)

theorem reduce_ext_unit (U : A.M.Sub Unit) : chart_linear_comp_eq_transition.integral_basis_reduction ω ι (chart_linear_comp_eq_transition.ext Unit U) = A.red P U := by
  unfold NumberFieldScalarExtension.integral_basis_reduction
  rw [chart_linear_comp_eq_transition.ext_of_sum_coordinates, DenseRationalPlaceSystem.reduction_weighted_product, Fin_101.coordinatewise_map_eq_sup]
  obtain ⟨j, hj⟩ := exists_basis_image_ne_zero ω ι
  apply le_antisymm
  · exact iSup_le fun d => PrimeUnitGroups.extrapolation_le_uniform_bound _ _
  · refine (PrimeUnitGroups.subspace_le_gradient_of_ne_zero _ (v := fun k => basis_image_matrix ω ι Unit k ((), j)) ?_).trans (le_iSup_of_le j le_rfl)
    simpa [basis_image_matrix] using hj

end NumberFieldScalarExtension

end com_125.Field
