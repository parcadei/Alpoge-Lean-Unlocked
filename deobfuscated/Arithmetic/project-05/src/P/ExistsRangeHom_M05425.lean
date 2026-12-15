module
public import P.AevalSmulOfIsHomogeneous_M01468
public import P.ExistsAlgHomNeZero_M78302

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial TensorProduct
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}

namespace intermediate_field_condition_108

theorem exists_range_hom {E A L n : Type} [Field E] [CommRing A] [CommRing L] [Algebra E A] [Algebra E L]
    (ξ : n → A) (x : n → L) (h : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval x q = 0) :
    ∃ φ : (aeval ξ : MvPolynomial n E →ₐ[E] A).range →ₐ[E] L,
      ∀ l, φ ⟨ξ l, X l, aeval_X ξ l⟩ = x l := by
  let f := (aeval ξ : MvPolynomial n E →ₐ[E] A).rangeRestrict
  have hf : Function.Surjective f := AlgHom.rangeRestrict_surjective _
  have exists_det_difference_representation : ∀ q ∈ RingHom.ker f, (aeval x : MvPolynomial n E →ₐ[E] L) q = 0 := fun q hq =>
    h q (by simpa [f] using congrArg Subtype.val (RingHom.mem_ker.mp hq))
  refine ⟨(Ideal.Quotient.liftₐ _ (aeval x) exists_det_difference_representation).comp (Ideal.quotientKerAlgEquivOfSurjective hf).symm.toAlgHom,
    fun l => ?_⟩
  have e : (⟨ξ l, X l, aeval_X ξ l⟩ : (aeval ξ : MvPolynomial n E →ₐ[E] A).range) = f (X l) :=
    Subtype.ext (by simp [f])
  have e2 : (Ideal.quotientKerAlgEquivOfSurjective hf).symm (f (X l)) = Ideal.Quotient.mk _ (X l) := by
    rw [AlgEquiv.symm_apply_eq, Ideal.quotientKerAlgEquivOfSurjective_mk]
  rw [AlgHom.comp_apply, e]
  erw [e2]
  rw [Ideal.Quotient.liftₐ_apply]
  erw [Ideal.Quotient.lift_mk]
  simp

theorem exists_common_field_extension (k E K K' : Type) [Field k] [Field E] [IsAlgClosed E] [Field K] [Field K']
    [Algebra k E] [Algebra E K] [Algebra E K'] :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra k K₂) (_ : Algebra E K₂) (_ : IsScalarTower k E K₂)
      (i : K →ₐ[E] K₂) (i' : K' →ₐ[E] K₂), Function.Injective (Algebra.TensorProduct.productMap i i') := by
  haveI := is_domain_tensor_product (E := E) (A := K) (B := K')
  letI : Algebra k (FractionRing (K ⊗[E] K')) :=
    ((algebraMap E (FractionRing (K ⊗[E] K'))).comp (algebraMap k E)).toAlgebra
  refine ⟨FractionRing (K ⊗[E] K'), inferInstance, this, inferInstance, .of_algebraMap_eq fun _ => rfl,
    (IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeLeft : K →ₐ[E] K ⊗[E] K'),
    (IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeRight : K' →ₐ[E] K ⊗[E] K'), ?_⟩
  have : Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom E (K ⊗[E] K') (FractionRing (K ⊗[E] K'))).comp
      (Algebra.TensorProduct.includeLeft : K →ₐ[E] K ⊗[E] K')) ((IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeRight : K' →ₐ[E] K ⊗[E] K')) =
      IsScalarTower.toAlgHom E (K ⊗[E] K') (FractionRing (K ⊗[E] K')) := by
    apply Algebra.TensorProduct.ext' fun a b => ?_
    simp [← map_mul]
  rw [this]
  exact IsFractionRing.injective _ _

end intermediate_field_condition_108

namespace HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws
variable {E K K' K₂ L : Type} [Field E] [Field K] [Field K'] [Field K₂] [Field L] [Algebra k E] [Algebra k K]
  [Algebra k K'] [Algebra k K₂] [Algebra k L] [Algebra E K] [Algebra E K'] [Algebra E K₂] [Algebra E L]
  [IsScalarTower k E K] [IsScalarTower k E K'] [IsScalarTower k E K₂] [IsScalarTower k E L]

theorem field_point_specialization_comparison (G : ω.CompleteProjectiveAdditionLaws) (hρ : Homogeneous_1 ρ) (i : K →ₐ[E] K₂) (i' : K' →ₐ[E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) {P : G.FieldValuedPoint K} {P' : G.FieldValuedPoint K'}
    {p p' : G.FieldValuedPoint L} (hp : P.Specialises_1 E p) (hp' : P'.Specialises_1 E p') :
    (G.map hρ (i.restrictScalars k) P - G.map hρ (i'.restrictScalars k) P').Specialises_1 E (p - p') := by
  obtain ⟨b, ξ, x, h_loc_17812, hpx, -, -, hs⟩ := hp.exists_siegel_combination_matrix hρ
  obtain ⟨b', coordinate_values, x', h_loc_24402, h_loc_776, -, -, hs'⟩ := hp'.exists_siegel_combination_matrix hρ
  obtain ⟨φ, hφ⟩ := intermediate_field_condition_108.exists_range_hom (E := E) ξ x hs
  obtain ⟨φ', hφ'⟩ := intermediate_field_condition_108.exists_range_hom (E := E) coordinate_values x' hs'
  let A := (aeval ξ : MvPolynomial (Fin (r + 1)) E →ₐ[E] K).range
  let A' := (aeval coordinate_values : MvPolynomial (Fin (r + 1)) E →ₐ[E] K').range
  let iR : A ⊗[E] A' →ₐ[E] K₂ := Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val)
  have h_loc_23023 : Function.Injective iR := by
    have : iR = (Algebra.TensorProduct.productMap i i').comp (Algebra.TensorProduct.map A.val A'.val) :=
      Algebra.TensorProduct.ext' fun a b => by simp [iR]
    rw [this]
    exact hi.comp (TensorProduct.map_injective_of_flat_flat A.val.toLinearMap A'.val.toLinearMap
      Subtype.val_injective Subtype.val_injective)
  let h_loc_19915 : A ⊗[E] A' →ₐ[E] L := Algebra.TensorProduct.productMap φ φ'
  let z : Fin (r + 1) → A ⊗[E] A' := fun l => (⟨ξ l, X l, aeval_X ξ l⟩ : A) ⊗ₜ (1 : A')
  let z' : Fin (r + 1) → A ⊗[E] A' := fun l => (1 : A) ⊗ₜ (⟨coordinate_values l, X l, aeval_X coordinate_values l⟩ : A')
  have e1 : (fun l => iR.restrictScalars k (z l)) = fun l => i.restrictScalars k (ξ l) := by
    funext l; simp [iR, z]
  have e2 : (fun l => iR.restrictScalars k (z' l)) = fun l => i'.restrictScalars k (coordinate_values l) := by
    funext l; simp [iR, z']
  have spe_100 : (fun l => h_loc_19915.restrictScalars k (z l)) = x := by funext l; simp [h_loc_19915, z, hφ]
  have finite_prime_condition_of_max_valuation_diff : (fun l => h_loc_19915.restrictScalars k (z' l)) = x' := by funext l; simp [h_loc_19915, z', hφ']
  have hQ := G.base_change_compatibility_map hρ (i.restrictScalars k) h_loc_17812
  have hQ' := G.base_change_compatibility_map hρ (i'.restrictScalars k) h_loc_24402
  rw [← e1] at hQ
  rw [← e2] at hQ'
  rw [← spe_100] at hpx
  rw [← finite_prime_condition_of_max_valuation_diff] at h_loc_776
  obtain ⟨w, hw1, exists_norm_reduction⟩ := G.base_change_compatibility_1 (iR.restrictScalars k) h_loc_23023 (h_loc_19915.restrictScalars k) z z' hQ hQ' hpx h_loc_776
  exact FieldValuedPoint.point_specialization_of_base_change iR h_loc_23023 h_loc_19915 w hw1 exists_norm_reduction

end HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws
end Corollaries_1.LogCotangent_1
