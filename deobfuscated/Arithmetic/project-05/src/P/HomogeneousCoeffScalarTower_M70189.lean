module
public import P.IntermediateFieldCondition_M54019
public import P.ExistsSimultaneousValuationWitness_M88223
public import P.ExistsPadicPolynomialTransform_M43021
public import P.ProjectiveChartMap_M89760

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open Module MvPolynomial

namespace subfield_derivation_condition

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem coefficient_family_extension (ω : HomogeneousCoefficientSystem ρ) {E C L : Type} [Field E] [Field C] [Field L] [Algebra k C]
    [Algebra E C] [Algebra k L] [Algebra C L] [Algebra E L] [IsScalarTower k C L] [IsScalarTower E C L]
    {p : ℕ} (lam : Fin p → Fin ω.g → E) (o : Fin (r + 1)) (z : Fin (r + 1) → L) (D : L → L) (i : Fin p) :
    ∑ l, aeval z (∑ a, algebraMap E C (lam i a) • map (algebraMap k C) (ω.c a o l)) * D (z l) =
      ∑ a, lam i a • ω.value_1 a o z D := by
  simp only [HomogeneousCoefficientSystem.value_1, map_sum, map_smul, aeval_map_algebraMap, Finset.smul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply E C L, mul_assoc]

theorem homogeneous_coeff_scalar_tower (ω : HomogeneousCoefficientSystem ρ) {C L : Type} [Field C] [Field L] [Algebra k C] [Algebra k L] [Algebra C L]
    [IsScalarTower k C L] (a : Fin ω.g) (o : Fin (r + 1)) (y : Fin (r + 1) → C) (D' : C → C) (D : L → L)
    (h : ∀ f, D (algebraMap C L f) = algebraMap C L (D' f)) :
    ω.value_1 a o (fun l => algebraMap C L (y l)) D = algebraMap C L (ω.value_1 a o y D') := by
  simp only [HomogeneousCoefficientSystem.value_1, map_sum, map_mul, h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← aeval_algebraMap_apply]
  rfl

end subfield_derivation_condition

theorem galois_product_coefficient : subfield_derivation_condition := by
  intro k _ _ r ι ρ hρ ω G hω E C K _ _ _ _ _ _ _ _ _ _ _ _ o ξ hξ hK hC p lam homogeneous_pred
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k E K, IsScalarTower.algebraMap_apply E C K,
      ← IsScalarTower.algebraMap_apply k E C]
  obtain ⟨m, y, t, ht⟩ := subfield_derivation_condition.closed_coefficients_in_tower ω hω hξ hK hC lam homogeneous_pred
  let q : Fin p → Fin (r + 1) → MvPolynomial (Fin (r + 1)) C := fun i l =>
    ∑ a, algebraMap E C (lam i a) • map (algebraMap k C) (ω.c a o l)
  obtain ⟨C₁, _, _, _, x, hxs, hxD⟩ := subfield_derivation_condition.exists_padic_polynomial_transform hK q y t fun D i => by
    rw [subfield_derivation_condition.coefficient_family_extension ω lam o ξ D i]; exact ht D i
  letI : Algebra k C₁ := ((algebraMap C C₁).comp (algebraMap k C)).toAlgebra
  haveI : IsScalarTower k C C₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : ω.projective_chart_condition_1 o x := by
    refine ⟨hξ.1, ?_, fun i => ?_⟩
    · have := hxs (X o - 1) (by simp [hξ.2.1])
      simpa [sub_eq_zero] using this
    · have := hxs (map (algebraMap k C) (ρ i)) (by rw [aeval_map_algebraMap]; exact hξ.2.2 i)
      rwa [aeval_map_algebraMap] at this
  obtain ⟨s, o', analytic_jet_coordinates, hs, hy, com_102⟩ := subfield_derivation_condition.exists_polynomial_for_separable_fibers (C := C) hρ G hx
  refine ⟨s.card, o', analytic_jet_coordinates, hs, hy, fun D D' h_loc_17824 i => ?_⟩
  haveI : IsScalarTower k E (AlgebraicClosure C) := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k C (AlgebraicClosure C), IsScalarTower.algebraMap_apply E C (AlgebraicClosure C),
      ← IsScalarTower.algebraMap_apply k E C]
  obtain ⟨IsHypersurfacePresentation, h_loc_9617⟩ := IntegralExtensions_2.exists_derivation_extension_of_char_zero (E := E) (C := C) (K := (AlgebraicClosure C)) D'
  have h1 : algebraMap C (AlgebraicClosure C) (∑ a, lam i a • ω.value_1 a o' analytic_jet_coordinates D') =
      ∑ a, lam i a • ω.value_1 a o' (fun l => algebraMap C (AlgebraicClosure C) (analytic_jet_coordinates l)) IsHypersurfacePresentation := by
    simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply E C (AlgebraicClosure C),
      subfield_derivation_condition.homogeneous_coeff_scalar_tower ω _ o' analytic_jet_coordinates D' IsHypersurfacePresentation h_loc_9617]
  have h2 : ∀ σ : C₁ →ₐ[C] (AlgebraicClosure C), ∑ a, lam i a • ω.value_1 a o (fun l => σ (x l)) IsHypersurfacePresentation =
      ∑ j, algebraMap C (AlgebraicClosure C) (t i j) * IsHypersurfacePresentation (algebraMap C (AlgebraicClosure C) (y j)) := fun σ => by
    rw [← subfield_derivation_condition.coefficient_family_extension (C := C) ω lam o (fun l => σ (x l)) IsHypersurfacePresentation i, ← hxD (AlgebraicClosure C) σ IsHypersurfacePresentation i]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [comp_aeval_apply]
  have h3 : ∑ a, lam i a • ω.value_1 a o' analytic_jet_coordinates D' = s.card • ∑ j, t i j * D' (y j) := by
    apply (algebraMap C (AlgebraicClosure C)).injective
    rw [h1, map_nsmul]
    have wed_100 := fun a => com_102 (IsHypersurfacePresentation.restrictScalars k) a
    simp only [Derivation.coe_restrictScalars] at wed_100
    simp only [wed_100, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, h2, Finset.sum_const, map_sum, map_mul, h_loc_9617]
  rw [h3, map_nsmul, ht D i]
  simp only [map_sum, map_mul, h_loc_17824]

end Corollaries_1.LogCotangent_1
