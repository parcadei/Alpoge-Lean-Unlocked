import Mathlib
import P.AlgebraicRatioApproximation_M81238

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Polynomial NumberField

def polynomial_root_field (P : ℚ[X]) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (P.rootSet ℂ)

instance splitting_field_instance (P : ℚ[X]) : IsSplittingField ℚ (polynomial_root_field P) P :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance splitting_extension_finite_dimensional (P : ℚ[X]) : FiniteDimensional ℚ (polynomial_root_field P) :=
  IsSplittingField.finiteDimensional _ P

instance splitting_extension_normal (P : ℚ[X]) : Normal ℚ (polynomial_root_field P) := Normal.of_isSplittingField P

instance splitting_extension_galois (P : ℚ[X]) : IsGalois ℚ (polynomial_root_field P) :=
  isGalois_iff.2 ⟨inferInstance, inferInstance⟩

instance splitting_extension_number_field (P : ℚ[X]) : NumberField (polynomial_root_field P) := {}

theorem exists_polynomial_containing_interfield (L : E.Equ_100) [FiniteDimensional ℚ L] :
    ∃ P : ℚ[X], L ≤ polynomial_root_field P := by
  let b := Module.finBasis ℚ L
  have hint : ∀ i, IsIntegral ℚ ((b i : L) : ℂ) := fun i =>
    ((Algebra.IsIntegral.isIntegral (R := ℚ) (b i)).map (IsScalarTower.toAlgHom ℚ L ℂ))
  let P : ℚ[X] := ∏ i, minpoly ℚ ((b i : L) : ℂ)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => minpoly.ne_zero (hint i)
  refine ⟨P, ?_⟩
  have hb : ∀ i, ((b i : L) : ℂ) ∈ polynomial_root_field P := by
    intro i
    refine IntermediateField.subset_adjoin ℚ _ (Polynomial.mem_rootSet.2 ⟨hP0, ?_⟩)
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (minpoly.aeval ℚ _)
  intro a ha
  have h1 := congrArg (fun y : L => (y : ℂ)) (b.sum_repr ⟨a, ha⟩)
  simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at h1
  rw [← h1]
  exact IntermediateField.sum_mem _ fun i _ => IntermediateField.smul_mem _ (hb i)

theorem number_field_minpoly_criterion : number_field_condition_45 := by
  intro h_loc_15655 h_arg_9902 L σ r hfd hr
  obtain ⟨c, hc⟩ := h_loc_15655
  obtain ⟨P, hle⟩ := exists_polynomial_containing_interfield L
  set L' := polynomial_root_field P
  let σ' : L' ≃ₐ[ℚ] L' :=
    (AlgEquiv.ofRingEquiv (f := σ) (fun q => map_ratCast σ q)).restrictNormal L'
  have hσ' : ∀ a : L', ((σ' a : L') : ℂ) = σ a := fun a =>
    AlgEquiv.restrictNormal_commutes (AlgEquiv.ofRingEquiv (f := σ) (fun q => map_ratCast σ q)) L' a
  set rr := r * (discr L').natAbs
  have h_loc_5812 : 0 < rr := Nat.mul_pos hr (Int.natAbs_pos.2 (discr_ne_zero L'))
  obtain ⟨p, Q, hp, hpr, hQ, hnorm, h_loc_15541, -⟩ := hc ℚ L' σ' rr h_loc_5812
  have hdisc : ¬ (p : ℤ) ∣ discr L' := by
    intro h
    apply hpr
    have h2 := Int.natAbs_dvd_natAbs.2 h
    rw [Int.natAbs_natCast] at h2
    exact Dvd.dvd.mul_left h2 r
  obtain ⟨v, wed_100, h_loc_8438, -⟩ := h_arg_9902 ℚ L' (algebraMap L' ℂ) σ' p Q hp hdisc hQ hnorm h_loc_15541
  refine ⟨p, v, wed_100, fun h => hpr (Dvd.dvd.mul_right h _), fun a ha => ?_⟩
  have h1 := h_loc_8438 ⟨a, hle ha⟩
  rw [IntermediateField.algebraMap_apply] at h1
  rw [h1, IntermediateField.algebraMap_apply, hσ']

end finite_scale_index.E7
