module
public import P.SpecializationComparison_M44924

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.subfield_derivation_condition
open Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace closed_coefficients_in_tower

def exists_simultaneous_valuation_witness (ω : HomogeneousCoefficientSystem ρ) {E K : Type} [Field E] [Field K] [Algebra k K] [Algebra E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (lam : Fin ω.g → E) : Derivation E K K →ₗ[K] K where
  toFun D := ∑ a, lam a • ω.value_1 a o ξ D
  map_add' D D' := by
    simp only [HomogeneousCoefficientSystem.value_1, Derivation.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, smul_add]
  map_smul' c D := by
    simp only [HomogeneousCoefficientSystem.value_1, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
      mul_smul_comm, mul_left_comm]

theorem valuation_witness_eq_sum (ω : HomogeneousCoefficientSystem ρ) {E K : Type} [Field E] [Field K] [Algebra k K] [Algebra E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (lam : Fin ω.g → E) (D : Derivation E K K) :
    exists_simultaneous_valuation_witness ω o ξ lam D = ∑ a, lam a • ω.value_1 a o ξ D := rfl

end closed_coefficients_in_tower

open closed_coefficients_in_tower in
theorem closed_coefficients_in_tower [CharZero k] (ω : HomogeneousCoefficientSystem ρ) (hω : ω.Closed_1)
    {E C K : Type} [Field E] [Field C] [Field K] [Algebra k E] [Algebra k C] [Algebra k K] [Algebra E C]
    [Algebra E K] [Algebra C K] [IsScalarTower k E C] [IsScalarTower k E K] [IsScalarTower E C K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (hξ : ω.projective_chart_condition_1 o ξ)
    (hK : IntermediateField.adjoin E (Set.range ξ) = ⊤)
    (hC : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range)
    {p : ℕ} (lam : Fin p → Fin ω.g → E) (homogeneous_pred : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value_1 a o ξ v = 0) :
    ∃ (m : ℕ) (y : Fin m → C) (t : Fin p → Fin m → C), ∀ (D : Derivation E K K) i,
      ∑ a, lam i a • ω.value_1 a o ξ D = ∑ j, algebraMap C K (t i j) * D (algebraMap C K (y j)) := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k E C x, IsScalarTower.algebraMap_apply k E K x,
      IsScalarTower.algebraMap_apply E C K]
  obtain ⟨m, y, hy⟩ := IntegralExtensions_2.exists_fin_transcendence_basis_of_adjoin_eq_top (C := C) hK
  have hlo_123 : AlgebraicIndependent E (algebraMap C K ∘ y) :=
    hy.1.map' (f := IsScalarTower.toAlgHom E C K) (algebraMap C K).injective
  choose IsRelativeDerivation_1 h_le_2821 using fun j =>
    IntegralExtensions_2.exists_derivation_of_algebraic_independent (C := K) (K := K) hlo_123 fun l => if l = j then (1 : K) else 0
  have h_loc_4284 : ∀ j l, IsRelativeDerivation_1 j (algebraMap C K (y l)) = if l = j then 1 else 0 := h_le_2821
  have h_loc_5765 : ∀ d : Derivation E K K, (∀ l, d (algebraMap C K (y l)) = 0) → ∀ i, exists_simultaneous_valuation_witness ω o ξ (lam i) d = 0 := by
    intro d hd i
    have h_loc_9808 : ∀ f : C, d (algebraMap C K f) = 0 := fun f =>
      IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin (d.compAlgebraMap C) (S := Set.range y)
        (by rintro _ ⟨l, rfl⟩; exact hd l) (hy.isAlgebraic_field.isAlgebraic f)
    obtain ⟨v, wed_100⟩ := IntegralExtensions_2.specialization_comparison d h_loc_9808
    have h_loc_24996 : (⇑v : K → K) = ⇑d := funext wed_100
    have h := homogeneous_pred v i
    rw [h_loc_24996] at h
    exact h
  have hconst : ∀ i j, ∃ c : C, algebraMap C K c = exists_simultaneous_valuation_witness ω o ξ (lam i) (IsRelativeDerivation_1 j) := by
    intro i j
    refine RingHom.mem_range.mp (hC _ fun v => ?_)
    set v' : Derivation k K K := v.restrictScalars k
    set D' : Derivation k K K := (IsRelativeDerivation_1 j).restrictScalars k
    have nonvanishing_on_closed_ball_of_frequently := fun a => hω K o ξ hξ a v' D'
    obtain ⟨w, hw⟩ := IntegralExtensions_2.specialization_comparison (E := k) (C := E) (K := K) ⁅v', D'⁆ fun f => by
      rw [Derivation.commutator_apply]
      simp only [v', D', Derivation.restrictScalars_apply]
      rw [(IsRelativeDerivation_1 j).map_algebraMap, map_zero, IsScalarTower.algebraMap_apply E C K, v.map_algebraMap, map_zero,
        sub_zero]
    have hw0 := h_loc_5765 w (fun l => by
      rw [hw, Derivation.commutator_apply]
      simp only [v', D', Derivation.restrictScalars_apply]
      rw [h_loc_4284, v.map_algebraMap, map_zero, sub_zero]
      split_ifs <;> simp) i
    have h_loc_10848 : (⇑w : K → K) = ⇑(⁅v', D'⁆ : Derivation k K K) := funext hw
    have height_cons_one_le_sum := homogeneous_pred v i
    calc v (exists_simultaneous_valuation_witness ω o ξ (lam i) (IsRelativeDerivation_1 j)) = ∑ a, lam i a • v (ω.value_1 a o ξ (IsRelativeDerivation_1 j)) := by
          rw [valuation_witness_eq_sum, map_sum]
          exact Finset.sum_congr rfl fun a _ => v.map_smul_of_tower _ _
      _ = ∑ a, lam i a • (IsRelativeDerivation_1 j (ω.value_1 a o ξ v) + ω.value_1 a o ξ w) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [h_loc_10848, ← nonvanishing_on_closed_ball_of_frequently a]
          simp only [v', D', Derivation.coe_restrictScalars]
          ring_nf
      _ = IsRelativeDerivation_1 j (∑ a, lam i a • ω.value_1 a o ξ v) + exists_simultaneous_valuation_witness ω o ξ (lam i) w := by
          rw [valuation_witness_eq_sum, map_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by rw [smul_add, (IsRelativeDerivation_1 j).map_smul]
      _ = 0 := by rw [height_cons_one_le_sum, map_zero, hw0, zero_add]
  choose t ht using hconst
  refine ⟨m, y, t, fun D i => ?_⟩
  have happ : ∀ x, (∑ j, D (algebraMap C K (y j)) • IsRelativeDerivation_1 j) x = ∑ j, D (algebraMap C K (y j)) * IsRelativeDerivation_1 j x := by
    intro x
    change Derivation.coeFnAddMonoidHom (∑ j, D (algebraMap C K (y j)) • IsRelativeDerivation_1 j) x = _
    rw [map_sum, Finset.sum_apply]
    rfl
  have hd := h_loc_5765 (D - ∑ j, D (algebraMap C K (y j)) • IsRelativeDerivation_1 j) (fun l => by
    rw [Derivation.sub_apply, happ]
    simp [h_loc_4284, Finset.sum_ite_eq]) i
  rw [map_sub, map_sum, sub_eq_zero] at hd
  simp only [map_smul, smul_eq_mul] at hd
  rw [← valuation_witness_eq_sum, hd]
  exact Finset.sum_congr rfl fun j _ => by rw [ht, mul_comm]

end Corollaries_1.LogCotangent_1.subfield_derivation_condition
