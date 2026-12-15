module
public import P.NumberFieldValuationHypothesis_M82260
public import P.DerivationStabilityIff_M24196
public import P.HomogeneousDerivationValuationBound_M56520

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial

namespace number_field_local_valuation_condition
variable (S : SmoothHomogeneousPresentation) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem derivation_extension_compatibility (D : Derivation S.E L L) {P : S.G.FieldValuedPoint L} {o x} (h : P.BaseChangeCompatibility x) (ho : S.ω.projective_chart_condition_1 o x)
    (a : Fin S.ω.g) : S.point_derivation_coordinate D P a = S.ω.value_1 a o x D :=
  HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws.sum_assignment_terms S.G S.homogeneous a _ h ho

theorem point_derivation_coordinate_add (D D' : Derivation S.E L L) (P : S.G.FieldValuedPoint L) (a : Fin S.ω.g) :
    S.point_derivation_coordinate (D + D') P a = S.point_derivation_coordinate D P a + S.point_derivation_coordinate D' P a := by
  obtain ⟨o, x, ho, hx⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates S.homogeneous P
  simp only [derivation_extension_compatibility S _ hx ho, HomogeneousCoefficientSystem.value_1, Derivation.coe_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem point_derivation_coordinate_smul (f : L) (D : Derivation S.E L L) (P : S.G.FieldValuedPoint L) (a : Fin S.ω.g) :
    S.point_derivation_coordinate (f • D) P a = f * S.point_derivation_coordinate D P a := by
  obtain ⟨o, x, ho, hx⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates S.homogeneous P
  simp only [derivation_extension_compatibility S _ hx ho, HomogeneousCoefficientSystem.value_1, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem point_derivation_coordinate_lie (t u : Derivation S.E L L) (P : S.G.FieldValuedPoint L) (a : Fin S.ω.g) :
    t (S.point_derivation_coordinate u P a) - u (S.point_derivation_coordinate t P a) = S.point_derivation_coordinate ⁅t, u⁆ P a := by
  obtain ⟨o, x, ho, hx⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates S.homogeneous P
  have hb : (⇑(⁅t.restrictScalars S.k, u.restrictScalars S.k⁆ : Derivation S.k L L)) =
      ⇑(⁅t, u⁆ : Derivation S.E L L) := by
    funext y
    simp [Derivation.commutator_apply, Derivation.coe_restrictScalars]
  have h := S.closed L o x ho a (t.restrictScalars S.k) (u.restrictScalars S.k)
  rw [hb] at h
  rw [derivation_extension_compatibility S _ hx ho, derivation_extension_compatibility S _ hx ho, derivation_extension_compatibility S _ hx ho]
  exact h

def point_derivation_evaluation (n p : ℕ) (η : Fin n → S.G.FieldValuedPoint L) (lam : Fin p → Fin S.ω.g → S.E) :
    Derivation S.E L L →ₗ[L] (Fin (n * p) → L) where
  toFun D i := ∑ a, lam (finProdFinEquiv.symm i).2 a • S.point_derivation_coordinate D (η (finProdFinEquiv.symm i).1) a
  map_add' D D' := by
    funext i
    simp only [point_derivation_coordinate_add, smul_add, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' f D := by
    funext i
    simp only [point_derivation_coordinate_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring

theorem coordinate_lie_apply (n p : ℕ) (η : Fin n → S.G.FieldValuedPoint L) (lam : Fin p → Fin S.ω.g → S.E)
    (t u : Derivation S.E L L) (i : Fin (n * p)) :
    t (point_derivation_evaluation S n p η lam u i) - u (point_derivation_evaluation S n p η lam t i) = point_derivation_evaluation S n p η lam ⁅t, u⁆ i := by
  simp only [point_derivation_evaluation, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Derivation.map_smul, ← Finset.sum_sub_distrib,
    ← smul_sub, point_derivation_coordinate_lie]

theorem exists_derivation_expansion (n p : ℕ) (η : Fin n → S.G.FieldValuedPoint L) (lam : Fin p → Fin S.ω.g → S.E)
    (C : IntermediateField S.E L) (s : L) (μ : Fin (n * p) → C)
    (hs : ∀ v : Derivation C L L, v s = ∑ i, μ i • point_derivation_evaluation S n p η lam (v.restrictScalars S.E) i)
    (v : Derivation C L L) : v s = 0 := by
  classical
  haveI : IsScalarTower S.k C L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  choose o x hx h_le_3077 using fun j => HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates S.homogeneous (η j)
  refine derivation_scalar_tower S.homogeneous S.ω (E := C) o x hx s
    (fun j a => ∑ b, μ (finProdFinEquiv (j, b)) * algebraMap S.E C (lam b a)) (fun v' => ?_) v
  rw [hs v']
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [point_derivation_evaluation, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
    derivation_extension_compatibility S _ (h_le_3077 j) (hx j), Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply S.E C L, map_mul]
  rw [mul_assoc]
  rfl

end number_field_local_valuation_condition

theorem local_valuation_condition_holds_7 : number_field_local_valuation_condition := by
  intro S L _ _ _ _ n p η lam w
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨Y, h_le_6454, h_le_5311⟩ := number_field_local_valuation_condition.intermediate_field_derivation_relation (number_field_local_valuation_condition.point_derivation_evaluation S n p η lam)
    (number_field_local_valuation_condition.coordinate_lie_apply S n p η lam) (number_field_local_valuation_condition.exists_derivation_expansion S n p η lam)
  have hT : ∀ D i, number_field_local_valuation_condition.point_derivation_evaluation S n p η lam D i = w D (finProdFinEquiv.symm i) := fun _ _ => rfl
  refine ⟨Y, fun s hs => h_le_6454 s fun D => ?_, fun μ hμ => ?_⟩
  · obtain ⟨D', hD'⟩ := hs D
    exact ⟨D', funext fun i => by rw [hT, hT]; exact congrFun hD' _⟩
  · obtain ⟨N, t, y, halg, hrep⟩ := h_le_5311 (fun i => μ (finProdFinEquiv.symm i)) fun v' ⟨D, hD⟩ => by
      have wed_100 : w D = fun matrix_factor_eq_of_mul_eq => algebraMap S.E L (v' (finProdFinEquiv matrix_factor_eq_of_mul_eq)) := funext fun matrix_factor_eq_of_mul_eq => by
        have := congrFun hD (finProdFinEquiv matrix_factor_eq_of_mul_eq)
        rw [hT, Equiv.symm_apply_apply] at this
        exact this
      have h := hμ _ ⟨D, wed_100⟩
      rw [← h]
      exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun i => by simp only [Equiv.apply_symm_apply]
    refine ⟨N, t, y, halg, fun D => ?_⟩
    rw [← hrep D]
    exact Fintype.sum_equiv finProdFinEquiv _ _ fun matrix_factor_eq_of_mul_eq => by simp only [hT, Equiv.symm_apply_apply]

end Corollaries_1.LogCotangent_1
