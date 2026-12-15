module
public import P.GrowthDualityHypotheses_M48503
public import P.ValueDerivationAdd_M94844

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.growth_duality_valuation_bound
open MvPolynomial

namespace SubmoduleEstimates
variable (S : SmoothHomogeneousPresentation) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

def exists_embedding_tensor_retraction (ξ : Fin (S.r + 1) → Ω) : Fin (S.r + 1) → IntermediateField.adjoin S.E (Set.range ξ) :=
  fun l => ⟨ξ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩

theorem adjoin_generators_eq_top (ξ : Fin (S.r + 1) → Ω) :
    IntermediateField.adjoin S.E (Set.range (exists_embedding_tensor_retraction S ξ)) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem coe_aeval_generators (ξ : Fin (S.r + 1) → Ω) (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    ((aeval (exists_embedding_tensor_retraction S ξ) p : IntermediateField.adjoin S.E (Set.range ξ)) : Ω) = aeval ξ p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    rfl
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p l hp => simp only [map_mul, aeval_X, IntermediateField.coe_mul, hp]; rfl

theorem projective_chart_condition_of_embedding {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} (ho : S.ω.projective_chart_condition_1 o ξ) :
    S.ω.projective_chart_condition_1 o (exists_embedding_tensor_retraction S ξ) :=
  ⟨ho.1, Subtype.ext ho.2.1, fun i => Subtype.ext ((coe_aeval_generators S ξ (S.ρ i)).trans (ho.2.2 i))⟩

def exists_algebraically_closed_lift {ξ : Fin (S.r + 1) → Ω} (D : Derivation S.E Ω Ω)
    (hD : ∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ), D x ∈ IntermediateField.adjoin S.E (Set.range ξ)) :
    Derivation S.E (IntermediateField.adjoin S.E (Set.range ξ)) (IntermediateField.adjoin S.E (Set.range ξ)) where
  toFun x := ⟨D x, hD x x.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' x y := Subtype.ext (by simp [Derivation.leibniz])

theorem algebraically_closed_lift_on_adjoin {ξ : Fin (S.r + 1) → Ω} (D : Derivation S.E Ω Ω)
    (hD : ∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ), D x ∈ IntermediateField.adjoin S.E (Set.range ξ))
    (x : IntermediateField.adjoin S.E (Set.range ξ)) : (exists_algebraically_closed_lift S D hD x : Ω) = D x := rfl

theorem point_derivation_restrict {ξ : Fin (S.r + 1) → Ω} (D : Derivation S.E Ω Ω)
    (D' : Derivation S.E (IntermediateField.adjoin S.E (Set.range ξ)) (IntermediateField.adjoin S.E (Set.range ξ)))
    (hD : ∀ x, (D' x : Ω) = D x) (a : Fin S.ω.g) (o : Fin (S.r + 1)) :
    ((S.ω.value_1 a o (exists_embedding_tensor_retraction S ξ) D' : IntermediateField.adjoin S.E (Set.range ξ)) : Ω) = S.ω.value_1 a o ξ D := by
  simp only [HomogeneousCoefficientSystem.value_1, IntermediateField.coe_sum, IntermediateField.coe_mul, coe_aeval_generators, hD]
  rfl

theorem point_derivation_coordinate_eq_value {P : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} (hP : P.BaseChangeCompatibility ξ)
    (ho : S.ω.projective_chart_condition_1 o ξ) (D : Derivation S.E Ω Ω) (a : Fin S.ω.g) : S.point_derivation_coordinate D P a = S.ω.value_1 a o ξ D := by
  rw [SmoothHomogeneousPresentation.point_derivation_coordinate, HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws.sum_assignment_terms S.G S.homogeneous a _ hP ho]
  rfl

end SubmoduleEstimates

open SubmoduleEstimates in
theorem chart_base_change_compatibility (hCK : intermediate_field_of_derivation_constants) (S : SmoothHomogeneousPresentation) {Ω : Type} [Field Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    (ho : S.ω.projective_chart_condition_1 o ξ) (hP : P.BaseChangeCompatibility ξ) {q : ℕ} (e : Fin q → Fin S.ω.g → Ω) (σ : Fin q → Fin S.ω.g)
    (he : ∀ s, ∃ D : Derivation S.E Ω Ω, (∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ),
      D x ∈ IntermediateField.adjoin S.E (Set.range ξ)) ∧ S.point_derivation_coordinate D P = e s)
    (hlo_136 : ∀ D : Derivation S.E Ω Ω, S.point_derivation_coordinate D P = ∑ s, S.point_derivation_coordinate D P (σ s) • e s) :
    ∃ (m : ℕ) (f : Fin m → Fin S.ω.g → S.E),
      (∀ j, ∃ D : Derivation S.E Ω Ω, S.point_derivation_coordinate D P = fun a => algebraMap S.E Ω (f j a)) ∧
      ∀ D : Derivation S.E Ω Ω, (∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ),
        D x ∈ IntermediateField.adjoin S.E (Set.range ξ)) → (∀ s a, D (e s a) = 0) →
        S.point_derivation_coordinate D P ∈ Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (f j a)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  set K := IntermediateField.adjoin S.E (Set.range ξ) with h_loc_10744
  have h_loc_8154 := (hCK S.k S.r S.ι S.ρ S.homogeneous S.ω S.spanning S.closed S.E K o (exists_embedding_tensor_retraction S ξ)
    (projective_chart_condition_of_embedding S ho) (adjoin_generators_eq_top S ξ)).1
  obtain ⟨m, f, hf⟩ := h_loc_8154
  refine ⟨m, f, fun j => ?_, fun D hD h_loc_5765 => ?_⟩
  · obtain ⟨D', -, hD'⟩ := (hf fun a => algebraMap S.E K (f j a)).2
      (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨D, hD⟩ := IntegralExtensions_2.exists_derivation_extension_of_char_zero (K := Ω) D'
    refine ⟨D, funext fun a => ?_⟩
    rw [point_derivation_coordinate_eq_value S hP ho, ← point_derivation_restrict S D D' (fun x => (hD x).symm) a o]
    exact congrArg (fun v : Fin S.ω.g → K => (v a : Ω)) hD'
  · set D' := exists_algebraically_closed_lift S D hD
    choose LieDirectSumDecomposition hDs using he
    have hwe : ∀ s a, ((S.ω.value_1 a o (exists_embedding_tensor_retraction S ξ) (exists_algebraically_closed_lift S (LieDirectSumDecomposition s) (hDs s).1) : K) : Ω) = e s a :=
      fun s a => (point_derivation_restrict S (LieDirectSumDecomposition s) _ (fun _ => rfl) a o).trans
        ((point_derivation_coordinate_eq_value S hP ho (LieDirectSumDecomposition s) a).symm.trans (congrFun (hDs s).2 a))
    have h_loc_21743 : derivation_coordinate_condition_1 (fun (D : Derivation S.E K K) a => S.ω.value_1 a o (exists_embedding_tensor_retraction S ξ) D) D' := by
      intro U
      obtain ⟨U', hU'⟩ := IntegralExtensions_2.exists_derivation_extension_of_char_zero (K := Ω) U
      have h_loc_16229 : ∀ b, ((D' (S.ω.value_1 b o (exists_embedding_tensor_retraction S ξ) U) : K) : Ω) = D (S.point_derivation_coordinate U' P b) := by
        intro b
        rw [algebraically_closed_lift_on_adjoin, point_derivation_restrict S U' U (fun x => (hU' x).symm) b o, point_derivation_coordinate_eq_value S hP ho]
      refine ⟨∑ s, D' (S.ω.value_1 (σ s) o (exists_embedding_tensor_retraction S ξ) U) • exists_algebraically_closed_lift S (LieDirectSumDecomposition s) (hDs s).1, funext fun a => ?_⟩
      have coefficient_linear_map_3 := congrFun (map_sum (intermediate_number_field_condition_3.derivation_coordinates_1 (E := S.E) S.ω o (exists_embedding_tensor_retraction S ξ))
        (fun s => D' (S.ω.value_1 (σ s) o (exists_embedding_tensor_retraction S ξ) U) • exists_algebraically_closed_lift S (LieDirectSumDecomposition s) (hDs s).1) Finset.univ) a
      simp only [map_smul, intermediate_number_field_condition_3.derivation_coordinates_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at coefficient_linear_map_3
      have commuting_matrix_polynomial_relation := congrFun (hlo_136 U') a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at commuting_matrix_polynomial_relation
      apply Subtype.ext
      calc ((D' (S.ω.value_1 a o (exists_embedding_tensor_retraction S ξ) U) : K) : Ω) = D (S.point_derivation_coordinate U' P a) := h_loc_16229 a
        _ = D (∑ s, S.point_derivation_coordinate U' P (σ s) * e s a) := by rw [commuting_matrix_polynomial_relation]
        _ = ∑ s, D (S.point_derivation_coordinate U' P (σ s)) * e s a := by
          simp [map_sum, Derivation.leibniz, h_loc_5765, mul_comm]
        _ = _ := by
          beta_reduce
          rw [coefficient_linear_map_3, IntermediateField.coe_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [IntermediateField.coe_mul, h_loc_16229, hwe]
    have hmem := (hf fun a => S.ω.value_1 a o (exists_embedding_tensor_retraction S ξ) D').1 ⟨D', h_loc_21743, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
    refine (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨fun j => (c j : Ω), funext fun a => ?_⟩
    have hca := congrArg (fun v : Fin S.ω.g → K => (v a : Ω)) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, IntermediateField.coe_sum,
      IntermediateField.coe_mul] at hca ⊢
    rw [point_derivation_coordinate_eq_value S hP ho, ← point_derivation_restrict S D D' (fun _ => rfl) a o, ← hca]
    rfl

end Corollaries_1.LogCotangent_1.growth_duality_valuation_bound
