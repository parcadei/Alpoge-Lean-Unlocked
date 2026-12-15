import P.CoeffSubstEqAeval_M31493

section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
open MvPolynomial w_arith.V w_arith.V.EffectiveHeightBounds

namespace independent_generating_coordinates

theorem localization_lift_mk {R L E : Type*} [CommRing R] [CommRing L] [Field E] {M : Submonoid R}
    [Algebra R L]
    [IsLocalization M L] {f : R →+* E} (hf : ∀ s : M, IsUnit (f s)) (a : R) (s : M) :
    IsLocalization.lift hf (IsLocalization.mk' L a s) = f a / f s := by
  rw [IsLocalization.lift_mk', div_eq_mul_inv]
  congr 1
  simp [Units.val_inv_eq_inv_val, IsUnit.coe_liftRight]

variable {K F ι : Type} [Field K] [Field F] (z : FieldValuedPoint K F) (x : ι → F)
  (q : Ideal (MvPolynomial ι z.A))

def right_tensor_fraction_embedding : MvPolynomial ι z.A →+* FractionRing (MvPolynomial ι z.A ⧸ q) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk q)

theorem embedding_eq_zero_iff (r : MvPolynomial ι z.A) : right_tensor_fraction_embedding z q r = 0 ↔ r ∈ q := by
  simp [right_tensor_fraction_embedding, Ideal.Quotient.eq_zero_iff_mem]

theorem monic_irreducible_fraction_field_criterion (hK : Subfield.closure (z.A : Set K) = ⊤) : IsFractionRing z.A K := by
  refine IsFractionRing.of_field z.A K fun k => ?_
  have hk : k ∈ Subfield.closure (z.A : Set K) := hK ▸ Subfield.mem_top k
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.mp hk
  rw [Subring.closure_eq] at ha hb
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

variable {z q} in
theorem fraction_embedding_comp_constant_injective {T : Finset ι}
    (hT : ∀ f : MvPolynomial T z.A, rename Subtype.val f ∈ q → f = 0) :
    Function.Injective ((right_tensor_fraction_embedding z q).comp C) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h := hT (C a) (by rw [rename_C]; exact (embedding_eq_zero_iff z q _).mp ha)
  exact C_eq_zero.mp h

variable [q.IsPrime]

section Field

variable [IsFractionRing z.A K] (hC : Function.Injective ((right_tensor_fraction_embedding z q).comp C))

def function_field_pullback : K →+* FractionRing (MvPolynomial ι z.A ⧸ q) := IsFractionRing.lift hC

theorem function_field_pullback_const (a : z.A) : function_field_pullback z q hC a = right_tensor_fraction_embedding z q (C a) :=
  IsFractionRing.lift_algebraMap hC a

theorem eval_fraction_embedding (r : MvPolynomial ι z.A) :
    eval₂ ((function_field_pullback z q hC).comp z.A.subtype) (fun i => right_tensor_fraction_embedding z q (X i)) r = right_tensor_fraction_embedding z q r := by
  rw [← coe_eval₂Hom]
  exact RingHom.congr_fun (ringHom_ext (fun a => by simp [function_field_pullback_const]) fun i => by simp) r

end Field

abbrev polynomial_relation_ideal_1 : Ideal (MvPolynomial ι z.A) := RingHom.ker (eval₂Hom z.φ x)

instance : (polynomial_relation_ideal_1 z x).IsPrime := RingHom.ker_isPrime _

variable {x q}

theorem right_tensor_embedding_is_unit (hq : q ≤ polynomial_relation_ideal_1 z x) (s : (polynomial_relation_ideal_1 z x).primeCompl) :
    IsUnit (right_tensor_fraction_embedding z q s) :=
  isUnit_iff_ne_zero.mpr fun h => s.2 (hq ((embedding_eq_zero_iff z q _).mp h))

variable (x) in
theorem is_unit_eval_prime_complement (s : (polynomial_relation_ideal_1 z x).primeCompl) : IsUnit (eval₂Hom z.φ x s) :=
  isUnit_iff_ne_zero.mpr fun h => s.2 (RingHom.mem_ker.mpr h)

def localization_to_quotient_fraction (hq : q ≤ polynomial_relation_ideal_1 z x) : Localization.AtPrime (polynomial_relation_ideal_1 z x) →+* FractionRing
    (MvPolynomial ι z.A ⧸ q) :=
  IsLocalization.lift (right_tensor_embedding_is_unit z hq)

variable (x) in
def localized_eval : Localization.AtPrime (polynomial_relation_ideal_1 z x) →+* F :=
  IsLocalization.lift (is_unit_eval_prime_complement z x)

theorem localization_kernel_le_eval_kernel (hq : q ≤ polynomial_relation_ideal_1 z x) : RingHom.ker (localization_to_quotient_fraction z hq) ≤
    RingHom.ker (localized_eval z x) := by
  intro l hl
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (polynomial_relation_ideal_1 z x).primeCompl l
  rw [RingHom.mem_ker, localization_to_quotient_fraction, localization_lift_mk, div_eq_zero_iff] at hl
  have ha : eval₂Hom z.φ x a = 0 := by
    rcases hl with h | h
    · exact RingHom.mem_ker.mp (hq ((embedding_eq_zero_iff z q a).mp h))
    · exact absurd h (right_tensor_embedding_is_unit z hq s).ne_zero
  rw [RingHom.mem_ker, localized_eval, localization_lift_mk, ha, zero_div]

def lift_of_relations (hq : q ≤ polynomial_relation_ideal_1 z x) : FieldValuedPoint (FractionRing (MvPolynomial ι z.A ⧸ q)) F where
  A := (localization_to_quotient_fraction z hq).range
  φ := (Ideal.Quotient.lift _ (localized_eval z x) fun _ h =>
      RingHom.mem_ker.mp (localization_kernel_le_eval_kernel z hq h)).comp
    (RingHom.quotientKerEquivRange (localization_to_quotient_fraction z hq)).symm.toRingHom

theorem localization_image_mem_relation_ring (hq : q ≤ polynomial_relation_ideal_1 z x) (l : Localization.AtPrime (polynomial_relation_ideal_1 z x)) :
    localization_to_quotient_fraction z hq l ∈ (lift_of_relations z hq).A :=
  ⟨l, rfl⟩

theorem localization_quotient_eval (hq : q ≤ polynomial_relation_ideal_1 z x) (l : Localization.AtPrime (polynomial_relation_ideal_1 z x)) :
    (lift_of_relations z hq).val (localization_to_quotient_fraction z hq l) = localized_eval z x l := by
  simp only [FieldValuedPoint.val, localization_image_mem_relation_ring z hq l, ↓reduceDIte]
  have h : (RingHom.quotientKerEquivRange (localization_to_quotient_fraction z hq)).symm
      ⟨localization_to_quotient_fraction z hq l, localization_image_mem_relation_ring z hq l⟩ =
      Ideal.Quotient.mk _ l := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  change Ideal.Quotient.lift _ (localized_eval z x)
      (fun _ h => RingHom.mem_ker.mp (localization_kernel_le_eval_kernel z hq h))
    ((RingHom.quotientKerEquivRange (localization_to_quotient_fraction z hq)).symm ⟨localization_to_quotient_fraction z hq l, _⟩) = _
  rw [h]
  exact Ideal.Quotient.lift_mk _ _ _

theorem charted_deformation_lift (hq : q ≤ polynomial_relation_ideal_1 z x) : ChartedDeformationData (lift_of_relations z hq) := by
  rintro _ ⟨l, rfl⟩ wed_100
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (polynomial_relation_ideal_1 z x).primeCompl l
  rw [localization_quotient_eval, localized_eval, localization_lift_mk, div_ne_zero_iff] at wed_100
  have ha : a ∈ (polynomial_relation_ideal_1 z x).primeCompl := fun h => wed_100.1 (RingHom.mem_ker.mp h)
  refine ⟨IsLocalization.mk' _ (s : MvPolynomial ι z.A) ⟨a, ha⟩, ?_⟩
  simp only [localization_to_quotient_fraction, localization_lift_mk, inv_div]

end independent_generating_coordinates

open independent_generating_coordinates in
theorem intermediate_polynomial_bound_holds : independent_generating_coordinates := by
  intro K F ι _ _ _ _ _ z T x q hq hK h_loc_17231 hT
  have := hq
  have := monic_irreducible_fraction_field_criterion z hK
  have hC := fraction_embedding_comp_constant_injective hT
  let _ : Algebra K (FractionRing (MvPolynomial ι z.A ⧸ q)) := (function_field_pullback z q hC).toAlgebra
  have exi_115 : ∀ r, eval₂ ((algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype)
      (fun i => right_tensor_fraction_embedding z q (X i)) r = right_tensor_fraction_embedding z q r := eval_fraction_embedding z q hC
  refine ⟨FractionRing (MvPolynomial ι z.A ⧸ q), inferInstance, (function_field_pullback z q hC).toAlgebra,
    fun i => right_tensor_fraction_embedding z q (X i), lift_of_relations z h_loc_17231, charted_deformation_lift z h_loc_17231, fun f hf => ?_,
        fun i => ?_,
    fun r hr => by rw [exi_115, embedding_eq_zero_iff]; exact hr, ?_, ?_⟩
  · have e : algebraMap K _ f = localization_to_quotient_fraction z h_loc_17231
        (algebraMap (MvPolynomial ι z.A) (Localization.AtPrime (polynomial_relation_ideal_1 z x)) (C ⟨f, hf⟩)) := by
      rw [localization_to_quotient_fraction, IsLocalization.lift_eq]
      exact function_field_pullback_const z q hC ⟨f, hf⟩
    rw [e]
    refine ⟨localization_image_mem_relation_ring z h_loc_17231 _, ?_⟩
    rw [localization_quotient_eval, localized_eval, IsLocalization.lift_eq]
    simp [FieldValuedPoint.val, hf]
  · have e : right_tensor_fraction_embedding z q (X i) = localization_to_quotient_fraction z h_loc_17231
        (algebraMap (MvPolynomial ι z.A) (Localization.AtPrime (polynomial_relation_ideal_1 z x)) (X i)) := by
      rw [localization_to_quotient_fraction, IsLocalization.lift_eq]
    change right_tensor_fraction_embedding z q (X i) ∈ (lift_of_relations z h_loc_17231).A ∧ (lift_of_relations z h_loc_17231).val (right_tensor_fraction_embedding z q (X i)) = x i
    rw [e]
    refine ⟨localization_image_mem_relation_ring z h_loc_17231 _, ?_⟩
    rw [localization_quotient_eval, localized_eval, IsLocalization.lift_eq]
    simp
  · have tower_1 : IsScalarTower z.A K (FractionRing (MvPolynomial ι z.A ⧸ q)) :=
      IsScalarTower.of_algebraMap_eq fun a => by
        rw [RingHom.algebraMap_toAlgebra, show algebraMap z.A K a = a from rfl, function_field_pullback_const,
          IsScalarTower.algebraMap_apply z.A (MvPolynomial ι z.A ⧸ q)]
        rfl
    have halg : algebraMap z.A (FractionRing (MvPolynomial ι z.A ⧸ q)) =
        (algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype :=
      IsScalarTower.algebraMap_eq z.A K _
    have : Algebra.IsAlgebraic z.A K :=
      (IsFractionRing.comap_isAlgebraic_iff (A := z.A) (K := K) (C := K)).mpr inferInstance
    refine AlgebraicIndependent.extendScalars (R := z.A) K ?_
    rw [algebraicIndependent_iff]
    intro p hp
    refine hT p ((embedding_eq_zero_iff z q _).mp ?_)
    rw [← hp, ← exi_115, show (fun t : T => right_tensor_fraction_embedding z q (X (t : ι))) =
        (fun i => right_tensor_fraction_embedding z q (X i)) ∘ Subtype.val
      from rfl, ← aeval_rename, aeval_def, halg]
  · have hmem : ∀ r, right_tensor_fraction_embedding z q r ∈ IntermediateField.adjoin K
        (Set.range fun i => right_tensor_fraction_embedding z q (X i)) := by
      intro r
      rw [← exi_115]
      induction r using MvPolynomial.induction_on with
      | C a => simp
      | add p p' h h' => rw [eval₂_add]; exact add_mem h h'
      | mul_X p i h =>
        rw [eval₂_mul, eval₂_X]
        exact mul_mem h (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    rw [eq_top_iff]
    intro y _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι z.A ⧸ q) y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact div_mem (hmem a) (hmem b)

end w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
