import Mathlib

open scoped TensorProduct

namespace SchemeGeometry_7
namespace PolynomialAlgebraData

universe u

section Data

variable {S R B : Type u} [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] {ι σ : Type} [Finite σ]
  (hsurj : Function.Surjective (algebraMap S R))
  (P : Algebra.SubmersivePresentation R B ι σ)

noncomputable def coordinate_poly (j : σ) : MvPolynomial ι S :=
  Function.surjInv (MvPolynomial.map_surjective (algebraMap S R) hsurj) (P.relation j)

theorem map_coordinate_poly (j : σ) :
    MvPolynomial.map (algebraMap S R) (coordinate_poly hsurj P j) = P.relation j :=
  Function.surjInv_eq (MvPolynomial.map_surjective (algebraMap S R) hsurj) (P.relation j)

abbrev polynomial_parameter_space_3 : Type u :=
  MvPolynomial ι S ⧸ Ideal.span (Set.range (coordinate_poly hsurj P))

private theorem polynomial_base_change_on_variables :
    Function.Surjective
      ⇑(MvPolynomial.aeval (fun i : ι =>
          Ideal.Quotient.mk (Ideal.span (Set.range (coordinate_poly hsurj P))) (MvPolynomial.X i)) :
        MvPolynomial ι S →ₐ[S] polynomial_parameter_space_3 hsurj P) := by
  have h_loc_5482 : (MvPolynomial.aeval (fun i : ι =>
      Ideal.Quotient.mk (Ideal.span (Set.range (coordinate_poly hsurj P))) (MvPolynomial.X i)) :
        MvPolynomial ι S →ₐ[S] polynomial_parameter_space_3 hsurj P) =
      Ideal.Quotient.mkₐ S (Ideal.span (Set.range (coordinate_poly hsurj P))) :=
    MvPolynomial.algHom_ext (fun i => by simp)
  have h : ∀ q : MvPolynomial ι S,
      (MvPolynomial.aeval (fun i : ι =>
        Ideal.Quotient.mk (Ideal.span (Set.range (coordinate_poly hsurj P))) (MvPolynomial.X i)) :
        MvPolynomial ι S →ₐ[S] polynomial_parameter_space_3 hsurj P) q =
      Ideal.Quotient.mk (Ideal.span (Set.range (coordinate_poly hsurj P))) q := by
    intro q
    rw [h_loc_5482]
    rfl
  intro x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨q, h q⟩

noncomputable def quotient_algebra_generators : Algebra.Generators S (polynomial_parameter_space_3 hsurj P) ι where
  val i := Ideal.Quotient.mk (Ideal.span (Set.range (coordinate_poly hsurj P))) (MvPolynomial.X i)
  σ' := Function.surjInv (polynomial_base_change_on_variables hsurj P)
  aeval_val_σ' := Function.surjInv_eq (polynomial_base_change_on_variables hsurj P)

private theorem span_coordinate_polys_eq_kernel :
    Ideal.span (Set.range (coordinate_poly hsurj P)) = (quotient_algebra_generators hsurj P).ker := by
  have com_102 : (quotient_algebra_generators hsurj P).val =
      fun i : ι => Ideal.Quotient.mk (Ideal.span (Set.range (coordinate_poly hsurj P)))
        (MvPolynomial.X i) := rfl
  have h : (MvPolynomial.aeval (quotient_algebra_generators hsurj P).val :
        MvPolynomial ι S →ₐ[S] polynomial_parameter_space_3 hsurj P) =
      Ideal.Quotient.mkₐ S (Ideal.span (Set.range (coordinate_poly hsurj P))) :=
    MvPolynomial.algHom_ext fun i => by
      simp [com_102]
  have hq : ∀ q : MvPolynomial ι S,
      (MvPolynomial.aeval (quotient_algebra_generators hsurj P).val) q =
        Ideal.Quotient.mk (Ideal.span (Set.range (coordinate_poly hsurj P))) q :=
    fun q => DFunLike.congr_fun h q
  refine Ideal.ext fun q => ?_
  have hmem : q ∈ (quotient_algebra_generators hsurj P).ker ↔
      (MvPolynomial.aeval (quotient_algebra_generators hsurj P).val) q = 0 := Iff.rfl
  rw [hmem, hq q, Ideal.Quotient.eq_zero_iff_mem]

noncomputable def induced_polynomial_presentation : Algebra.Presentation S (polynomial_parameter_space_3 hsurj P) ι σ where
  toGenerators := quotient_algebra_generators hsurj P
  relation := coordinate_poly hsurj P
  span_range_relation_eq_ker := span_coordinate_polys_eq_kernel hsurj P

noncomputable def induced_pre_submersive_presentation :
    Algebra.PreSubmersivePresentation S (polynomial_parameter_space_3 hsurj P) ι σ where
  toPresentation := induced_polynomial_presentation hsurj P
  map := P.map
  map_inj := P.map_inj

@[simp] theorem induced_presentation_relation (j : σ) :
    (induced_pre_submersive_presentation hsurj P).relation j = coordinate_poly hsurj P j := rfl

@[simp] theorem induced_presentation_map :
    (induced_pre_submersive_presentation hsurj P).map = P.map := rfl

abbrev polynomial_carrier : Type u := Localization.Away (induced_pre_submersive_presentation hsurj P).jacobian

private theorem localized_jacobian_is_unit :
    IsUnit (Algebra.PreSubmersivePresentation.comp
      (Algebra.PreSubmersivePresentation.localizationAway (S := polynomial_carrier hsurj P)
        (induced_pre_submersive_presentation hsurj P).jacobian) (induced_pre_submersive_presentation hsurj P)).jacobian := by
  rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
    Algebra.smul_def]
  exact (IsLocalization.Away.algebraMap_isUnit (S := polynomial_carrier hsurj P)
      (induced_pre_submersive_presentation hsurj P).jacobian).mul
    (Algebra.SubmersivePresentation.localizationAway (S := polynomial_carrier hsurj P)
      (induced_pre_submersive_presentation hsurj P).jacobian).jacobian_isUnit

noncomputable def lift_submersive_presentation :
    Algebra.SubmersivePresentation S (polynomial_carrier hsurj P) (Unit ⊕ ι) (Unit ⊕ σ) where
  toPreSubmersivePresentation :=
    Algebra.PreSubmersivePresentation.comp
      (Algebra.PreSubmersivePresentation.localizationAway (S := polynomial_carrier hsurj P)
        (induced_pre_submersive_presentation hsurj P).jacobian) (induced_pre_submersive_presentation hsurj P)
  jacobian_isUnit := localized_jacobian_is_unit hsurj P

theorem polynomial_carrier_standard_smooth [Finite ι] :
    Algebra.IsStandardSmooth S (polynomial_carrier hsurj P) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype σ := Fintype.ofFinite σ
  exact ⟨Unit ⊕ ι, Unit ⊕ σ, inferInstance, inferInstance, ⟨lift_submersive_presentation hsurj P⟩⟩

noncomputable def polynomial_base_change_map :
    MvPolynomial ι R →ₐ[R] R ⊗[S] polynomial_carrier hsurj P :=
  MvPolynomial.aeval fun i : ι =>
    (1 : R) ⊗ₜ[S] (algebraMap (polynomial_parameter_space_3 hsurj P) (polynomial_carrier hsurj P)
      (Ideal.Quotient.mk (Ideal.span (Set.range (coordinate_poly hsurj P))) (MvPolynomial.X i)))

private theorem coordinate_quotient_lift (f : MvPolynomial ι S) :
    polynomial_base_change_map hsurj P (MvPolynomial.map (algebraMap S R) f) =
      (1 : R) ⊗ₜ[S] (algebraMap (polynomial_parameter_space_3 hsurj P) (polynomial_carrier hsurj P)
        (Ideal.Quotient.mk (Ideal.span (Set.range (coordinate_poly hsurj P))) f)) := by
  induction f using MvPolynomial.induction_on
  next a =>
    have hI : Ideal.Quotient.mk (Ideal.span (Set.range (coordinate_poly hsurj P)))
        (MvPolynomial.C a) = algebraMap S (polynomial_parameter_space_3 hsurj P) a := by
      rw [← MvPolynomial.algebraMap_eq]
      exact (Ideal.Quotient.mkₐ S (Ideal.span (Set.range (coordinate_poly hsurj P)))).commutes a
    have hL : polynomial_base_change_map hsurj P (MvPolynomial.map (algebraMap S R) (MvPolynomial.C a))
        = algebraMap S (R ⊗[S] polynomial_carrier hsurj P) a := by
      rw [MvPolynomial.map_C]
      simp only [polynomial_base_change_map, MvPolynomial.aeval_C]
      rw [← IsScalarTower.algebraMap_apply S R (R ⊗[S] polynomial_carrier hsurj P) a]
    rw [hL, hI, ← IsScalarTower.algebraMap_apply S (polynomial_parameter_space_3 hsurj P) (polynomial_carrier hsurj P) a,
      Algebra.algebraMap_eq_smul_one a, Algebra.algebraMap_eq_smul_one a,
      Algebra.TensorProduct.one_def, TensorProduct.tmul_smul]
  next p q hp hq =>
    simp [hp, hq, TensorProduct.tmul_add]
  next p i hp =>
    have hX : polynomial_base_change_map hsurj P (MvPolynomial.X i)
        = (1 : R) ⊗ₜ[S] (algebraMap (polynomial_parameter_space_3 hsurj P) (polynomial_carrier hsurj P)
            (Ideal.Quotient.mk (Ideal.span (Set.range (coordinate_poly hsurj P)))
              (MvPolynomial.X i))) := by
      simp [polynomial_base_change_map]
    simp [hp, hX, Algebra.TensorProduct.tmul_mul_tmul]

private theorem base_change_relation_eq_zero (j : σ) :
    polynomial_base_change_map hsurj P (P.relation j) = 0 := by
  have hz : Ideal.Quotient.mk (Ideal.span (Set.range (coordinate_poly hsurj P)))
      (coordinate_poly hsurj P j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))
  have h := coordinate_quotient_lift hsurj P (coordinate_poly hsurj P j)
  rw [map_coordinate_poly hsurj P j, hz] at h
  simpa using h

private theorem base_change_eq_zero_of_aeval_eq_zero (q : MvPolynomial ι R)
    (hq : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q = 0) :
    polynomial_base_change_map hsurj P q = 0 := by
  have hmem : q ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hq
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (polynomial_base_change_map hsurj P : MvPolynomial ι R →+* R ⊗[S] polynomial_carrier hsurj P) := by
    rw [Ideal.span_le]
    rintro x ⟨j, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.coe_toRingHom]
    exact base_change_relation_eq_zero hsurj P j
  simpa only [RingHom.mem_ker, AlgHom.coe_toRingHom] using hsub hmem

private theorem base_change_section_one :
    polynomial_base_change_map hsurj P (P.σ' 1) = 1 := by
  have h1 : (MvPolynomial.aeval P.val) (P.σ' (1 : B) - 1) = 0 := by
    rw [map_sub, map_one, P.aeval_val_σ' 1, sub_self]
  have hA : P.σ' (1 : B) - 1 ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h1
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (polynomial_base_change_map hsurj P).toRingHom := by
    rw [Ideal.span_le]
    intro x hx
    obtain ⟨j, rfl⟩ := hx
    exact base_change_relation_eq_zero hsurj P j
  have h0 : polynomial_base_change_map hsurj P (P.σ' (1 : B) - 1) = 0 :=
    RingHom.mem_ker.mp (hsub hA)
  rw [map_sub, map_one] at h0
  linear_combination h0

private theorem base_change_section_mul (x y : B) :
    polynomial_base_change_map hsurj P (P.σ' (x * y)) =
      polynomial_base_change_map hsurj P (P.σ' x) * polynomial_base_change_map hsurj P (P.σ' y) := by
  have exists_det_difference_representation : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (P.σ' (x * y) - P.σ' x * P.σ' y) = 0 := by
    simp [P.aeval_val_σ']
  have h := base_change_eq_zero_of_aeval_eq_zero hsurj P _ exists_det_difference_representation
  rw [map_sub, map_mul] at h
  linear_combination h

private theorem base_change_section_zero :
    polynomial_base_change_map hsurj P (P.σ' 0) = 0 := by
  have hrel : ∀ j : σ, polynomial_base_change_map hsurj P (P.relation j) = 0 := by
    intro j
    have hq : Ideal.Quotient.mk (Ideal.span (Set.range (coordinate_poly hsurj P)))
        (coordinate_poly hsurj P j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
    rw [← map_coordinate_poly hsurj P j, coordinate_quotient_lift]
    simp [hq]
  have h0 : (MvPolynomial.aeval P.val) (P.σ' (0 : B)) = 0 := P.aeval_val_σ' 0
  have hmem : P.σ' (0 : B) ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h0
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (polynomial_base_change_map hsurj P).toRingHom := by
    rw [Ideal.span_le]
    rintro x ⟨j, rfl⟩
    exact SetLike.mem_coe.mpr (RingHom.mem_ker.mpr (hrel j))
  exact RingHom.mem_ker.mp (hsub hmem)

private theorem base_change_section_add (x y : B) :
    polynomial_base_change_map hsurj P (P.σ' (x + y)) =
      polynomial_base_change_map hsurj P (P.σ' x) + polynomial_base_change_map hsurj P (P.σ' y) := by
  have h1 : (MvPolynomial.aeval P.val) (P.σ' (x + y) - (P.σ' x + P.σ' y)) = 0 := by
    rw [map_sub, map_add, P.aeval_val_σ' (x + y), P.aeval_val_σ' x, P.aeval_val_σ' y, sub_self]
  have hA : P.σ' (x + y) - (P.σ' x + P.σ' y) ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h1
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (polynomial_base_change_map hsurj P).toRingHom := by
    rw [Ideal.span_le]
    intro z hz
    obtain ⟨j, rfl⟩ := hz
    exact base_change_relation_eq_zero hsurj P j
  have h0 : polynomial_base_change_map hsurj P (P.σ' (x + y) - (P.σ' x + P.σ' y)) = 0 :=
    RingHom.mem_ker.mp (hsub hA)
  rw [map_sub, map_add] at h0
  linear_combination h0

private theorem base_change_section_algebra_map (r : R) :
    polynomial_base_change_map hsurj P (P.σ' (algebraMap R B r)) =
      algebraMap R (R ⊗[S] polynomial_carrier hsurj P) r := by
  have h1 : (MvPolynomial.aeval P.val) (P.σ' (algebraMap R B r) - MvPolynomial.C r) = 0 := by
    rw [map_sub, P.aeval_val_σ' (algebraMap R B r), MvPolynomial.aeval_C, sub_self]
  have hA : P.σ' (algebraMap R B r) - MvPolynomial.C r ∈
      Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h1
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (polynomial_base_change_map hsurj P).toRingHom := by
    rw [Ideal.span_le]
    intro z hz
    obtain ⟨j, rfl⟩ := hz
    exact base_change_relation_eq_zero hsurj P j
  have h0 : polynomial_base_change_map hsurj P (P.σ' (algebraMap R B r) - MvPolynomial.C r) = 0 :=
    RingHom.mem_ker.mp (hsub hA)
  have hC : polynomial_base_change_map hsurj P (MvPolynomial.C r) =
      algebraMap R (R ⊗[S] polynomial_carrier hsurj P) r := by
    have h_loc_22746 := (polynomial_base_change_map hsurj P).commutes r
    rwa [MvPolynomial.algebraMap_eq] at h_loc_22746
  rw [map_sub, hC] at h0
  linear_combination h0

noncomputable def tensor_polynomial_algebra_map : B →ₐ[R] R ⊗[S] polynomial_carrier hsurj P where
  toFun b := polynomial_base_change_map hsurj P (P.σ' b)
  map_one' := base_change_section_one hsurj P
  map_mul' := base_change_section_mul hsurj P
  map_zero' := base_change_section_zero hsurj P
  map_add' := base_change_section_add hsurj P
  commutes' := base_change_section_algebra_map hsurj P

theorem base_change_aeval (q : MvPolynomial ι R) :
    tensor_polynomial_algebra_map hsurj P (MvPolynomial.aeval P.val q) = polynomial_base_change_map hsurj P q := by
  have exists_det_difference_representation : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (P.σ' ((MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q) - q) = 0 := by
    rw [map_sub, P.aeval_val_σ', sub_self]
  have h := base_change_eq_zero_of_aeval_eq_zero hsurj P _ exists_det_difference_representation
  rw [map_sub] at h
  have hf : tensor_polynomial_algebra_map hsurj P ((MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q)
      = polynomial_base_change_map hsurj P
          (P.σ' ((MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q)) := rfl
  rw [hf]
  linear_combination h

section Tower

variable [Algebra S B] [IsScalarTower S R B]

theorem aeval_eq_zero_of_mem_relation_span (q : MvPolynomial ι S)
    (hq : q ∈ Ideal.span (Set.range (coordinate_poly hsurj P))) :
    (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) q = 0 := by
  have hsub : Ideal.span (Set.range (coordinate_poly hsurj P)) ≤
      RingHom.ker (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B).toRingHom := by
    rw [Ideal.span_le]
    rintro x ⟨j, rfl⟩
    have hmem : P.relation j ∈ Ideal.span (Set.range P.relation) :=
      Ideal.subset_span ⟨j, rfl⟩
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val] at hmem
    have h0 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) (P.relation j) = 0 := by
      simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hmem
    have h1 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
        (MvPolynomial.map (algebraMap S R) (coordinate_poly hsurj P j)) =
          (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) (coordinate_poly hsurj P j) := by
      rw [MvPolynomial.aeval_map_algebraMap]
    rw [map_coordinate_poly hsurj P j] at h1
    have h2 : (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B)
        (coordinate_poly hsurj P j) = 0 := by
      rw [← h1]
      exact h0
    simpa only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] using h2
  simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hsub hq

noncomputable def polynomial_presentation_hom : polynomial_parameter_space_3 hsurj P →ₐ[S] B :=
  Ideal.Quotient.liftₐ (Ideal.span (Set.range (coordinate_poly hsurj P)))
    (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B)
    (aeval_eq_zero_of_mem_relation_span hsurj P)

@[simp] theorem local_ideal_lift_mk (q : MvPolynomial ι S) :
    polynomial_presentation_hom hsurj P
        (Ideal.Quotient.mk (Ideal.span (Set.range (coordinate_poly hsurj P))) q) =
      (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) q := rfl

private theorem is_unit_map_jacobian_1 :
    IsUnit ((polynomial_presentation_hom hsurj P).toRingHom (induced_pre_submersive_presentation hsurj P).jacobian) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  have com_102 : (induced_pre_submersive_presentation hsurj P).val =
      fun i : ι => Ideal.Quotient.mk (Ideal.span (Set.range (coordinate_poly hsurj P)))
        (MvPolynomial.X i) := rfl
  have uniform_intermediate_valuation_condition_1 : ∀ q : MvPolynomial ι S,
      (MvPolynomial.aeval (induced_pre_submersive_presentation hsurj P).val) q =
        Ideal.Quotient.mk (Ideal.span (Set.range (coordinate_poly hsurj P))) q := by
    have h : (MvPolynomial.aeval (induced_pre_submersive_presentation hsurj P).val :
          MvPolynomial ι S →ₐ[S] polynomial_parameter_space_3 hsurj P) =
        Ideal.Quotient.mkₐ S (Ideal.span (Set.range (coordinate_poly hsurj P))) :=
      MvPolynomial.algHom_ext fun i => by simp [com_102]
    exact fun q => DFunLike.congr_fun h q
  have h_loc_21243 : ∀ a b : σ,
      MvPolynomial.map (algebraMap S R) ((induced_pre_submersive_presentation hsurj P).jacobiMatrix a b)
        = P.jacobiMatrix a b := by
    intro a b
    rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply,
      Algebra.PreSubmersivePresentation.jacobiMatrix_apply, induced_presentation_map,
      induced_presentation_relation, ← MvPolynomial.pderiv_map, map_coordinate_poly]
  have h1 : (induced_pre_submersive_presentation hsurj P).jacobiMatrix.map
      (MvPolynomial.map (algebraMap S R)) = P.jacobiMatrix := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.map_apply]
    exact h_loc_21243 a b
  have dif_105 : MvPolynomial.map (algebraMap S R)
      ((induced_pre_submersive_presentation hsurj P).jacobiMatrix.det) = P.jacobiMatrix.det := by
    calc MvPolynomial.map (algebraMap S R) ((induced_pre_submersive_presentation hsurj P).jacobiMatrix.det)
        = ((induced_pre_submersive_presentation hsurj P).jacobiMatrix.map
            (MvPolynomial.map (algebraMap S R))).det := RingHom.map_det ..
      _ = P.jacobiMatrix.det := by rw [h1]
  have h_mem_2158 : (induced_pre_submersive_presentation hsurj P).jacobian =
      Ideal.Quotient.mk (Ideal.span (Set.range (coordinate_poly hsurj P)))
        ((induced_pre_submersive_presentation hsurj P).jacobiMatrix.det) := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    exact uniform_intermediate_valuation_condition_1 _
  have h_lt_840 : P.jacobian =
      (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) P.jacobiMatrix.det := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
      Algebra.Generators.algebraMap_apply]
  have h2 : IsUnit (polynomial_presentation_hom hsurj P ((induced_pre_submersive_presentation hsurj P).jacobian)) := by
    have hlo_102 : polynomial_presentation_hom hsurj P ((induced_pre_submersive_presentation hsurj P).jacobian) = P.jacobian := by
      rw [h_mem_2158, local_ideal_lift_mk, h_lt_840, ← dif_105]
      simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      rw [← IsScalarTower.algebraMap_eq S R B]
    rw [hlo_102]
    exact P.jacobian_isUnit
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using h2

private theorem local_lift_algebra_map (s : S) :
    ((IsLocalization.Away.lift (induced_pre_submersive_presentation hsurj P).jacobian
        (is_unit_map_jacobian_1 hsurj P) : polynomial_carrier hsurj P →+* B))
      (algebraMap S (polynomial_carrier hsurj P) s) = algebraMap S B s := by
  have h : ∀ x : polynomial_parameter_space_3 hsurj P,
      ((IsLocalization.Away.lift (induced_pre_submersive_presentation hsurj P).jacobian
          (is_unit_map_jacobian_1 hsurj P) : polynomial_carrier hsurj P →+* B))
        (algebraMap (polynomial_parameter_space_3 hsurj P) (polynomial_carrier hsurj P) x) =
        (polynomial_presentation_hom hsurj P).toRingHom x := by
    intro x
    exact IsLocalization.lift_eq ..
  rw [IsScalarTower.algebraMap_apply S (polynomial_parameter_space_3 hsurj P) (polynomial_carrier hsurj P) s, h]
  exact (polynomial_presentation_hom hsurj P).commutes s

noncomputable def local_ideal_lift : polynomial_carrier hsurj P →ₐ[S] B :=
  { (IsLocalization.Away.lift (induced_pre_submersive_presentation hsurj P).jacobian
      (is_unit_map_jacobian_1 hsurj P) : polynomial_carrier hsurj P →+* B) with
    commutes' := local_lift_algebra_map hsurj P }

theorem polynomial_carrier_apply (x : polynomial_parameter_space_3 hsurj P) :
    local_ideal_lift hsurj P (algebraMap (polynomial_parameter_space_3 hsurj P) (polynomial_carrier hsurj P) x) =
      polynomial_presentation_hom hsurj P x := by
  have h : local_ideal_lift hsurj P (algebraMap (polynomial_parameter_space_3 hsurj P) (polynomial_carrier hsurj P) x) =
      (IsLocalization.Away.lift (induced_pre_submersive_presentation hsurj P).jacobian
        (is_unit_map_jacobian_1 hsurj P) : polynomial_carrier hsurj P →+* B)
        (algebraMap (polynomial_parameter_space_3 hsurj P) (polynomial_carrier hsurj P) x) := rfl
  rw [h]
  simp only [IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

theorem local_ideal_lift_surjective : Function.Surjective (local_ideal_lift hsurj P) := by
  intro b
  obtain ⟨p, hp⟩ := MvPolynomial.map_surjective (algebraMap S R) hsurj (P.σ' b)
  have h1 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (MvPolynomial.map (algebraMap S R) p) =
        (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) p := by
    rw [MvPolynomial.aeval_map_algebraMap]
  refine ⟨algebraMap (polynomial_parameter_space_3 hsurj P) (polynomial_carrier hsurj P)
    (Ideal.Quotient.mk (Ideal.span (Set.range (coordinate_poly hsurj P))) p), ?_⟩
  rw [polynomial_carrier_apply, local_ideal_lift_mk, ← h1, hp]
  exact P.aeval_val_σ' b

noncomputable def base_change_order_hom : (R ⊗[S] polynomial_carrier hsurj P) →ₐ[R] B :=
  Algebra.TensorProduct.lift (Algebra.ofId R B) (local_ideal_lift hsurj P)
    (fun _ _ => Commute.all _ _)

private theorem base_change_lift_polynomial (q : polynomial_parameter_space_3 hsurj P) :
    tensor_polynomial_algebra_map hsurj P (polynomial_presentation_hom hsurj P q) =
      (1 : R) ⊗ₜ[S] (algebraMap (polynomial_parameter_space_3 hsurj P) (polynomial_carrier hsurj P) q) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  have h1 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (MvPolynomial.map (algebraMap S R) p) =
        (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) p := by
    rw [MvPolynomial.aeval_map_algebraMap]
  rw [local_ideal_lift_mk, ← h1, base_change_aeval]
  exact coordinate_quotient_lift hsurj P p

private theorem base_change_local_lift (x : polynomial_carrier hsurj P) :
    tensor_polynomial_algebra_map hsurj P (local_ideal_lift hsurj P x) = (1 : R) ⊗ₜ[S] x := by
  have key : (tensor_polynomial_algebra_map hsurj P).toRingHom.comp (local_ideal_lift hsurj P).toRingHom =
      (Algebra.TensorProduct.includeRight :
        polynomial_carrier hsurj P →ₐ[S] R ⊗[S] polynomial_carrier hsurj P).toRingHom := by
    refine IsLocalization.ringHom_ext
      (Submonoid.powers (induced_pre_submersive_presentation hsurj P).jacobian) ?_
    refine RingHom.ext fun q => ?_
    have h := base_change_lift_polynomial hsurj P q
    rw [← polynomial_carrier_apply hsurj P q] at h
    exact h
  exact DFunLike.congr_fun key x

theorem polynomial_base_change_bijective : Function.Bijective (base_change_order_hom hsurj P) := by
  constructor
  · have hleft : Function.LeftInverse (tensor_polynomial_algebra_map hsurj P) (base_change_order_hom hsurj P) := by
      intro t
      refine TensorProduct.induction_on
        (motive := fun t => tensor_polynomial_algebra_map hsurj P (base_change_order_hom hsurj P t) = t) t ?_ ?_ ?_
      · simp
      · intro r x
        have h1 : base_change_order_hom hsurj P (r ⊗ₜ[S] x)
            = algebraMap R B r * local_ideal_lift hsurj P x := by
          simp only [base_change_order_hom, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
        have h2 : tensor_polynomial_algebra_map hsurj P (algebraMap R B r)
            = r ⊗ₜ[S] (1 : polynomial_carrier hsurj P) := (tensor_polynomial_algebra_map hsurj P).commutes r
        rw [h1, map_mul, h2, base_change_local_lift,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      · intro a b ha hb
        rw [map_add, map_add, ha, hb]
    exact hleft.injective
  · intro b
    obtain ⟨x, hx⟩ := local_ideal_lift_surjective hsurj P b
    refine ⟨(1 : R) ⊗ₜ[S] x, ?_⟩
    rw [← hx]
    simp only [base_change_order_hom, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

noncomputable def tensor_carrier_equiv : (R ⊗[S] polynomial_carrier hsurj P) ≃ₐ[R] B :=
  AlgEquiv.ofBijective (base_change_order_hom hsurj P) (polynomial_base_change_bijective hsurj P)

theorem base_change_one_tmul (b' : polynomial_carrier hsurj P) :
    tensor_carrier_equiv hsurj P (1 ⊗ₜ[S] b') = local_ideal_lift hsurj P b' := by
  have h : tensor_carrier_equiv hsurj P (1 ⊗ₜ[S] b')
      = (Algebra.ofId R B) (1 : R) * local_ideal_lift hsurj P b' := rfl
  rw [h, map_one, one_mul]

end Tower

end Data

section Statement

variable (S R B : Type u) [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] [Algebra S B] [IsScalarTower S R B]

theorem exists_standard_smooth_lift [Algebra.IsStandardSmooth R B]
    (hsurj : Function.Surjective (algebraMap S R)) :
    ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra S B') (f : B' →ₐ[S] B),
      Algebra.IsStandardSmooth S B' ∧ Function.Surjective f ∧
        ∃ e : (R ⊗[S] B') ≃ₐ[R] B, ∀ b' : B', e (1 ⊗ₜ[S] b') = f b' := by
  obtain ⟨ι, σ, hι, hσ, ⟨P⟩⟩ := ‹Algebra.IsStandardSmooth R B›
  have : Finite ι := hσ
  have : Finite σ := hι
  exact ⟨polynomial_carrier hsurj P, inferInstance, inferInstance, local_ideal_lift hsurj P,
    polynomial_carrier_standard_smooth hsurj P, local_ideal_lift_surjective hsurj P,
    tensor_carrier_equiv hsurj P, base_change_one_tmul hsurj P⟩

end Statement

end PolynomialAlgebraData
end SchemeGeometry_7
