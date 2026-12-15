module

public import P.PartialPolynomialTransform_M48761
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.Ideal.GoingDown

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
open MvPolynomial

namespace subprime_avoiding_renamed_polynomials

variable {ι A : Type} [DecidableEq ι] [CommRing A] (T : Finset ι)

def split_variables_hom_1 : ι ≃ {l // l ∉ T} ⊕ T :=
  (Equiv.sumCompl (· ∈ T)).symm.trans (Equiv.sumComm _ _)

lemma split_variables_outside (j : {l // l ∉ T}) : split_variables_hom_1 T j.1 = Sum.inl j := by
  simp [split_variables_hom_1, Equiv.sumCompl_symm_apply_of_neg, j.2]

lemma split_variables_inside (t : T) : split_variables_hom_1 T t.1 = Sum.inr t := by
  simp [split_variables_hom_1, Equiv.sumCompl_symm_apply_of_pos, t.2]

def split : MvPolynomial ι A ≃ₐ[A] MvPolynomial {l // l ∉ T} (MvPolynomial T A) :=
  (renameEquiv A (split_variables_hom_1 T)).trans (sumAlgEquiv A _ _)

lemma split_rename_subtype_eq_const (f : MvPolynomial T A) : split T (rename Subtype.val f) = C f := by
  have h : ((split T).toAlgHom.comp (rename Subtype.val) : MvPolynomial T A →ₐ[A] _) =
      IsScalarTower.toAlgHom A (MvPolynomial T A) _ := by
    ext t
    simp [split, split_variables_inside, sumAlgEquiv_X_inr]
  simpa using congr($h f)

lemma pderiv_split (j : {l // l ∉ T}) (p : MvPolynomial ι A) :
    pderiv j (split T p) = split T (pderiv (j : ι) p) := by
  simp only [split, AlgEquiv.trans_apply, renameEquiv_apply, pderiv_sumAlgEquiv]
  rw [← split_variables_outside, pderiv_rename (split_variables_hom_1 T).injective]

variable [Fintype ι] (ρ : ι → MvPolynomial ι A)

def equations (i : {l // l ∉ T}) : MvPolynomial {l // l ∉ T} (MvPolynomial T A) :=
  split T (ρ i)

abbrev polynomial_data_2 := MvPolynomial {l // l ∉ T} (MvPolynomial T A) ⧸ Ideal.span (Set.range (equations T ρ))

def bounded_frame_of_valuation_eq : Algebra.PreSubmersivePresentation (MvPolynomial T A) (polynomial_data_2 T ρ) {l // l ∉ T} {l // l ∉ T} :=
  .naive id Function.injective_id

lemma jacobian_eq_quotient_split :
    (bounded_frame_of_valuation_eq T ρ).jacobian = Ideal.Quotient.mk _ (split T (partial_polynomial_transform T ρ)) := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  have hM : (bounded_frame_of_valuation_eq T ρ).jacobiMatrix =
      (Matrix.map (fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)) (split T)).transpose := by
    ext i j : 1
    change _ = split T (pderiv (i : ι) (ρ j))
    simp [bounded_frame_of_valuation_eq, equations, pderiv_split]
  have h := RingHom.map_det (split T).toRingHom fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)
  rw [hM, Matrix.det_transpose, partial_polynomial_transform]
  exact congrArg (Ideal.Quotient.mk _) h.symm

abbrev polynomial_coordinates := Localization.Away (bounded_frame_of_valuation_eq T ρ).jacobian

instance flat : Module.Flat (MvPolynomial T A) (polynomial_coordinates T ρ) := by
  have hunit : IsUnit ((Algebra.PreSubmersivePresentation.localizationAway (polynomial_coordinates T ρ)
      (bounded_frame_of_valuation_eq T ρ).jacobian).comp (bounded_frame_of_valuation_eq T ρ)).jacobian := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
    have h := IsLocalization.map_units (polynomial_coordinates T ρ)
      (⟨_, 1, pow_one _⟩ : Submonoid.powers (bounded_frame_of_valuation_eq T ρ).jacobian)
    exact h.mul h
  have : Algebra.IsStandardSmooth (MvPolynomial T A) (polynomial_coordinates T ρ) :=
    ⟨_, _, inferInstance, inferInstance, ⟨⟨_, hunit⟩⟩⟩
  exact Algebra.Smooth.flat _ _

end subprime_avoiding_renamed_polynomials
open subprime_avoiding_renamed_polynomials in
theorem intermediate_polynomial_condition_holds : subprime_avoiding_renamed_polynomials := by
  intro ι A _ _ _ _ T ρ P hP hρ blo_104
  let J := Ideal.span (Set.range (equations T ρ))
  let P' : Ideal (MvPolynomial {l // l ∉ T} (MvPolynomial T A)) := P.comap (split T).symm
  have hP' : P'.IsPrime := Ideal.comap_isPrime _ _
  have hJP : J ≤ P' := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simpa [P', equations] using hρ i i.2
  have exists_det_difference_representation : RingHom.ker (Ideal.Quotient.mk J) ≤ P' := by rw [Ideal.mk_ker]; exact hJP
  let P'' := P'.map (Ideal.Quotient.mk J)
  have hP'' : P''.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective exists_det_difference_representation
  have hcomap : P''.comap (Ideal.Quotient.mk J) = P' := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.2 exists_det_difference_representation]
  have hr : (bounded_frame_of_valuation_eq T ρ).jacobian ∉ P'' := by
    rw [jacobian_eq_quotient_split]
    intro h
    have h' : split T (partial_polynomial_transform T ρ) ∈ P' := by rw [← hcomap]; exact h
    exact blo_104 (by simpa [P'] using h')
  have hdisj : Disjoint (Submonoid.powers (bounded_frame_of_valuation_eq T ρ).jacobian : Set (polynomial_data_2 T ρ)) P'' := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ h
    exact hr (hP''.mem_of_pow_mem n h)
  let PB := P''.map (algebraMap (polynomial_data_2 T ρ) (polynomial_coordinates T ρ))
  have h_loc_24806 : PB.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ _ hP'' hdisj
  have h_loc_14332 : PB.under (polynomial_data_2 T ρ) = P'' := IsLocalization.under_map_of_isPrime_disjoint _ _ hP'' hdisj
  have : Algebra.HasGoingDown (MvPolynomial T A) (polynomial_coordinates T ρ) := Algebra.HasGoingDown.of_flat
  obtain ⟨Q, h_mem_608, hQ, h_ne_86⟩ : ∃ Q ≤ PB, Q.IsPrime ∧ Q.under (MvPolynomial T A) = ⊥ := by
    by_cases h : PB.under (MvPolynomial T A) = ⊥
    · exact ⟨PB, le_rfl, h_loc_24806, h⟩
    · obtain ⟨Q, h_mem_608, hQ, h_loc_1754⟩ := Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt
        (p := (⊥ : Ideal (MvPolynomial T A))) PB (bot_lt_iff_ne_bot.2 h)
      exact ⟨Q, h_mem_608, hQ, h_loc_1754.over.symm⟩
  let φ : MvPolynomial ι A →+* polynomial_coordinates T ρ :=
    (algebraMap (polynomial_data_2 T ρ) (polynomial_coordinates T ρ)).comp ((Ideal.Quotient.mk J).comp (split T).toRingHom)
  refine ⟨Q.comap φ, Ideal.comap_isPrime _ _, fun x hx => ?_, fun i hi => ?_, fun f hf => ?_⟩
  · have h1 : Ideal.Quotient.mk J (split T x) ∈ P'' := by rw [← h_loc_14332]; exact h_mem_608 hx
    have h2 : split T x ∈ P' := by rw [← hcomap]; exact h1
    simpa [P'] using h2
  · have h0 : Ideal.Quotient.mk J (split T (ρ i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩)
    change algebraMap (polynomial_data_2 T ρ) (polynomial_coordinates T ρ) (Ideal.Quotient.mk J (split T (ρ i))) ∈ Q
    rw [h0, map_zero]
    exact Q.zero_mem
  · have h1 : φ (rename Subtype.val f) = algebraMap (MvPolynomial T A) (polynomial_coordinates T ρ) f := by
      rw [IsScalarTower.algebraMap_apply (MvPolynomial T A) (polynomial_data_2 T ρ) (polynomial_coordinates T ρ)]
      change algebraMap (polynomial_data_2 T ρ) (polynomial_coordinates T ρ) (Ideal.Quotient.mk J (split T (rename Subtype.val f))) = _
      rw [split_rename_subtype_eq_const]
      rfl
    have h2 : f ∈ Q.under (MvPolynomial T A) := by
      rw [Ideal.under, Ideal.mem_comap, ← h1]
      exact hf
    rwa [h_ne_86, Ideal.mem_bot] at h2

end w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
