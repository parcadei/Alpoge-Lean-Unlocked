module
public import P.Value_M21121
public import P.ApproximateTranslationsOfSmallRange_M10950

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition.SquareZeroPolynomials

open MvPolynomial TrivSqZeroExt

variable (k : Type) [Field k] [CharP k 2]

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable abbrev nonzero_of_avoids_subgroup : SmoothHomogeneousPresentation k where
  Base := MvPolynomial Unit ℤ
  Red := MvPolynomial Unit k
  AnalyticLocalSection := Unit
  Func := Unit
  CommonFormallyEtaleHypersurfaceChart := Bool
  Frame := Unit
  Coord := Unit
  dim := 1
  order := 0
  trace_congruence_successor_bound := 1
  rank := 1
  red := map (Int.castRingHom k)
  grade := homogeneousSubmodule Unit k
  frame _ := X
  jacobian _ := 1
  vanishing_1 := 0
  reduced_jacobian_mem_grade _ := by rw [map_one]; exact isHomogeneous_one Unit k
  constant_zero := 0
  degree_growth_parameter_bound := 0
  zero_value := 0

noncomputable def unit_coordinate_derivations : ScaledCoordinateDerivations ℤ (X : Unit → MvPolynomial Unit ℤ) 1 where
  part := pderiv
  part_eq_delta _ _ := by simp
  expand b := by
    induction b using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp_all [add_smul]
    | mul_X a i ha => simp_all [add_smul, smul_smul, mul_comm]

theorem one_condition_of_char_two {B R : Type} [CommRing B] [CommRing R] [CharP R 2] (π : B →+* R) :
    (binary_polynomial_map_1 π).root_translation_condition 1 := fun z γ => by
  have h : ∀ l j, (binary_polynomial_map_1 π).form l ((approximate_translations_of_small_range π).translation_linear_map (z j)) =
      cond l 1 0 * (z j : DualNumber R).snd := fun l j => by
    cases l
    exacts [(zero_mul _).symm, (one_mul _).symm]
  refine (Matrix.det_fin_two _).trans ?_
  simp only [Matrix.of_apply, h]
  ring

noncomputable abbrev lifted_constraint_subspace : ProjectiveImageCriterion (nonzero_of_avoids_subgroup k) (MvPolynomial Unit k) where
  polynomial_ring_eq := MvPolynomial Unit ℤ
  Lift := Polynomial (MvPolynomial Unit ℤ)
  Total := DualNumber (MvPolynomial Unit k)
  approximate_translations_of_small_range := approximate_translations_of_small_range (map (Int.castRingHom k))
  coord := AlgHom.id _ _
  base_eq_coord_red _ := rfl
  smooth := by
    convert Algebra.instFormallySmoothMvPolynomial (R := ℤ) Unit
    exact Subsingleton.elim _ _
  polynomial_instance := inferInstance
  univariate_coordinate_grading _ := unit_coordinate_derivations
  binary_polynomial_map_1 := binary_polynomial_map_1 _
  one_condition_of_char_two := one_condition_of_char_two _

noncomputable def additive_coefficient_map {B R B' R' : Type} [CommRing B] [CommRing R] [CharP R 2] [CommRing B']
    [CommRing R'] [CharP R' 2] (π : B →+* R) (π' : B' →+* R') (φ : R →+* R') :
    (approximate_translations_of_small_range π).RootTranslationMorphism_1 (approximate_translations_of_small_range π') where
  map_additive_coeffs := φ
  onFun := dual_number_map φ
  matrix := 1
  on_fun_algebra_map r := by ext <;> simp [algebraMap_eq_inl, dual_number_map]
  maps_to_parameter_fiber _ _ _ := trivial
  map_pole _ := map_one _
  field_on_fun b z := by
    obtain rfl : b = 0 := Subsingleton.elim b 0
    ext <;> simp [approximate_translations_of_small_range, dual_number_snd_formula, dual_number_map]

theorem binary_map_derivation_compatible {B R B' R' : Type} [CommRing B] [CommRing R] [CharP R 2] [CommRing B']
    [CommRing R'] [CharP R' 2] (π : B →+* R) (π' : B' →+* R') (φ : R →+* R') :
    (binary_polynomial_map_1 π).derivation_compatible_at (binary_polynomial_map_1 π') (additive_coefficient_map π π' φ) 1 1 :=
  ⟨fun _ => by ext <;> simp [binary_polynomial_map_1, additive_coefficient_map, dual_number_map], fun l ω => by
    cases l <;> simp [binary_polynomial_map_1, additive_coefficient_map, dual_number_map, ApproximateRootTranslations.RootTranslationMorphism_1.push]⟩

noncomputable def eval_weighted_homogeneous_scale {A : Type} [CommRing A] (V : Type) [CommRing V] (ξ : A →+* V) (τ x : V) :
    MvPolynomial Unit A →+* V := eval₂Hom ξ fun _ => τ * x

theorem weighted_homogeneous_eval_scale {A V : Type} [CommRing A] [CommRing V] (ξ : MvPolynomial Unit A →+* V)
    (τ : V) {d : ℕ} {a : MvPolynomial Unit A} (ha : a.IsHomogeneous d) :
    eval_weighted_homogeneous_scale V (ξ.comp C) τ (ξ (X ())) a = τ ^ d * ξ a := by
  induction ha using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, map_add, mul_add]
  | monomial e r he =>
    obtain rfl : e () = d := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using he
    simp [eval_weighted_homogeneous_scale, monomial_eq, Finsupp.prod_fintype, mul_pow, mul_left_comm]

def graded_polynomial_piece (d : ℤ) : Set (Polynomial (MvPolynomial Unit ℤ)) :=
  {w | ∃ (m j : ℕ) (b : MvPolynomial Unit ℤ),
    d = m ∧ b.IsHomogeneous m ∧ w = Polynomial.monomial j b}

theorem mem_closure_union_graded_pieces (v : Polynomial (MvPolynomial Unit ℤ)) :
    v ∈ AddSubgroup.closure (⋃ d, graded_polynomial_piece d) := by
  induction v using Polynomial.induction_on' with
  | add a b ha hb => exact add_mem ha hb
  | monomial j b =>
    rw [← sum_homogeneousComponent b, map_sum]
    exact sum_mem fun m _ => AddSubgroup.subset_closure
      (Set.mem_iUnion.2 ⟨m, m, j, _, rfl, homogeneousComponent_isHomogeneous m b, rfl⟩)

noncomputable def projective_degree_piece : (lifted_constraint_subspace k).approximate_translations_of_small_range.CompatibleDegreeFamilies where
  graded_pieces d := {b : MvPolynomial Unit ℤ | ∃ m : ℕ, d = m ∧ b.IsHomogeneous m}
  degree := graded_polynomial_piece
  algebraMap_mem _ b := fun ⟨m, hm, hb⟩ => ⟨m, 0, b, hm, hb, rfl⟩
  closure_union_eq_top := top_unique fun (b : MvPolynomial Unit ℤ) _ => by
    rw [← sum_homogeneousComponent b]
    exact sum_mem fun m _ => AddSubgroup.subset_closure
      (Set.mem_iUnion.2 ⟨m, m, rfl, homogeneousComponent_isHomogeneous m b⟩)
  degree_closure_eq_top := top_unique fun v _ => mem_closure_union_graded_pieces v
  local_member_condition _ v _ :=
    AddSubgroup.closure_mono (Set.subset_inter le_rfl fun _ _ => trivial) (mem_closure_union_graded_pieces v)
  twist V _ ξ τ := by
    let h_loc_13854 : Polynomial (MvPolynomial Unit ℤ) →+* V := ξ
    refine ⟨Polynomial.eval₂RingHom (eval_weighted_homogeneous_scale V ((h_loc_13854.comp Polynomial.C).comp C) τ
      (h_loc_13854.comp Polynomial.C (X ()))) (h_loc_13854 Polynomial.X), ?_⟩
    rintro _ _ ⟨m, j, b, rfl, hb, rfl⟩
    change Polynomial.eval₂ _ _ _ = _ * h_loc_13854 _
    rw [Polynomial.eval₂_monomial, weighted_homogeneous_eval_scale _ _ hb, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp [mul_assoc]

noncomputable def unit_variable_action (t : kˣ) : MvPolynomial Unit k →ₐ[k] MvPolynomial Unit k :=
  aeval fun _ => C (t : k) * X ()

omit [CharP k 2] in
theorem unit_action_on_homogeneous (t : kˣ) {d : ℕ} {a : MvPolynomial Unit k} (ha : a.IsHomogeneous d) :
    unit_variable_action k t a = C ((t : k) ^ d) * a := by
  rw [map_pow]
  exact weighted_homogeneous_eval_scale (RingHom.id (MvPolynomial Unit k)) (C (t : k)) ha

noncomputable def projective_graded_scaling_lift (t : kˣ) : (lifted_constraint_subspace k).GradedScalingLift (projective_degree_piece k) t where
  toRootTranslationMorphism_1 := additive_coefficient_map (map (Int.castRingHom k)) (map (Int.castRingHom k))
    (unit_variable_action k t : MvPolynomial Unit k →+* MvPolynomial Unit k)
  auxiliary_polynomial_8 := unit_variable_action k t
  smul_on_grade _ _ ha := by rw [unit_action_on_homogeneous k t ha, smul_eq_C_mul]
  map_coord _ := rfl
  polynomial_identity_12 := by
    rintro _ _ ⟨m, j, b, rfl, hb, rfl⟩
    change dual_number_map _ (Polynomial.eval₂ _ _ _) = C _ • Polynomial.eval₂ _ _ _
    rw [Polynomial.eval₂_monomial, map_mul, map_pow]
    have h : dual_number_map (unit_variable_action k t : MvPolynomial Unit k →+* MvPolynomial Unit k)
        DualNumber.eps = DualNumber.eps := by ext1 <;> simp [dual_number_map]
    rw [h, ← smul_mul_assoc]
    congr 1
    ext1 <;> simp [dual_number_map, algebraMap_eq_inl, unit_action_on_homogeneous k t (hb.map _)]
  compatible := by
    simpa only [zpow_zero, map_one] using binary_map_derivation_compatible (map (Int.castRingHom k))
      (map (Int.castRingHom k)) (unit_variable_action k t : MvPolynomial Unit k →+* MvPolynomial Unit k)
  coefficient_identity_1 := by
    rw [zpow_zero, map_one]
    exact Matrix.det_one

noncomputable abbrev valuation_cover_of_finite_family : PolynomialReconstructionConditions (nonzero_of_avoids_subgroup k) where
  Gen := MvPolynomial Unit k
  Index := Unit
  Loc _ := MvPolynomial Unit k
  gen := lifted_constraint_subspace k
  loc _ := lifted_constraint_subspace k
  res _ :=
    { toRootTranslationMorphism_1 := additive_coefficient_map (map (Int.castRingHom k)) (map (Int.castRingHom k)) (RingHom.id _)
      onBase := RingHom.id _
      ring_hom := RingHom.id _
      map_algebra_map _ := rfl
      reduction_commutes _ := by ext1 <;> simp [additive_coefficient_map, dual_number_map]
      map_mem_of_mem _ _ _ := trivial
      on_base_algebra_map _ := rfl
      map_coord _ := rfl
      injective_1 := Function.injective_id
      compatible := binary_map_derivation_compatible _ _ _
      coefficient_identity_1 := Matrix.det_one }
  generator_indices_eq := Function.injective_id
  exists_ltwo_coordinate z _ := ⟨z, rfl⟩
  jacobian_coord_is_unit _ := by rw [map_one, map_one]; exact isUnit_one
  split _ := binary_polynomial_adjoint_spectral_condition _
  augmented_atlas_filtration := projective_degree_piece k
  map_frame_mem_one _ i := ⟨1, rfl, isHomogeneous_X ℤ i⟩
  unit_action := projective_graded_scaling_lift k

theorem unit_coordinate_regular {A : Type} [Field A] (x : MvPolynomial Unit k →+* A) :
    (valuation_cover_of_finite_family k).Regular_1 x := by
  refine ⟨(), x, fun _ => rfl, ⟨x.comp ((fstHom k _ _).toRingHom.comp
    (Subalgebra.val ⊤).toRingHom), fun _ => rfl⟩, fun _ => (), ?_⟩
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h₁ : x 1 = 0 := congrFun h true
  simp at h₁

theorem unit_field_coordinate_relations {A : Type} [CommRing A] (x : MvPolynomial Unit k →+* A) :
    (valuation_cover_of_finite_family k).field_coordinate_relations x :=
  ⟨Set.univ, Ideal.span_univ, fun _ _ => ⟨(), (algebraMap A _).comp x, fun _ => rfl⟩⟩

end w_arith.AbelianHeights_1.valuation_level_condition.SquareZeroPolynomials
