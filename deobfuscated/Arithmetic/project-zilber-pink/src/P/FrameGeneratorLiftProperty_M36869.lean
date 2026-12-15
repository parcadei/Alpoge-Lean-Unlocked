import Mathlib
import P.ExtendFiveTupleEq_M85954
import P.FrameSeparatorEqSquare_M96382
import P.WeierstrassArithmeticLaw_M59705
import P.SectionNeZeroOfInterpolation_M21818

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.F.NumberFieldWeierstrassCurve

open residue_matrix_condition_6 residue_matrix_condition_6.F Polynomial WeierstrassCurve.Affine

noncomputable section

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K}

local notation "padic_matrix_set_transform" => AlgebraicClosure K
local notation "φ" => algebraMap K (AlgebraicClosure K)

theorem padic_field_is_algebraic : @Algebra.IsAlgebraic ℚ padic_matrix_set_transform _ _ DivisionRing.toRatAlgebra := by
  have h := Algebra.IsAlgebraic.trans ℚ K padic_matrix_set_transform
  convert h

theorem padic_field_is_alg_closure : @IsAlgClosure ℚ padic_matrix_set_transform _ _ DivisionRing.toRatAlgebra _ := ⟨inferInstance, padic_field_is_algebraic⟩

theorem normal_normal_closure (X : IntermediateField ℚ padic_matrix_set_transform) :
    Normal ℚ (IntermediateField.normalClosure ℚ X padic_matrix_set_transform) := by
  have := padic_field_is_alg_closure (K := K)
  have hN : @Normal ℚ padic_matrix_set_transform _ _ DivisionRing.toRatAlgebra := IsAlgClosure.normal _ _
  exact normalClosure.normal ℚ X padic_matrix_set_transform

theorem is_galois_normal_closure (X : IntermediateField ℚ padic_matrix_set_transform) :
    IsGalois ℚ (IntermediateField.normalClosure ℚ X padic_matrix_set_transform) := by
  have := padic_field_is_alg_closure (K := K)
  have hS : @Algebra.IsSeparable ℚ padic_matrix_set_transform _ _ DivisionRing.toRatAlgebra := IsAlgClosure.separable _ _
  have := Algebra.isSeparable_tower_bot_of_isSeparable ℚ (IntermediateField.normalClosure ℚ X padic_matrix_set_transform) padic_matrix_set_transform
  have := normal_normal_closure X
  exact IsGalois.mk

theorem finite_dimensional_adjoin_union (S S' : Set padic_matrix_set_transform) (hS : S.Finite) (hS' : S'.Finite) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K padic_matrix_set_transform) ∪ S ∪ S')) := by
  have := padic_field_is_algebraic (K := K)
  have : Finite S := hS
  have : Finite S' := hS'
  rw [IntermediateField.adjoin_union, IntermediateField.adjoin_union]
  have h1 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have h_loc_21736 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S') :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have h2 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K padic_matrix_set_transform))) := by
    have e : IntermediateField.adjoin ℚ (Set.range (algebraMap K padic_matrix_set_transform)) =
        (algebraMap K padic_matrix_set_transform).toRatAlgHom.fieldRange := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨a, rfl⟩
        exact ⟨a, rfl⟩
      · rintro _ ⟨a, rfl⟩
        exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
    rw [e]
    exact LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField _).toLinearEquiv
  infer_instance

theorem frame_generator_lift_property (fr : Frame W) (T : WittCoordinateLift W) {x : padic_matrix_set_transform}
    (hx : x ∈ Set.range (algebraMap K padic_matrix_set_transform) ∪ Set.range fr.e ∪ {fr.s, fr.source_frame.s, fr.target_frame.s,
      definable_exists_of_reindexing (fr.field_range_le_of_ratios_generate T), derivation_expansion_with_integral_remainder (fr.field_range_le_of_ratios_generate T), definable_exists_of_reindexing (fr.source_frame.field_range_le_of_ratios_generate T), derivation_expansion_with_integral_remainder (fr.source_frame.field_range_le_of_ratios_generate T), definable_exists_of_reindexing (fr.target_frame.field_range_le_of_ratios_generate T),
      derivation_expansion_with_integral_remainder (fr.target_frame.field_range_le_of_ratios_generate T)}) : x ∈ AffineLieMorphism fr T :=
  IntermediateField.le_normalClosure _ (IntermediateField.subset_adjoin _ _ hx)

theorem fderiv_lift_at_zero (fr : Frame W) (T : WittCoordinateLift W) : FiniteDimensional ℚ (AffineLieMorphism fr T) := by
  have := finite_dimensional_adjoin_union (Set.range fr.e) ({fr.s, fr.source_frame.s, fr.target_frame.s, definable_exists_of_reindexing (fr.field_range_le_of_ratios_generate T), derivation_expansion_with_integral_remainder (fr.field_range_le_of_ratios_generate T),
    definable_exists_of_reindexing (fr.source_frame.field_range_le_of_ratios_generate T), derivation_expansion_with_integral_remainder (fr.source_frame.field_range_le_of_ratios_generate T), definable_exists_of_reindexing (fr.target_frame.field_range_le_of_ratios_generate T), derivation_expansion_with_integral_remainder (fr.target_frame.field_range_le_of_ratios_generate T)} : Set padic_matrix_set_transform)
    (Set.finite_range _) (Set.toFinite _)
  unfold AffineLieMorphism
  infer_instance

theorem frame_field_number_field (fr : Frame W) (T : WittCoordinateLift W) : NumberField (AffineLieMorphism fr T) :=
  { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (AffineLieMorphism fr T)).injective
    to_finiteDimensional := fderiv_lift_at_zero fr T }

theorem frame_field_is_galois (fr : Frame W) (T : WittCoordinateLift W) : IsGalois ℚ (AffineLieMorphism fr T) := by
  unfold AffineLieMorphism
  exact is_galois_normal_closure _

theorem root_eq_zero_or_mem (fr : Frame W) (y : padic_matrix_set_transform)
    (hy : y ∈ W.twoTorsionPolynomial.toPoly.rootSet padic_matrix_set_transform) : ∃ i, y = fr.e i := by
  have h := ((mem_rootSet).1 hy).2
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C,
    aeval_X, map_ofNat] at h
  have hb2 : φ W.b₂ = φ W.a₁ ^ 2 + 4 * φ W.a₂ := by
    simp only [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat]
  have h_loc_15306 : φ W.b₄ = 2 * φ W.a₄ + φ W.a₁ * φ W.a₃ := by
    simp only [WeierstrassCurve.b₄, map_add, map_mul, map_ofNat]
  have h_loc_13604 : φ W.b₆ = φ W.a₃ ^ 2 + 4 * φ W.a₆ := by
    simp only [WeierstrassCurve.b₆, map_add, map_mul, map_pow, map_ofNat]
  obtain ⟨v2, le_mul_pow_succ_of_div_le, v6⟩ := residue_matrix_condition_6.C.WeierstrassPolynomial_2.weierstrass_coefficients_of_roots fr
  rw [hb2, h_loc_15306, h_loc_13604, v2, le_mul_pow_succ_of_div_le, v6] at h
  have h3 : 4 * ((y - fr.e 0) * ((y - fr.e 1) * (y - fr.e 2))) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h3 with h4 | h4
  · norm_num at h4
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact ⟨0, sub_eq_zero.1 h5⟩
  rcases mul_eq_zero.1 h5 with abv_100 | abv_100
  · exact ⟨1, sub_eq_zero.1 abv_100⟩
  · exact ⟨2, sub_eq_zero.1 abv_100⟩

theorem mem_frame_field (fr : Frame W) (T : WittCoordinateLift W) (x : padic_matrix_set_transform) (hx : x ∈ preserves_product_and_polynomial W) : x ∈ AffineLieMorphism fr T := by
  let X := IntermediateField.adjoin ℚ (Set.range (algebraMap K padic_matrix_set_transform) ∪ Set.range fr.e ∪
    {fr.s, fr.source_frame.s, fr.target_frame.s, definable_exists_of_reindexing (fr.field_range_le_of_ratios_generate T), derivation_expansion_with_integral_remainder (fr.field_range_le_of_ratios_generate T), definable_exists_of_reindexing (fr.source_frame.field_range_le_of_ratios_generate T), derivation_expansion_with_integral_remainder (fr.source_frame.field_range_le_of_ratios_generate T),
      definable_exists_of_reindexing (fr.target_frame.field_range_le_of_ratios_generate T), derivation_expansion_with_integral_remainder (fr.target_frame.field_range_le_of_ratios_generate T)})
  let X' : IntermediateField K padic_matrix_set_transform := X.toSubfield.toIntermediateField
    (fun r => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨r, rfl⟩)))
  have h1 : ∀ y, y ∈ X → y ∈ X' := fun y h => h
  have h2 : ∀ y, y ∈ X' → y ∈ X := fun y h => h
  have hle : preserves_product_and_polynomial W ≤ X' := by
    unfold preserves_product_and_polynomial
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    obtain ⟨i, rfl⟩ := root_eq_zero_or_mem fr y hy
    exact h1 _ (IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inr ⟨i, rfl⟩)))
  exact IntermediateField.le_normalClosure X (h2 _ (hle hx))

theorem exists_marked_affine_point [W.IsElliptic] (E : IntermediateField ℚ padic_matrix_set_transform) (fr' : Frame W) (T : WittCoordinateLift W)
    (hl : fr'.lam ∈ E) (hx : definable_exists_of_reindexing (fr'.field_range_le_of_ratios_generate T) ∈ E) (hy : derivation_expansion_with_integral_remainder (fr'.field_range_le_of_ratios_generate T) ∈ E) :
    ∃ iterated_bound_of_le : (MarkedLabel (⟨fr'.lam, hl⟩ : E)).toAffine.Point, addOrderOf iterated_bound_of_le = addOrderOf T ∧
      ((definable_exists_of_reindexing iterated_bound_of_le : E) : padic_matrix_set_transform) = definable_exists_of_reindexing (fr'.field_range_le_of_ratios_generate T) ∧ ((derivation_expansion_with_integral_remainder iterated_bound_of_le : E) : padic_matrix_set_transform) = derivation_expansion_with_integral_remainder (fr'.field_range_le_of_ratios_generate T) := by
  classical
  obtain ⟨_, log_height_add_le_of_finrank_le, hbij⟩ := residue_matrix_condition_6.C.weierstrass_modular_condition_2 K W fr'
  have h_loc_11950 : addOrderOf (fr'.field_range_le_of_ratios_generate T) = addOrderOf T :=
    addOrderOf_injective (AddMonoidHom.mk' fr'.field_range_le_of_ratios_generate log_height_add_le_of_finrank_le) hbij.1 T
  obtain ⟨m, hm, hms⟩ := residue_matrix_condition_6.C.weierstrass_arithmetic_law E padic_matrix_set_transform (algebraMap E padic_matrix_set_transform) ⟨fr'.lam, hl⟩
  rw [← h_loc_11950]
  generalize fr'.field_range_le_of_ratios_generate T = P at hx hy ⊢
  cases P with
  | zero =>
    refine ⟨0, ?_, rfl, rfl⟩
    show addOrderOf (0 : (MarkedLabel (⟨fr'.lam, hl⟩ : E)).toAffine.Point) = addOrderOf (0 : (MarkedLabel fr'.lam).toAffine.Point)
    simp
  | some x y h =>
    have hW : (MarkedLabel (⟨fr'.lam, hl⟩ : E)).toAffine.map (algebraMap E padic_matrix_set_transform) = (MarkedLabel fr'.lam).toAffine := by
      ext <;> simp [MarkedLabel, exists_adjoin_generator_smul_sq]
    have h' : (MarkedLabel (⟨fr'.lam, hl⟩ : E)).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ := by
      refine ((MarkedLabel (⟨fr'.lam, hl⟩ : E)).toAffine.map_nonsingular (algebraMap E padic_matrix_set_transform).injective
        ⟨x, hx⟩ ⟨y, hy⟩).1 ?_
      rw [hW]
      exact h
    refine ⟨.some ⟨x, hx⟩ ⟨y, hy⟩ h', ?_, rfl, rfl⟩
    obtain ⟨_, he⟩ := hms ⟨x, hx⟩ ⟨y, hy⟩ h'
    rw [← addOrderOf_injective m hm, he]
    rfl

end

end residue_matrix_condition_6.F.NumberFieldWeierstrassCurve

namespace residue_matrix_condition_6.F

open residue_matrix_condition_6.F.NumberFieldWeierstrassCurve

theorem weierstrass_frame_field_properties : weierstrass_reduction_condition_4 := by
  intro K _ _ W _ N T hS fr
  refine ⟨frame_field_number_field fr T, frame_field_is_galois fr T, fun x hx => mem_frame_field fr T x hx, ?_⟩
  intro fr' h_loc_12983
  have he : ∀ j, fr.e j ∈ AffineLieMorphism fr T := fun j => frame_generator_lift_property fr T (Or.inl (Or.inr ⟨j, rfl⟩))
  have key : ∀ fr' : Frame W, (∀ j, fr'.e j ∈ AffineLieMorphism fr T) → definable_exists_of_reindexing (fr'.field_range_le_of_ratios_generate T) ∈ AffineLieMorphism fr T →
      derivation_expansion_with_integral_remainder (fr'.field_range_le_of_ratios_generate T) ∈ AffineLieMorphism fr T →
      ∃ (hl : fr'.lam ∈ AffineLieMorphism fr T) (iterated_bound_of_le : (MarkedLabel (⟨fr'.lam, hl⟩ : AffineLieMorphism fr T)).toAffine.Point),
        addOrderOf iterated_bound_of_le = N ∧ ((definable_exists_of_reindexing iterated_bound_of_le : AffineLieMorphism fr T) : AlgebraicClosure K) = definable_exists_of_reindexing (fr'.field_range_le_of_ratios_generate T) ∧
          ((derivation_expansion_with_integral_remainder iterated_bound_of_le : AffineLieMorphism fr T) : AlgebraicClosure K) = derivation_expansion_with_integral_remainder (fr'.field_range_le_of_ratios_generate T) := by
    intro fr' lie_bracket_eq_zero_of_ne hx hy
    have hl : fr'.lam ∈ AffineLieMorphism fr T := div_mem (sub_mem (lie_bracket_eq_zero_of_ne 2) (lie_bracket_eq_zero_of_ne 0)) (sub_mem (lie_bracket_eq_zero_of_ne 1) (lie_bracket_eq_zero_of_ne 0))
    obtain ⟨iterated_bound_of_le, h1, h2, h3⟩ := exists_marked_affine_point (AffineLieMorphism fr T) fr' T hl hx hy
    exact ⟨hl, iterated_bound_of_le, h1.trans hS.2.1, h2, h3⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h_loc_12983
  rcases h_loc_12983 with rfl | rfl | rfl
  · exact key _ he (frame_generator_lift_property _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (frame_generator_lift_property _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact key _ (fun j => he _) (frame_generator_lift_property _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      (frame_generator_lift_property _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  · exact key _ (fun j => he _)
      (frame_generator_lift_property _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      (frame_generator_lift_property _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))

theorem weierstrass_number_field_criterion_2 : effective_weierstrass_condition := by
  intro K _ _ W _ N T hS fr n hn g hg
  have log_height_add_le_of_finrank_le : residue_matrix_condition_6.F.AffineWeierstrassArithmetic.weierstrass_frame_map_additivity := fun K _ _ W _ fr => (residue_matrix_condition_6.C.weierstrass_modular_condition_2 K W fr).2.1
  rw [← InfiniteGalois.fixedField_fixingSubgroup (preserves_product_and_polynomial W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  have he : ∀ j, σ (fr.e j) = fr.e j := fun j => hσ _ (fr.measurable_event_mem_matrix_space j)
  have h_loc_12568 : g.map (σ : AlgebraicClosure K →+* AlgebraicClosure K) = g := by
    ext i
    rw [Polynomial.coeff_map]
    exact hσ _ (hg i)
  have key : ∀ a, σ (g.eval a) = g.eval (σ a) := fun a => by
    conv_rhs => rw [← h_loc_12568]
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_at_apply (p := g) (σ : AlgebraicClosure K →+* AlgebraicClosure K) a).symm
  have e1 := AddEquiv.map_finsum_mem σ.toRingEquiv.toAddEquiv (fun Q => g.eval (definable_exists_of_reindexing Q))
    (residue_matrix_condition_6.F.AffineWeierstrassArithmetic.finite_marked_points log_height_add_le_of_finrank_le hS fr hn)
  change σ.toRingEquiv.toAddEquiv (∑ᶠ S ∈ marked_points fr.lam (fr.PeriodGrowthBounds N T n), g.eval (definable_exists_of_reindexing S)) = _
  rw [e1]
  apply finsum_mem_eq_of_bijOn (residue_matrix_condition_6.F.AffineWeierstrassArithmetic.conj σ (residue_matrix_condition_6.F.AffineWeierstrassArithmetic.frame_lambda_fixed fr σ he))
    (residue_matrix_condition_6.F.AffineWeierstrassArithmetic.bij_on_marked_points_conj log_height_add_le_of_finrank_le hS fr n σ he)
  intro Q _
  rw [residue_matrix_condition_6.F.AffineWeierstrassArithmetic.coordinate_conj]
  exact key _

end residue_matrix_condition_6.F
