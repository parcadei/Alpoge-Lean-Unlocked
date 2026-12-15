module
public import P.PointsGaloisRelated_M48646

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.LinearRelations

open AbcStatement_1 Polynomial WeierstrassCurve

namespace torsion_coordinates_algebraic_1

theorem exists_algebraic_lift_of_integral {S : Type} [Field S] [Algebra ℚ S] [Algebra S ℂ]
    [IsScalarTower ℚ S ℂ] [Algebra.IsAlgebraic ℚ S] {z : ℂ} (hz : IsIntegral S z) :
    ∃ z' : Algebraic_1, (z' : ℂ) = z :=
  ⟨⟨z, mem_algebraicClosure_iff.2 (hz.trans_isAlgebraic (R := ℚ))⟩, rfl⟩

theorem algebraic_lifts_of_torsion_coordinates (W : WeierstrassCurve Algebraic_1) (x y : ℂ) (h)
    (h2 : 2 • (.some x y h : (W.map (algebraMap Algebraic_1 ℂ)).toAffine.Point) = 0) :
    (∃ x' : Algebraic_1, (x' : ℂ) = x) ∧ ∃ y' : Algebraic_1, (y' : ℂ) = y := by
  have hneg := eq_neg_of_add_eq_zero_left (by rwa [two_smul] at h2)
  rw [Affine.Point.neg_some, Affine.Point.some.injEq] at hneg
  have hy : 2 * y + algebraMap Algebraic_1 ℂ W.a₁ * x + algebraMap Algebraic_1 ℂ W.a₃ = 0 := by
    have := hneg.2
    simp only [Affine.negY, map_a₁, map_a₃] at this
    linear_combination this
  have heq := (Affine.equation_iff _ _).1 h.1
  simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at heq
  set q : Algebraic_1[X] := C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆ with hq
  have tan_101 : q ≠ 0 := by
    intro h0
    have := congrArg (coeff · 3) h0
    simp [hq] at this
  have scaled_root_bound : aeval x q = 0 := by
    simp only [hq, map_add, map_mul, aeval_C, aeval_X, map_pow, b₂, b₄, b₆, map_ofNat]
    linear_combination (-4 : ℂ) * heq +
      (2 * y + algebraMap Algebraic_1 ℂ W.a₁ * x + algebraMap Algebraic_1 ℂ W.a₃) * hy
  obtain ⟨x', hx'⟩ := exists_algebraic_lift_of_integral (S := Algebraic_1)
    (isAlgebraic_iff_isIntegral.1 ⟨q, tan_101, scaled_root_bound⟩)
  refine ⟨⟨x', hx'⟩, -(W.a₁ * x' + W.a₃) / 2, ?_⟩
  simp only [IntermediateField.algebraMap_apply] at hy
  have h_lt_1297 : ((2 : Algebraic_1) : ℂ) = 2 := map_ofNat (algebraMap Algebraic_1 ℂ) 2
  push_cast
  rw [hx', h_lt_1297]
  linear_combination -hy / 2


theorem exists_pair_parametrization_of_torsion (hU : sharp_szpiro_conjecture_4) (hA : serre_uniformity_question_1) (W : WeierstrassCurve ℂ)
    (hΔ : W.Δ ≠ 0) (p : ℕ) [NeZero p] :
    ∃ g : ZMod p × ZMod p → W.toAffine.Point, ∀ T, p • T = 0 → T ∈ Set.range g := by
  obtain ⟨L, hL⟩ := hU W hΔ
  obtain ⟨φ, hsurj, exists_det_difference_representation, -⟩ := hA W L hL
  refine ⟨fun norm_bound_operator_action => φ ((norm_bound_operator_action.1.val * L.ω₁ + norm_bound_operator_action.2.val * L.ω₂) / p), fun T hT => ?_⟩
  obtain ⟨z, rfl⟩ := hsurj T
  rw [← map_nsmul, exists_det_difference_representation, PeriodPair.mem_lattice] at hT
  obtain ⟨a, b, hab⟩ := hT
  refine ⟨((a : ZMod p), (b : ZMod p)), ?_⟩
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  rw [eq_comm, ← sub_eq_zero, ← map_sub, exists_det_difference_representation, PeriodPair.mem_lattice]
  refine ⟨a / p, b / p, ?_⟩
  have ha : (((a : ZMod p).val : ℤ) : ℂ) = ((a % p : ℤ) : ℂ) := by rw [ZMod.val_intCast]
  have hb : (((b : ZMod p).val : ℤ) : ℂ) = ((b % p : ℤ) : ℂ) := by rw [ZMod.val_intCast]
  have ha' : ((a : ℤ) : ℂ) = p * ((a / p : ℤ) : ℂ) + ((a % p : ℤ) : ℂ) := by
    exact_mod_cast (Int.mul_ediv_add_emod a p).symm
  have hb' : ((b : ℤ) : ℂ) = p * ((b / p : ℤ) : ℂ) + ((b % p : ℤ) : ℂ) := by
    exact_mod_cast (Int.mul_ediv_add_emod b p).symm
  push_cast at ha hb
  rw [nsmul_eq_mul] at hab
  rw [ha, hb]
  field_simp
  linear_combination hab - L.ω₁ * ha' - L.ω₂ * hb'

theorem torsion_mem_of_card_ge_square (hU : sharp_szpiro_conjecture_4) (hA : serre_uniformity_question_1) (W : WeierstrassCurve ℂ)
    (hΔ : W.Δ ≠ 0) (p : ℕ) [NeZero p] (S : Finset W.toAffine.Point) (hcard : p ^ 2 ≤ S.card)
    (hS : ∀ T ∈ S, p • T = 0) (T : W.toAffine.Point) (hT : p • T = 0) : T ∈ S := by
  classical
  obtain ⟨g, hg⟩ := exists_pair_parametrization_of_torsion hU hA W hΔ p
  have hsub : S ⊆ Finset.univ.image g := fun T' hT' => by
    obtain ⟨norm_bound_operator_action, rfl⟩ := hg T' (hS T' hT')
    exact Finset.mem_image_of_mem g (Finset.mem_univ _)
  have hle : (Finset.univ.image g).card ≤ S.card := by
    refine Finset.card_image_le.trans (le_trans ?_ hcard)
    simp [ZMod.card, sq]
  rw [Finset.eq_of_subset_of_card_le hsub hle]
  obtain ⟨norm_bound_operator_action, rfl⟩ := hg T hT
  exact Finset.mem_image_of_mem g (Finset.mem_univ _)

noncomputable def weierstrass_field_of_definition (W : WeierstrassCurve Algebraic_1) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {(W.a₁ : ℂ), (W.a₂ : ℂ), (W.a₃ : ℂ), (W.a₄ : ℂ), (W.a₆ : ℂ)}

instance (W : WeierstrassCurve Algebraic_1) : FiniteDimensional ℚ (weierstrass_field_of_definition W) := by
  refine IntermediateField.finiteDimensional_adjoin fun z hz => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact mem_algebraicClosure_iff'.1 (Subtype.prop _)

instance (W : WeierstrassCurve Algebraic_1) : NumberField (weierstrass_field_of_definition W) where

noncomputable def weierstrass_curve_over_subfield (W : WeierstrassCurve Algebraic_1) : WeierstrassCurve (weierstrass_field_of_definition W) where
  a₁ := ⟨W.a₁, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₂ := ⟨W.a₂, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₃ := ⟨W.a₃, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₄ := ⟨W.a₄, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₆ := ⟨W.a₆, IntermediateField.subset_adjoin _ _ (by simp)⟩

theorem descended_curve_base_change (W : WeierstrassCurve Algebraic_1) :
    (weierstrass_curve_over_subfield W).baseChange ℂ = W.map (algebraMap Algebraic_1 ℂ) :=
  rfl

theorem algebraic_coordinates_of_base_changed_torsion (hU : sharp_szpiro_conjecture_4) (hA : serre_uniformity_question_1) (hB : torsion_basis_product_formula)
    (W : WeierstrassCurve Algebraic_1) (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (hΔ : W.Δ ≠ 0) (x y : ℂ)
    (h : ((weierstrass_curve_over_subfield W).baseChange ℂ).toAffine.Nonsingular x y)
    (hP : p • (.some x y h : ((weierstrass_curve_over_subfield W).baseChange ℂ).toAffine.Point) = 0) :
    (∃ x' : Algebraic_1, (x' : ℂ) = x) ∧ ∃ y' : Algebraic_1, (y' : ℂ) = y := by
  classical
  have h_loc_21985 : ((weierstrass_curve_over_subfield W).baseChange ℂ).Δ ≠ 0 := by
    rw [descended_curve_base_change, map_Δ]
    exact (_root_.map_ne_zero _).2 hΔ
  have h_ne_zero_400 : (weierstrass_curve_over_subfield W).Δ ≠ 0 := by
    intro h0
    apply h_loc_21985
    rw [baseChange, map_Δ, h0, map_zero]
  obtain ⟨e, ⟨he, -⟩, -⟩ := hB (weierstrass_field_of_definition W) (weierstrass_curve_over_subfield W) p h_ne_zero_400 hp
  let ι : AlgebraicClosure (weierstrass_field_of_definition W) →ₐ[weierstrass_field_of_definition W] ℂ := IsAlgClosed.lift
  let S : Finset ((weierstrass_curve_over_subfield W).baseChange ℂ).toAffine.Point :=
    Finset.univ.image fun v => Affine.Point.map ι (e v)
  have hcard : p ^ 2 ≤ S.card := by
    rw [Finset.card_image_of_injective (f := fun v => Affine.Point.map ι (e v)) _
      ((Affine.Point.map_injective ι).comp he)]
    simp [ZMod.card]
  have hS : ∀ T ∈ S, p • T = 0 := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨v, rfl⟩
    rw [← map_nsmul, ← map_nsmul, show p • v = 0 by ext i; simp, map_zero, map_zero]
  have hmem := torsion_mem_of_card_ge_square hU hA _ h_loc_21985 p S hcard hS (.some x y h) hP
  simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hmem
  obtain ⟨v, wed_100⟩ := hmem
  rcases exi_115 : e v with _ | ⟨x₀, y₀, h₀⟩
  · rw [exi_115] at wed_100
    cases wed_100
  · rw [exi_115, Affine.Point.map_some, Affine.Point.some.injEq] at wed_100
    obtain ⟨rfl, rfl⟩ := wed_100
    exact ⟨exists_algebraic_lift_of_integral ((Algebra.IsIntegral.isIntegral (R := weierstrass_field_of_definition W) x₀).map ι),
      exists_algebraic_lift_of_integral ((Algebra.IsIntegral.isIntegral (R := weierstrass_field_of_definition W) y₀).map ι)⟩

end torsion_coordinates_algebraic_1

open torsion_coordinates_algebraic_1 in
theorem torsion_coordinates_algebraic : torsion_coordinates_algebraic_1 := by
  intro hU hA hB W p x y h hΔ hp hP
  have := Fact.mk hp
  rcases hp.two_le.eq_or_lt with rfl | h3
  · exact algebraic_lifts_of_torsion_coordinates W x y h hP
  · exact algebraic_coordinates_of_base_changed_torsion hU hA hB W p h3 hΔ x y h hP


end Corollaries_1.zilber_pink_conjecture_1.LinearRelations
