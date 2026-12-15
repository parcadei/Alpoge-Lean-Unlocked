import P.FrobeniusScalingOfPowMemSubring_M11475

noncomputable section

namespace w_arith.AbelianHeights_1.WeierstrassModelHeights

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron_1

lemma unit_is_immersion {k : Type} [Field k] (G : affine_group_type k) :
    IsImmersion (η[G.X]).left := by
  have h := Over.w η[G.X]
  rw [Over.tensorUnit_hom] at h
  have : IsImmersion ((η[G.X]).left ≫ G.X.hom) := by
    rw [h]
    exact inferInstanceAs (IsImmersion (𝟙 (Spec (.of k))))
  exact IsImmersion.of_comp _ G.X.hom

open MonoidalCategory in
lemma unit_quasi_compact {k : Type} [Field k] (G : affine_group_type k)
    (hG : relative_scheme_condition G.X) : QuasiCompact (η[G.X]).left := by
  have := hG.1
  have := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : CompactSpace (𝟙_ (Over (Spec (.of k)))).left := by
    rw [Over.tensorUnit_left]; infer_instance
  exact quasiCompact_of_compactSpace _

lemma is_pullback_over_left {S : Scheme.{0}} {X Y Z : Over S} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback (pullback.fst f g).left (pullback.snd f g).left f.left g.left :=
  (IsPullback.of_hasPullback f g).map (Over.forget S)

theorem valuation_extension_condition_holds_19 : valuation_extension_condition_35 := by
  intro polynomial_bound_of_canonical_heights k _ G n hG
  have ten_101 : ∀ {T : Over (Spec (.of k))} (P : T ⟶ G.X), P ^ n = P ≫ (𝟙 G.X) ^ n := by
    intro T P
    rw [comp_pow, Category.comp_id]
  have := hG.1
  have := hG.2
  have := unit_is_immersion G
  have := unit_quasi_compact G hG
  have hi : IsImmersion (pullback.fst ((𝟙 G.X) ^ n) η[G.X]).left :=
    MorphismProperty.of_isPullback (is_pullback_over_left _ _).flip ‹_›
  have hq : QuasiCompact (pullback.fst ((𝟙 G.X) ^ n) η[G.X]).left :=
    MorphismProperty.of_isPullback (is_pullback_over_left _ _).flip ‹_›
  have int_109 : relative_scheme_condition (pullback ((𝟙 G.X) ^ n) η[G.X]) := by
    rw [relative_scheme_condition, ← Over.w (pullback.fst ((𝟙 G.X) ^ n) η[G.X])]
    exact ⟨inferInstance, inferInstance⟩
  have hfst : (pullback.fst ((𝟙 G.X) ^ n) η[G.X]) ^ n = 1 := by
    refine (ten_101 _).trans ?_
    rw [pullback.condition, Hom.one_def]
    congr 1
    exact CartesianMonoidalCategory.toUnit_unique _ _
  rcases polynomial_bound_of_canonical_heights k _ int_109 with hfin | ⟨R, _, _, j, f, hj, hf⟩
  · left
    intro Ω _ _
    have := hfin Ω
    refine (Set.finite_range fun z : spec k Ω ⟶ pullback ((𝟙 G.X) ^ n) η[G.X] =>
      z ≫ pullback.fst _ _).subset ?_
    intro P hP
    refine ⟨pullback.lift P (CartesianMonoidalCategory.toUnit _) ?_, pullback.lift_fst _ _ _⟩
    rw [← ten_101 P, show P ^ n = 1 from hP, Hom.one_def]
  · right
    refine ⟨R, _, _, j ≫ pullback.fst _ _, f, ?_, ?_, hf⟩
    · rw [Over.comp_left]
      infer_instance
    · rw [← comp_pow, hfst, comp_one]

end w_arith.AbelianHeights_1.WeierstrassModelHeights
