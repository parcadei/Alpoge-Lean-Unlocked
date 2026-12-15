import P.AffineRatioCover_M57796
import P.Isomorphic_M48523
import P.ExistsValuationAdaptedCoordinates_M57733

namespace NumberFieldEmbeddings_1

open Eff_100 AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

private theorem sections_agree_on_range {Y Z : Scheme.{0}} [IsIntegral Y] (y : Y ⟶ Spec (.of Alg_100)) [UniversallyClosed y]
    {W : Z.Opens} (hW : IsAffineOpen W) {g : Y ⟶ Z} (hg : Set.range g ⊆ W) {s s' : Spec (.of Alg_100) ⟶ Y}
    (hs : s ≫ y = 𝟙 _) (hs' : s' ≫ y = 𝟙 _) : s ≫ g = s' ≫ g := by
  have : IsAffine W := hW
  have exists_theta_mem_mul_with_smul_identity := (IsAlgClosed.ringHom_bijective_of_isIntegral _ (RingHom.IsIntegral.trans _ _
    (RingHom.isIntegral_of_surjective _ (Scheme.ΓSpecIso (.of Alg_100)).symm.commRingCatIsoToRingEquiv.surjective)
    (isIntegral_appTop_of_universallyClosed y))).2
  have : Epi y.appTop := ConcreteCategory.epi_of_surjective _ (Function.Surjective.of_comp exists_theta_mem_mul_with_smul_identity)
  rw [← IsOpenImmersion.lift_fac W.ι g (by rwa [W.range_ι]), ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ W.ι) (ext_of_isAffine ?_)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, (cancel_epi y.appTop).1 (show _ ≫ s.appTop = _ ≫ s'.appTop by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hs, hs'])]

variable {K : Equ_100} {A B : Abe_100 K}

theorem eq_one_of_left_right_unit {δ : A.X ⊗ A.X ⟶ B.X} (left : η ▷ A.X ≫ δ = 1) (right : lift (𝟙 _) 1 ≫ δ = 1) : δ = 1 := by
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left := inferInstanceAs (IsIntegral (pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have : UniversallyClosed (fst A.X A.X).left := inferInstanceAs (UniversallyClosed (pullback.fst A.X.hom A.X.hom))
  let o : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨_, ⟨W, hW, rfl⟩, mem, -⟩ := B.X.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (η[B.X].left o)) isOpen_univ
  let V : A.X.left.Opens := ⟨_, ((fst A.X A.X).left.isClosedMap _ (δ.left ⁻¹ᵁ W).isOpen.isClosed_compl).isOpen_compl⟩
  have origin : η[A.X].left o ∈ V := by
    rintro ⟨z, hz, e⟩
    obtain ⟨z, rfl⟩ : z ∈ Set.range (η[A.X] ▷ A.X).left := by
      rw [Over.whiskerRight_left, Scheme.Pullback.range_map]
      exact ⟨⟨o, e.symm⟩, _, rfl⟩
    refine hz (show (η ▷ A.X ≫ δ).left z ∈ W from ?_)
    rw [left]
    exact Set.mem_of_eq_of_mem (congrArg η[B.X].left
      (Subsingleton.elim (α := Spec (.of K)) ((toUnit (𝟙_ _ ⊗ A.X)).left z) o)) mem
  have : IsDominant ((fst A.X A.X).left ⁻¹ᵁ V).ι := ⟨by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact (TopologicalSpace.Opens.isOpen _).dense ⟨(lift η[A.X] η[A.X]).left o,
      show (lift η[A.X] η[A.X] ≫ fst _ _).left o ∈ V by rwa [lift_fst]⟩⟩
  have base := (Over.w δ).trans (Over.w (1 : _ ⟶ B.X)).symm
  refine Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated B.X.hom base ((fst A.X A.X).left ⁻¹ᵁ V).ι
    (is_dependent_over_set.DifferentialLieComparison.ext' (is_dependent_over_set.homogeneous_mem_span_of_degree_gt (algebraMap K Alg_100) (A.X ⊗ A.X)) (Scheme.Opens.ι _) B.X.hom
      (by rw [Category.assoc, Category.assoc, base]) fun q ⟨Q, hQ⟩ => ?_))
  replace hQ : Q.left = q ≫ _ := hQ
  rw [← Category.assoc, ← Category.assoc, ← hQ]
  have : IsIntegral (spec (algebraMap K Alg_100) ⊗ A.X).left :=
    inferInstanceAs (IsIntegral (pullback (X := Spec (.of Alg_100)) (specMap_1 (algebraMap K Alg_100)) A.X.hom))
  have : UniversallyClosed (fst (spec (algebraMap K Alg_100)) A.X).left :=
    inferInstanceAs (UniversallyClosed (pullback.fst _ A.X.hom))
  have := sections_agree_on_range (fst (spec (algebraMap K Alg_100)) A.X).left hW
    (g := ((Q ≫ fst _ _) ▷ A.X ≫ δ).left) (by
      rintro _ ⟨z, rfl⟩
      refine by_contra fun hz => (q ((fst _ A.X).left z)).2 ⟨((Q ≫ fst _ _) ▷ A.X).left z, hz, ?_⟩
      exact (congrArg (·.left z) (whiskerRight_fst (Q ≫ fst A.X A.X) A.X)).trans
        (congrArg (fun f : Spec (.of Alg_100) ⟶ _ =>
          (fst A.X A.X).left (f ((fst (spec (algebraMap K Alg_100)) A.X).left z))) hQ))
    (congrArg Over.Hom.left (lift_fst (𝟙 _) (Q ≫ snd A.X A.X))) (congrArg Over.Hom.left (lift_fst (𝟙 _) (1 : _ ⟶ A.X)))
  rw [← Over.comp_left, ← Over.comp_left, lift_whiskerRight_assoc, lift_whiskerRight_assoc, Category.id_comp,
    lift_comp_fst_snd, show lift (Q ≫ fst _ _) 1 = (Q ≫ fst _ _) ≫ lift (𝟙 A.X) 1 by simp, Category.assoc, right,
    comp_one] at this
  exact this.trans (congrArg Over.Hom.left (comp_one (M := B.X) Q).symm)

variable {I : Type}

private theorem exists_group_hom_of_mul_on_points (c : AffineRatioCover A.X I) (c' : AffineRatioCover B.X I)
    (h : ∀ (y : I → Alg_100) (P : TranslatedThresholdFamily A), c.represents_in_ratio_cover P.derivation_compatibility_of_realizations y → ∃ Q : TranslatedThresholdFamily B, c'.represents_in_ratio_cover Q.derivation_compatibility_of_realizations y) :
    ∃ f : A.X ⟶ B.X, ∀ (y : I → Alg_100) (P : TranslatedThresholdFamily A) (Q : TranslatedThresholdFamily B), c.represents_in_ratio_cover P.derivation_compatibility_of_realizations y → c'.represents_in_ratio_cover Q.derivation_compatibility_of_realizations y →
      P.hom ≫ f = Q.hom := by
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  let d : is_dependent_over_set.SmoothCoordinateFrame A.X I := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  let d' : is_dependent_over_set.SmoothCoordinateFrame B.X I := ⟨c'.1, c'.2, c'.3, c'.4, c'.5, c'.6, c'.7, c'.8⟩
  choose x hx using fun P : TranslatedThresholdFamily A => d.exists_etale_solution P.derivation_compatibility_of_realizations
  choose φ hφ using fun P => h _ P (hx P)
  have key {P : TranslatedThresholdFamily A} {y} (k : d.EtaleSolution P.derivation_compatibility_of_realizations y) : d'.EtaleSolution (φ P).derivation_compatibility_of_realizations y :=
    (is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.smul d' (hφ P)).2 ((is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.smul d (hx P)).1 k)
  obtain ⟨f, hf⟩ := is_dependent_over_set.exists_group_hom_of_mul_on_points (S := Set.univ) d' (Set.image_univ ▸ is_dependent_over_set.homogeneous_mem_span_of_degree_gt (algebraMap K Alg_100) A.X)
    (fun P => (φ P.1).hom) fun P => (hx P.1).elim fun j k => ⟨_, c.ratio j, k.1, fun Q m => key (P := Q.1) (by
      have one : ev Q.1.left _ (c.ratio j j) = (1 : Alg_100) := by
        rw [c.tangent_minor_self_eq_one]
        exact (is_dependent_over_set.DifferentialLieComparison.eval_eq_quadratic_remainder m _).trans (map_one _)
      exact ⟨j, m, .of_mul_eq_one 1 ((_root_.mul_one _).trans one), fun i =>
        ((congrArg (· * _) one).trans (_root_.one_mul _)).symm⟩)⟩
  exact ⟨f, fun y P Q k k' => (hf ⟨P.hom, trivial⟩).trans (is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.ext d' (key k) k')⟩

theorem affine_cover_comparison (c : AffineRatioCover A.X I) (c' : AffineRatioCover B.X I)
    (h : ∀ y : I → Alg_100, (∃ P : TranslatedThresholdFamily A, c.represents_in_ratio_cover P.derivation_compatibility_of_realizations y) ↔ ∃ Q : TranslatedThresholdFamily B, c'.represents_in_ratio_cover Q.derivation_compatibility_of_realizations y) {o : I → Alg_100}
    (zero : c.represents_in_ratio_cover (0 : TranslatedThresholdFamily A).derivation_compatibility_of_realizations o) (zero' : c'.represents_in_ratio_cover (0 : TranslatedThresholdFamily B).derivation_compatibility_of_realizations o) : Isomorphic_1 A B := by
  obtain ⟨f, hf⟩ := exists_group_hom_of_mul_on_points c c' fun y P k => (h y).1 ⟨P, k⟩
  obtain ⟨g, hg⟩ := exists_group_hom_of_mul_on_points c' c fun y P k => (h y).2 ⟨P, k⟩
  have ext {T : Over (Spec (.of K))} [IsReduced T.left] [LocallyOfFiniteType T.hom] {C : Abe_100 K} {u v : T ⟶ C.X}
      (k : ∀ P : spec (algebraMap K Alg_100) ⟶ T, P ≫ u = P ≫ v) : u = v :=
    is_dependent_over_set.lift_unique_1 (S := Set.univ) (Set.image_univ ▸ is_dependent_over_set.homogeneous_mem_span_of_degree_gt (algebraMap K Alg_100) T) fun P _ => k P
  have point {C : Abe_100 K} (d : AffineRatioCover C.X I) (P : TranslatedThresholdFamily C) : ∃ y, d.represents_in_ratio_cover P.derivation_compatibility_of_realizations y :=
    is_dependent_over_set.SmoothCoordinateFrame.exists_etale_solution ⟨d.1, d.2, d.3, d.4, d.5, d.6, d.7, d.8⟩ P.derivation_compatibility_of_realizations
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  have one : (1 : A.X ⟶ A.X) ≫ f = 1 := ext fun P => by
    rw [← Category.assoc, comp_one, comp_one]
    exact hf o 0 0 zero zero'
  have unit : η[A.X] ≫ f = 1 := by rw [← comp_one η[A.X], ← one, ← Category.assoc, comp_one, one_eq_one]
  have mul := eq_one_of_left_right_unit (δ := (μ ≫ f) / (fst _ _ ≫ f * snd _ _ ≫ f))
    (by simp [GrpObj.comp_div, comp_mul, unit, leftUnitor_hom])
    (by simp [GrpObj.comp_div, comp_mul, one, ← Hom.mul_def, ← Category.assoc])
  refine ⟨⟨f, g, ext fun P => ?_, ext fun Q => ?_⟩, .mk' (fun P => Additive.ofMul (P.hom ≫ f)) fun P Q => ?_,
    fun _ => rfl⟩
  · obtain ⟨y, k⟩ := point c P
    obtain ⟨Q, k'⟩ := (h y).1 ⟨P, k⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (hf y P Q k k')).trans (hg y Q P k' k))
  · obtain ⟨y, k⟩ := point c' Q
    obtain ⟨P, k'⟩ := (h y).2 ⟨Q, k⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) (hg y Q P k k')).trans (hf y P Q k' k))
  change (P.hom * Q.hom) ≫ f = P.hom ≫ f * Q.hom ≫ f
  rw [Hom.mul_def, Category.assoc, div_eq_one.1 mul, comp_mul, lift_fst_assoc, lift_snd_assoc]

end NumberFieldEmbeddings_1
