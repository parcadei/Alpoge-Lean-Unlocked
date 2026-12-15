import P.AffineChartOfIdealSpan_M24878

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace w_arith.Hyperbolic_1.IdealLocus

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}}

theorem chart_ideal_morphism_of_span {π : X' ⟶ X} {J : X.IdealSheafData}
    (hπ : SchemeGeometry_7.ideal_morphism_condition π J) {A A' : Subalgebra k K} (h_mem_503 : A ≤ A')
    {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (blo_104 : chart_vanishing_ideal_1 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_mem_503).toRingHom) ≫ ι)
    {W : X'.Opens} (h_analytic_53 : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤))
    (hC : is_regular_common_divisor_on_open π ι am l W hW) : IsIso (ι' ∣_ W) := by
  obtain ⟨ρ₀, h_le_1312⟩ := affine_chart_of_ideal_span hπ h_mem_503 blo_104 u hu l hua hgen ha hι' h_analytic_53 hW hC
  have hρ : (h_analytic_53.isoSpec.hom ≫ ρ₀) ≫ ι' = W.ι := by
    rw [Category.assoc, h_le_1312, IsAffineOpen.isoSpec_hom_fromSpec]
  have hrange : Set.range (h_analytic_53.isoSpec.hom ≫ ρ₀) ⊆ Set.range (ι' ⁻¹ᵁ W).ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    change ι' ((h_analytic_53.isoSpec.hom ≫ ρ₀) w) ∈ W
    rw [← Scheme.Hom.comp_apply, hρ]
    exact w.2
  have hs := IsOpenImmersion.lift_fac (ι' ⁻¹ᵁ W).ι _ hrange
  have h1 : IsOpenImmersion.lift (ι' ⁻¹ᵁ W).ι _ hrange ≫ (ι' ∣_ W) = 𝟙 _ := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, reassoc_of% hs, Category.id_comp,
      ← Category.assoc, hρ]
  have hA : ((ι' ∣_ W) ≫ h_analytic_53.isoSpec.hom ≫ ρ₀) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_mem_503).toRingHom) =
      (ι' ⁻¹ᵁ W).ι ≫ Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_mem_503).toRingHom) := by
    rw [← cancel_mono ι, Category.assoc, Category.assoc, ← hι', Category.assoc,
      reassoc_of% hρ, morphismRestrict_ι_assoc, Category.assoc, hι']
  have hR := congrArg (fun g => (global_sections_of_to_spec g).hom) hA
  simp only [global_sections_comp_spec_map, CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hR
  have eva_108 : Subalgebra.inclusion h_mem_503 (am l) ≠ 0 := fun h => ha (Subtype.ext
    (by simpa using congrArg Subtype.val h))
  have heq := ring_hom_ext_of_adjoin h_mem_503 u hu (am l) (fun m => (hua m).symm ▸ (am m).2) hgen
    hR.symm (restriction_mem_non_zero_divisors (ι' ⁻¹ᵁ W) eva_108)
  have h2 : (ι' ∣_ W) ≫ IsOpenImmersion.lift (ι' ⁻¹ᵁ W).ι _ hrange = 𝟙 _ := by
    rw [← cancel_mono (ι' ⁻¹ᵁ W).ι, Category.assoc, hs, Category.id_comp]
    exact hom_to_spec_ext (CommRingCat.hom_ext heq.symm)
  exact ⟨⟨_, h2, h1⟩⟩

theorem chart_vanishing_ideal_span_condition {π : X' ⟶ X} {J : X.IdealSheafData}
    (hπ : SchemeGeometry_7.ideal_morphism_condition π J) {A A' : Subalgebra k K} (h_mem_503 : A ≤ A')
    {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (blo_104 : chart_vanishing_ideal_1 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (ha : am l ≠ 0) {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_mem_503).toRingHom) ≫ ι)
    (q : Spec (CommRingCat.of A')) :
    ∃ (W : X'.Opens) (_ : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)),
      is_regular_common_divisor_on_open π ι am l W hW ∧ ι' q ∈ W := by
  have hx : ι' q ∈ π ⁻¹ᵁ (ι ''ᵁ ⊤) := by
    change π (ι' q) ∈ ι ''ᵁ ⊤
    rw [← Scheme.Hom.comp_apply, hι', Scheme.Hom.comp_apply]
    exact ⟨_, trivial, rfl⟩
  obtain ⟨W₀, f, h_arg_4030, h_loc_19809, hf, local_valuation_transfer_of_variable_family⟩ := exists_local_regular_generator hπ.1 hx
  have hlo_136 : Ideal.span {f} =
      Ideal.span (Set.range fun m => (affine_chart_to_sections π ι W₀.1 h_loc_19809).hom (am m)) := by
    rw [← local_valuation_transfer_of_variable_family, comap_ideal_eq_chart_map J π ι W₀ h_loc_19809, blo_104, Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨v, wed_100⟩ : ∃ v, (affine_chart_to_sections π ι W₀.1 h_loc_19809).hom (am l) = v * f := by
    have hmem : (affine_chart_to_sections π ι W₀.1 h_loc_19809).hom (am l) ∈ Ideal.span {f} :=
      hlo_136 ▸ Ideal.subset_span ⟨l, rfl⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨c, hc.symm⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin n → Γ(X', W₀.1),
      ∑ m, r m * (affine_chart_to_sections π ι W₀.1 h_loc_19809).hom (am m) = f := by
    have hmem : f ∈ Ideal.span (Set.range fun m => (affine_chart_to_sections π ι W₀.1 h_loc_19809).hom (am m)) :=
      hlo_136 ▸ Ideal.mem_span_singleton_self f
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem
    exact ⟨c, hc⟩
  have hq : q ∈ ι' ⁻¹ᵁ W₀.1 := h_arg_4030
  have happ := spec_map_restriction_compatibility π ι (Subalgebra.inclusion h_mem_503).toRingHom ι' hι' W₀.1 h_loc_19809
  have hβ : ∀ a : A, ι'.app W₀.1 ((affine_chart_to_sections π ι W₀.1 h_loc_19809).hom a) =
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of A')).inv (Subalgebra.inclusion h_mem_503 a)) := fun a => by
    have h := congrArg (fun g => g.hom a) happ
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h
    exact h
  have : Nonempty (ι' ⁻¹ᵁ W₀.1) := ⟨⟨q, hq⟩⟩
  have hinj : Function.Injective fun y : A' =>
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of A')).inv y) := by
    have h1 := map_injective_of_isIntegral (X := Spec (CommRingCat.of A'))
      (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤))
    have h2 : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of A')).inv.hom :=
      ((Scheme.ΓSpecIso (CommRingCat.of A')).commRingCatIsoToRingEquiv.symm).injective
    exact h1.comp h2
  have hsplit : ∀ m, ι'.app W₀.1 ((affine_chart_to_sections π ι W₀.1 h_loc_19809).hom (am m)) =
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of A')).inv ⟨u m, hu m⟩) *
      ι'.app W₀.1 ((affine_chart_to_sections π ι W₀.1 h_loc_19809).hom (am l)) := by
    intro m
    rw [hβ, hβ, ← map_mul, ← map_mul]
    congr 2
    exact Subtype.ext (by simp [hua])
  have eva_108 : ι'.app W₀.1 ((affine_chart_to_sections π ι W₀.1 h_loc_19809).hom (am l)) ≠ 0 := by
    rw [hβ]
    intro h0
    refine ha (Subtype.ext ?_)
    have h3 : Subalgebra.inclusion h_mem_503 (am l) = 0 := by
      apply hinj
      dsimp only
      rw [h0, map_zero, map_zero]
    simpa using congrArg Subtype.val h3
  have key : ι'.app W₀.1 ((affine_chart_to_sections π ι W₀.1 h_loc_19809).hom (am l)) =
      (ι'.app W₀.1 v * ∑ m, ι'.app W₀.1 (r m) *
        (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
          ((Scheme.ΓSpecIso (CommRingCat.of A')).inv ⟨u m, hu m⟩)) *
      ι'.app W₀.1 ((affine_chart_to_sections π ι W₀.1 h_loc_19809).hom (am l)) := by
    conv_lhs => rw [wed_100, map_mul, ← hr, map_sum]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, hsplit, mul_assoc]
  have hunit : IsUnit (ι'.app W₀.1 v) :=
    IsUnit.of_mul_eq_one _ (mul_right_cancel₀ eva_108 (key.symm.trans (one_mul _).symm))
  refine ⟨X'.basicOpen v, W₀.2.basicOpen v, (X'.basicOpen_le v).trans h_loc_19809,
    pullback_chart_ideal_generators blo_104 W₀ h_loc_19809 f hf local_valuation_transfer_of_variable_family l v wed_100, ?_⟩
  have hmem : q ∈ ι' ⁻¹ᵁ X'.basicOpen v := by
    rw [Scheme.preimage_basicOpen, Scheme.basicOpen_of_isUnit _ hunit]
    exact hq
  exact hmem

theorem chart_generators_under_ideal_morphism {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : SchemeGeometry_7.ideal_morphism_condition π J)
    {A A' : Subalgebra k K} (h_mem_503 : A ≤ A') {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (blo_104 : chart_vanishing_ideal_1 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_mem_503).toRingHom) ≫ ι) :
    IsOpenImmersion ι' := by
  refine IsZariskiLocalAtTarget.of_range_subset_iSup (P := @IsOpenImmersion)
    (fun W : {W : X'.Opens // IsAffineOpen W ∧
      ∃ hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤), is_regular_common_divisor_on_open π ι am l W hW} => W.1) ?_ ?_
  · rintro _ ⟨q, rfl⟩
    obtain ⟨W, h_analytic_53, hW, hC, hq⟩ :=
      chart_vanishing_ideal_span_condition hπ h_mem_503 blo_104 u hu l hua ha hι' q
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, h_analytic_53, hW, hC⟩, hq⟩
  · rintro ⟨W, h_analytic_53, hW, hC⟩
    have := chart_ideal_morphism_of_span hπ h_mem_503 blo_104 u hu l hua hgen ha hι' h_analytic_53 hW hC
    infer_instance

end w_arith.Hyperbolic_1.IdealLocus
