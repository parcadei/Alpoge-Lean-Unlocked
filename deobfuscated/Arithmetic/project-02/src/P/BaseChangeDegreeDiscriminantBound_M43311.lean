import P.FieldRangeLeOfRatiosGenerate_M48107
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section
namespace w_arith.UniformTestBounds.ValuationSchemes
open CategoryTheory AlgebraicGeometry SmoothCurve_1 MvPolynomial HomogeneousLocalization

variable {F : Type} [Field F]

theorem integral_image_of_spec_field {P : Scheme.{0}} (g : Spec (.of F) ⟶ P) : IsIntegral g.image := by
  have : IrreducibleSpace g.image := by
    have h := ((IrreducibleSpace.isIrreducible_univ (Spec (.of F))).image g.toImage
      g.toImage.continuous.continuousOn).closure
    rw [Set.image_univ, g.toImage.denseRange.closure_range] at h
    exact (irreducibleSpace_def _).2 h
  have (x : g.image) : _root_.IsReduced (g.image.presheaf.stalk x) := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := P.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (g.imageι x)) isOpen_univ
    have hV : IsAffineOpen (g.imageι ⁻¹ᵁ U) := IsAffineOpen.preimage hU _
    have : _root_.IsReduced Γ(g.image, g.imageι ⁻¹ᵁ U) :=
      isReduced_of_injective (g.toImage.app _).hom (g.toImage_app_injective ⟨U, hU⟩)
    have hx' : x ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hx
    obtain ⟨y, rfl⟩ := hx'
    exact isReduced_of_injective _ (asIso (hV.fromSpec.stalkMap y)).commRingCatIsoToRingEquiv.injective
  have := isReduced_of_isReduced_stalk g.image
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem exists_common_galois_extension {P : Scheme.{0}} (b : P ⟶ Spec (.of ℚ)) [IsProper b] (g : Spec (.of F) ⟶ P) :
    ∃ (M : ProperIntegralVariety F) (c : M.X ⟶ P), IsClosedImmersion c ∧ field_range_le_of_ratios_generate M ≫ c = g := by
  have := integral_image_of_spec_field g
  have h : g.toImage (IsLocalRing.closedPoint F) ⤳ genericPoint g.image := by
    rw [specializes_iff_mem_closure]
    convert g.toImage.denseRange (genericPoint g.image)
    ext x
    constructor
    · rintro rfl
      exact ⟨_, rfl⟩
    · rintro ⟨p, rfl⟩
      exact congrArg g.toImage (Subsingleton.elim (α := PrimeSpectrum F) _ _)
  let ι := g.image.presheaf.stalkSpecializes h ≫ Scheme.stalkClosedPointTo g.toImage
  refine ⟨⟨g.image, g.imageι ≫ b, ι.hom⟩, g.imageι, inferInstance, ?_⟩
  change (Spec.map ι ≫ g.image.fromSpecStalk _) ≫ _ = _
  rw [Spec.map_comp, Category.assoc _ _ (g.image.fromSpecStalk _), Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk, Scheme.Hom.toImage_imageι]

attribute [local instance] MvPolynomial.gradedAlgebra

variable [CharZero F] {ι : Type} (ρ : ι → F)

def homogeneous_localization_eval_2 (f : MvPolynomial ι ℚ) (h : aeval ρ f ≠ 0) : Away (homogeneousSubmodule ι ℚ) f →+* F :=
  (Localization.awayLift (aeval ρ : MvPolynomial ι ℚ →ₐ[ℚ] F).toRingHom f (Ne.isUnit h)).comp
    (algebraMap _ (Localization.Away f))

theorem away_eval_mk {f : MvPolynomial ι ℚ} (h : aeval ρ f ≠ 0) {d : ℕ} (hf : f ∈ homogeneousSubmodule ι ℚ d) (n a ha) :
    homogeneous_localization_eval_2 ρ f h (Away.mk _ hf n a ha) = aeval ρ a / aeval ρ f ^ n := by
  rw [homogeneous_localization_eval_2, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  rw [Away.val_mk, Localization.mk_eq_mk', Localization.awayLift, IsLocalization.Away.lift,
    IsLocalization.lift_mk'_spec]
  simp
  field_simp

theorem evaluation_comp_away_map {f g x : MvPolynomial ι ℚ} (h : aeval ρ f ≠ 0) (h' : aeval ρ x ≠ 0) {d e : ℕ}
    (hf : f ∈ homogeneousSubmodule ι ℚ d) (hg : g ∈ homogeneousSubmodule ι ℚ e) (hx : x = f * g) :
    (homogeneous_localization_eval_2 ρ x h').comp (awayMap _ hg hx) = homogeneous_localization_eval_2 ρ f h := by
  ext a
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ hf a
  rw [RingHom.comp_apply, awayMap_mk, away_eval_mk, away_eval_mk]
  subst hx
  rw [map_mul, mul_ne_zero_iff] at h'
  simp only [map_mul, map_pow, mul_pow]
  have := h'.2
  field_simp

theorem range_eq_coordinate_hypersurface (j : ι) (h : aeval ρ (X j : MvPolynomial ι ℚ) ≠ 0) : (homogeneous_localization_eval_2 ρ (X j) h).range = hypersurface_of_finite_trdeg ρ j := by
  have hj : (X j : MvPolynomial ι ℚ) ∈ homogeneousSubmodule ι ℚ 1 := isHomogeneous_X _ _
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ hj a
    rw [away_eval_mk, aeval_def, eval₂_eq, Finset.sum_div]
    refine sum_mem fun s hs => ?_
    have hn : ∑ i ∈ s.support, s i = n := by
      have := ha (mem_support_iff.1 hs)
      simpa [Finsupp.weight_apply, Finsupp.sum] using this
    rw [mul_div_assoc, ← hn, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    refine mul_mem (Subring.subset_closure (.inl ⟨_, rfl⟩)) (prod_mem fun i _ => ?_)
    rw [← div_pow, aeval_X]
    exact pow_mem (Subring.subset_closure (.inr ⟨_, rfl⟩)) _
  · rw [hypersurface_of_finite_trdeg, Subring.closure_le]
    rintro _ (⟨q, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Away.mk _ hj 0 (C q) (isHomogeneous_C _ _), (away_eval_mk ρ h hj _ _ _).trans (by simp)⟩
    · exact ⟨Away.mk _ hj 1 (X i) (isHomogeneous_X _ _), (away_eval_mk ρ h hj _ _ _).trans (by simp)⟩

theorem exists_eventual_specialization_limit [Fintype ι] : ∃ b : Proj (homogeneousSubmodule ι ℚ) ⟶ Spec (.of ℚ), IsProper b := by
  have : Algebra.FiniteType (homogeneousSubmodule ι ℚ 0) (MvPolynomial ι ℚ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℚ _ _
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap ℚ (homogeneousSubmodule ι ℚ 0)))) := by
    refine IsClosedImmersion.spec_of_surjective _ fun a => ?_
    obtain ⟨a, ha⟩ := a
    have hb := ha
    rw [homogeneousSubmodule_zero, Submodule.mem_one] at hb
    obtain ⟨q, rfl⟩ := hb
    exact ⟨q, rfl⟩
  exact ⟨Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (homogeneousSubmodule ι ℚ 0))), inferInstance⟩

theorem base_change_degree_discriminant_bound [Fintype ι] (h : ρ ≠ 0) :
    ∃ (M : ProperIntegralVariety F) (U : ι → M.X.Opens), ∀ j, ρ j ≠ 0 → M.AnalyticGroupCoordinatesAtOne (U j) (hypersurface_of_finite_trdeg ρ j) := by
  obtain ⟨b, hb⟩ := exists_eventual_specialization_limit (ι := ι)
  obtain ⟨j₀, h₀⟩ := Function.ne_iff.1 h
  have hX (j : ι) : (X j : MvPolynomial ι ℚ) ∈ homogeneousSubmodule ι ℚ 1 := isHomogeneous_X _ _
  have e (j : ι) (h : ρ j ≠ 0) : aeval ρ (X j : MvPolynomial ι ℚ) ≠ 0 := by simpa using h
  obtain ⟨M, c, hc, hg⟩ := exists_common_galois_extension b (Spec.map (CommRingCat.ofHom (homogeneous_localization_eval_2 ρ (X j₀) (e j₀ h₀))) ≫
    Proj.awayι _ (X j₀) (hX j₀) one_pos)
  refine ⟨M, fun j => c ⁻¹ᵁ (Proj.awayι _ (X j) (hX j) one_pos).opensRange, fun j hj => ?_⟩
  rw [← range_eq_coordinate_hypersurface ρ j (e j hj)]
  refine smooth_local_coordinates_of_open_immersion M c _ (CommRingCat.ofHom (homogeneous_localization_eval_2 ρ (X j) (e j hj))) ?_
  have hx : aeval ρ (X j * X j₀ : MvPolynomial ι ℚ) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (e j hj) (e j₀ h₀)
  rw [hg, ← evaluation_comp_away_map ρ (e j hj) hx (hX j) (hX j₀) rfl, ← evaluation_comp_away_map ρ (e j₀ h₀) hx (hX j₀) (hX j) (mul_comm _ _),
    CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

end w_arith.UniformTestBounds.ValuationSchemes
