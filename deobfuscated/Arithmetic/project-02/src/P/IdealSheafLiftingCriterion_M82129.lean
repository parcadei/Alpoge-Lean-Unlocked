import P.NumberFieldHeightBoundCondition_M45419
import P.SpecMapInclusionComp_M92108
import P.ProjectiveIdealOfChartGenerators_M01392

noncomputable section

open CategoryTheory AlgebraicGeometry w_arith.V.SchemeSetting_1 w_arith.Hyperbolic_1.IdealLocus

namespace w_arith.Hyperbolic_1

theorem ideal_sheaf_lifting_criterion (hle_120 : bombieri_lang_conjecture_9) {k K : Type} [Field k] [Field K] [Algebra k K]
    (Y : ProjectiveImageCriterion k K) {X X' : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k))
    (η : Spec (CommRingCat.of K) ⟶ X) (π : X' ⟶ X) (J : X.IdealSheafData)
    (hR : ∃ ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X,
      (∀ b, IsOpenImmersion (ι b) ∧
        ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.exists_chart_for_parameter_fiber b))) ∧
        Spec.map (CommRingCat.ofHom (Y.exists_chart_for_parameter_fiber b).val.toRingHom) ≫ ι b = η) ∧
      (∀ x : X, ∃ b q, (ι b).base q = x) ∧
      ∀ b c (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
        (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.exists_chart_for_parameter_fiber b) ∉ q.asIdeal)
    (hπ : SchemeGeometry_7.ideal_morphism_condition π J) (eva_108 : Nonempty X') :
    ∃ (Y' : ProjectiveImageCriterion k K) (η' : Spec (CommRingCat.of K) ⟶ X'),
      (∃ ι' : ∀ b, Spec (CommRingCat.of (Y'.exists_chart_for_parameter_fiber b)) ⟶ X',
        (∀ b, IsOpenImmersion (ι' b) ∧
          ι' b ≫ π ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y'.exists_chart_for_parameter_fiber b))) ∧
          Spec.map (CommRingCat.ofHom (Y'.exists_chart_for_parameter_fiber b).val.toRingHom) ≫ ι' b = η') ∧
        (∀ x : X', ∃ b q, (ι' b).base q = x) ∧
        ∀ b c (q : PrimeSpectrum (Y'.exists_chart_for_parameter_fiber b)), (∃ q', (ι' c).base q' = (ι' b).base q) ↔
          (⟨Y'.x c / Y'.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y'.exists_chart_for_parameter_fiber b) ∉ q.asIdeal) ∧
      η' ≫ π = η ∧ ∀ b', ∃ b, Y.exists_chart_for_parameter_fiber b ≤ Y'.exists_chart_for_parameter_fiber b' := by
  obtain ⟨ι, hι, hcov, h_loc_8341⟩ := hR
  have hopen : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  have hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.exists_chart_for_parameter_fiber b).val.toRingHom) ≫ ι b = η :=
    fun b => (hι b).2.2
  obtain ⟨R, e, g, a, hga⟩ :=
    hle_120 k K Y (fun b => chart_vanishing_ideal_1 J (ι b)) (generic_point_chart_compatibility_1 ι hopen η hη h_loc_8341 J)
  have hne' : ∃ l, g l ≠ 0 := by
    obtain ⟨x'⟩ := eva_108
    obtain ⟨i, q, hq⟩ := hcov (π.base x')
    have := hopen i
    have hx : x' ∈ π ⁻¹ᵁ (ι i ''ᵁ ⊤) := ⟨q, trivial, hq⟩
    obtain ⟨l, -, -, -, -, -, hl⟩ := chart_vanishing_of_span_generators hπ (hga i).2 hx
    refine ⟨l, fun h => hl (Subtype.ext ?_)⟩
    rw [(hga i).1 l, h, zero_div]
    rfl
  obtain ⟨G, hG⟩ := projective_ideal_of_chart_generators (fun b => chart_vanishing_ideal_1 J (ι b)) g a (fun b => (hga b).1)
    (fun b => (hga b).2) hne'
  refine ⟨G.lifted_constraint_subspace,
    Spec.map (CommRingCat.ofHom (G.lifted_constraint_subspace.exists_chart_for_parameter_fiber 0).val.toRingHom) ≫ blowup_chart_coordinate_1 hπ ι G hG 0,
    ⟨blowup_chart_coordinate_1 hπ ι G hG, fun j => ⟨ideal_morphism_chart_criterion hπ ι hopen G hG j,
      chart_factorization_of_span hπ ι G hG (fun b => (hι b).2.1) j,
      ideal_morphism_chart_compatibility hπ ι η hη G hG j⟩,
    open_chart_ideal_criterion hπ ι hopen G hG hcov, ideal_sheaf_open_cover_criterion hπ ι hopen η hη h_loc_8341 G hG⟩,
    ?_, fun j => ⟨G.ambient_index j, G.ambient_fibre_le_lifted_fibre j⟩⟩
  rw [Category.assoc, vanishing_ideal_coordinate_relation, parameter_chart_morphism, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  exact hη (G.ambient_index 0)

theorem scheme_condition_holds_1 : galois_restriction_of_bombieri_lang := by
  intro hle_120 k K _ _ _ Y X X' f π J hR hπ eva_108
  obtain ⟨ι, η, hR'⟩ := hR
  obtain ⟨Y', η', ⟨ι', hR''⟩, -, -⟩ := ideal_sheaf_lifting_criterion hle_120 Y f η π J ⟨ι, hR'⟩ hπ eva_108
  exact ⟨Y', ι', η', hR''⟩

end w_arith.Hyperbolic_1
