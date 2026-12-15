import Mathlib
import R.BlowupChartCoordinateApply_M68617
import R.ExistsLocalSectionRefinement_M69369
import R.ChartConditionIffExistsCoordinates_M86516
import R.AppTopCompApply_M67315
import R.EtaleCoordinateChart_M97060
import R.StableUnderBaseChangedEndomorphism_M91027
import R.LocalIdealPresentation_M19502
import R.LocalSqErrorCutoffEstimate_M59561
import R.CubicSplittingHeightTransfer_M17238

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem comap_subscheme_inclusion {W : Scheme.{u}} (J : W.IdealSheafData) :
    J.comap J.subschemeι = ⊥ := by
  simp [Scheme.IdealSheafData.comap]

theorem card_erase_coordinate (m : ℕ) (S : Finset (Fin m)) (a : Fin m) (ha : a ∈ S) :
    (erase_coordinate_indices m S a).card = S.card - 1 := by
  classical
  rw [← Finset.card_erase_of_mem ha]
  refine Finset.card_bij (fun t _ => complement_order_embedding m ({a} : Finset (Fin m)) t) ?_ ?_ ?_
  · intro t ht
    rw [mem_complement_indices_iff] at ht
    refine Finset.mem_erase.mpr ⟨?_, ht⟩
    intro hcontra
    exact (complement_embedding_not_mem m {a} t) (by rw [hcontra]; exact Finset.mem_singleton_self a)
  · intro t₁ _ t₂ _ h_loc_5482
    exact (complement_order_embedding m ({a} : Finset (Fin m))).injective h_loc_5482
  · intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_erase.mp hb
    obtain ⟨t, ht⟩ := exists_complement_index m ({a} : Finset (Fin m)) (by simpa using hb1)
    exact ⟨t, mem_complement_indices m S a hb2 ht, ht⟩

namespace LocalIdealPresentation

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

theorem comap_subscheme_eq_bot (C : LocalIdealPresentation p τ I c) :
    C.finite_local_ideals.local_ideal_sheaf.comap C.finite_local_ideals.local_ideal_sheaf.subschemeι = ⊥ :=
  comap_subscheme_inclusion C.finite_local_ideals.local_ideal_sheaf

theorem ker_to_closed_subscheme (C : LocalIdealPresentation p τ I c) [IsClosedImmersion τ] :
    Scheme.Hom.ker C.to_closed_subscheme =
      (Scheme.Hom.ker C.chart_projection).comap C.finite_local_ideals.local_ideal_sheaf.subschemeι := by
  have h := Scheme.Hom.ker_comp C.to_closed_subscheme C.finite_local_ideals.local_ideal_sheaf.subschemeι
  rw [C.closed_subscheme_lift_comp] at h
  rw [h, map_comap_closed_immersion]

theorem presentation_codimension_step (C : LocalIdealPresentation p τ I c) [IsClosedImmersion τ] :
    relative_morphism_condition (C.finite_local_ideals.local_ideal_sheaf.subschemeι ≫ C.proj ≫ p) C.to_closed_subscheme
      (c - 1) := by
  intro x
  obtain ⟨i, y, hy⟩ :=
    SchemeGeometry_1.FiniteLocalIdeals.local_morphisms_jointly_surjective C.finite_local_ideals (C.chart_projection.base x)
  have h_mem_1970 : C.chart_projection.base x ∈ C.finite_local_ideals.local_ideal_open i := by
    rw [← hy]
    exact Set.mem_range_self y
  have h_mem_2522 : C.finite_local_ideals.local_ideals_projection.base (C.chart_projection.base x) ∈ C.finite_local_ideals.domains_open i := by
    rw [← hy]
    exact SchemeGeometry_1.FiniteLocalIdeals.local_projection_mem_domain C.finite_local_ideals i y
  have h1 : τ.base (C.structure_morphism_3.base x)
      = C.finite_local_ideals.local_ideals_projection.base (C.chart_projection.base x) := by
    have h0 : C.structure_morphism_3 ≫ τ = C.chart_projection ≫ C.proj := Limits.pullback.condition
    have h2 := congrArg (fun f : C.associated_scheme ⟶ X' => f.base x) h0
    simpa using h2
  rcases C.adapted i with ⟨-, h_le_8549⟩ | ⟨n, ch, S, j, hcard, h_mem_2158, exists_det_difference_representation, hloc⟩
  · exfalso
    refine h_le_8549 (C.structure_morphism_3.base x) ?_
    rw [h1]
    exact h_mem_2522
  · have h_loc_14748 : IsAffineOpen (C.finite_local_ideals.local_ideal_open i) :=
      SchemeGeometry_1.FiniteLocalIdeals.is_affine_open_local_ideal C.finite_local_ideals i (C.is_affine_open_1 i)
    have h_loc_22125 : Scheme.Hom.ker C.chart_projection
        = (Scheme.Hom.ker τ).comap C.finite_local_ideals.local_ideals_projection := C.chart_projection_kernel
    have hH : restrict_ideal_sheaf C.finite_local_ideals.local_ideal_sheaf (C.finite_local_ideals.local_ideal_open i) =
        (C.finite_local_ideals.local_ideal_chart i ch).coordinate_stratum_ideal_1 {j} := by
      rw [SchemeGeometry_1.FiniteLocalIdeals.local_ideal_eq_comap C.finite_local_ideals i,
        SchemeGeometry_1.FiniteLocalIdeals.transport_coordinate_stratum_ideal C.finite_local_ideals i ch {j}, hloc]
    have h2 := SchemeGeometry_1.FiniteLocalIdeals.restrict_comap_local_projection
      C.finite_local_ideals i (Scheme.Hom.ker τ)
    have h3 := SchemeGeometry_1.FiniteLocalIdeals.transport_coordinate_stratum_ideal C.finite_local_ideals i ch S
    have int_109 : restrict_ideal_sheaf (Scheme.Hom.ker C.chart_projection) (C.finite_local_ideals.local_ideal_open i) =
        (C.finite_local_ideals.local_ideal_chart i ch).coordinate_stratum_ideal_1 S := by
      rw [h_loc_22125, h3]
      exact h2.trans (by rw [exists_det_difference_representation])
    have hb : C.finite_local_ideals.local_ideal_sheaf.subschemeι.base (C.to_closed_subscheme.base x)
        = C.chart_projection.base x := by
      have h4 := congrArg (fun f : C.associated_scheme ⟶ C.finite_local_ideals.lie_word_functional_of_graph_condition => f.base x)
        C.closed_subscheme_lift_comp
      simpa using h4
    refine ⟨C.finite_local_ideals.local_ideal_sheaf.subschemeι ⁻¹ᵁ C.finite_local_ideals.local_ideal_open i, ?_,
      n - ({j} : Finset (Fin n)).card,
      (C.finite_local_ideals.local_ideal_chart i ch).restrict_etale_chart h_loc_14748 C.finite_local_ideals.local_ideal_sheaf {j} hH,
      erase_coordinate_indices n S j, ?_, ?_⟩
    · show C.finite_local_ideals.local_ideal_sheaf.subschemeι.base (C.to_closed_subscheme.base x) ∈
        C.finite_local_ideals.local_ideal_open i
      rw [hb]
      exact h_mem_1970
    · rw [card_erase_coordinate n S j h_mem_2158, hcard]
    · rw [C.ker_to_closed_subscheme]
      exact restrict_stratum_to_hypersurface (C.finite_local_ideals.local_ideal_chart i ch)
        h_loc_14748 (Scheme.Hom.ker C.chart_projection) C.finite_local_ideals.local_ideal_sheaf S j int_109 hH

theorem is_iso_of_codimension_one (C : LocalIdealPresentation p τ I c) [IsClosedImmersion τ] (hc : c = 1) :
    IsIso C.to_closed_subscheme := by
  have h_loc_22125 : Scheme.Hom.ker C.chart_projection
      = (Scheme.Hom.ker τ).comap C.finite_local_ideals.local_ideals_projection := C.chart_projection_kernel
  have hlo_102 : Scheme.Hom.ker C.chart_projection = C.finite_local_ideals.local_ideal_sheaf := by
    rw [h_loc_22125]
    refine SchemeGeometry_1.FiniteLocalIdeals.ext_of_local_comap C.finite_local_ideals (fun i => ?_)
    have e1 : C.finite_local_ideals.local_ideal_sheaf.comap (C.finite_local_ideals.local_morphism i)
        = C.finite_local_ideals.binary_coordinate_ideal i :=
      SchemeGeometry_1.FiniteLocalIdeals.comap_local_ideal_sheaf C.finite_local_ideals i
    have e2 : ((Scheme.Hom.ker τ).comap C.finite_local_ideals.local_ideals_projection).comap
          (C.finite_local_ideals.local_morphism i)
        = restrict_ideal_sheaf (Scheme.Hom.ker τ) (C.finite_local_ideals.domains_open i) := by
      rw [← Scheme.IdealSheafData.comap_comp,
        SchemeGeometry_1.FiniteLocalIdeals.local_morphism_comp_projection C.finite_local_ideals i]
    rw [e1, e2]
    rcases C.adapted i with ⟨hloc, h_le_8549⟩ | ⟨n, ch, S, j, hcard, h_mem_2158, exists_det_difference_representation, hloc⟩
    · rw [hloc]
      exact restrict_kernel_eq_top τ (C.finite_local_ideals.domains_open i) h_le_8549
    · have hS : S = {j} := by
        have h1 : S.card = 1 := by rw [hcard, hc]
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        subst ha
        rw [Finset.mem_singleton] at h_mem_2158
        rw [h_mem_2158]
      rw [exists_det_difference_representation, hloc, hS]
  have h_ne_156 : Scheme.Hom.ker C.to_closed_subscheme = ⊥ := by
    rw [C.ker_to_closed_subscheme, hlo_102, C.comap_subscheme_eq_bot]
  exact IsClosedImmersion.isIso_iff_ker_eq_bot.mpr h_ne_156

end LocalIdealPresentation

end SchemeGeometry_7

end
