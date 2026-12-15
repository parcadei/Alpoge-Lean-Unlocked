import Mathlib
import R.LiftUnique_M92452
import R.CompBaseApply_M09175
import R.SchemeResolutionProperty_M25534
import R.TransitionIsBlowup_M98547
import R.MapIdealEqKer_M18867
import R.FlatModelMap_M64701
import R.IndexedSchemeNoetherian_M86477
import R.TransitionCompAffinePieceMap_M98253
import R.FlatBaseChangeCompatible_M04576
import R.MarkedTransformPullback_M86067
import R.CompatibleBlowupStep_M84508
import R.CompatibleBlowupStep_M64189
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.TransitionSuccEqComp_M05136
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.FiniteBlowupSequenceOfRelation_M95276
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace FlatModelMap

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {h_arg_6751 : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType h_arg_6751]
  {S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex} {S' : AffineSchemeModel k' Y' h_arg_6751}

private theorem hom_apply_congr {A B : Scheme.{u}} {f g : A ⟶ B} (e : f = g) (a : A) :
    f a = g a := by
  rw [e]

@[reassoc]
theorem reindex_blowup_transition (F : FlatModelMap S S') (j : ℕ) (hj : j < S'.sum_nat_abs_coeff_le)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    F.matrix_period_point (j + 1) (Nat.succ_le_of_lt hj) ≫ S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem hσ =
      S'.transition_morphism j ≫ F.matrix_period_point j (le_of_lt hj) := by
  have hσ' : F.reindex j + 1 ≤ F.reindex (j + 1) := F.reindex_lt_succ_3 j hj
  have key : S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem hσ' ≫ S.transition_morphism (F.reindex j) = S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem hσ := by
    rw [show S.transition_morphism (F.reindex j) = S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem (Nat.le_succ (F.reindex j)) from
        S.blowup_sequence_1.transition_map_eq_descend _, S.blowup_sequence_1.transition_comp_1]
  have hw := (F.is_pullback_transition_of_flat j hj hσ').w
  rw [Category.assoc, key] at hw
  exact hw

@[reassoc]
theorem reindex_scheme_transition (F : FlatModelMap S S') (j : ℕ) (hj : j < S'.sum_nat_abs_coeff_le)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    F.reindexed_scheme_map (j + 1) (Nat.succ_le_of_lt hj) ≫ S.transition_morphism_1 hσ =
      S'.stage_transition j ≫ F.reindexed_scheme_map j (le_of_lt hj) := by
  have : Mono (S.stage_morphism (F.reindex j)) := inferInstance
  rw [← cancel_mono (S.stage_morphism (F.reindex j))]
  have e1 : (F.reindexed_scheme_map (j + 1) (Nat.succ_le_of_lt hj) ≫ S.transition_morphism_1 hσ) ≫
        S.stage_morphism (F.reindex j)
      = S'.stage_morphism (j + 1) ≫ (S'.transition_morphism j ≫ F.matrix_period_point j (le_of_lt hj)) := by
    rw [Category.assoc, S.stage_morphism_descend, ← Category.assoc, F.reindexed_stage_naturality,
      Category.assoc, F.reindex_blowup_transition j hj hσ]
  have e2 : (S'.stage_transition j ≫ F.reindexed_scheme_map j (le_of_lt hj)) ≫ S.stage_morphism (F.reindex j)
      = S'.stage_morphism (j + 1) ≫ (S'.transition_morphism j ≫ F.matrix_period_point j (le_of_lt hj)) := by
    rw [Category.assoc, F.reindexed_stage_naturality, ← Category.assoc, S'.transition_comp_stage, Category.assoc]
  rw [e1, e2]

@[reassoc]
theorem coprod_inr_reindex_stage (F : FlatModelMap S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le) :
    (coprod.inr : S'.stage_scheme j ⟶ S'.stage_scheme_2 j) ≫ F.stage_comparison_map j hj =
      F.reindexed_stage_map j hj ≫
        (coprod.inr : S.stage_scheme (F.reindex j) ⟶ S.stage_scheme_2 (F.reindex j)) := by
  simp [FlatModelMap.stage_comparison_map]

private theorem reindex_coprod_transition (F : FlatModelMap S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.sum_nat_abs_coeff_le)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    S'.uniform_bound_of_monic_family j ≫ F.stage_comparison_map j (le_of_lt hj) =
      F.stage_comparison_map (j + 1) (Nat.succ_le_of_lt hj) ≫ S.inverse_transition hσ := by
  apply coprod.hom_ext
  · have e1 : (coprod.inl : S'.indexed_scheme (j + 1) ⟶ S'.stage_scheme_2 (j + 1)) ≫
          (S'.uniform_bound_of_monic_family j ≫ F.stage_comparison_map j (le_of_lt hj))
        = S'.stage_transition j ≫ F.reindexed_scheme_map j (le_of_lt hj) ≫ coprod.inl := by
      rw [← Category.assoc, S'.inl_comp_stage_transition, Category.assoc, F.inl_comp_stage_map]
    have e2 : (coprod.inl : S'.indexed_scheme (j + 1) ⟶ S'.stage_scheme_2 (j + 1)) ≫
          (F.stage_comparison_map (j + 1) (Nat.succ_le_of_lt hj) ≫ S.inverse_transition hσ)
        = S'.stage_transition j ≫ F.reindexed_scheme_map j (le_of_lt hj) ≫ coprod.inl := by
      rw [← Category.assoc, F.inl_comp_stage_map, Category.assoc, S.forward_transition_inl,
        ← Category.assoc, F.reindex_scheme_transition j hj hσ, Category.assoc]
    rw [e1, e2]
  · apply S'.stage_morphism_ext (j + 1)
    intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
    · have h1 := F.stage_inclusion_comp_reindexed_map (j + 1) (Nat.succ_le_of_lt hj) s hs
      have h4 := F.stage_inclusion_comp_reindexed_map j (le_of_lt hj) s hlt
      have h2 := S.stage_transition_comp_forward (F.reindex_strict_mono_1 hlt (le_of_lt hj)) hσ
      have h3 := S.inverse_transition_inr hσ
      have abv_100 := S'.transition_comp_eq_inr j (F.stage_comparison_map j (le_of_lt hj))
      rw [reassoc_of% h1, ← h2]
      rw [S'.transition_succ_eq_comp s j hlt]
      simp only [Category.assoc]
      rw [abv_100, h4, h3]
    · subst heq
      have h1 := F.stage_inclusion_comp_reindexed_map (s + 1) (Nat.succ_le_of_lt hj) s hs
      rw [reassoc_of% h1, S.inl_comp_descend hσ (le_refl (F.reindex s))
          (F.reindex_lt_succ_3 s hj), S.transition_refl_3]
      rw [S'.transition_adjacent_eq_successor s]
      simp only [Category.id_comp]
      rw [S'.stage_inl_comp_eq s (F.stage_comparison_map s (le_of_lt hj)),
        F.inl_comp_stage_map, F.reindex_stage_square_assoc s hj coprod.inl]

private theorem reindex_coprod_stage_ideal (F : FlatModelMap S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le) :
    S'.stage_ideal_sheaf_1 i = (S.stage_ideal_sheaf_1 (F.reindex i)).comap (F.stage_comparison_map i hi.le) := by
  apply SchemeGeometry_7.ideal_sheaf_ext_coprod
  · have l1 : (S'.stage_ideal_sheaf_1 i).comap
        (coprod.inl : S'.indexed_scheme i ⟶ S'.stage_scheme_2 i) = S'.stage_ideal_2 i := by
      rw [S'.stage_ideal_eq_kernel_inl, SchemeGeometry_7.ker_comp_inl_comap,
        Scheme.IdealSheafData.ker_subschemeι]
    have exists_square_decomposition_of_quartic : (S.stage_ideal_sheaf_1 (F.reindex i)).comap
        (coprod.inl : S.indexed_scheme (F.reindex i) ⟶ S.stage_scheme_2 (F.reindex i))
        = S.stage_ideal_2 (F.reindex i) := by
      rw [S.stage_ideal_eq_kernel_inl, SchemeGeometry_7.ker_comp_inl_comap,
        Scheme.IdealSheafData.ker_subschemeι]
    rw [l1, ← Scheme.IdealSheafData.comap_comp, F.inl_comp_stage_map,
      Scheme.IdealSheafData.comap_comp, exists_square_decomposition_of_quartic, ← F.stage_ideal_eq_comap i hi]
  · have r1 : (S'.stage_ideal_sheaf_1 i).comap
        (coprod.inr : S'.stage_scheme i ⟶ S'.stage_scheme_2 i) = ⊤ := by
      rw [S'.stage_ideal_eq_kernel_inl]
      exact SchemeGeometry_7.ker_inl_comap_inr_1 _
    rw [r1, ← Scheme.IdealSheafData.comap_comp, F.coprod_inr_reindex_stage,
      Scheme.IdealSheafData.comap_comp, S.stage_ideal_eq_kernel_inl,
      SchemeGeometry_7.ker_inl_comap_inr_1]
    simp

private theorem pullback_skipped_center_eq_top (F : FlatModelMap S S') (h : S.ideal_sheaf_resolution_condition) (i : ℕ)
    (hi : i < S.sum_nat_abs_coeff_le) (h_ne_146 : ∀ j, j < S'.sum_nat_abs_coeff_le → F.reindex j ≠ i) :
    ((S.blowup_sequence h).center i).comap (pullback.snd F.localization_away_hom ((S.blowup_sequence h).structure_morphism_to_spec i)) = ⊤ := by
  rw [SchemeGeometry_7.AffineSchemeModel.blowup_sequence_center]
  apply SchemeGeometry_7.comap_eq_top_of_avoids_support_1
  intro x hx
  rw [S.stage_ideal_eq_kernel_inl] at hx
  have hmem : (pullback.snd F.localization_away_hom ((S.blowup_sequence h).structure_morphism_to_spec i)) x ∈
      closure (Set.range
        (⇑((S.stage_ideal_2 i).subschemeι ≫
          (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i)))) := by
    rw [← Scheme.Hom.support_ker]
    exact hx
  have hrange : Set.range
        (⇑((S.stage_ideal_2 i).subschemeι ≫ (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i)))
      ⊆ (⇑(coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i)) ''
        (↑(S.stage_ideal_2 i).support : Set (S.indexed_scheme i)) := by
    rintro y ⟨t, rfl⟩
    refine ⟨(S.stage_ideal_2 i).subschemeι t, ?_, (Scheme.Hom.comp_apply _ _ t).symm⟩
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact Set.mem_range_self t
  have hce : Topology.IsClosedEmbedding
      (⇑(coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i)) :=
    AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding
      (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i)
  have h_loc_4219 : IsClosed (↑(S.stage_ideal_2 i).support : Set (S.indexed_scheme i)) :=
    (S.stage_ideal_2 i).support.2
  have hclosed : IsClosed ((⇑(coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i)) ''
      (↑(S.stage_ideal_2 i).support : Set (S.indexed_scheme i))) :=
    hce.isClosedMap _ h_loc_4219
  obtain ⟨a, ha, hax⟩ := (closure_minimal hrange hclosed) hmem
  have polynomial_differentiation : (S.stage_morphism i) a ∈ (↑(S.stage_ideal_sheaf_2 i).support : Set (S.hom_congruence_of_trace_nondegenerate i)) :=
    S.stage_support_preimage i ha
  set b := (pullback.fst F.localization_away_hom ((S.blowup_sequence h).structure_morphism_to_spec i)) x with hb
  have h_exists_120 := hom_apply_congr (pullback.condition (f := F.localization_away_hom)
    (g := (S.blowup_sequence h).structure_morphism_to_spec i)) x
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h_exists_120
  have h_loc_15186 : ((S.blowup_sequence h).structure_morphism_to_spec i) ((coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i) a)
      = (S.stage_morphism_2 i) a :=
    hom_apply_congr (SchemeGeometry_7.stage_inclusion_comp_projection S h i) a
  have h_loc_6245 := hom_apply_congr F.embedding_is_pullback.w b
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h_loc_6245
  have hae := hom_apply_congr (S.stage_embedding_commutes i) a
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hae
  have h_loc_2985 : F.scheme_map (S'.emb b) = (S.blowup_sequence_1.structure_morphism_to_spec i) ((S.stage_morphism i) a) := by
    rw [← h_loc_6245, ← hae, ← h_loc_15186, hax, ← h_exists_120]
  obtain ⟨z, coordinate_height_bound_one, hz2⟩ :=
    Scheme.Pullback.exists_preimage_pullback (S'.emb b) ((S.stage_morphism i) a) h_loc_2985
  have hcs := F.comap_eq_top_of_skipped i hi (fun j hj => h_ne_146 j hj)
    (pullback F.scheme_map (S.blowup_sequence_1.structure_morphism_to_spec i))
    (pullback.snd F.scheme_map (S.blowup_sequence_1.structure_morphism_to_spec i))
    (pullback.fst F.scheme_map (S.blowup_sequence_1.structure_morphism_to_spec i))
    ((IsPullback.of_hasPullback F.scheme_map (S.blowup_sequence_1.structure_morphism_to_spec i)).flip)
  have h_loc_8439 : (pullback.snd F.scheme_map (S.blowup_sequence_1.structure_morphism_to_spec i)) z ∈
      (S.stage_ideal_sheaf_2 i).support := by
    rw [hz2]; exact polynomial_differentiation
  have hz : z ∈ ((S.stage_ideal_sheaf_2 i).comap
      (pullback.snd F.scheme_map (S.blowup_sequence_1.structure_morphism_to_spec i))).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact h_loc_8439
  rw [hcs] at hz
  simp at hz
  exact hz

private def stage_pullback_iso_1 (F : FlatModelMap S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.ideal_sheaf_resolution_condition) (h' : S'.ideal_sheaf_resolution_condition)
    (i : ℕ) (hi : i ≤ (S'.blowup_sequence h').length) :
    (S'.blowup_sequence h').extend_by_product i ≅ pullback F.localization_away_hom ((S.blowup_sequence h).structure_morphism_to_spec (F.reindex i)) :=
  ((F.reindex_blowup_is_pullback h h' i
    (by rwa [SchemeGeometry_7.AffineSchemeModel.blowup_sequence_length] at hi)).flip).isoPullback

private theorem stage_pullback_iso_hom_fst (F : FlatModelMap S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.ideal_sheaf_resolution_condition) (h' : S'.ideal_sheaf_resolution_condition)
    (i : ℕ) (hi : i ≤ (S'.blowup_sequence h').length) :
    (F.stage_pullback_iso_1 h h' i hi).hom ≫ pullback.fst F.localization_away_hom ((S.blowup_sequence h).structure_morphism_to_spec (F.reindex i))
      = (S'.blowup_sequence h').structure_morphism_to_spec i :=
  IsPullback.isoPullback_hom_fst _

private theorem stage_pullback_iso_hom_snd (F : FlatModelMap S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.ideal_sheaf_resolution_condition) (h' : S'.ideal_sheaf_resolution_condition)
    (i : ℕ) (hi : i ≤ (S'.blowup_sequence h').length) :
    (F.stage_pullback_iso_1 h h' i hi).hom ≫ pullback.snd F.localization_away_hom ((S.blowup_sequence h).structure_morphism_to_spec (F.reindex i))
      = F.stage_comparison_map i (by rwa [SchemeGeometry_7.AffineSchemeModel.blowup_sequence_length] at hi) :=
  IsPullback.isoPullback_hom_snd _

theorem blowup_sequence_compatible_localization (F : FlatModelMap S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    (h : S.ideal_sheaf_resolution_condition) (h' : S'.ideal_sheaf_resolution_condition) :
    is_blowup_sequence_compatible F.localization_away_hom (S'.blowup_sequence h') (S.blowup_sequence h) := by
  refine ⟨F.reindex, fun i hi => F.stage_pullback_iso_1 h h' i hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [SchemeGeometry_7.AffineSchemeModel.blowup_sequence_length] at hi ⊢
    exact F.reindex_lt i hi
  · intro i j hj hij
    rw [SchemeGeometry_7.AffineSchemeModel.blowup_sequence_length] at hj
    exact F.reindex_strict_mono hij hj
  · rw [SchemeGeometry_7.AffineSchemeModel.blowup_sequence_length, SchemeGeometry_7.AffineSchemeModel.blowup_sequence_length]
    exact F.reindex_length
  · intro i hi hns
    have hi' : i < S.sum_nat_abs_coeff_le := by rwa [SchemeGeometry_7.AffineSchemeModel.blowup_sequence_length] at hi
    have h_ne_146 : ∀ j, j < S'.sum_nat_abs_coeff_le → F.reindex j ≠ i := by
      intro j hj he
      exact hns ⟨j, by rwa [SchemeGeometry_7.AffineSchemeModel.blowup_sequence_length], he⟩
    rintro ⟨x, hx⟩
    rw [F.pullback_skipped_center_eq_top h i hi' h_ne_146] at hx
    simp at hx
    exact hx
  · intro i hi
    exact F.stage_pullback_iso_hom_fst h h' i hi
  · intro i hi hr
    have hi' : i < S'.sum_nat_abs_coeff_le := by rwa [SchemeGeometry_7.AffineSchemeModel.blowup_sequence_length] at hi
    apply pullback.hom_ext
    · rw [Category.assoc, F.stage_pullback_iso_hom_fst, Category.assoc,
        BlowupSequence_1.pullback_transition_fst, F.stage_pullback_iso_hom_fst,
        BlowupSequence_1.transition_map_eq_descend, BlowupSequence_1.transition_comp_structure_morphism]
    · rw [Category.assoc, F.stage_pullback_iso_hom_snd, Category.assoc,
        BlowupSequence_1.pullback_transition_snd, ← Category.assoc, F.stage_pullback_iso_hom_snd,
        SchemeGeometry_7.blowup_sequence_transition, SchemeGeometry_7.blowup_descent_eq_inverse_transition]
      exact F.reindex_coprod_transition i hi' hr
  · intro i hi
    have hi' : i < S'.sum_nat_abs_coeff_le := by rwa [SchemeGeometry_7.AffineSchemeModel.blowup_sequence_length] at hi
    rw [F.stage_pullback_iso_hom_snd, SchemeGeometry_7.AffineSchemeModel.blowup_sequence_center, SchemeGeometry_7.AffineSchemeModel.blowup_sequence_center]
    exact F.reindex_coprod_stage_ideal i hi'

theorem flat_model_map_commutes (F : FlatModelMap S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    (h : S.ideal_sheaf_resolution_condition) (h' : S'.ideal_sheaf_resolution_condition) :
    compatible_blowup_sequences F.localization_away_hom (S'.blowup_sequence_of_resolution h') (S.blowup_sequence_of_resolution h) :=
  (F.blowup_sequence_compatible_localization h h').compatible_blowup_step_1

end FlatModelMap

end SchemeGeometry_7

end
