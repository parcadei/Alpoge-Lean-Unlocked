import Mathlib
import R.LiftUnique_M92452
import R.CompBaseApply_M09175
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.TransitionIsBlowup_M98547
import R.FlatModelMap_M64701
import R.IndexedSchemeNoetherian_M86477
import R.CoproductIsPullback_M41509
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.TransitionSuccEqComp_M05136
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]

namespace AffineSchemeModel

theorem stage_transition_comp_forward_1 (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) (s a b : ℕ)
    (hsa : s < a) (hab : a + 1 ≤ b) :
    S.stage_transition_morphism s a hsa ≫ S.successor_morphism a ≫ S.forward_transition hab =
      S.stage_transition_morphism s b (lt_of_lt_of_le hsa (le_trans (Nat.le_succ a) hab)) := by
  rw [← Category.assoc, ← S.transition_succ_eq_comp s a hsa, S.stage_transition_comp_forward]

theorem stage_step_comp_forward (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) (a b : ℕ) (hab : a + 1 ≤ b) :
    S.next_stage_morphism a ≫ S.forward_transition hab =
      S.stage_transition_morphism a b (lt_of_lt_of_le (Nat.lt_succ_self a) hab) := by
  rw [← S.transition_adjacent_eq_successor a, S.stage_transition_comp_forward]

def affine_piece_map (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) (h : S.ideal_sheaf_resolution_condition) (i : ℕ) :
    S.stage_scheme i ⟶ Y :=
  (coprod.inr : S.stage_scheme i ⟶ S.stage_scheme_2 i) ≫ (S.blowup_sequence h).structure_morphism_to_spec i

theorem transition_comp_affine_piece_map (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) (h : S.ideal_sheaf_resolution_condition) (s i : ℕ)
    (hs : s < i) :
    S.stage_transition_morphism s i hs ≫ S.affine_piece_map h i = S.stage_structure_map_1 s ≫ S.stage_morphism_2 s :=
  tower_structure_morphism_eq S h s i hs

theorem blowup_stage_structure_map (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) (h : S.ideal_sheaf_resolution_condition) (i : ℕ) :
    coprod.desc (S.stage_morphism_2 i) (S.affine_piece_map h i) = (S.blowup_sequence h).structure_morphism_to_spec i := by
  apply coprod.hom_ext
  · rw [coprod.inl_desc]
    exact (stage_inclusion_comp_projection S h i).symm
  · rw [coprod.inr_desc]
    rfl

end AffineSchemeModel

namespace FlatModelMap

variable {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {h_arg_6751 : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType h_arg_6751]
  {S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex} {S' : AffineSchemeModel k' Y' h_arg_6751}

theorem flat_localization_map (F : FlatModelMap S S') : AlgebraicGeometry.Flat F.localization_away_hom := by
  have hg : AlgebraicGeometry.Flat F.scheme_map := F.flat_base_map
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback F.embedding_is_pullback.flip hg

theorem reindex_succ_le (F : FlatModelMap S S') (j : ℕ) (hj : j < S'.sum_nat_abs_coeff_le) :
    F.reindex j + 1 ≤ F.reindex (j + 1) :=
  F.reindex_lt_succ_3 j hj

theorem reindex_strict_mono_1 (F : FlatModelMap S S') {s j : ℕ} (hsj : s < j)
    (hj : j ≤ S'.sum_nat_abs_coeff_le) : F.reindex s < F.reindex j :=
  F.reindex_strict_mono hsj hj

private theorem reindex_le_succ (F : FlatModelMap S S') (j : ℕ) (hj : j + 1 ≤ S'.sum_nat_abs_coeff_le) :
    F.reindex j ≤ F.reindex (j + 1) :=
  (F.reindex_lt_succ_3 j (by omega)).le

private theorem reindex_lt_succ (F : FlatModelMap S S') (j : ℕ) (hj : j + 1 ≤ S'.sum_nat_abs_coeff_le) :
    F.reindex j < F.reindex (j + 1) :=
  F.reindex_lt_succ_3 j (by omega)

theorem reindexed_stage_projection (F : FlatModelMap S S') (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le) :
    F.reindexed_scheme_map j hj ≫ S.stage_morphism_2 (F.reindex j) = S'.stage_morphism_2 j ≫ F.localization_away_hom := by
  have : CategoryTheory.Mono S.emb := inferInstance
  have key : (F.reindexed_scheme_map j hj ≫ S.stage_morphism_2 (F.reindex j)) ≫ S.emb
      = (S'.stage_morphism_2 j ≫ F.localization_away_hom) ≫ S.emb := by
    calc (F.reindexed_scheme_map j hj ≫ S.stage_morphism_2 (F.reindex j)) ≫ S.emb
        = F.reindexed_scheme_map j hj ≫ (S.stage_morphism_2 (F.reindex j) ≫ S.emb) := Category.assoc _ _ _
      _ = F.reindexed_scheme_map j hj ≫
            (S.stage_morphism (F.reindex j) ≫ S.blowup_sequence_1.structure_morphism_to_spec (F.reindex j)) := by
            rw [S.stage_embedding_commutes (F.reindex j)]
      _ = (F.reindexed_scheme_map j hj ≫ S.stage_morphism (F.reindex j)) ≫
            S.blowup_sequence_1.structure_morphism_to_spec (F.reindex j) := (Category.assoc _ _ _).symm
      _ = (S'.stage_morphism j ≫ F.matrix_period_point j hj) ≫ S.blowup_sequence_1.structure_morphism_to_spec (F.reindex j) := by
            rw [F.reindexed_stage_naturality j hj]
      _ = S'.stage_morphism j ≫ (F.matrix_period_point j hj ≫ S.blowup_sequence_1.structure_morphism_to_spec (F.reindex j)) :=
            Category.assoc _ _ _
      _ = S'.stage_morphism j ≫ (S'.blowup_sequence_1.structure_morphism_to_spec j ≫ F.scheme_map) := by
            rw [(F.coeff_index_condition j hj).w]
      _ = (S'.stage_morphism j ≫ S'.blowup_sequence_1.structure_morphism_to_spec j) ≫ F.scheme_map :=
            (Category.assoc _ _ _).symm
      _ = (S'.stage_morphism_2 j ≫ S'.emb) ≫ F.scheme_map := by rw [S'.stage_embedding_commutes j]
      _ = S'.stage_morphism_2 j ≫ (S'.emb ≫ F.scheme_map) := Category.assoc _ _ _
      _ = S'.stage_morphism_2 j ≫ (F.localization_away_hom ≫ S.emb) := by rw [F.embedding_is_pullback.w]
      _ = (S'.stage_morphism_2 j ≫ F.localization_away_hom) ≫ S.emb := (Category.assoc _ _ _).symm
  exact (cancel_mono S.emb).mp key

theorem stage_localization_is_pullback (F : FlatModelMap S S') (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le) :
    IsPullback (F.reindexed_scheme_map j hj) (S'.stage_morphism_2 j) (S.stage_morphism_2 (F.reindex j))
      F.localization_away_hom := by
  have h1 := (F.period_point_is_pullback j hj).paste_vert (F.coeff_index_condition j hj)
  have h2 : IsPullback (F.reindexed_scheme_map j hj) (S'.stage_morphism_2 j ≫ S'.emb)
      (S.stage_morphism_2 (F.reindex j) ≫ S.emb) F.scheme_map := by
    rw [S'.stage_embedding_commutes j, S.stage_embedding_commutes (F.reindex j)]
    exact h1
  exact h2.of_bot (F.reindexed_stage_projection j hj) F.embedding_is_pullback

theorem is_empty_of_skipped_stage (F : FlatModelMap S S') (s : ℕ) (hs : s < S.sum_nat_abs_coeff_le)
    (h_ne_146 : ∀ j, j < S'.sum_nat_abs_coeff_le → F.reindex j ≠ s) (Q : Scheme.{u}) (q : Q ⟶ S.stage_scheme_1 s)
    (p : Q ⟶ Y') (hcomm : q ≫ S.stage_structure_map_1 s ≫ S.stage_morphism_2 s = p ≫ F.localization_away_hom) :
    IsEmpty ↥Q := by
  refine F.reindex_stage_lift s hs h_ne_146 Q q (p ≫ S'.emb) ?_
  calc q ≫ S.stage_structure_map_1 s ≫ S.stage_morphism s ≫ S.blowup_sequence_1.structure_morphism_to_spec s
      = q ≫ S.stage_structure_map_1 s ≫ S.stage_morphism_2 s ≫ S.emb := by rw [S.stage_embedding_commutes s]
    _ = (q ≫ S.stage_structure_map_1 s ≫ S.stage_morphism_2 s) ≫ S.emb := by simp only [Category.assoc]
    _ = (p ≫ F.localization_away_hom) ≫ S.emb := by rw [hcomm]
    _ = p ≫ (F.localization_away_hom ≫ S.emb) := Category.assoc _ _ _
    _ = p ≫ (S'.emb ≫ F.scheme_map) := by rw [F.embedding_is_pullback.w]
    _ = (p ≫ S'.emb) ≫ F.scheme_map := (Category.assoc _ _ _).symm

private theorem is_empty_of_hom_to_initial {P : Scheme.{u}}
    (f : P ⟶ ⊥_ Scheme.{u}) : IsEmpty ↥P :=
  Function.isEmpty f.base

private theorem affine_piece_pullback (T : AffineSchemeModel k Y self_adjoint_lie_projection_reindex)
    (hT : T.ideal_sheaf_resolution_condition) (i : ℕ) :
    T.affine_piece_map hT (i + 1) =
      coprod.desc (T.affine_piece_map hT i) (T.stage_structure_map_1 i ≫ T.stage_morphism_2 i) := by
  have hl : T.successor_morphism i ≫ T.affine_piece_map hT (i + 1) = T.affine_piece_map hT i := by
    refine T.stage_morphism_ext i ?_
    intro s hs
    calc T.stage_transition_morphism s i hs ≫ T.successor_morphism i ≫ T.affine_piece_map hT (i + 1)
        = (T.stage_transition_morphism s i hs ≫ T.successor_morphism i) ≫ T.affine_piece_map hT (i + 1) :=
          (Category.assoc _ _ _).symm
      _ = T.stage_transition_morphism s (i + 1) (Nat.lt_succ_of_lt hs) ≫ T.affine_piece_map hT (i + 1) := by
          rw [T.transition_succ_eq_comp s i hs]
      _ = T.stage_structure_map_1 s ≫ T.stage_morphism_2 s :=
          T.transition_comp_affine_piece_map hT s (i + 1) (Nat.lt_succ_of_lt hs)
      _ = T.stage_transition_morphism s i hs ≫ T.affine_piece_map hT i :=
          (T.transition_comp_affine_piece_map hT s i hs).symm
  have hr : T.next_stage_morphism i ≫ T.affine_piece_map hT (i + 1) = T.stage_structure_map_1 i ≫ T.stage_morphism_2 i := by
    calc T.next_stage_morphism i ≫ T.affine_piece_map hT (i + 1)
        = T.stage_transition_morphism i (i + 1) (Nat.lt_succ_self i) ≫ T.affine_piece_map hT (i + 1) := by
          rw [T.transition_adjacent_eq_successor i]
      _ = T.stage_structure_map_1 i ≫ T.stage_morphism_2 i :=
          T.transition_comp_affine_piece_map hT i (i + 1) (Nat.lt_succ_self i)
  refine T.hom_ext_of_components i ?_ ?_
  · exact hl.trans (coprod.inl_desc _ _).symm
  · exact hr.trans (coprod.inr_desc _ _).symm

private theorem exists_lift_of_skipped_stage (F : FlatModelMap S S')
    (h : S.ideal_sheaf_resolution_condition) :
    ∀ (i : ℕ), (∀ s, s < i → s < S.sum_nat_abs_coeff_le) →
      (∀ s, s < i → ∀ j, j < S'.sum_nat_abs_coeff_le → F.reindex j ≠ s) →
      ∀ (P : Scheme.{u}) (q : P ⟶ S.stage_scheme i) (p : P ⟶ Y'),
        q ≫ S.affine_piece_map h i = p ≫ F.localization_away_hom → IsEmpty ↥P := by
  intro i
  induction i with
  | zero =>
      intro _ _ P q _ _
      exact is_empty_of_hom_to_initial q
  | succ n ih =>
      intro hlt h_ne_146 P q p hcomm
      have h1 : IsPullback (initial.to (S.stage_scheme n)) (initial.to Y')
          (S.affine_piece_map h n) F.localization_away_hom :=
        is_pullback_initial_of_empty (S.affine_piece_map h n) F.localization_away_hom
          (fun Q a b hab =>
            ih (fun s hs => hlt s (Nat.lt_succ_of_lt hs))
              (fun s hs => h_ne_146 s (Nat.lt_succ_of_lt hs)) Q a b hab)
      have h2 : IsPullback (initial.to (S.stage_scheme_1 n)) (initial.to Y')
          (S.stage_structure_map_1 n ≫ S.stage_morphism_2 n) F.localization_away_hom :=
        is_pullback_initial_of_empty (S.stage_structure_map_1 n ≫ S.stage_morphism_2 n) F.localization_away_hom
          (fun Q c d hcd =>
            F.is_empty_of_skipped_stage n (hlt n (Nat.lt_succ_self n))
              (h_ne_146 n (Nat.lt_succ_self n)) Q c d hcd)
      have h3 := coproduct_is_pullback (initial.to (S.stage_scheme n))
        (initial.to (S.stage_scheme_1 n)) (initial.to Y') (initial.to Y')
        (S.affine_piece_map h n) (S.stage_structure_map_1 n ≫ S.stage_morphism_2 n) F.localization_away_hom h1 h2
      have hcomm' : q ≫ coprod.desc (S.affine_piece_map h n) (S.stage_structure_map_1 n ≫ S.stage_morphism_2 n)
          = p ≫ F.localization_away_hom :=
        (congrArg (fun t : S.stage_scheme (n + 1) ⟶ Y => q ≫ t)
          (affine_piece_pullback S h n)).symm.trans hcomm
      exact is_empty_of_hom_to_initial
        (h3.lift q p hcomm' ≫ coprod.desc (𝟙 (⊥_ Scheme.{u})) (𝟙 (⊥_ Scheme.{u})))

theorem exists_lift_of_compatible_maps (F : FlatModelMap S S') (h : S.ideal_sheaf_resolution_condition)
    (i : ℕ) (hlt : ∀ s, s < i → s < S.sum_nat_abs_coeff_le)
    (h_ne_146 : ∀ s, s < i → ∀ j, j < S'.sum_nat_abs_coeff_le → F.reindex j ≠ s) (P : Scheme.{u})
    (q : P ⟶ S.stage_scheme i) (p : P ⟶ Y')
    (hcomm : q ≫ S.affine_piece_map h i = p ≫ F.localization_away_hom) : IsEmpty ↥P :=
  exists_lift_of_skipped_stage F h i hlt h_ne_146 P q p hcomm

theorem skipped_stage_lift (F : FlatModelMap S S') (h : S.ideal_sheaf_resolution_condition)
    {a b : ℕ} (hab : a ≤ b) (hlt : ∀ s, a ≤ s → s < b → s < S.sum_nat_abs_coeff_le)
    (h_ne_146 : ∀ s, a ≤ s → s < b → ∀ j, j < S'.sum_nat_abs_coeff_le → F.reindex j ≠ s) {P : Scheme.{u}}
    (q : P ⟶ S.stage_scheme a) (p : P ⟶ Y')
    (hsq : IsPullback q p (S.affine_piece_map h a) F.localization_away_hom) :
    IsPullback (q ≫ S.forward_transition hab) p (S.affine_piece_map h b) F.localization_away_hom := by
  have main : ∀ (c : ℕ) (hac : a ≤ c),
      (∀ s, a ≤ s → s < c → s < S.sum_nat_abs_coeff_le) →
      (∀ s, a ≤ s → s < c → ∀ j, j < S'.sum_nat_abs_coeff_le → F.reindex j ≠ s) →
      IsPullback (q ≫ S.forward_transition hac) p (S.affine_piece_map h c) F.localization_away_hom := by
    intro c hac
    induction c, hac using Nat.le_induction with
    | base =>
        intro _ _
        have homogeneous_component_eq_self_1 : S.forward_transition (Nat.le_refl a) = 𝟙 (S.stage_scheme a) := S.forward_transition_refl a
        have h_loc_3158 : IsPullback (q ≫ S.forward_transition (Nat.le_refl a)) p
            (S.affine_piece_map h a) F.localization_away_hom := by
          rw [homogeneous_component_eq_self_1, Category.comp_id]
          exact hsq
        exact h_loc_3158
    | succ c hac ih =>
        intro h_lt_299 h_arg_3793
        have ih' := ih (fun s h1 h2 => h_lt_299 s h1 (Nat.lt_succ_of_lt h2))
          (fun s h1 h2 => h_arg_3793 s h1 (Nat.lt_succ_of_lt h2))
        have hc : c < S.sum_nat_abs_coeff_le := h_lt_299 c hac (Nat.lt_succ_self c)
        have hsk : ∀ j, j < S'.sum_nat_abs_coeff_le → F.reindex j ≠ c := h_arg_3793 c hac (Nat.lt_succ_self c)
        have hF : ∀ (Q : Scheme.{u}) (cc : Q ⟶ S.stage_scheme_1 c) (d : Q ⟶ Y'),
            cc ≫ S.stage_structure_map_1 c ≫ S.stage_morphism_2 c = d ≫ F.localization_away_hom → IsEmpty Q :=
          fun Q cc d hcomm => F.is_empty_of_skipped_stage c hc hsk Q cc d hcomm
        have hinl : S.successor_morphism c ≫ S.affine_piece_map h (c + 1) = S.affine_piece_map h c := by
          show S.successor_morphism c ≫ (coprod.inr : S.stage_scheme (c + 1) ⟶ S.stage_scheme_2 (c + 1)) ≫
              (S.blowup_sequence h).structure_morphism_to_spec (c + 1) = S.affine_piece_map h c
          rw [BlowupSequence_1.structure_morphism_succ_1, blowup_sequence_transition]
          exact S.transition_comp_eq_inr c ((S.blowup_sequence h).structure_morphism_to_spec c)
        have hinr : S.next_stage_morphism c ≫ S.affine_piece_map h (c + 1) =
            S.stage_structure_map_1 c ≫ S.stage_morphism_2 c := by
          have hlo_102 := S.transition_comp_affine_piece_map h c (c + 1) (Nat.lt_succ_self c)
          rw [S.transition_adjacent_eq_successor c] at hlo_102
          exact hlo_102
        have hdesc : (coprod.desc (S.affine_piece_map h c) (S.stage_structure_map_1 c ≫ S.stage_morphism_2 c) :
            S.stage_scheme c ⨿ S.stage_scheme_1 c ⟶ Y) = S.affine_piece_map h (c + 1) := by
          apply coprod.hom_ext
          · rw [coprod.inl_desc]
            exact hinl.symm
          · rw [coprod.inr_desc]
            exact hinr.symm
        have exists_root_action_scalar : IsPullback ((q ≫ S.forward_transition hac) ≫ S.successor_morphism c) p
            (S.affine_piece_map h (c + 1)) F.localization_away_hom := by
          have algebraic_of_unique_normalization := coproduct_pullback_of_disjoint (q ≫ S.forward_transition hac) p
            (S.affine_piece_map h c) F.localization_away_hom (S.stage_structure_map_1 c ≫ S.stage_morphism_2 c) ih' hF
          rw [hdesc] at algebraic_of_unique_normalization
          exact algebraic_of_unique_normalization
        have height_linear_forms_le : S.forward_transition (Nat.le_succ_of_le hac) = S.forward_transition hac ≫ S.successor_morphism c :=
          S.forward_transition_succ hac
        have final : IsPullback (q ≫ S.forward_transition (Nat.le_succ_of_le hac)) p
            (S.affine_piece_map h (c + 1)) F.localization_away_hom := by
          rw [height_linear_forms_le, ← Category.assoc]
          exact exists_root_action_scalar
        exact final
  exact main b hab hlt h_ne_146

theorem reindexed_stage_pullback_1 (F : FlatModelMap S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.sum_nat_abs_coeff_le) :
    IsPullback (F.reindexed_stage_morphism j hj) (S'.stage_structure_map_1 j ≫ S'.stage_morphism_2 j)
      (S.stage_structure_map_1 (F.reindex j) ≫ S.stage_morphism_2 (F.reindex j)) F.localization_away_hom :=
  (F.reindex_stage_is_pullback j hj).paste_vert (F.stage_localization_is_pullback j hj.le)

def reindexed_stage_map (F : FlatModelMap S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] :
    ∀ (j : ℕ), j ≤ S'.sum_nat_abs_coeff_le → (S'.stage_scheme j ⟶ S.stage_scheme (F.reindex j))
  | 0, _ => eqToHom S'.stage_zero_eq_initial ≫ initial.to (S.stage_scheme (F.reindex 0))
  | (j + 1), hj =>
      eqToHom (S'.stage_scheme_succ j) ≫
        coprod.desc
          (reindexed_stage_map F j (Nat.le_of_succ_le hj) ≫ S.forward_transition (F.reindex_le_succ j hj))
          (F.reindexed_stage_morphism j (by omega) ≫
            S.stage_transition_morphism (F.reindex j) (F.reindex (j + 1)) (F.reindex_lt_succ j hj))

private theorem reindexed_stage_map_succ_desc (F : FlatModelMap S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (n : ℕ)
    (hj : n + 1 ≤ S'.sum_nat_abs_coeff_le) :
    F.reindexed_stage_map (n + 1) hj =
      coprod.desc
        (F.reindexed_stage_map n (Nat.le_of_succ_le hj) ≫ S.forward_transition (F.reindex_le_succ n hj))
        (F.reindexed_stage_morphism n (lt_of_lt_of_le (Nat.lt_succ_self n) hj) ≫
          S.stage_transition_morphism (F.reindex n) (F.reindex (n + 1)) (F.reindex_lt_succ n hj)) := by
  have h0 : F.reindexed_stage_map (n + 1) hj =
      eqToHom (S'.stage_scheme_succ n) ≫
        coprod.desc
          (F.reindexed_stage_map n (Nat.le_of_succ_le hj) ≫ S.forward_transition (F.reindex_le_succ n hj))
          (F.reindexed_stage_morphism n (lt_of_lt_of_le (Nat.lt_succ_self n) hj) ≫
            S.stage_transition_morphism (F.reindex n) (F.reindex (n + 1)) (F.reindex_lt_succ n hj)) := rfl
  have local_valuation_transfer_of_variable_family : eqToHom (S'.stage_scheme_succ n) = 𝟙 (S'.stage_scheme (n + 1)) := eqToHom_refl _ _
  rw [h0, local_valuation_transfer_of_variable_family]
  exact Category.id_comp _

private theorem reindexed_stage_transition_commutes (F : FlatModelMap S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (n : ℕ)
    (hj : n + 1 ≤ S'.sum_nat_abs_coeff_le) :
    S'.successor_morphism n ≫ F.reindexed_stage_map (n + 1) hj =
      F.reindexed_stage_map n (Nat.le_of_succ_le hj) ≫ S.forward_transition (F.reindex_le_succ n hj) := by
  rw [reindexed_stage_map_succ_desc F n hj]
  exact coprod.inl_desc _ _

private theorem reindexed_stage_map_succ_comp (F : FlatModelMap S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (n : ℕ)
    (hj : n + 1 ≤ S'.sum_nat_abs_coeff_le) :
    S'.next_stage_morphism n ≫ F.reindexed_stage_map (n + 1) hj =
      F.reindexed_stage_morphism n (lt_of_lt_of_le (Nat.lt_succ_self n) hj) ≫
        S.stage_transition_morphism (F.reindex n) (F.reindex (n + 1)) (F.reindex_lt_succ n hj) := by
  rw [reindexed_stage_map_succ_desc F n hj]
  exact coprod.inr_desc _ _

private theorem transition_reindexed_map (F : FlatModelMap S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] :
    ∀ (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le) (s : ℕ) (hs : s < j),
      S'.stage_transition_morphism s j hs ≫ F.reindexed_stage_map j hj =
        F.reindexed_stage_morphism s (lt_of_lt_of_le hs hj) ≫
          S.stage_transition_morphism (F.reindex s) (F.reindex j) (F.reindex_strict_mono_1 hs hj) := by
  intro j
  induction j with
  | zero =>
      intro hj s hs
      exact absurd hs (Nat.not_lt_zero s)
  | succ n ih =>
      intro hj s hs
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | heq
      · rw [S'.transition_succ_eq_comp s n hlt, Category.assoc,
          reindexed_stage_transition_commutes F n hj, ← Category.assoc,
          ih (Nat.le_of_succ_le hj) s hlt, Category.assoc, S.stage_transition_comp_forward]
      · subst heq
        rw [S'.transition_adjacent_eq_successor s, reindexed_stage_map_succ_comp F s hj]

theorem transition_reindexed_map_assoc (F : FlatModelMap S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le)
    (s : ℕ) (hs : s < j) :
    S'.stage_transition_morphism s j hs ≫ F.reindexed_stage_map j hj =
      F.reindexed_stage_morphism s (lt_of_lt_of_le hs hj) ≫
        S.stage_transition_morphism (F.reindex s) (F.reindex j) (F.reindex_strict_mono_1 hs hj) :=
  transition_reindexed_map F j hj s hs

private theorem stage_structure_comp_forward (T : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) {c b : ℕ}
    (hcb : c + 1 ≤ b) :
    (coprod.inl : T.stage_scheme c ⟶ T.stage_scheme c ⨿ T.stage_scheme_1 c) ≫ T.forward_transition hcb =
      T.forward_transition (Nat.le_of_succ_le hcb) := by
  refine T.stage_morphism_ext c (fun s hs => ?_)
  have h1 := T.stage_transition_comp_forward_1 s c b hs hcb
  have h2 := T.stage_transition_comp_forward hs (Nat.le_of_succ_le hcb)
  exact h1.trans h2.symm

private theorem stage_structure_comp_eq_transition (T : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) {c b : ℕ}
    (hcb : c + 1 ≤ b) :
    (coprod.inr : T.stage_scheme_1 c ⟶ T.stage_scheme c ⨿ T.stage_scheme_1 c) ≫ T.forward_transition hcb =
      T.stage_transition_morphism c b hcb :=
  T.stage_step_comp_forward c b hcb

private theorem pullback_congr_fst {P X Z W : Scheme.{u}} {f f' : P ⟶ X} {g : P ⟶ Z}
    {q : X ⟶ W} {u : Z ⟶ W} (hf : f = f') (hp : IsPullback f' g q u) : IsPullback f g q u := by
  subst hf
  exact hp

private theorem pullback_congr_legs {P X Z W : Scheme.{u}} {f f' : P ⟶ X}
    {g g' : P ⟶ Z} {q : X ⟶ W} {u : Z ⟶ W} (hf : f = f') (hg : g = g')
    (hp : IsPullback f' g' q u) : IsPullback f g q u := by
  subst hf
  subst hg
  exact hp

private theorem pullback_congr_diagonal {P X Z W : Scheme.{u}} {f : P ⟶ X} {g g' : P ⟶ Z}
    {q q' : X ⟶ W} {u : Z ⟶ W} (hg : g = g') (hq : q = q')
    (hp : IsPullback f g' q' u) : IsPullback f g q u := by
  subst hg
  subst hq
  exact hp

theorem reindexed_affine_piece_compatibility (F : FlatModelMap S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    (h : S.ideal_sheaf_resolution_condition) (h' : S'.ideal_sheaf_resolution_condition) (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le) :
    IsPullback (F.reindexed_stage_map j hj) (S'.affine_piece_map h' j)
      (S.affine_piece_map h (F.reindex j)) F.localization_away_hom := by
  have main : ∀ (m : ℕ) (hm : m ≤ S'.sum_nat_abs_coeff_le),
      IsPullback (F.reindexed_stage_map m hm) (S'.affine_piece_map h' m)
        (S.affine_piece_map h (F.reindex m)) F.localization_away_hom := by
    intro m
    induction m with
    | zero =>
        intro hm
        have hI : IsInitial (S'.stage_scheme 0) := initialIsInitial
        have hlen : F.reindex 0 ≤ S.sum_nat_abs_coeff_le := F.norm_submatrix_equiv_le (Nat.zero_le S'.sum_nat_abs_coeff_le)
        have hempty : ∀ (P : Scheme.{u}) (a : P ⟶ S.stage_scheme (F.reindex 0)) (b : P ⟶ Y'),
            a ≫ S.affine_piece_map h (F.reindex 0) = b ≫ F.localization_away_hom → IsEmpty ↥P := by
          intro P a b hcomm
          exact F.exists_lift_of_compatible_maps h (F.reindex 0)
            (fun s hs => lt_of_lt_of_le hs hlen)
            (fun s hs j' hj' => F.reindex_ne_before_first s hs j' hj') P a b hcomm
        have hpb :=
          is_pullback_initial_of_empty (S.affine_piece_map h (F.reindex 0)) F.localization_away_hom hempty
        have e1 : F.reindexed_stage_map 0 hm = initial.to (S.stage_scheme (F.reindex 0)) :=
          hI.hom_ext _ _
        have e2 : S'.affine_piece_map h' 0 = initial.to Y' := hI.hom_ext _ _
        exact pullback_congr_legs e1 e2 hpb
    | succ n ih =>
        intro hm
        have hn : n ≤ S'.sum_nat_abs_coeff_le := Nat.le_of_succ_le hm
        have hnlt : n < S'.sum_nat_abs_coeff_le := hm
        have hab : F.reindex n + 1 ≤ F.reindex (n + 1) := F.reindex_lt_succ_3 n hnlt
        have hlen : F.reindex (n + 1) ≤ S.sum_nat_abs_coeff_le := F.norm_submatrix_equiv_le hm
        have hcop := coproduct_is_pullback (F.reindexed_stage_map n hn)
          (F.reindexed_stage_morphism n hnlt) (S'.affine_piece_map h' n) (S'.stage_structure_map_1 n ≫ S'.stage_morphism_2 n)
          (S.affine_piece_map h (F.reindex n))
          (S.stage_structure_map_1 (F.reindex n) ≫ S.stage_morphism_2 (F.reindex n)) F.localization_away_hom (ih hn)
          (F.reindexed_stage_pullback_1 n hnlt)
        have h_loc_23918 : IsPullback
            (coprod.map (F.reindexed_stage_map n hn) (F.reindexed_stage_morphism n hnlt))
            (S'.affine_piece_map h' (n + 1)) (S.affine_piece_map h (F.reindex n + 1)) F.localization_away_hom :=
          pullback_congr_diagonal (affine_piece_pullback S' h' n)
            (affine_piece_pullback S h (F.reindex n)) hcop
        have exists_square_parameter_configuration := F.skipped_stage_lift h hab
          (fun s _ det_eq_weight_two_minor => lt_of_lt_of_le det_eq_weight_two_minor hlen)
          (fun s hs1 det_eq_weight_two_minor j' hj' => F.reindex_ne_between_successive n hnlt s (by omega) det_eq_weight_two_minor j' hj')
          (coprod.map (F.reindexed_stage_map n hn) (F.reindexed_stage_morphism n hnlt))
          (S'.affine_piece_map h' (n + 1)) h_loc_23918
        have hE : F.reindexed_stage_map (n + 1) hm =
            coprod.map (F.reindexed_stage_map n hn) (F.reindexed_stage_morphism n hnlt) ≫
              S.forward_transition hab := by
          refine S'.hom_ext_of_components n ?_ ?_
          · exact (reindexed_stage_transition_commutes F n hm).trans
              ((coprod.inl_map_assoc (F.reindexed_stage_map n hn)
                  (F.reindexed_stage_morphism n hnlt) (S.forward_transition hab)).trans
                (congrArg
                  (fun t : (S.stage_scheme (F.reindex n) ⟶ S.stage_scheme (F.reindex (n + 1))) =>
                    F.reindexed_stage_map n hn ≫ t)
                  (stage_structure_comp_forward S hab))).symm
          · exact (reindexed_stage_map_succ_comp F n hm).trans
              ((coprod.inr_map_assoc (F.reindexed_stage_map n hn)
                  (F.reindexed_stage_morphism n hnlt) (S.forward_transition hab)).trans
                (congrArg
                  (fun t : (S.stage_scheme_1 (F.reindex n) ⟶ S.stage_scheme (F.reindex (n + 1))) =>
                    F.reindexed_stage_morphism n hnlt ≫ t)
                  (stage_structure_comp_eq_transition S hab))).symm
        exact pullback_congr_fst hE exists_square_parameter_configuration
  exact main j hj

def stage_comparison_map (F : FlatModelMap S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le) :
    S'.stage_scheme_2 j ⟶ S.stage_scheme_2 (F.reindex j) :=
  coprod.map (F.reindexed_scheme_map j hj) (F.reindexed_stage_map j hj)

theorem stage_map_eq_coprod_map (F : FlatModelMap S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le) :
    F.stage_comparison_map j hj = coprod.map (F.reindexed_scheme_map j hj) (F.reindexed_stage_map j hj) := rfl

theorem inl_comp_stage_map (F : FlatModelMap S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le) :
    (coprod.inl : S'.indexed_scheme j ⟶ S'.stage_scheme_2 j) ≫ F.stage_comparison_map j hj =
      F.reindexed_scheme_map j hj ≫
        (coprod.inl : S.indexed_scheme (F.reindex j) ⟶ S.stage_scheme_2 (F.reindex j)) := by
  simp [FlatModelMap.stage_comparison_map]

theorem stage_inclusion_comp_reindexed_map (F : FlatModelMap S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le)
    (s : ℕ) (hs : s < j) :
    S'.stage_transition_morphism s j hs ≫ (coprod.inr : S'.stage_scheme j ⟶ S'.stage_scheme_2 j) ≫
        F.stage_comparison_map j hj =
      F.reindexed_stage_morphism s (lt_of_lt_of_le hs hj) ≫
        S.stage_transition_morphism (F.reindex s) (F.reindex j) (F.reindex_strict_mono_1 hs hj) ≫
          (coprod.inr : S.stage_scheme (F.reindex j) ⟶ S.stage_scheme_2 (F.reindex j)) := by
  rw [F.stage_map_eq_coprod_map j hj, coprod.inr_map, ← Category.assoc,
    F.transition_reindexed_map_assoc j hj s hs, Category.assoc]

theorem stage_map_flat_1 (F : FlatModelMap S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.ideal_sheaf_resolution_condition) (h' : S'.ideal_sheaf_resolution_condition)
    (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le) : AlgebraicGeometry.Flat (F.stage_comparison_map j hj) := by
  have hsq := coproduct_is_pullback (F.reindexed_scheme_map j hj) (F.reindexed_stage_map j hj)
    (S'.stage_morphism_2 j) (S'.affine_piece_map h' j) (S.stage_morphism_2 (F.reindex j))
    (S.affine_piece_map h (F.reindex j)) F.localization_away_hom (F.stage_localization_is_pullback j hj)
    (F.reindexed_affine_piece_compatibility h h' j hj)
  have exists_chain_preimage : AlgebraicGeometry.Flat F.localization_away_hom := F.flat_localization_map
  rw [F.stage_map_eq_coprod_map j hj]
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip exists_chain_preimage

theorem reindex_blowup_is_pullback (F : FlatModelMap S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.ideal_sheaf_resolution_condition) (h' : S'.ideal_sheaf_resolution_condition)
    (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le) :
    IsPullback (F.stage_comparison_map j hj) ((S'.blowup_sequence h').structure_morphism_to_spec j)
      ((S.blowup_sequence h).structure_morphism_to_spec (F.reindex j)) F.localization_away_hom := by
  have key := coproduct_is_pullback (F.reindexed_scheme_map j hj)
    (F.reindexed_stage_map j hj) (S'.stage_morphism_2 j) (S'.affine_piece_map h' j)
    (S.stage_morphism_2 (F.reindex j)) (S.affine_piece_map h (F.reindex j)) F.localization_away_hom
    (F.stage_localization_is_pullback j hj) (F.reindexed_affine_piece_compatibility h h' j hj)
  rw [S'.blowup_stage_structure_map h' j, S.blowup_stage_structure_map h (F.reindex j)] at key
  rw [F.stage_map_eq_coprod_map j hj]
  exact key

end FlatModelMap

end SchemeGeometry_7

end
