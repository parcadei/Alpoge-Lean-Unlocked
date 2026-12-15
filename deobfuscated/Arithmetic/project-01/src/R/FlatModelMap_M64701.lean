import Mathlib
import R.ExistsCommonNumberField_M94334
import R.TransitionIsBlowup_M98547
import R.ComapOpenRestriction_M78301
import R.TransformPullbackCompatibility_M83154
import R.ExistsTowerReindexing_M87596
import R.KernelFlatBaseChange_M04974
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StageStructureEq_M37177
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemeGeometry_7

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {h_arg_6751 : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType h_arg_6751]

structure FlatModelMap (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) (S' : AffineSchemeModel k' Y' h_arg_6751) where
  scheme_map : S'.base_scheme ⟶ S.base_scheme
  flat_base_map : AlgebraicGeometry.Flat scheme_map
  localization_away_hom : Y' ⟶ Y
  embedding_is_pullback : IsPullback localization_away_hom S'.emb S.emb scheme_map
  reindex : ℕ → ℕ
  matrix_period_point : ∀ j : ℕ, j ≤ S'.sum_nat_abs_coeff_le → (S'.hom_congruence_of_trace_nondegenerate j ⟶ S.hom_congruence_of_trace_nondegenerate (reindex j))
  reindex_lt : ∀ j : ℕ, j < S'.sum_nat_abs_coeff_le → reindex j < S.sum_nat_abs_coeff_le
  reindex_lt_succ_3 : ∀ j : ℕ, j < S'.sum_nat_abs_coeff_le → reindex j < reindex (j + 1)
  reindex_length : reindex S'.sum_nat_abs_coeff_le = S.sum_nat_abs_coeff_le
  coeff_index_condition : ∀ (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le),
    IsPullback (matrix_period_point j hj) (S'.blowup_sequence_1.structure_morphism_to_spec j)
      (S.blowup_sequence_1.structure_morphism_to_spec (reindex j)) scheme_map
  reindex_stage_compatibility : ∀ (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le) (i : ℕ) (hi : i ≤ reindex j),
    (∀ m, i ≤ m → m < reindex j → ∀ j', j' < S'.sum_nat_abs_coeff_le → reindex j' ≠ m) →
    IsPullback (matrix_period_point j hj ≫ S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem hi) (S'.blowup_sequence_1.structure_morphism_to_spec j)
      (S.blowup_sequence_1.structure_morphism_to_spec i) scheme_map
  is_pullback_transition_of_flat : ∀ (j : ℕ) (hj : j < S'.sum_nat_abs_coeff_le) (hσ : reindex j + 1 ≤ reindex (j + 1)),
    IsPullback (matrix_period_point (j + 1) (Nat.succ_le_of_lt hj) ≫ S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem hσ)
      (S'.transition_morphism j) (S.transition_morphism (reindex j)) (matrix_period_point j (Nat.le_of_lt hj))
  center_eq : ∀ (j : ℕ) (hj : j < S'.sum_nat_abs_coeff_le),
    S'.stage_ideal_sheaf_2 j = (S.stage_ideal_sheaf_2 (reindex j)).comap (matrix_period_point j (Nat.le_of_lt hj))
  comap_eq_top_of_skipped : ∀ i, i < S.sum_nat_abs_coeff_le → (∀ j, j < S'.sum_nat_abs_coeff_le → reindex j ≠ i) →
    ∀ (P : Scheme.{u}) (q : P ⟶ S.hom_congruence_of_trace_nondegenerate i) (p : P ⟶ S'.base_scheme),
      IsPullback q p (S.blowup_sequence_1.structure_morphism_to_spec i) scheme_map → (S.stage_ideal_sheaf_2 i).comap q = ⊤

namespace FlatModelMap

variable {S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex} {S' : AffineSchemeModel k' Y' h_arg_6751}

instance flat_model_scheme_map (F : FlatModelMap S S') :
    AlgebraicGeometry.Flat F.scheme_map := F.flat_base_map

private theorem strict_mono_below_of_lt_succ
    {σ : ℕ → ℕ} {N : ℕ} (h : ∀ j, j < N → σ j < σ (j + 1)) :
    ∀ j, j ≤ N → ∀ i, i < j → σ i < σ j := by
  intro j hj i hij
  exact strictMonoOn_Iic_of_lt_succ h (Set.mem_Iic.mpr (le_trans (le_of_lt hij) hj))
    (Set.mem_Iic.mpr hj) hij

theorem reindex_strict_mono (F : FlatModelMap S S') {i j : ℕ} (hij : i < j) (hj : j ≤ S'.sum_nat_abs_coeff_le) :
    F.reindex i < F.reindex j :=
  strict_mono_below_of_lt_succ (σ := F.reindex) (N := S'.sum_nat_abs_coeff_le)
    F.reindex_lt_succ_3 j hj i hij

theorem norm_submatrix_equiv_le (F : FlatModelMap S S') {j : ℕ} (hj : j ≤ S'.sum_nat_abs_coeff_le) :
    F.reindex j ≤ S.sum_nat_abs_coeff_le := by
  rcases eq_or_lt_of_le hj with h | h
  · subst h
    exact le_of_eq F.reindex_length
  · exact le_of_lt (F.reindex_lt j h)

theorem stage_map_flat (F : FlatModelMap S S') (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le) :
    AlgebraicGeometry.Flat (F.matrix_period_point j hj) := by
  have hst : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) := inferInstance
  exact hst.of_isPullback (F.coeff_index_condition j hj).flip F.flat_base_map

theorem smooth_reindexed_stage_map (F : FlatModelMap S S') [AlgebraicGeometry.Smooth F.scheme_map]
    (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le) :
    AlgebraicGeometry.Smooth (F.matrix_period_point j hj) := by
  have hsq : IsPullback (F.matrix_period_point j hj) (S'.blowup_sequence_1.structure_morphism_to_spec j)
      (S.blowup_sequence_1.structure_morphism_to_spec (F.reindex j)) F.scheme_map := F.coeff_index_condition j hj
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) hsq.flip inferInstance

theorem reindex_ne_before_first (F : FlatModelMap S S') (m : ℕ)
    (hm : m < F.reindex 0) (j : ℕ) (hj : j < S'.sum_nat_abs_coeff_le) : F.reindex j ≠ m := by
  have h : F.reindex 0 ≤ F.reindex j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      exact le_rfl
    · exact le_of_lt (F.reindex_strict_mono h0 (le_of_lt hj))
  omega

theorem reindex_ne_between_successive (F : FlatModelMap S S') (j : ℕ) (hj : j < S'.sum_nat_abs_coeff_le) (m : ℕ)
    (h1 : F.reindex j < m) (h2 : m < F.reindex (j + 1)) (j' : ℕ) (hj' : j' < S'.sum_nat_abs_coeff_le) :
    F.reindex j' ≠ m := by
  intro h_loc_5482
  rcases Nat.lt_or_ge j' (j + 1) with hlt | has_independent_restrictions
  · have hle : F.reindex j' ≤ F.reindex j := by
      rcases Nat.lt_or_ge j' j with h | h
      · exact le_of_lt (F.reindex_strict_mono h (le_of_lt hj))
      · have h_loc_15441 : j' = j := le_antisymm (Nat.lt_succ_iff.mp hlt) h
        subst h_loc_15441
        exact le_rfl
    omega
  · have hle : F.reindex (j + 1) ≤ F.reindex j' := by
      rcases Nat.eq_or_lt_of_le has_independent_restrictions with h | h
      · exact le_of_eq (congrArg F.reindex h)
      · exact le_of_lt (F.reindex_strict_mono h (le_of_lt hj'))
    omega

private theorem skipped_stage_ideal_comap (F : FlatModelMap S S') (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le) :
    ∀ (n i : ℕ) (hi : i ≤ F.reindex j), i + n = F.reindex j →
      (∀ m, i ≤ m → m < F.reindex j → ∀ j', j' < S'.sum_nat_abs_coeff_le → F.reindex j' ≠ m) →
      (S.stage_ideal_sheaf_3 i).comap (F.matrix_period_point j hj ≫ S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem hi)
        = (S.stage_ideal_sheaf_3 (F.reindex j)).comap (F.matrix_period_point j hj) := by
  intro n
  induction n with
  | zero =>
      intro i hi hsum _
      have h_loc_7060 : i = F.reindex j := by omega
      subst h_loc_7060
      rw [S.blowup_sequence_1.tower_transition_self hi, Category.comp_id]
  | succ n ih =>
      intro i hi hsum h_ne_146
      have hi1 : i + 1 ≤ F.reindex j := by omega
      have hlen : F.reindex j ≤ S.sum_nat_abs_coeff_le := F.norm_submatrix_equiv_le hj
      have hiS : i + 1 ≤ S.sum_nat_abs_coeff_le := le_trans hi1 hlen
      have := S.stage_is_noetherian (i + 1) hiS
      have h_mem_563 := ih (i + 1) hi1 (by omega)
        (fun m hm par_101 j' hj' => h_ne_146 m (by omega) par_101 j' hj')
      have h_loc_3218 : S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem hi1 ≫ S.transition_morphism i = S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem hi := by
        have h := S.blowup_sequence_1.transition_comp_1 (Nat.le_succ i) hi1
        rw [← S.blowup_sequence_1.transition_map_eq_descend] at h
        exact h
      have htop : (S.stage_ideal_sheaf_2 i).comap (F.matrix_period_point j hj ≫ S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem hi) = ⊤ :=
        F.comap_eq_top_of_skipped i (by omega) (fun j' hj' => h_ne_146 i le_rfl (by omega) j' hj')
          (S'.hom_congruence_of_trace_nondegenerate j) (F.matrix_period_point j hj ≫ S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem hi)
          (S'.blowup_sequence_1.structure_morphism_to_spec j) (F.reindex_stage_compatibility j hj i hi h_ne_146)
      have hg : ((S.stage_ideal_sheaf_2 i).comap (S.transition_morphism i)).comap
          (F.matrix_period_point j hj ≫ S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem hi1) = ⊤ := by
        rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, h_loc_3218]
        exact htop
      have hst := comap_transform_off_center (S.transition_morphism i)
        (S.stage_ideal_sheaf_2 i) (S.stage_ideal_sheaf_3 i) (F.matrix_period_point j hj ≫ S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem hi1) hg
      rw [← h_mem_563, S.stage_ideal_succ i, hst, ← Scheme.IdealSheafData.comap_comp, Category.assoc,
        h_loc_3218]

theorem stage_ideal_eq_reindexed_comap (F : FlatModelMap S S') (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le) :
    S'.stage_ideal_sheaf_3 j = (S.stage_ideal_sheaf_3 (F.reindex j)).comap (F.matrix_period_point j hj) := by
  revert hj
  induction j with
  | zero =>
      intro hj
      have h0 : (0 : ℕ) ≤ F.reindex 0 := Nat.zero_le _
      have h_ne_146 : ∀ m, 0 ≤ m → m < F.reindex 0 → ∀ j', j' < S'.sum_nat_abs_coeff_le → F.reindex j' ≠ m :=
        fun m _ hm j' hj' => F.reindex_ne_before_first m hm j' hj'
      have hlo_102 := skipped_stage_ideal_comap F 0 hj (F.reindex 0) 0 h0 (by omega) h_ne_146
      have h_loc_9611 : IsPullback (F.matrix_period_point 0 hj ≫ S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem h0)
          (S'.blowup_sequence_1.structure_morphism_to_spec 0) (S.blowup_sequence_1.structure_morphism_to_spec 0) F.scheme_map :=
        F.reindex_stage_compatibility 0 hj 0 h0 h_ne_146
      have hcomm : S'.blowup_sequence_1.isoZero.inv ≫ (F.matrix_period_point 0 hj ≫ S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem h0)
          = F.scheme_map ≫ S.blowup_sequence_1.isoZero.inv := by
        have h1 := h_loc_9611.w
        rw [S.blowup_sequence_1.structure_morphism_zero, S'.blowup_sequence_1.structure_morphism_zero] at h1
        have h2 : (S'.blowup_sequence_1.isoZero.inv ≫ (F.matrix_period_point 0 hj ≫ S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem h0)) ≫
            S.blowup_sequence_1.isoZero.hom
            = (F.scheme_map ≫ S.blowup_sequence_1.isoZero.inv) ≫ S.blowup_sequence_1.isoZero.hom := by
          simp only [Category.assoc] at h1 ⊢
          rw [h1]
          simp
        exact (cancel_mono S.blowup_sequence_1.isoZero.hom).mp h2
      have hD : IsPullback F.scheme_map S'.blowup_sequence_1.isoZero.inv S.blowup_sequence_1.isoZero.inv
          (F.matrix_period_point 0 hj ≫ S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem h0) :=
        (IsPullback.of_horiz_isIso ⟨hcomm⟩).flip
      have hC : IsPullback F.localization_away_hom (S'.emb ≫ S'.blowup_sequence_1.isoZero.inv)
          (S.emb ≫ S.blowup_sequence_1.isoZero.inv) (F.matrix_period_point 0 hj ≫ S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem h0) :=
        F.embedding_is_pullback.paste_vert hD
      have : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.blowup_sequence_1.isoZero.inv) := inferInstance
      have : AlgebraicGeometry.QuasiCompact (S'.emb ≫ S'.blowup_sequence_1.isoZero.inv) :=
        quasi_compact_of_pullback hC
      have : AlgebraicGeometry.Flat (F.matrix_period_point 0 hj ≫ S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem h0) :=
        MorphismProperty.IsStableUnderBaseChange.of_isPullback
          (P := @AlgebraicGeometry.Flat) h_loc_9611.flip inferInstance
      rw [← hlo_102, S'.image_ideal_zero, S.image_ideal_zero]
      exact kernel_flat_base_change hC
  | succ n ih =>
      intro hj
      have hn : n < S'.sum_nat_abs_coeff_le := Nat.lt_of_succ_le hj
      have hnle : n ≤ S'.sum_nat_abs_coeff_le := Nat.le_of_lt hn
      have hσ : F.reindex n + 1 ≤ F.reindex (n + 1) := F.reindex_lt_succ_3 n hn
      have hlen : F.reindex (n + 1) ≤ S.sum_nat_abs_coeff_le := F.norm_submatrix_equiv_le hj
      have h_mem_563 := ih hnle
      have h_exists_50 : S'.stage_ideal_sheaf_2 n
          = (S.stage_ideal_sheaf_2 (F.reindex n)).comap (F.matrix_period_point n hnle) := F.center_eq n hn
      have : AlgebraicGeometry.Flat (F.matrix_period_point n hnle) := F.stage_map_flat n hnle
      have := S.stage_is_noetherian (F.reindex n + 1) (le_trans hσ hlen)
      have := S'.stage_is_noetherian (n + 1) hj
      have hst := transform_pullback_compatibility
        (S.transition_morphism (F.reindex n)) (F.matrix_period_point n hnle) (S'.transition_morphism n)
        (F.matrix_period_point (n + 1) hj ≫ S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem hσ)
        (F.is_pullback_transition_of_flat n hn hσ) (S.stage_ideal_sheaf_2 (F.reindex n))
        (S.stage_ideal_sheaf_3 (F.reindex n))
        (S.blowup_sequence_1.transition_is_blowup (F.reindex n) (F.reindex_lt n hn))
      have h_le_8195 : ∀ m, F.reindex n + 1 ≤ m → m < F.reindex (n + 1) →
          ∀ j', j' < S'.sum_nat_abs_coeff_le → F.reindex j' ≠ m :=
        fun m h1 h2 j' hj' => F.reindex_ne_between_successive n hn m (by omega) h2 j' hj'
      have hlo_102 := skipped_stage_ideal_comap F (n + 1) hj
        (F.reindex (n + 1) - (F.reindex n + 1)) (F.reindex n + 1) hσ (by omega) h_le_8195
      rw [← hlo_102, S.stage_ideal_succ (F.reindex n), hst, ← h_mem_563, ← h_exists_50]
      exact S'.stage_ideal_succ n

private theorem exists_iso_of_mutual_mono_factorization
    {A Z W : Scheme.{u}} (g : Z ⟶ A) (i : W ⟶ A)
    [CategoryTheory.Mono g] [CategoryTheory.Mono i] (a : W ⟶ Z) (b : Z ⟶ W)
    (ha : a ≫ g = i) (hb : b ≫ i = g) :
    ∃ u : W ≅ Z, u.hom ≫ g = i := by
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine (cancel_mono i).mp ?_
    rw [Category.assoc, hb, ha, Category.id_comp]
  · refine (cancel_mono g).mp ?_
    rw [Category.assoc, ha, hb, Category.id_comp]

private theorem exists_kernel_subscheme_iso
    {A Z : Scheme.{u}} (g : Z ⟶ A) [AlgebraicGeometry.IsClosedImmersion g] :
    ∃ u : (Scheme.Hom.ker g).subscheme ≅ Z, u.hom ≫ g = (Scheme.Hom.ker g).subschemeι := by
  have exists_det_difference_representation : Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι = Scheme.Hom.ker g :=
    AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι _
  have h1 : Scheme.Hom.ker g ≤ Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι :=
    le_of_eq exists_det_difference_representation.symm
  have h2 : Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι ≤ Scheme.Hom.ker g := le_of_eq exists_det_difference_representation
  exact exists_iso_of_mutual_mono_factorization g (Scheme.Hom.ker g).subschemeι
    (AlgebraicGeometry.IsClosedImmersion.lift g (Scheme.Hom.ker g).subschemeι h1)
    (AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker g).subschemeι g h2)
    (AlgebraicGeometry.IsClosedImmersion.lift_fac ..)
    (AlgebraicGeometry.IsClosedImmersion.lift_fac ..)

private theorem exists_subscheme_map_of_pullback_kernel
    {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData) (J : A.IdealSheafData)
    (blo_104 : J = Scheme.Hom.ker (pullback.fst f I.subschemeι)) :
    ∃ g : J.subscheme ⟶ I.subscheme,
      g ≫ I.subschemeι = J.subschemeι ≫ f ∧
        IsPullback g J.subschemeι I.subschemeι f := by
  subst blo_104
  have : AlgebraicGeometry.IsClosedImmersion (pullback.fst f I.subschemeι) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.IsClosedImmersion)
      (IsPullback.of_hasPullback f I.subschemeι).flip inferInstance
  obtain ⟨u, hu⟩ := exists_kernel_subscheme_iso (pullback.fst f I.subschemeι)
  have hfst : (u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f
      = u.hom ≫ pullback.snd f I.subschemeι := by
    rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_fst]
  have hsnd : (u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.snd I.subschemeι f
      = (Scheme.Hom.ker (pullback.fst f I.subschemeι)).subschemeι := by
    rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd, hu]
  have hcomm : ((u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f)
        ≫ I.subschemeι
      = (Scheme.Hom.ker (pullback.fst f I.subschemeι)).subschemeι ≫ f := by
    rw [hfst, Category.assoc, ← pullback.condition, ← Category.assoc, hu]
  exact ⟨(u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f, hcomm,
    IsPullback.of_iso_pullback ⟨hcomm⟩ (u ≪≫ pullbackSymmetry f I.subschemeι) rfl hsnd⟩

theorem exists_stage_pullback_map (F : FlatModelMap S S') (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le) :
    ∃ g : S'.indexed_scheme j ⟶ S.indexed_scheme (F.reindex j),
      g ≫ S.stage_morphism (F.reindex j) = S'.stage_morphism j ≫ F.matrix_period_point j hj ∧
        IsPullback g (S'.stage_morphism j) (S.stage_morphism (F.reindex j)) (F.matrix_period_point j hj) := by
  have blo_104 : S'.stage_ideal_sheaf_3 j
      = Scheme.Hom.ker (pullback.fst (F.matrix_period_point j hj)
          (S.stage_ideal_sheaf_3 (F.reindex j)).subschemeι) := F.stage_ideal_eq_reindexed_comap j hj
  exact exists_subscheme_map_of_pullback_kernel (F.matrix_period_point j hj)
    (S.stage_ideal_sheaf_3 (F.reindex j)) (S'.stage_ideal_sheaf_3 j) blo_104

def reindexed_scheme_map (F : FlatModelMap S S') (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le) :
    S'.indexed_scheme j ⟶ S.indexed_scheme (F.reindex j) :=
  (F.exists_stage_pullback_map j hj).choose

theorem reindexed_stage_naturality (F : FlatModelMap S S') (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le) :
    F.reindexed_scheme_map j hj ≫ S.stage_morphism (F.reindex j) = S'.stage_morphism j ≫ F.matrix_period_point j hj :=
  (F.exists_stage_pullback_map j hj).choose_spec.1

theorem period_point_is_pullback (F : FlatModelMap S S') (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le) :
    IsPullback (F.reindexed_scheme_map j hj) (S'.stage_morphism j) (S.stage_morphism (F.reindex j))
      (F.matrix_period_point j hj) :=
  (F.exists_stage_pullback_map j hj).choose_spec.2

theorem flat_reindexed_scheme_map (F : FlatModelMap S S') (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le) :
    AlgebraicGeometry.Flat (F.reindexed_scheme_map j hj) := by
  have hst : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) := inferInstance
  exact hst.of_isPullback (F.period_point_is_pullback j hj).flip (F.stage_map_flat j hj)

theorem smooth_reindexed_scheme_map (F : FlatModelMap S S') [AlgebraicGeometry.Smooth F.scheme_map]
    (j : ℕ) (hj : j ≤ S'.sum_nat_abs_coeff_le) :
    AlgebraicGeometry.Smooth (F.reindexed_scheme_map j hj) := by
  have : AlgebraicGeometry.Smooth (F.matrix_period_point j hj) := F.smooth_reindexed_stage_map j hj
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) (F.period_point_is_pullback j hj).flip inferInstance

end FlatModelMap

def flat_model_map_of_sequences (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) (S' : AffineSchemeModel k' Y' h_arg_6751)
    (f : S'.base_scheme ⟶ S.base_scheme) [AlgebraicGeometry.Flat f] (b : Y' ⟶ Y)
    (hb : IsPullback b S'.emb S.emb f)
    (hpb : compatible_blowup_sequences f S'.blowup_sequence_1 S.blowup_sequence_1) :
    FlatModelMap S S' where
  scheme_map := f
  flat_base_map := inferInstance
  localization_away_hom := b
  embedding_is_pullback := hb
  reindex := (compatible_blowup_sequences.exists_tower_reindexing f hpb).choose
  matrix_period_point := (compatible_blowup_sequences.exists_tower_reindexing f hpb).choose_spec.choose
  reindex_lt := (compatible_blowup_sequences.exists_tower_reindexing f hpb).choose_spec.choose_spec.1
  reindex_lt_succ_3 := (compatible_blowup_sequences.exists_tower_reindexing f hpb).choose_spec.choose_spec.2.1
  reindex_length := (compatible_blowup_sequences.exists_tower_reindexing f hpb).choose_spec.choose_spec.2.2.1
  coeff_index_condition := (compatible_blowup_sequences.exists_tower_reindexing f hpb).choose_spec.choose_spec.2.2.2.1
  reindex_stage_compatibility := (compatible_blowup_sequences.exists_tower_reindexing f hpb).choose_spec.choose_spec.2.2.2.2.1
  is_pullback_transition_of_flat :=
    (compatible_blowup_sequences.exists_tower_reindexing f hpb).choose_spec.choose_spec.2.2.2.2.2.1
  center_eq :=
    (compatible_blowup_sequences.exists_tower_reindexing f hpb).choose_spec.choose_spec.2.2.2.2.2.2.1
  comap_eq_top_of_skipped :=
    (compatible_blowup_sequences.exists_tower_reindexing f hpb).choose_spec.choose_spec.2.2.2.2.2.2.2

end SchemeGeometry_7

end
