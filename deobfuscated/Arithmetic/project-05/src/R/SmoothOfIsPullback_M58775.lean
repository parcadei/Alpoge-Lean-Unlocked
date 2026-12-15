import Mathlib
import R.LiftUnique_M92452
import R.ExistsCommonNumberField_M94334
import R.TransitionIsBlowup_M98547
import R.ComapOpenRestriction_M78301
import R.IdealSheafPullbackEqComap_M66304
import R.TransformPullbackCompatibility_M83154
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.ContDiffClmApplyOfContDiff_M10244
import R.ExistsPrimeLeOfDerivativeDetNotMem_M16430
import R.DerivationCompatibilityOfBasis_M93968
import R.IntegralLieBracketBasis_M20838
import R.EventuallySiegelFamilyEstimate_M85715
import R.CubicSplittingHeightTransfer_M17238
import R.SchemeTowerIso_M17476
import R.SchemeTowerOver_M88987
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

private theorem comap_eq_to_hom_of_index_eq {F : ℕ → Scheme.{u}} (K : ∀ i : ℕ, (F i).IdealSheafData)
    {a b : ℕ} (h : a = b) : (K b).comap (eqToHom (congrArg F h)) = K a := by
  subst h
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _

private theorem smooth_of_is_pullback {A B C D : Scheme.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {h : B ⟶ D} {k : C ⟶ D} (sq : IsPullback f g h k) [AlgebraicGeometry.Smooth k] :
    AlgebraicGeometry.Smooth f :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth) sq.flip inferInstance

private theorem flat_of_pullback {A B C D : Scheme.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {h : B ⟶ D} {k : C ⟶ D} (sq : IsPullback f g h k) [AlgebraicGeometry.Flat k] :
    AlgebraicGeometry.Flat f :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Flat) sq.flip inferInstance

private theorem is_pullback_of_unique_factorization {P A C B : Scheme.{u}} (e : P ⟶ A) [IsIso e]
    (ψ : A ⟶ C) (h : C ⟶ B) (φ : A ⟶ B) (hψ : ψ ≫ h = φ)
    (huniq : ∀ (T : Scheme.{u}) (v : T ⟶ A) (u : T ⟶ C), u ≫ h = v ≫ φ → u = v ≫ ψ) :
    IsPullback (e ≫ ψ) e h φ := by
  have w : (e ≫ ψ) ≫ h = e ≫ φ := by rw [Category.assoc, hψ]
  refine IsPullback.of_isLimit' ⟨w⟩
    (Limits.PullbackCone.IsLimit.mk w (fun s => s.snd ≫ inv e) ?_ ?_ ?_)
  · intro s
    have h1 := huniq s.pt s.snd s.fst s.condition
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    exact h1.symm
  · intro s
    simp
  · intro s m _ par_101
    rw [← par_101]
    simp

private theorem exists_stage_lift {A B : Scheme.{u}} (φ : A ⟶ B) (c : BlowupSequence_1 B)
    (hinv : ∀ i : ℕ, i < c.length → ∀ ψ : A ⟶ c.extend_by_product i,
      ψ ≫ c.structure_morphism_to_spec i = φ → (c.center i).comap ψ = ⊤) :
    ∀ i : ℕ, i ≤ c.length → ∃ ψ : A ⟶ c.extend_by_product i, ψ ≫ c.structure_morphism_to_spec i = φ ∧
      ∀ (T : Scheme.{u}) (v : T ⟶ A) (u : T ⟶ c.extend_by_product i), u ≫ c.structure_morphism_to_spec i = v ≫ φ →
        u = v ≫ ψ := by
  intro i
  induction i with
  | zero =>
    intro _
    have : IsIso (c.structure_morphism_to_spec 0) := by
      rw [BlowupSequence_1.structure_morphism_zero]
      infer_instance
    refine ⟨φ ≫ CategoryTheory.inv (c.structure_morphism_to_spec 0), by simp, ?_⟩
    intro T v u h
    rw [← Category.assoc, ← h]
    simp
  | succ m ih =>
    intro hm
    obtain ⟨ψ, hψ, hu⟩ := ih (Nat.le_of_lt hm)
    have h_lt_1267 : m < c.length := hm
    have htop : (c.center m).comap ψ = ⊤ := hinv m h_lt_1267 ψ hψ
    have hbl : ideal_morphism_condition (c.transition_map m) (c.center m) := c.transition_is_blowup m h_lt_1267
    have h_loc_21380 : ideal_sheaf_condition_3 ((c.center m).comap ψ) := by
      rw [htop]
      exact top_ideal_sheaf_condition _
    have h2 : c.transition_map m ≫ c.structure_morphism_to_spec m = c.structure_morphism_to_spec (m + 1) := by
      rw [BlowupSequence_1.transition_map_eq_descend]
      exact c.transition_comp_structure_morphism _
    refine ⟨hbl.lift ψ h_loc_21380, ?_, ?_⟩
    · have h1 : hbl.lift ψ h_loc_21380 ≫ c.transition_map m = ψ := hbl.free_algebra_lift_comp ψ h_loc_21380
      rw [← h2, ← Category.assoc, h1, hψ]
    · intro T v u h
      have h_loc_3218 : u ≫ c.transition_map m = v ≫ ψ := by
        refine hu T v (u ≫ c.transition_map m) ?_
        rw [Category.assoc, h2]
        exact h
      have h_loc_2233 : ideal_sheaf_condition_3 ((c.center m).comap (v ≫ ψ)) := by
        rw [Scheme.IdealSheafData.comap_comp, htop]
        exact ideal_condition_comap_top v
      refine hbl.lift_unique_1 h_loc_2233 h_loc_3218 ?_
      rw [Category.assoc, hbl.free_algebra_lift_comp ψ h_loc_21380]

private theorem tower_ideal_recurrence {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : BlowupSequence_1 X'}
    {t : BlowupSequence_1 X} (c : ReindexedSchemeTowerMap φ t' t)
    (K : ∀ i : ℕ, (t.extend_by_product i).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.extend_by_product i))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = transform_ideal_sheaf (t.transition_map i) (t.center i) (K i))
    (j : ℕ) (hj : j ≤ t'.length) (i : ℕ) (hi : i < c.idx j)
    (h_loc_19713 : ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i)
    (L : (t'.extend_by_product j).IdealSheafData)
    (h : L = (K i).comap (c.extend_by_product_map j hj i (le_of_lt hi))) :
    L = (K (i + 1)).comap (c.extend_by_product_map j hj (i + 1) hi) := by
  have hilt : i < t.length := lt_of_lt_of_le hi (c.tower_map_index_le_length j hj)
  have : AlgebraicGeometry.IsNoetherian (t.extend_by_product (i + 1)) := hN (i + 1) hilt
  have h_exists_50 : ((t.center i).comap (t.transition_map i)).comap (c.extend_by_product_map j hj (i + 1) hi) = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_comp, ← c.extended_map_step j hj i hi]
    exact c.skipped_center_comap_eq_top j hj i hi h_loc_19713
  rw [h, hrec i hilt,
    SchemeGeometry_7.comap_transform_off_center (t.transition_map i) (t.center i) (K i)
      (c.extend_by_product_map j hj (i + 1) hi) h_exists_50,
    ← Scheme.IdealSheafData.comap_comp, ← c.extended_map_step j hj i hi]

private theorem tower_comparison_of_recursive_steps {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : BlowupSequence_1 X'}
    {t : BlowupSequence_1 X} (c : ReindexedSchemeTowerMap φ t' t)
    (K : ∀ i : ℕ, (t.extend_by_product i).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.extend_by_product i))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = transform_ideal_sheaf (t.transition_map i) (t.center i) (K i))
    (j : ℕ) (hj : j ≤ t'.length) (L : (t'.extend_by_product j).IdealSheafData) (i₀ : ℕ) (hi₀ : i₀ ≤ c.idx j)
    (h_loc_19713 : ∀ i : ℕ, i₀ ≤ i → i < c.idx j → ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i)
    (h : L = (K i₀).comap (c.extend_by_product_map j hj i₀ hi₀)) :
    ∀ i : ℕ, i₀ ≤ i → ∀ hi : i ≤ c.idx j, L = (K i).comap (c.extend_by_product_map j hj i hi) := by
  intro i hii
  induction i, hii using Nat.le_induction with
  | base => intro _; exact h
  | succ p hp ih =>
    intro hi
    have h_lt_1311 : p < c.idx j := hi
    exact tower_ideal_recurrence c K hN hrec j hj p h_lt_1311 (h_loc_19713 p hp h_lt_1311) L (ih (le_of_lt h_lt_1311))

private theorem flat_tower_ideal_comparison {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : BlowupSequence_1 X'}
    {t : BlowupSequence_1 X} (c : ReindexedSchemeTowerMap φ t' t) [AlgebraicGeometry.Flat φ]
    (K : ∀ i : ℕ, (t.extend_by_product i).IdealSheafData) (K' : ∀ j : ℕ, (t'.extend_by_product j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.extend_by_product i))
    (hN' : ∀ j : ℕ, j ≤ t'.length → AlgebraicGeometry.IsNoetherian (t'.extend_by_product j))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = transform_ideal_sheaf (t.transition_map i) (t.center i) (K i))
    (h_loc_1965 : ∀ j : ℕ, j < t'.length →
      K' (j + 1) = transform_ideal_sheaf (t'.transition_map j) (t'.center j) (K' j))
    (j : ℕ) (hj : j < t'.length)
    (h : K' j = (K (c.idx j)).comap (c.map j (le_of_lt hj))) :
    K' (j + 1) = (K (c.idx (j + 1))).comap (c.map (j + 1) hj) := by
  have h_lt_768 : c.idx j < t.length := c.scheme_bound j hj
  have : AlgebraicGeometry.IsNoetherian (t.extend_by_product (c.idx j + 1)) := hN (c.idx j + 1) h_lt_768
  have : AlgebraicGeometry.IsNoetherian (t'.extend_by_product (j + 1)) := hN' (j + 1) hj
  have : AlgebraicGeometry.Flat (c.map j (le_of_lt hj)) := c.derivation_compatibility_of_basis j (le_of_lt hj)
  have hsq := c.is_pullback_transition_of_flat j hj
  have key := SchemeGeometry_7.transform_pullback_compatibility
    (t.transition_map (c.idx j)) (c.map j (le_of_lt hj)) (t'.transition_map j)
    (c.extend_by_product_map (j + 1) hj (c.idx j + 1) (c.scheme_dimension_bound j hj)) hsq
    (t.center (c.idx j)) (K (c.idx j)) (t.transition_is_blowup (c.idx j) h_lt_768)
  have e1 : K (c.idx j + 1)
      = transform_ideal_sheaf (t.transition_map (c.idx j)) (t.center (c.idx j)) (K (c.idx j)) :=
    hrec (c.idx j) h_lt_768
  have e2 : K' (j + 1)
      = (K (c.idx j + 1)).comap (c.extend_by_product_map (j + 1) hj (c.idx j + 1) (c.scheme_dimension_bound j hj)) := by
    rw [h_loc_1965 j hj, e1, key, h, c.comap_eq_center j hj]
  have h_loc_19713 : ∀ i : ℕ, c.idx j + 1 ≤ i → i < c.idx (j + 1) →
      ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i :=
    fun i h1 h2 => c.index_ne_between_successive j hj i h1 h2
  have hfin := tower_comparison_of_recursive_steps c K hN hrec (j + 1) hj (K' (j + 1)) (c.idx j + 1)
    (c.scheme_dimension_bound j hj) h_loc_19713 e2 (c.idx (j + 1)) (c.scheme_dimension_bound j hj) le_rfl
  rw [c.extended_stage_map_self (j + 1) hj] at hfin
  exact hfin

private theorem flat_tower_ideal_base_change {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : BlowupSequence_1 X'}
    {t : BlowupSequence_1 X} (c : ReindexedSchemeTowerMap φ t' t) [AlgebraicGeometry.Flat φ]
    (K : ∀ i : ℕ, (t.extend_by_product i).IdealSheafData) (K' : ∀ j : ℕ, (t'.extend_by_product j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.extend_by_product i))
    (hN' : ∀ j : ℕ, j ≤ t'.length → AlgebraicGeometry.IsNoetherian (t'.extend_by_product j))
    (house_zero_2 : K' 0 = (K 0).comap (c.extend_by_product_map 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = transform_ideal_sheaf (t.transition_map i) (t.center i) (K i))
    (h_loc_1965 : ∀ j : ℕ, j < t'.length →
      K' (j + 1) = transform_ideal_sheaf (t'.transition_map j) (t'.center j) (K' j)) :
    K' t'.length = (K t.length).comap c.terminal_tower_map := by
  have main : ∀ (j : ℕ) (hj : j ≤ t'.length), K' j = (K (c.idx j)).comap (c.map j hj) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h_loc_19713 : ∀ i : ℕ, 0 ≤ i → i < c.idx 0 → ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i :=
        fun i _ h2 => c.index_ne_before_first i h2
      have hfin := tower_comparison_of_recursive_steps c K hN hrec 0 hj (K' 0) 0 (Nat.zero_le _) h_loc_19713 house_zero_2
        (c.idx 0) (Nat.zero_le _) le_rfl
      rw [c.extended_stage_map_self 0 hj] at hfin
      exact hfin
    | succ m ih =>
      intro hj
      exact flat_tower_ideal_comparison c K K' hN hN' hrec h_loc_1965 m hj (ih (Nat.le_of_lt hj))
  have product_index_transfer := main t'.length le_rfl
  have h_loc_8721 : c.terminal_tower_map = c.map t'.length le_rfl ≫ eqToHom (congrArg t.extend_by_product c.scheme_eq) := rfl
  rw [product_index_transfer, h_loc_8721, Scheme.IdealSheafData.comap_comp, comap_eq_to_hom_of_index_eq]
  exact c.scheme_eq

namespace ReindexedSchemeTowerMap

section h_arg_3963

variable {X X' : Scheme.{u}} {φ : X' ⟶ X}

theorem smooth_stage_map {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X} (c : ReindexedSchemeTowerMap φ s' s)
    [AlgebraicGeometry.Smooth φ] (j : ℕ) (hj : j ≤ s'.length) :
    AlgebraicGeometry.Smooth (c.map j hj) :=
  smooth_of_is_pullback (c.isPullback j hj)

theorem smooth_terminal_tower_map {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X} (c : ReindexedSchemeTowerMap φ s' s)
    [AlgebraicGeometry.Smooth φ] : AlgebraicGeometry.Smooth c.terminal_tower_map :=
  smooth_of_is_pullback c.terminal_square_is_pullback

theorem flat_terminal_tower_map_1 {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X} (c : ReindexedSchemeTowerMap φ s' s)
    [AlgebraicGeometry.Flat φ] : AlgebraicGeometry.Flat c.terminal_tower_map :=
  flat_of_pullback c.terminal_square_is_pullback

end h_arg_3963

section valuation_operator_compatibility

variable {k k' : Type u} [Field k] [Field k']
variable {X Y : Scheme.{u}}
variable {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')}
variable {g : Y ⟶ X}
variable {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
variable {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}

abbrev reindexed_stage_ideal {S : IdealBoundarySequence p I m E} {S' : IdealBoundarySequence q I' m E'}
    (c : ReindexedSchemeTowerMap g S'.toBlowupSequence_1 S.toBlowupSequence_1)
    (K : ∀ i : ℕ, (S.extend_by_product i).IdealSheafData) (K' : ∀ j : ℕ, (S'.extend_by_product j).IdealSheafData)
    (j : ℕ) (hj : j ≤ S'.length) (i : ℕ) (hi : i ≤ c.idx j) : Prop :=
  K' j = (K i).comap (c.extend_by_product_map j hj i hi)

theorem transform_tower_comparison {s : IdealSheafTowerWithProjections p I m E} {s' : IdealSheafTowerWithProjections q I' m E'}
    (d : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    [AlgebraicGeometry.Flat g]
    (K : ∀ i : ℕ, (s.obj i).IdealSheafData) (K' : ∀ j : ℕ, (s'.obj j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j))
    (house_zero_2 : K' 0 = (K 0).comap (d.extend_by_product_map 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < s.length →
      K (i + 1) = transform_ideal_sheaf (s.map i) (s.center i) (K i))
    (h_loc_1965 : ∀ j : ℕ, j < s'.length →
      K' (j + 1) = transform_ideal_sheaf (s'.map j) (s'.center j) (K' j)) :
    K' s'.length = (K s.length).comap d.terminal_tower_map := by
  refine flat_tower_ideal_base_change d K K' ?_ ?_ house_zero_2 ?_ ?_
  · intro i hi
    exact hN i hi
  · intro j hj
    exact hN' j hj
  · intro i hi
    rw [IdealSheafTowerWithProjections.boundary_tower_transition_eq, IdealSheafTowerWithProjections.boundary_tower_center_eq]
    exact hrec i hi
  · intro j hj
    rw [IdealSheafTowerWithProjections.boundary_tower_transition_eq, IdealSheafTowerWithProjections.boundary_tower_center_eq]
    exact h_loc_1965 j hj

end valuation_operator_compatibility

end ReindexedSchemeTowerMap

theorem compatible_of_trivial_center_pullbacks {A B : Scheme.{u}} (φ : A ⟶ B)
    (n : BlowupSequence_1 A) (c : BlowupSequence_1 B) (hn : n.length = 0)
    (hinv : ∀ i : ℕ, i < c.length → ∀ ψ : A ⟶ c.extend_by_product i,
      ψ ≫ c.structure_morphism_to_spec i = φ → (c.center i).comap ψ = ⊤) :
    compatible_blowup_sequences φ n c := by
  obtain ⟨ψ, hψ, huniq⟩ := exists_stage_lift φ c hinv c.length le_rfl
  have hlt : ∀ j : ℕ, ¬ j < n.length := by
    intro j hj
    rw [hn] at hj
    exact Nat.not_lt_zero j hj
  refine ReindexedSchemeTowerMap.compatible_blowups_of_reindexed_map
    { idx := fun _ => c.length
      map := fun j _ => n.structure_morphism_to_spec j ≫ ψ
      scheme_eq := rfl
      scheme_bound := fun j hj => absurd hj (hlt j)
      scheme_dimension_bound := fun j hj => absurd hj (hlt j)
      isPullback := ?_
      step := fun j hj => absurd hj (hlt j)
      comap_eq_center := fun j hj => absurd hj (hlt j)
      finite_type_scheme_reduction := fun j hj => absurd hj (hlt j)
      omitted := ?_ }
  · intro j hj
    have hj0 : j = 0 := by
      rw [hn] at hj
      omega
    subst hj0
    have : IsIso (n.structure_morphism_to_spec 0) := by
      rw [BlowupSequence_1.structure_morphism_zero]
      infer_instance
    exact is_pullback_of_unique_factorization (n.structure_morphism_to_spec 0) ψ (c.structure_morphism_to_spec c.length) φ hψ huniq
  · intro i hi _ z hz x' hcon
    obtain ⟨h_arg_125, h_inj_64, h_arg_1976⟩ := exists_stage_lift φ c hinv i (le_of_lt hi)
    have htop : (c.center i).comap h_arg_125 = ⊤ := hinv i hi h_arg_125 h_inj_64
    obtain ⟨w, hw1, exists_norm_reduction⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
        (f := c.structure_morphism_to_spec i) (g := φ) (x := z) (y := x') hcon.symm
    have hfac : Limits.pullback.fst (c.structure_morphism_to_spec i) φ
        = Limits.pullback.snd (c.structure_morphism_to_spec i) φ ≫ h_arg_125 :=
      h_arg_1976 _ (Limits.pullback.snd (c.structure_morphism_to_spec i) φ) (Limits.pullback.fst (c.structure_morphism_to_spec i) φ)
        Limits.pullback.condition
    have hza : h_arg_125.base ((Limits.pullback.snd (c.structure_morphism_to_spec i) φ).base w) = z := by
      rw [← hw1]
      show (Limits.pullback.snd (c.structure_morphism_to_spec i) φ ≫ h_arg_125).base w
        = (Limits.pullback.fst (c.structure_morphism_to_spec i) φ).base w
      rw [hfac]
    have key : (1 : ℕ∞) ≤ ideal_order_at ((c.center i).comap h_arg_125)
        ((Limits.pullback.snd (c.structure_morphism_to_spec i) φ).base w) := by
      refine le_trans ?_ (order_le_comap_order h_arg_125 (c.center i) _)
      show (1 : ℕ∞) ≤ ideal_order_at (c.center i) (h_arg_125.base _)
      rw [hza]
      exact (one_le_ideal_order_iff_mem_support _ _).2 hz
    rw [htop, ideal_order_top_1] at key
    simp at key

namespace SchemeGeometry_1

theorem flat_pullback_ideal_tower {k : Type u} [Field k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)} {g : Y ⟶ X}
    [AlgebraicGeometry.Flat g]
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : IdealSheafTowerWithProjections p I m E) (s' : IdealSheafTowerWithProjections q I' m E')
    (d : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (H : X.IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j))
    (house_zero_2 : iterated_ideal_transform s' (H.comap g) 0 =
      (iterated_ideal_transform s H 0).comap (d.extend_by_product_map 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < s.length →
      iterated_ideal_transform s H (i + 1) =
        transform_ideal_sheaf (s.map i) (s.center i) (iterated_ideal_transform s H i))
    (h_loc_1965 : ∀ j : ℕ, j < s'.length →
      iterated_ideal_transform s' (H.comap g) (j + 1) =
        transform_ideal_sheaf (s'.map j) (s'.center j) (iterated_ideal_transform s' (H.comap g) j))
    (htop : terminal_transform s H = iterated_ideal_transform s H s.length)
    (h_mem_1482 : terminal_transform s' (H.comap g) = iterated_ideal_transform s' (H.comap g) s'.length) :
    terminal_transform s' (H.comap g) = (terminal_transform s H).comap d.terminal_tower_map := by
  rw [htop, h_mem_1482]
  exact ReindexedSchemeTowerMap.transform_tower_comparison d (iterated_ideal_transform s H)
    (iterated_ideal_transform s' (H.comap g)) hN hN' house_zero_2 hrec h_loc_1965

end SchemeGeometry_1

end SchemeGeometry_7
