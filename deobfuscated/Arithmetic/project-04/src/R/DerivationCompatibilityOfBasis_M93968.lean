import Mathlib
import R.LiftUnique_M92452
import R.SchemeResolutionProperty_M25534
import R.TransitionIsBlowup_M98547
import R.QuasiCompactIdealInclusion_M43716
import R.ComapOpenRestriction_M78301
import R.IdealSheafPullbackEqComap_M66304
import R.IdealSheafConditionFlatComap_M77542
import R.LaurentCoefficientBound_M09965
import R.TransformPullbackCompatibility_M83154
import R.FlatBaseChangeCompatible_M04576
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.ContDiffClmApplyOfContDiff_M10244
import R.ExistsPrimeLeOfDerivativeDetNotMem_M16430
import R.EventuallySiegelFamilyEstimate_M85715
import R.SchemeTowerOver_M88987
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

namespace SchemeGeometry_7

private theorem boundary_relation_append_1 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    SchemeOverField.boundary_list_relation (L ++ [⊤]) L := by
  rw [SchemeOverField.boundary_relation_iff_transform_eq]
  induction L with
  | nil => simp [SchemeOverField.transform_ideal_sheaves]
  | cons D t ih =>
      simp only [SchemeOverField.transform_ideal_sheaves, List.cons_append, List.filter_cons] at ih ⊢
      rw [ih]

private theorem boundary_relation_congr_right_1 {X : Scheme.{u}} {A B C : List X.IdealSheafData}
    (h : SchemeOverField.boundary_list_relation A B) (e : C = B) : SchemeOverField.boundary_list_relation A C := by
  subst e
  exact h

private theorem top_pow_mul {X : Scheme.{u}} (J : X.IdealSheafData) (m : ℕ) :
    (⊤ : X.IdealSheafData) ^ m * J = J := by
  have e : (1 : X.IdealSheafData) = ⊤ := rfl
  rw [← e, one_pow, one_mul]

private theorem comap_comp_eq_to_hom {F : ℕ → Scheme.{u}} (G : ∀ n, (F n).IdealSheafData)
    {a b : ℕ} (h : a = b) {W : Scheme.{u}} (f : W ⟶ F a) :
    (G b).comap (f ≫ eqToHom (congrArg F h)) = (G a).comap f := by
  cases h
  have e : (eqToHom (congrArg F (rfl : a = a)) : F a ⟶ F a) = 𝟙 (F a) := rfl
  rw [e, Category.comp_id]

private theorem map_comap_comp_eq_to_hom {F : ℕ → Scheme.{u}} (G : ∀ n, List (F n).IdealSheafData)
    {a b : ℕ} (h : a = b) {W : Scheme.{u}} (f : W ⟶ F a) :
    (G b).map (fun D => D.comap (f ≫ eqToHom (congrArg F h)))
      = (G a).map (fun D => D.comap f) := by
  cases h
  have e : (eqToHom (congrArg F (rfl : a = a)) : F a ⟶ F a) = 𝟙 (F a) := rfl
  rw [e]
  simp

private theorem tower_step_comap_transform {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : IdealSheafTowerWithProjections p I m E) (n : ℕ) (hn : n < s.length)
    {W : Scheme.{u}} (f : W ⟶ s.obj (n + 1))
    (h_loc_12189 : AlgebraicGeometry.IsNoetherian (s.obj (n + 1)))
    (hf : (s.center n).comap (f ≫ s.map n) = ⊤) :
    (s.ideal n).comap (f ≫ s.map n) = (s.ideal (n + 1)).comap f ∧
      SchemeOverField.boundary_list_relation ((s.boundary (n + 1)).map (fun D => D.comap f))
        ((s.boundary n).map (fun D => D.comap (f ≫ s.map n))) := by
  have := h_loc_12189
  have he : ((s.center n).comap (s.map n)).comap f = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_comp]
    exact hf
  have hST : ∀ D : (s.obj n).IdealSheafData,
      (transform_ideal_sheaf (s.map n) (s.center n) D).comap f = D.comap (f ≫ s.map n) := by
    intro D
    rw [comap_transform_off_center (s.map n) (s.center n) D f he,
      ← Scheme.IdealSheafData.comap_comp]
  constructor
  · have h1 := s.boundary_index_lt_1 n hn
    simp only [ideal_sheaf_pullback_eq_comap] at h1
    have h2 := congrArg (fun J : (s.obj (n + 1)).IdealSheafData => J.comap f) h1
    rw [Scheme.IdealSheafData.ideal_sheaf_comap_mul, Scheme.IdealSheafData.comap_pow, he,
      top_pow_mul] at h2
    simpa [Scheme.IdealSheafData.comap_comp] using h2.symm
  · have h_loc_24996 : ((fun D : (s.obj (n + 1)).IdealSheafData => D.comap f) ∘
        transform_ideal_sheaf (s.map n) (s.center n))
        = fun D => D.comap (f ≫ s.map n) := by
      funext D
      exact hST D
    rw [s.local_index_lt n hn, List.map_append, List.map_map, List.map_cons, List.map_nil,
      ideal_sheaf_pullback_eq_comap, he, h_loc_24996]
    exact boundary_relation_append_1 _

namespace ReindexedSchemeTowerMap

variable {X X' : Scheme.{u}} {φ : X' ⟶ X}

def extend_by_product_map {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X} (c : ReindexedSchemeTowerMap φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) : s'.extend_by_product j ⟶ s.extend_by_product i :=
  c.map j hj ≫ s.exists_prime_le_of_derivative_det_not_mem hi

theorem extended_map_eq_comp_descent {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X} (c : ReindexedSchemeTowerMap φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) :
    c.extend_by_product_map j hj i hi = c.map j hj ≫ s.exists_prime_le_of_derivative_det_not_mem hi := rfl

theorem extended_stage_map_self {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X} (c : ReindexedSchemeTowerMap φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) :
    c.extend_by_product_map j hj (c.idx j) le_rfl = c.map j hj := by
  rw [extended_map_eq_comp_descent, BlowupSequence_1.transition_self_eq_identity, Category.comp_id]

theorem extended_map_step {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X} (c : ReindexedSchemeTowerMap φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i < c.idx j) :
    c.extend_by_product_map j hj i (le_of_lt hi) = c.extend_by_product_map j hj (i + 1) hi ≫ s.transition_map i := by
  simp only [extended_map_eq_comp_descent, BlowupSequence_1.transition_map_eq_descend, Category.assoc, BlowupSequence_1.transition_comp_1]

theorem stage_structure_map_commutes {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X} (c : ReindexedSchemeTowerMap φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) :
    c.extend_by_product_map j hj i hi ≫ s.structure_morphism_to_spec i = s'.structure_morphism_to_spec j ≫ φ := by
  rw [extended_map_eq_comp_descent, Category.assoc, BlowupSequence_1.transition_comp_structure_morphism]
  exact (c.isPullback j hj).w

private theorem index_monotone_on_stages {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (c : ReindexedSchemeTowerMap φ s' s) :
    ∀ b : ℕ, b ≤ s'.length → ∀ a : ℕ, a ≤ b → c.idx a ≤ c.idx b := by
  intro b
  induction b with
  | zero =>
      intro _ a ha
      rw [Nat.le_zero.1 ha]
  | succ n ih =>
      intro hb a ha
      rcases Nat.lt_or_ge a (n + 1) with h | h
      · exact le_trans (ih (Nat.le_of_succ_le hb) a (Nat.lt_succ_iff.1 h))
          (le_of_lt (c.scheme_dimension_bound n hb))
      · have hae : a = n + 1 := le_antisymm ha h
        subst hae
        exact le_rfl

theorem tower_map_index_le_length {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X} (c : ReindexedSchemeTowerMap φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) : c.idx j ≤ s.length := by
  rcases Nat.lt_or_ge j s'.length with h | h
  · exact le_of_lt (c.scheme_bound j h)
  · have h_le_7686 : j = s'.length := le_antisymm hj h
    subst h_le_7686
    exact le_of_eq c.scheme_eq

theorem skipped_center_comap_eq_top {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (c : ReindexedSchemeTowerMap φ s' s) (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i < c.idx j)
    (h_loc_19713 : ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ i) :
    (s.center i).comap (c.extend_by_product_map j hj i (le_of_lt hi)) = ⊤ := by
  have hilt : i < s.length := lt_of_lt_of_le hi (c.tower_map_index_le_length j hj)
  have hw : c.extend_by_product_map j hj i (le_of_lt hi) ≫ s.structure_morphism_to_spec i = s'.structure_morphism_to_spec j ≫ φ :=
    c.stage_structure_map_commutes j hj i (le_of_lt hi)
  rw [Scheme.IdealSheafData.eq_top_iff_support_empty]
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  rw [Scheme.IdealSheafData.support_comap] at hy
  refine c.omitted i hilt h_loc_19713 _ hy ((s'.structure_morphism_to_spec j).base y) ?_
  have hb : (c.extend_by_product_map j hj i (le_of_lt hi) ≫ s.structure_morphism_to_spec i).base y
      = (s'.structure_morphism_to_spec j ≫ φ).base y := by rw [hw]
  simpa using hb.symm

theorem index_ne_between_successive {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (c : ReindexedSchemeTowerMap φ s' s) (j : ℕ) (hj : j + 1 ≤ s'.length) (i : ℕ)
    (hlo : c.idx j < i) (hhi : i < c.idx (j + 1)) :
    ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ i := by
  intro j' hj' h_loc_5482
  rcases Nat.lt_or_ge j' (j + 1) with h | h
  · have hm := index_monotone_on_stages c j (Nat.le_of_succ_le hj) j' (Nat.lt_succ_iff.1 h)
    omega
  · have hm := index_monotone_on_stages c j' (le_of_lt hj') (j + 1) h
    omega

theorem index_ne_before_first {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (c : ReindexedSchemeTowerMap φ s' s) (i : ℕ) (hi : i < c.idx 0) :
    ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ i := by
  intro j' hj' h_loc_5482
  have hm := index_monotone_on_stages c j' (le_of_lt hj') 0 (Nat.zero_le _)
  omega

theorem derivation_compatibility_of_basis {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X} (c : ReindexedSchemeTowerMap φ s' s)
    [AlgebraicGeometry.Flat φ] (j : ℕ) (hj : j ≤ s'.length) :
    AlgebraicGeometry.Flat (c.map j hj) := by
  have h : MorphismProperty.IsStableUnderBaseChange (@AlgebraicGeometry.Flat) := inferInstance
  exact h.of_isPullback (c.isPullback j hj).flip inferInstance

theorem is_pullback_transition_of_flat {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X} (c : ReindexedSchemeTowerMap φ s' s)
    [AlgebraicGeometry.Flat φ] (j : ℕ) (hj : j < s'.length) :
    IsPullback (c.extend_by_product_map (j + 1) hj (c.idx j + 1) (c.scheme_dimension_bound j hj))
      (s'.transition_map j) (s.transition_map (c.idx j)) (c.map j (le_of_lt hj)) := by
  have h_lt_768 : c.idx j < s.length := c.scheme_bound j hj
  have hbl : ideal_morphism_condition (s.transition_map (c.idx j)) (s.center (c.idx j)) :=
    s.transition_is_blowup _ h_lt_768
  have : AlgebraicGeometry.Flat (c.map j (le_of_lt hj)) := c.derivation_compatibility_of_basis j (le_of_lt hj)
  have hbj : ideal_morphism_condition (s'.transition_map j) (s'.center j) := s'.transition_is_blowup j hj
  have h_loc_9992 : ideal_morphism_condition (s'.transition_map j) ((s.center (c.idx j)).comap (c.map j (le_of_lt hj))) := by
    rw [← c.comap_eq_center j hj]
    exact hbj
  obtain ⟨q, hq, hsq⟩ := hbl.exists_pullback_of_ideal_condition (c.map j (le_of_lt hj)) h_loc_9992
  have h_loc_7707 : ideal_sheaf_condition_3 ((s'.center j).comap (s'.transition_map j)) := by
    unfold SchemeGeometry_7.ideal_morphism_condition at hbj
    exact hbj.1
  have h_loc_21380 : ideal_sheaf_condition_3
      ((s.center (c.idx j)).comap (s'.transition_map j ≫ c.map j (le_of_lt hj))) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, ← c.comap_eq_center j hj]
    exact h_loc_7707
  have exists_square_parameter_configuration : c.extend_by_product_map (j + 1) hj (c.idx j + 1) (c.scheme_dimension_bound j hj) ≫ s.transition_map (c.idx j)
      = s'.transition_map j ≫ c.map j (le_of_lt hj) := by
    rw [← c.extended_map_step (j + 1) hj (c.idx j) (c.scheme_dimension_bound j hj), extended_map_eq_comp_descent]
    exact (c.step j hj).symm
  have heq : c.extend_by_product_map (j + 1) hj (c.idx j + 1) (c.scheme_dimension_bound j hj) = q :=
    hbl.lift_unique_1 h_loc_21380 exists_square_parameter_configuration hq
  rw [heq]
  exact hsq

private def ideal_transform_comparison_1 {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : IdealSheafTowerWithProjections p I m E) (s' : IdealSheafTowerWithProjections q I' m E')
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) : s'.obj j ⟶ s.obj i :=
  c.extend_by_product_map j hj i hi

private def boundary_base_change {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : IdealSheafTowerWithProjections p I m E) (s' : IdealSheafTowerWithProjections q I' m E')
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (j : ℕ) (hj : j ≤ s'.length) : s'.obj j ⟶ s.obj (c.idx j) :=
  c.map j hj

private theorem ideal_tower_base_change {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : IdealSheafTowerWithProjections p I m E) (s' : IdealSheafTowerWithProjections q I' m E')
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) :
    ideal_transform_comparison_1 s s' c j hj i hi ≫ s.proj i = s'.proj j ≫ g := by
  have h := c.stage_structure_map_commutes j hj i hi
  rw [IdealSheafTowerWithProjections.boundary_tower_structure_map, IdealSheafTowerWithProjections.boundary_tower_structure_map] at h
  exact h

private theorem boundary_tower_base_change {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : IdealSheafTowerWithProjections p I m E) (s' : IdealSheafTowerWithProjections q I' m E')
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (j : ℕ) (hj : j ≤ s'.length) :
    ideal_transform_comparison_1 s s' c j hj (c.idx j) le_rfl = boundary_base_change s s' c j hj :=
  c.extended_stage_map_self j hj

theorem flat_pullback_ideal_property {k k' : Type u} [Field k] [Field k'] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')}
    {g : Y ⟶ X} [AlgebraicGeometry.Flat g]
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : IdealSheafTowerWithProjections p I m E) (s' : IdealSheafTowerWithProjections q I' m E')
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (hI : I' = I.comap g)
    (hE : SchemeOverField.boundary_list_relation E' (E.map (fun D => D.comap g)))
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j)) :
    s'.ideal s'.length = (s.ideal s.length).comap c.terminal_tower_map ∧
      SchemeOverField.boundary_list_relation (s'.boundary s'.length)
        ((s.boundary s.length).map (fun D => D.comap c.terminal_tower_map)) := by
  subst hI
  have h_loc_22908 : ∀ (j : ℕ) (hj : j ≤ s'.length) (b : ℕ) (hb : b ≤ c.idx j) (a : ℕ) (hab : a ≤ b),
      (∀ t : ℕ, a ≤ t → t < b → ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ t) →
        (s.ideal a).comap (ideal_transform_comparison_1 s s' c j hj a (le_trans hab hb)) =
            (s.ideal b).comap (ideal_transform_comparison_1 s s' c j hj b hb) ∧
          SchemeOverField.boundary_list_relation
            ((s.boundary a).map (fun D => D.comap (ideal_transform_comparison_1 s s' c j hj a (le_trans hab hb))))
            ((s.boundary b).map (fun D => D.comap (ideal_transform_comparison_1 s s' c j hj b hb))) := by
    intro j hj b
    induction b with
    | zero =>
        intro hb a hab _
        have ha0 : a = 0 := Nat.le_zero.1 hab
        subst ha0
        exact ⟨rfl, SchemeOverField.boundary_list_relation.exists_root_reflection_matrix _⟩
    | succ nn ihb =>
        intro hb a hab h_loc_23147
        rcases Nat.lt_or_ge a (nn + 1) with h | h
        · have han : a ≤ nn := Nat.lt_succ_iff.1 h
          have hnb : nn ≤ c.idx j := le_trans (Nat.le_succ nn) hb
          obtain ⟨ist_101, evr_100⟩ := ihb hnb a han (fun t ht height_pair_one => h_loc_23147 t ht (Nat.lt_succ_of_lt height_pair_one))
          have hnlt : nn < c.idx j := lt_of_lt_of_le (Nat.lt_succ_self nn) hb
          have hlen : c.idx j ≤ s.length := c.tower_map_index_le_length j hj
          have h_lt_1041 : nn < s.length := lt_of_lt_of_le hnlt hlen
          have h_loc_21428 : (s.center nn).comap (ideal_transform_comparison_1 s s' c j hj nn hnb) = ⊤ := by
            have h0 := c.skipped_center_comap_eq_top j hj nn hnlt (h_loc_23147 nn han (Nat.lt_succ_self nn))
            rw [IdealSheafTowerWithProjections.boundary_tower_center_eq] at h0
            exact h0
          have hmt : ideal_transform_comparison_1 s s' c j hj nn hnb
              = ideal_transform_comparison_1 s s' c j hj (nn + 1) hb ≫ s.map nn := by
            have h0 := c.extended_map_step j hj nn hnlt
            rw [IdealSheafTowerWithProjections.boundary_tower_transition_eq] at h0
            exact h0
          have h_loc_21247 : (s.center nn).comap
              (ideal_transform_comparison_1 s s' c j hj (nn + 1) hb ≫ s.map nn) = ⊤ := by
            rw [← hmt]
            exact h_loc_21428
          obtain ⟨ite_101, blm_100⟩ := tower_step_comap_transform s nn h_lt_1041 (ideal_transform_comparison_1 s s' c j hj (nn + 1) hb)
            (hN (nn + 1) h_lt_1041) h_loc_21247
          constructor
          · refine ist_101.trans ?_
            rw [hmt]
            exact ite_101
          · refine evr_100.trans ?_
            rw [hmt]
            exact blm_100.symm
        · have hae : a = nn + 1 := le_antisymm hab h
          subst hae
          exact ⟨rfl, SchemeOverField.boundary_list_relation.exists_root_reflection_matrix _⟩
  have main : ∀ (j : ℕ) (hj : j ≤ s'.length),
      s'.ideal j = (s.ideal (c.idx j)).comap (boundary_base_change s s' c j hj) ∧
        SchemeOverField.boundary_list_relation (s'.boundary j)
          ((s.boundary (c.idx j)).map (fun D => D.comap (boundary_base_change s s' c j hj))) := by
    intro j
    induction j with
    | zero =>
        intro hj0
        have hz : (0 : ℕ) ≤ c.idx 0 := Nat.zero_le _
        obtain ⟨r1, r2⟩ := h_loc_22908 0 hj0 (c.idx 0) le_rfl 0 hz
          (fun t _ ht => c.index_ne_before_first t ht)
        have hmi : ideal_transform_comparison_1 s s' c 0 hj0 (c.idx 0) le_rfl = boundary_base_change s s' c 0 hj0 :=
          boundary_tower_base_change s s' c 0 hj0
        have e1 : s'.ideal 0 = (s.ideal 0).comap (ideal_transform_comparison_1 s s' c 0 hj0 0 hz) := by
          rw [s'.eq_zero_of_pderiv_closed, s.eq_zero_of_pderiv_closed, ← s.proj_zero, ← s'.proj_zero,
            ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
            ideal_tower_base_change]
        constructor
        · refine e1.trans ?_
          rw [← hmi]
          exact r1
        · have is_unit_of_matrix_base_change : SchemeOverField.boundary_list_relation
              (E'.map (fun D => D.comap (s'.proj 0)))
              ((E.map (fun D => D.comap g)).map (fun D => D.comap (s'.proj 0))) :=
            SchemeOverField.boundary_list_relation.map _ (by simp) hE
          have hlist : (E.map (fun D => D.comap g)).map (fun D => D.comap (s'.proj 0))
              = (E.map (fun D => D.comap (s.proj 0))).map
                (fun D => D.comap (ideal_transform_comparison_1 s s' c 0 hj0 0 hz)) := by
            simp only [List.map_map]
            apply List.map_congr_left
            intro D _
            simp only [Function.comp_apply]
            rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
              ideal_tower_base_change]
          have analytic_polynomial_condition_of_special_linear : s'.boundary 0 = E'.map (fun D => D.comap (s'.proj 0)) := by
            rw [s'.boundary_zero, ← s'.proj_zero]
          have h_loc_21354 : s.boundary 0 = E.map (fun D => D.comap (s.proj 0)) := by
            rw [s.boundary_zero, ← s.proj_zero]
          rw [analytic_polynomial_condition_of_special_linear]
          refine is_unit_of_matrix_base_change.trans ?_
          rw [hlist, ← h_loc_21354, ← hmi]
          exact r2
    | succ n ih =>
        intro hj
        have hn : n < s'.length := hj
        have hnle : n ≤ s'.length := le_of_lt hn
        obtain ⟨h_arg_4062, h_arg_14040⟩ := ih hnle
        have h_lt_768 : c.idx n < s.length := c.scheme_bound n hn
        have h_loc_15186 : c.idx n < c.idx (n + 1) := c.scheme_dimension_bound n hn
        have center_eq_comap_1 : s'.center n = (s.center (c.idx n)).comap (boundary_base_change s s' c n hnle) := by
          have h0 := c.comap_eq_center n hn
          rw [IdealSheafTowerWithProjections.boundary_tower_center_eq, IdealSheafTowerWithProjections.boundary_tower_center_eq] at h0
          exact h0
        have hsq : IsPullback (ideal_transform_comparison_1 s s' c (n + 1) hj (c.idx n + 1) h_loc_15186) (s'.map n)
            (s.map (c.idx n)) (boundary_base_change s s' c n hnle) := by
          have h0 := c.is_pullback_transition_of_flat n hn
          rw [IdealSheafTowerWithProjections.boundary_tower_transition_eq, IdealSheafTowerWithProjections.boundary_tower_transition_eq] at h0
          exact h0
        have hw := hsq.w
        have h_loc_16384 : (s'.center n).comap (s'.map n)
            = ((s.center (c.idx n)).comap (s.map (c.idx n))).comap
              (ideal_transform_comparison_1 s s' c (n + 1) hj (c.idx n + 1) h_loc_15186) := by
          rw [center_eq_comap_1, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hw]
        have ideal_condition_of_lt_length : ideal_morphism_condition (s.map (c.idx n)) (s.center (c.idx n)) := s.boundary_lt_eq _ h_lt_768
        have hb' : ideal_morphism_condition (s'.map n) (s'.center n) := s'.boundary_lt_eq n hn
        have h_loc_21380 : ideal_sheaf_condition_3 ((s'.center n).comap (s'.map n)) := by
          unfold SchemeGeometry_7.ideal_morphism_condition at hb'
          exact hb'.1
        have h_loc_12710 : s'.ideal (n + 1)
            = (s.ideal (c.idx n + 1)).comap
              (ideal_transform_comparison_1 s s' c (n + 1) hj (c.idx n + 1) h_loc_15186) := by
          refine (h_loc_21380.pow m).laurent_coefficient_bound ?_
          have h1 := s'.boundary_index_lt_1 n hn
          have h2 := s.boundary_index_lt_1 (c.idx n) h_lt_768
          simp only [ideal_sheaf_pullback_eq_comap] at h1 h2
          rw [h1, h_arg_4062, ← Scheme.IdealSheafData.comap_comp, ← hw,
            Scheme.IdealSheafData.comap_comp, ← h2, Scheme.IdealSheafData.ideal_sheaf_comap_mul,
            Scheme.IdealSheafData.comap_pow, ← h_loc_16384]
        have : AlgebraicGeometry.Flat (boundary_base_change s s' c n hnle) := c.derivation_compatibility_of_basis n hnle
        have := hN (c.idx n + 1) h_lt_768
        have := hN' (n + 1) hj
        have hST : ∀ D : (s.obj (c.idx n)).IdealSheafData,
            (transform_ideal_sheaf (s.map (c.idx n)) (s.center (c.idx n)) D).comap
                (ideal_transform_comparison_1 s s' c (n + 1) hj (c.idx n + 1) h_loc_15186)
              = transform_ideal_sheaf (s'.map n) (s'.center n) (D.comap (boundary_base_change s s' c n hnle)) := by
          intro D
          rw [transform_pullback_compatibility (s.map (c.idx n))
            (boundary_base_change s s' c n hnle) (s'.map n)
            (ideal_transform_comparison_1 s s' c (n + 1) hj (c.idx n + 1) h_loc_15186) hsq
            (s.center (c.idx n)) D ideal_condition_of_lt_length, ← center_eq_comap_1]
        have submodule_independence : ((s.boundary (c.idx n)).map (fun D => D.comap (boundary_base_change s s' c n hnle))).map
              (transform_ideal_sheaf (s'.map n) (s'.center n)) ++ [(s'.center n).comap (s'.map n)]
            = (s.boundary (c.idx n + 1)).map
              (fun D => D.comap (ideal_transform_comparison_1 s s' c (n + 1) hj (c.idx n + 1) h_loc_15186)) := by
          rw [s.local_index_lt (c.idx n) h_lt_768, List.map_append, List.map_map, List.map_map,
            List.map_cons, List.map_nil, ideal_sheaf_pullback_eq_comap, ← h_loc_16384]
          congr 1
          apply List.map_congr_left
          intro D _
          exact (hST D).symm
        have hB1 : SchemeOverField.boundary_list_relation (s'.boundary (n + 1))
            (((s.boundary (c.idx n)).map (fun D => D.comap (boundary_base_change s s' c n hnle))).map
              (transform_ideal_sheaf (s'.map n) (s'.center n)) ++
                [(s'.center n).comap (s'.map n)]) := by
          rw [s'.local_index_lt n hn, ideal_sheaf_pullback_eq_comap]
          exact BlowupSequence.boundary_relation_append_2
            (SchemeOverField.boundary_list_relation.map _ (transform_top_1 _ _) h_arg_14040)
            (SchemeOverField.boundary_list_relation.exists_root_reflection_matrix _)
        obtain ⟨r1, r2⟩ := h_loc_22908 (n + 1) hj (c.idx (n + 1)) le_rfl (c.idx n + 1) h_loc_15186
          (fun t ht height_pair_one => c.index_ne_between_successive n hj t (by omega) height_pair_one)
        have hmi :
            ideal_transform_comparison_1 s s' c (n + 1) hj (c.idx (n + 1)) le_rfl = boundary_base_change s s' c (n + 1) hj :=
          boundary_tower_base_change s s' c (n + 1) hj
        constructor
        · refine h_loc_12710.trans ?_
          rw [← hmi]
          exact r1
        · refine hB1.trans ?_
          rw [submodule_independence, ← hmi]
          exact r2
  obtain ⟨h_ne_zero_553, h_le_1496⟩ := main s'.length le_rfl
  have e1 : (s.ideal s.length).comap c.terminal_tower_map
      = (s.ideal (c.idx s'.length)).comap (boundary_base_change s s' c s'.length le_rfl) :=
    comap_comp_eq_to_hom (F := s.boundary_tower_of_maximal.toBlowupSequence_1.extend_by_product) (fun n => s.ideal n) c.scheme_eq
      (c.map s'.length le_rfl)
  have e2 : (s.boundary s.length).map (fun D => D.comap c.terminal_tower_map)
      = (s.boundary (c.idx s'.length)).map
        (fun D => D.comap (boundary_base_change s s' c s'.length le_rfl)) :=
    map_comap_comp_eq_to_hom (F := s.boundary_tower_of_maximal.toBlowupSequence_1.extend_by_product) (fun n => s.boundary n) c.scheme_eq
      (c.map s'.length le_rfl)
  exact ⟨h_ne_zero_553.trans e1.symm, boundary_relation_congr_right_1 h_le_1496 e2⟩

end ReindexedSchemeTowerMap

end SchemeGeometry_7

end
