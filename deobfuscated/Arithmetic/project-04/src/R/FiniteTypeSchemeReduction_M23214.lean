import Mathlib
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.TransformEqComapConstruction_M47406
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.ExistsAffineOpenNeighborhood_M95754
import R.MemSupportComapOfMemSupport_M17658
import R.OrderLocusSubsetSupport_M99909
import R.MatrixMeasureMulLe_M80962
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.BoundaryIdealFactorization_M28420
import R.TransformBoundaryLength_M91976
import R.EventuallySiegelFamilyEstimate_M11996
import R.CubicSplittingHeightTransfer_M17238
import R.ProjectionLocallyOfFiniteType_M62783
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.ProperCenterCondition_M47130
import R.ProperCenterBoundaryCompatibility_M89651
import R.SchemeTowerOver_M88987
import R.SchemeIdealPrinciple_M07460
import R.IdealMorphismTransport_M04054
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace BlowupSequence_2

def tower_stage_condition_1 (S : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary) (n : ℕ) : Prop :=
  ∀ (i : ℕ), i < n → ∀ hi : i < (s.boundary s.length).length,
    order_at_least_locus (s.ideal s.length) S.mult ∩
        ((((s.boundary s.length).get ⟨i, hi⟩).support : Set ↥(s.obj s.length))) = ∅

def tower_stage_condition (S : SchemeOverField.{u}) (H : S.scheme.IdealSheafData)
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary) (n : ℕ) : Prop :=
  tower_stage_condition_1 S s n ∧ (∀ i < s.length, s.center i ≠ ⊤) ∧
    ideal_sheaves_over_field (s.proj 0 ≫ S.structure_morphism_to_spec) [SchemeGeometry_1.iterated_ideal_transform s H 0]

theorem tower_stage_condition.tower_condition_of_ideal_condition {S : SchemeOverField.{u}} {H : S.scheme.IdealSheafData}
    {s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary} {n : ℕ}
    (h : tower_stage_condition S H s n) : tower_stage_condition_1 S s n := h.1

theorem tower_stage_condition.finite_type_scheme_reduction {S : SchemeOverField.{u}} {H : S.scheme.IdealSheafData}
    {s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary} {n : ℕ}
    (h : tower_stage_condition S H s n) : ∀ i < s.length, s.center i ≠ ⊤ := h.2.1

theorem tower_stage_condition.initial_iterated_transform {S : SchemeOverField.{u}}
    {H : S.scheme.IdealSheafData}
    {s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary} {n : ℕ}
    (h : tower_stage_condition S H s n) :
    ideal_sheaves_over_field (s.proj 0 ≫ S.structure_morphism_to_spec) [SchemeGeometry_1.iterated_ideal_transform s H 0] := h.2.2

private theorem ne_top_of_support_nonempty {X : Scheme.{u}} {J : X.IdealSheafData}
    (h : ((J.support : Set ↥X)).Nonempty) : J ≠ ⊤ := by
  intro hc
  obtain ⟨x, hx⟩ := h
  rw [hc] at hx
  have h1 : (1 : ℕ∞) ≤ ideal_order_at (⊤ : X.IdealSheafData) x :=
    (one_le_ideal_order_iff_mem_support (⊤ : X.IdealSheafData) x).2 hx
  rw [ideal_order_top_1] at h1
  exact absurd h1 (by simp)

private theorem comap_iso_ne_top {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData)
    (blo_104 : J ≠ ⊤) : J.comap e.hom ≠ ⊤ := by
  have hs : ((J.support : Set ↥Y)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hc
    exact blo_104 ((AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty J).2 hc)
  obtain ⟨y, hy⟩ := hs
  have h2 : e.hom (e.inv y) = y := by simp
  have h3 : e.hom.base (e.inv.base y) ∈ J.support := by
    rw [show e.hom.base (e.inv.base y) = y from h2]
    exact hy
  have h4 : e.inv.base y ∈ (J.comap e.hom).support :=
    AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_of_mem_support.2 h3
  exact ne_top_of_support_nonempty ⟨e.inv.base y, h4⟩

private theorem comap_eq_to_hom_ne_top {X Y : Scheme.{u}} (h : X = Y)
    (J : Y.IdealSheafData) (blo_104 : J ≠ ⊤) : J.comap (eqToHom h) ≠ ⊤ :=
  comap_iso_ne_top (eqToIso h) J blo_104

private theorem comap_iso_inv_ne_top {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : X.IdealSheafData) (blo_104 : J ≠ ⊤) : J.comap e.inv ≠ ⊤ :=
  comap_iso_ne_top e.symm J blo_104

private theorem order_locus_disjoint_congr {X : Scheme.{u}} {I I' D D' : X.IdealSheafData}
    {m : ℕ} (hI : I = I') (hD : D = D')
    (h : order_at_least_locus I' m ∩ (D'.support : Set ↥X) = ∅) :
    order_at_least_locus I m ∩ (D.support : Set ↥X) = ∅ := by
  subst hI
  subst hD
  exact h

private theorem order_inter_support_empty_comap {X Y : Scheme.{u}} (hinv : IdealSheafLocusInvariance.{u})
    (e : X ≅ Y) (I D : Y.IdealSheafData) (m : ℕ)
    (h : order_at_least_locus I m ∩ (D.support : Set ↥Y) = ∅) :
    order_at_least_locus (I.comap e.hom) m ∩ ((D.comap e.hom).support : Set ↥X) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx1, hx2⟩
  rw [hinv.order_at_least_locus_comap_smooth e I m] at hx1
  have h_mem_1118 : x ∈ (D.comap e.hom).support := hx2
  have h_mem_288 : e.hom.base x ∈ D.support :=
    AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_of_mem_support.1 h_mem_1118
  have hmem : e.hom.base x ∈ order_at_least_locus I m ∩ (D.support : Set ↥Y) := ⟨hx1, h_mem_288⟩
  rw [h] at hmem
  exact hmem

private theorem order_locus_disjoint_transport {X Y : Scheme.{u}} (hinv : IdealSheafLocusInvariance.{u})
    (h : X = Y) (I D : Y.IdealSheafData) (m : ℕ)
    (hsep : order_at_least_locus I m ∩ (D.support : Set ↥Y) = ∅) :
    order_at_least_locus (I.comap (eqToHom h)) m ∩ ((D.comap (eqToHom h)).support : Set ↥X) = ∅ :=
  order_inter_support_empty_comap hinv (eqToIso h) I D m hsep

private theorem order_inter_support_empty_of_comap {X Y : Scheme.{u}} (hinv : IdealSheafLocusInvariance.{u})
    (e : X ≅ Y) (I D : Y.IdealSheafData) (m : ℕ)
    (h : order_at_least_locus (I.comap e.hom) m ∩ ((D.comap e.hom).support : Set ↥X) = ∅) :
    order_at_least_locus I m ∩ (D.support : Set ↥Y) = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hy1, hy2⟩
  have h2 : e.hom (e.inv y) = y := by simp
  have shifted_commutator_sandwich_eq_zero : e.inv.base y ∈ order_at_least_locus (I.comap e.hom) m := by
    rw [hinv.order_at_least_locus_comap_smooth e I m]
    show e.hom.base (e.inv.base y) ∈ order_at_least_locus I m
    rw [show e.hom.base (e.inv.base y) = y from h2]
    exact hy1
  have mul_106 : e.inv.base y ∈ ((D.comap e.hom).support : Set ↥X) := by
    have h_loc_14592 : e.hom.base (e.inv.base y) ∈ D.support := by
      rw [show e.hom.base (e.inv.base y) = y from h2]
      exact hy2
    exact AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_of_mem_support.2 h_loc_14592
  have hmem : e.inv.base y ∈
      order_at_least_locus (I.comap e.hom) m ∩ ((D.comap e.hom).support : Set ↥X) := ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩
  rw [h] at hmem
  exact hmem

private theorem get_elem_congr {α : Type*} {L L' : List α} (h : L = L') (n : ℕ)
    (hn : n < L.length) (hn' : n < L'.length) : L[n]'hn = L'[n]'hn' := by
  subst h
  rfl

private theorem get_elem_map {α β : Type*} (f : α → β) :
    ∀ (L : List α) (n : ℕ) (hn : n < L.length) (hn' : n < (L.map f).length),
      (L.map f)[n]'hn' = f (L[n]'hn) := by
  intro L
  induction L with
  | nil =>
      intro n hn _
      exact absurd hn (Nat.not_lt_zero n)
  | cons a L ih =>
      intro n hn hn'
      cases n with
      | zero => rfl
      | succ r =>
          have h1 : r < L.length := by
            simp only [List.length_cons] at hn
            omega
          have h2 : r < (L.map f).length := by
            simp only [List.length_map, List.length_cons] at hn' ⊢
            omega
          exact ih r h1 h2

private theorem get_elem_map_append_left {α β : Type*} (f : α → β) :
    ∀ (L : List α) (R : List β) (n : ℕ) (hn : n < L.length)
      (hn' : n < (L.map f ++ R).length), (L.map f ++ R)[n]'hn' = f (L[n]'hn) := by
  intro L
  induction L with
  | nil =>
      intro R n hn _
      exact absurd hn (Nat.not_lt_zero n)
  | cons a L ih =>
      intro R n hn hn'
      cases n with
      | zero => rfl
      | succ r =>
          have h1 : r < L.length := by
            simp only [List.length_cons] at hn
            omega
          have h2 : r < (L.map f ++ R).length := by
            simp only [List.length_append, List.length_map, List.length_cons] at hn' ⊢
            omega
          exact ih R r h1 h2

private theorem tower_boundary_get_elem {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : IdealSheafTowerWithProjections p I m E) (i : ℕ) (hi : i ≤ u.length) (n : ℕ) (hn : n < E.length)
    (hn' : n < (u.boundary i).length) :
    (u.boundary i)[n]'hn' = u.eventually_siegel_family_estimate i (E[n]'hn) := by
  have h1 : u.boundary i = E.map (u.eventually_siegel_family_estimate i) ++ u.transform_ideal_list_2 ([] : List X.IdealSheafData) i := by
    rw [← IdealSheafTowerWithProjections.transform_list_eq_boundary u i hi]
    exact SchemeTowerOver.tower_transform_list_eq_append u.toSchemeTowerOver E i
  have h2 : n < (E.map (u.eventually_siegel_family_estimate i) ++ u.transform_ideal_list_2 ([] : List X.IdealSheafData) i).length := by
    rw [← h1]
    exact hn'
  rw [get_elem_congr h1 n hn' h2]
  exact get_elem_map_append_left (u.eventually_siegel_family_estimate i) E
    (u.transform_ideal_list_2 ([] : List X.IdealSheafData) i) n hn h2

private theorem ideal_tower_concatenation (h_loc_6437 : ProperCenterCondition.{u}) {k : Type u} [Field k]
    {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : IdealSheafTowerWithProjections p I m E)
    (t : IdealSheafTowerWithProjections (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IdealSheafLocusInvariance.{u}) (r : ℕ) (hr : r < (s.append_reindexed_tower_maps t hinv).length) :
    order_at_least_locus ((s.append_reindexed_tower_maps t hinv).ideal (r + 1)) m ⊆
      ⇑((s.append_reindexed_tower_maps t hinv).map r) ⁻¹' order_at_least_locus ((s.append_reindexed_tower_maps t hinv).ideal r) m := by
  have hlen := IdealSheafTowerWithProjections.append_length s t hinv
  have h_lt_782 : r < (s.initial_scheme_tower t).length := by
    rw [IdealSheafTowerWithProjections.initial_append_length]
    omega
  have hb : ideal_morphism_condition ((s.append_reindexed_tower_maps t hinv).map r) ((s.append_reindexed_tower_maps t hinv).center r) :=
    (s.append_reindexed_tower_maps t hinv).boundary_lt_eq r hr
  have heq : pullback_ideal_sheaf ((s.append_reindexed_tower_maps t hinv).map r) ((s.append_reindexed_tower_maps t hinv).center r) ^ m *
      (s.append_reindexed_tower_maps t hinv).ideal (r + 1)
        = ((s.append_reindexed_tower_maps t hinv).ideal r).comap ((s.append_reindexed_tower_maps t hinv).map r) :=
    IdealSheafTowerWithProjections.initial_tower_ideal_succ s t hinv r h_lt_782
  have hsupp : (((s.append_reindexed_tower_maps t hinv).center r).support : Set ↥((s.append_reindexed_tower_maps t hinv).obj r)) ⊆
      order_at_least_locus ((s.append_reindexed_tower_maps t hinv).ideal r) m :=
    IdealSheafTowerWithProjections.initial_tower_order_locus_subset s t hinv r h_lt_782
  exact h_loc_6437.center_morphism_condition ((s.append_reindexed_tower_maps t hinv).map r) ((s.append_reindexed_tower_maps t hinv).center r) hb
    ((s.append_reindexed_tower_maps t hinv).ideal r) ((s.append_reindexed_tower_maps t hinv).ideal (r + 1)) m heq hsupp

private theorem marked_tower_concatenation (h_loc_6437 : ProperCenterCondition.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (S : SchemeOverField.{u}) (H : S.scheme.IdealSheafData) (hH : ideal_sheaves_over_field S.structure_morphism_to_spec [H])
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (t : IdealSheafTowerWithProjections (s.proj s.length ≫ S.structure_morphism_to_spec) (s.ideal s.length) S.mult
      (s.boundary s.length))
    (j : ℕ) (hj : j < S.boundary.length) (hbj : j < (s.boundary s.length).length)
    (h_gt_5 : tower_stage_condition S H s j)
    (hN : ∀ i, i ≤ t.length → AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (K : ∀ r : ℕ, (t.obj r).IdealSheafData)
    (h0 : K 0 = ((s.boundary s.length)[j]'hbj).comap t.isoZero.hom)
    (exists_square_parameter_configuration : ∀ r, r < t.length →
      K (r + 1) = transform_ideal_sheaf (t.map r) (t.center r) (K r) ∨
        K (r + 1) = (K r).comap (t.map r))
    (h_loc_19512 : ∀ r, r = t.length →
      order_at_least_locus (t.ideal r) S.mult ∩ ((K r).support : Set ↥(t.obj r)) = ∅)
    (h_loc_24000 : ∀ r, r < t.length → t.center r ≠ ⊤) :
    tower_stage_condition S H (s.append_reindexed_tower_maps t hinv) (j + 1) := by
  have hsub : ∀ r, r ≤ t.length →
      ((t.eventually_siegel_family_estimate r ((s.boundary s.length)[j]'hbj)).support : Set ↥(t.obj r)) ⊆
        ((K r).support : Set ↥(t.obj r)) := by
    intro r hr
    exact SchemeTowerOver.square_parameters_at_initial_stage t.toSchemeTowerOver hN
      ((s.boundary s.length)[j]'hbj) K h0 exists_square_parameter_configuration r hr
  have h_le_5203 : ∀ r, r ≤ t.length →
      order_at_least_locus (t.ideal r) S.mult ∩ ((K r).support : Set ↥(t.obj r)) = ∅ →
      order_at_least_locus (t.ideal r) S.mult ∩
        ((t.eventually_siegel_family_estimate r ((s.boundary s.length)[j]'hbj)).support : Set ↥(t.obj r)) = ∅ := by
    intro r hr hsep
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx1, hx2⟩
    have hmem : x ∈ order_at_least_locus (t.ideal r) S.mult ∩ ((K r).support : Set ↥(t.obj r)) :=
      ⟨hx1, hsub r hr hx2⟩
    rw [hsep] at hmem
    exact hmem
  have h_loc_10107 : (s.append_reindexed_tower_maps t hinv).length = s.length + t.length :=
    IdealSheafTowerWithProjections.append_length s t hinv
  have hsle : s.length ≤ (s.append_reindexed_tower_maps t hinv).length := by omega
  have hdesc : ∀ r, r < (s.append_reindexed_tower_maps t hinv).length →
      order_at_least_locus ((s.append_reindexed_tower_maps t hinv).ideal (r + 1)) S.mult ⊆
        ⇑((s.append_reindexed_tower_maps t hinv).map r) ⁻¹' order_at_least_locus ((s.append_reindexed_tower_maps t hinv).ideal r) S.mult :=
    fun r hr => ideal_tower_concatenation h_loc_6437 s t hinv r hr
  have h_le_3257 : ∀ r, r ≤ (s.append_reindexed_tower_maps t hinv).length →
      ((s.append_reindexed_tower_maps t hinv).boundary r).length = S.boundary.length + r :=
    fun r hr => IdealSheafTowerWithProjections.transform_boundary_length (s.append_reindexed_tower_maps t hinv) r hr
  have h_loc_8889 : (s.initial_scheme_tower t).obj s.length = s.obj s.length :=
    IdealSheafTowerWithProjections.extend_obj_of_le_length s t (le_refl s.length)
  have h_loc_11899 : (s.append_reindexed_tower_maps t hinv).ideal s.length = (s.ideal s.length).comap (eqToHom h_loc_8889) := by
    rw [IdealSheafTowerWithProjections.append_ideal_eq s t hinv s.length,
      IdealSheafTowerWithProjections.extend_ideal_of_le_length s t (le_refl s.length)]
  have h_loc_18012 : (s.append_reindexed_tower_maps t hinv).boundary s.length
      = (s.boundary s.length).map (fun D => D.comap (eqToHom h_loc_8889)) := by
    rw [IdealSheafTowerWithProjections.append_tower_boundary s t hinv s.length,
      IdealSheafTowerWithProjections.extend_boundary_of_le s t (le_refl s.length)]
  have h_loc_2082 : ∀ (i : ℕ) (hiS : i < (s.boundary s.length).length)
      (hiU : i < ((s.append_reindexed_tower_maps t hinv).boundary s.length).length),
      order_at_least_locus (s.ideal s.length) S.mult ∩
          (((s.boundary s.length)[i]'hiS).support : Set ↥(s.obj s.length)) = ∅ →
        order_at_least_locus ((s.append_reindexed_tower_maps t hinv).ideal s.length) S.mult ∩
          ((((s.append_reindexed_tower_maps t hinv).boundary s.length)[i]'hiU).support :
            Set ↥((s.append_reindexed_tower_maps t hinv).obj s.length)) = ∅ := by
    intro i hiS hiU hsep
    have h_lt_8 : i < ((s.boundary s.length).map
        (fun D => D.comap (eqToHom h_loc_8889))).length := by simpa using hiS
    have h_loc_5721 : ((s.append_reindexed_tower_maps t hinv).boundary s.length)[i]'hiU
        = ((s.boundary s.length)[i]'hiS).comap (eqToHom h_loc_8889) :=
      (get_elem_congr h_loc_18012 i hiU h_lt_8).trans
        (get_elem_map
          (fun D : (s.obj s.length).IdealSheafData => D.comap (eqToHom h_loc_8889))
          (s.boundary s.length) i hiS h_lt_8)
    exact order_locus_disjoint_congr h_loc_11899 h_loc_5721
      (order_locus_disjoint_transport hinv h_loc_8889 (s.ideal s.length)
        ((s.boundary s.length)[i]'hiS) S.mult hsep)
  have hmid : ∀ (h_lt_414 : j < ((s.append_reindexed_tower_maps t hinv).boundary (s.length + t.length)).length),
      order_at_least_locus ((s.append_reindexed_tower_maps t hinv).ideal (s.length + t.length)) S.mult ∩
        ((((s.append_reindexed_tower_maps t hinv).boundary (s.length + t.length))[j]'h_lt_414).support :
          Set ↥((s.append_reindexed_tower_maps t hinv).obj (s.length + t.length))) = ∅ := by
    intro h_lt_414
    rcases Nat.eq_zero_or_pos t.length with hz | hpos
    · have hI0 : t.ideal 0 = (s.ideal s.length).comap t.isoZero.hom := t.eq_zero_of_pderiv_closed
      have h_loc_15039 : order_at_least_locus (s.ideal s.length) S.mult ∩
          (((s.boundary s.length)[j]'hbj).support : Set ↥(s.obj s.length)) = ∅ := by
        refine order_inter_support_empty_of_comap hinv t.isoZero (s.ideal s.length)
          ((s.boundary s.length)[j]'hbj) S.mult ?_
        have h1 := h_le_5203 0 (Nat.zero_le _) (h_loc_19512 0 hz.symm)
        rw [SchemeTowerOver.transform_tower_zero] at h1
        exact order_locus_disjoint_congr hI0.symm rfl h1
      have h_lt_631 : j < ((s.append_reindexed_tower_maps t hinv).boundary s.length).length := by
        have h := h_le_3257 s.length hsle
        omega
      exact (s.append_reindexed_tower_maps t hinv).order_locus_separation hdesc hj hsle
        (h_loc_2082 j hbj h_lt_631 h_loc_15039) (s.length + t.length) (Nat.le_add_right _ _)
        (le_of_eq h_loc_10107.symm)
    · have h_loc_8714 : (s.initial_scheme_tower t).obj (s.length + t.length) = t.obj t.length :=
        IdealSheafTowerWithProjections.append_obj_last s t hpos
      have h_loc_11193 : (s.append_reindexed_tower_maps t hinv).ideal (s.length + t.length)
          = (t.ideal t.length).comap (eqToHom h_loc_8714) :=
        IdealSheafTowerWithProjections.concat_terminal_ideal s t hinv hpos
      have h_loc_18394 : (s.append_reindexed_tower_maps t hinv).boundary (s.length + t.length)
          = (t.boundary t.length).map (fun D => D.comap (eqToHom h_loc_8714)) :=
        IdealSheafTowerWithProjections.append_terminal_boundary s t hinv hpos
      have h_lt_1082 : j < (t.boundary t.length).length := by
        have h := IdealSheafTowerWithProjections.transform_boundary_length t t.length (le_refl t.length)
        omega
      have h_lt_944 : j < ((t.boundary t.length).map
          (fun D => D.comap (eqToHom h_loc_8714))).length := by simpa using h_lt_1082
      have h_loc_5866 : ((s.append_reindexed_tower_maps t hinv).boundary (s.length + t.length))[j]'h_lt_414
          = ((t.boundary t.length)[j]'h_lt_1082).comap (eqToHom h_loc_8714) :=
        (get_elem_congr h_loc_18394 j h_lt_414 h_lt_944).trans
          (get_elem_map
            (fun D : (t.obj t.length).IdealSheafData => D.comap (eqToHom h_loc_8714))
            (t.boundary t.length) j h_lt_1082 h_lt_944)
      have h_subset_130 : (t.boundary t.length)[j]'h_lt_1082
          = t.eventually_siegel_family_estimate t.length ((s.boundary s.length)[j]'hbj) :=
        tower_boundary_get_elem t t.length (le_refl t.length) j hbj h_lt_1082
      refine order_locus_disjoint_congr h_loc_11193 h_loc_5866 ?_
      refine order_locus_disjoint_transport hinv h_loc_8714 (t.ideal t.length)
        ((t.boundary t.length)[j]'h_lt_1082) S.mult ?_
      exact order_locus_disjoint_congr rfl h_subset_130
        (h_le_5203 t.length (le_refl t.length) (h_loc_19512 t.length rfl))
  have htop : ∀ (h_lt_414 : j < ((s.append_reindexed_tower_maps t hinv).boundary ((s.append_reindexed_tower_maps t hinv).length)).length),
      order_at_least_locus ((s.append_reindexed_tower_maps t hinv).ideal ((s.append_reindexed_tower_maps t hinv).length)) S.mult ∩
        ((((s.append_reindexed_tower_maps t hinv).boundary ((s.append_reindexed_tower_maps t hinv).length))[j]'h_lt_414).support :
          Set ↥((s.append_reindexed_tower_maps t hinv).obj ((s.append_reindexed_tower_maps t hinv).length))) = ∅ := by
    intro h_lt_414
    have h_lt_492 : j < ((s.append_reindexed_tower_maps t hinv).boundary (s.length + t.length)).length := by
      have h := h_le_3257 (s.length + t.length) (le_of_eq h_loc_10107.symm)
      omega
    exact (s.append_reindexed_tower_maps t hinv).order_locus_separation hdesc hj (le_of_eq h_loc_10107.symm)
      (hmid h_lt_492) ((s.append_reindexed_tower_maps t hinv).length) (le_of_eq h_loc_10107.symm) (le_refl _)
  refine ⟨?_, ?_, initial_transform_over_field S (s.append_reindexed_tower_maps t hinv) H hH⟩
  · intro i hi hii
    simp only [List.get_eq_getElem]
    rcases Nat.lt_or_ge i j with hij | hij
    · have h_lt_860 : i < S.boundary.length := lt_trans hij hj
      have h_lt_851 : i < ((s.append_reindexed_tower_maps t hinv).boundary s.length).length := by
        have h := h_le_3257 s.length hsle
        omega
      have hiS : i < (s.boundary s.length).length := by
        have h := IdealSheafTowerWithProjections.transform_boundary_length s s.length (le_refl s.length)
        omega
      have hbase : order_at_least_locus (s.ideal s.length) S.mult ∩
          (((s.boundary s.length)[i]'hiS).support : Set ↥(s.obj s.length)) = ∅ := by
        have h := h_gt_5.1 i hij hiS
        simp only [List.get_eq_getElem] at h
        exact h
      exact (s.append_reindexed_tower_maps t hinv).order_locus_separation hdesc h_lt_860 hsle
        (h_loc_2082 i hiS h_lt_851 hbase) ((s.append_reindexed_tower_maps t hinv).length) hsle (le_refl _)
    · have h_loc_1660 : i = j := by omega
      subst h_loc_1660
      exact htop hii
  · intro r hr
    rw [IdealSheafTowerWithProjections.append_underlying_tower]
    rcases lt_trichotomy r s.length with h | h | h
    · rw [IdealSheafTowerWithProjections.append_center_of_lt_length s t h]
      exact comap_eq_to_hom_ne_top _ _ (h_gt_5.2.1 r h)
    · subst h
      rw [IdealSheafTowerWithProjections.append_center_at_length_2 s t]
      have hpos : 0 < t.length := by omega
      exact comap_eq_to_hom_ne_top _ _
        (comap_iso_inv_ne_top t.isoZero (t.center 0) (h_loc_24000 0 hpos))
    · rw [IdealSheafTowerWithProjections.concat_center_of_length_lt s t h]
      have hlt : r - s.length < t.length := by omega
      exact comap_eq_to_hom_ne_top _ _ (h_loc_24000 (r - s.length) hlt)

theorem boundary_base_change_sequence (h_loc_6437 : ProperCenterCondition.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → scheme_parameter_type.{u})
    (B : scheme_parameter_type.{u}) (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (T : SchemeOverField.{u}) (h_le_7061 : P T.dim) (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞)) (h_loc_13833 : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData) (hH : ideal_sheaves_over_field S.structure_morphism_to_spec [H])
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (j : ℕ) (hj : j < S.boundary.length) (h_gt_5 : tower_stage_condition S H s j) :
    tower_stage_condition S H
      (SchemeGeometry_1.extend_tower_with_ideals hinv T (SchemeConstructions_1.specialization_by_dimension A T) S s [] 0 j) (j + 1) := by
  classical
  have hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec) :=
    projection_locally_of_finite_type h_loc_6437 S hV s s.length (le_refl s.length)
  have hm : 1 ≤ S.mult := hV.one_le_mult
  have hbj : j < (s.boundary s.length).length := by
    have h := IdealSheafTowerWithProjections.transform_boundary_length s s.length (le_refl s.length)
    omega
  have h_loc_4507 : ideal_sheaves_over_field (s.proj s.length ≫ S.structure_morphism_to_spec) (s.boundary s.length) := by
    have h := (h_loc_6437.specialization_stage_condition S hV s.boundary_tower_of_maximal s.length (le_refl s.length)).scheme_compatibility
    simp at h
    with_unfolding_all exact h
  have h_loc_18869 : ideal_sheaves_over_field (s.proj s.length ≫ S.structure_morphism_to_spec)
      (([] : List ((s.obj s.length)).IdealSheafData) ++ (s.boundary s.length).drop 0) := by
    simpa using h_loc_4507
  have hVc : (SchemeAlgebra.tower_terminal_scheme S s hft [] 0).theta_value_entry_nonvanishing :=
    tower_boundary_extension h_loc_6437 S hV s hft [] 0 h_loc_18869
  have h_le_7850 : (SchemeAlgebra.tower_terminal_scheme S s hft [] 0).dim ≤ T.dim := by
    have h1 := h_loc_6437.specialization_stage_spec S hV s.boundary_tower_of_maximal s.length (le_refl s.length)
    have h2 : (SchemeAlgebra.tower_terminal_scheme S s hft [] 0).dim ≤ S.dim := by
      with_unfolding_all exact h1
    exact le_trans h2 h_loc_13833
  have h_loc_13446 : P (SchemeAlgebra.tower_terminal_scheme S s hft [] 0).dim := hmono _ _ h_le_7850 h_le_7061
  have h_mem_1787 := SchemeConstructions.normalized_scheme_center h_loc_6437 S hV hm hO s hft [] 0 hVc
  have h_le_1179 := SchemeConstructions.boundary_sequence_finite_type_criterion h_loc_6437 S hV hm hO s hft [] 0 hVc
  have h_loc_6462 : (SchemeAlgebra.tower_terminal_scheme S s hft [] 0).boundary = s.boundary s.length := by
    rw [SchemeAlgebra.terminal_boundary_bound]
    simp
  have h_lt_1063 : j < (SchemeAlgebra.tower_terminal_scheme S s hft [] 0).boundary.length := by
    rw [h_loc_6462]
    exact hbj
  have h_loc_8782 : j < (([] : List ((s.obj s.length)).IdealSheafData)
      ++ (s.boundary s.length).drop 0).length := by simpa using hbj
  have h_mem_489 : ∀ D ∈ (s.boundary s.length).take 0,
      order_at_least_locus (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅ := by
    intro D hD
    simp at hD
  obtain ⟨uniform_intermediate_valuation_condition_1, h_loc_5494, hcos⟩ := SchemeConstructions.specialization_by_dimension_induction h_loc_6437 hinv T P A B j (hspec j)
    (SchemeConstructions_1.specialization_by_dimension A T) (fun _ _ _ => rfl) S hV hm hO s [] 0 hft h_le_7850 h_loc_13446 hVc
    h_loc_8782 h_mem_489
  obtain ⟨Isr_100, bv, _, finite_group_eq, _, submodule_geometry_eq, submodule_geometry, h_le_2747, _⟩ :=
    (hspec j).shape (SchemeAlgebra.tower_terminal_scheme S s hft [] 0) hVc h_loc_13446 h_mem_1787 h_le_1179 h_lt_1063
  have h_loc_13102 : ((SchemeAlgebra.tower_terminal_scheme S s hft [] 0).boundary.get ⟨j, h_lt_1063⟩)
      = (s.boundary s.length)[j]'hbj := by
    simp only [List.get_eq_getElem]
    exact get_elem_congr h_loc_6462 j h_lt_1063 hbj
  rw [h_loc_5494]
  refine marked_tower_concatenation h_loc_6437 hinv S H hH s _ j hj hbj h_gt_5 ?_ Isr_100 ?_ ?_ ?_ ?_
  · intro i hi
    exact terminal_boundary_extension_1 h_loc_6437 S hV s hft [] 0 hVc
      (A j (SchemeAlgebra.tower_terminal_scheme S s hft [] 0)) i hi
  · rw [finite_group_eq, h_loc_13102]
    with_unfolding_all rfl
  · intro r hr
    by_cases hb : bv = true ∧ r = 0
    · obtain ⟨hb1, hb2⟩ := hb
      subst hb2
      exact Or.inr (submodule_geometry_eq hb1).2.2
    · exact Or.inl (submodule_geometry r hr hb)
  · intro r h_loc_5812
    have hrr' : r = (A j (SchemeAlgebra.tower_terminal_scheme S s hft [] 0)).length := h_loc_5812
    subst hrr'
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx1, hx2⟩
    have hc := hcos ((A j (SchemeAlgebra.tower_terminal_scheme S s hft [] 0)).length) (le_refl _)
    have h_loc_3325 : x ∈ order_at_least_locus
        ((SchemeTowerOver.to_scheme_tower (A j (SchemeAlgebra.tower_terminal_scheme S s hft [] 0)).toBlowupSequence_1).ideal_transform_tower
          (s.ideal s.length) S.mult ((A j (SchemeAlgebra.tower_terminal_scheme S s hft [] 0)).length))
        S.mult := hx1
    rw [hc] at h_loc_3325
    have hmem : x ∈ order_at_least_locus
        (IdealBoundarySequence.boundary_product_ideal (A j (SchemeAlgebra.tower_terminal_scheme S s hft [] 0)))
        (SchemeAlgebra.tower_terminal_scheme S s hft [] 0).mult ∩
        (((Isr_100 ((A j (SchemeAlgebra.tower_terminal_scheme S s hft [] 0)).length)).support) :
          Set ↥((A j (SchemeAlgebra.tower_terminal_scheme S s hft [] 0)).extend_by_product
            ((A j (SchemeAlgebra.tower_terminal_scheme S s hft [] 0)).length))) := ⟨h_loc_3325, hx2⟩
    rw [h_le_2747] at hmem
    exact hmem
  · intro r hr htop
    exact ((hspec j).center_nonempty (SchemeAlgebra.tower_terminal_scheme S s hft [] 0) hVc h_loc_13446 h_mem_1787 h_le_1179
      h_lt_1063 r hr).ne_empty
      ((AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty _).1 htop)

abbrev transformed_ideal_tower_1 (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) (hinv : IdealSheafLocusInvariance.{u})
    (A : ℕ → scheme_parameter_type.{u}) (j : ℕ) :
    IdealSheafTowerWithProjections (SchemeAlgebra.scheme_transform T wed_100).structure_morphism_to_spec
      (SchemeAlgebra.scheme_transform T wed_100).ideal (SchemeAlgebra.scheme_transform T wed_100).mult
      (SchemeAlgebra.scheme_transform T wed_100).boundary :=
  SchemeGeometry_1.iterated_ideal_tower hinv T (SchemeConstructions_1.specialization_by_dimension A T)
    (SchemeAlgebra.scheme_transform T wed_100) j

abbrev transformed_ideal_sheaf_tower (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) (hinv : IdealSheafLocusInvariance.{u})
    (A : ℕ → scheme_parameter_type.{u}) :
    IdealSheafTowerWithProjections (SchemeAlgebra.scheme_transform T wed_100).structure_morphism_to_spec
      (SchemeAlgebra.scheme_transform T wed_100).ideal (SchemeAlgebra.scheme_transform T wed_100).mult
      (SchemeAlgebra.scheme_transform T wed_100).boundary :=
  transformed_ideal_tower_1 T wed_100 hinv A (SchemeAlgebra.scheme_transform T wed_100).boundary.length

abbrev finite_type_blowup_projection (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) (hinv : IdealSheafLocusInvariance.{u})
    (A : ℕ → scheme_parameter_type.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((transformed_ideal_sheaf_tower T wed_100 hinv A).proj (transformed_ideal_sheaf_tower T wed_100 hinv A).length ≫
        (SchemeAlgebra.scheme_transform T wed_100).structure_morphism_to_spec)) : SchemeOverField.{u} :=
  SchemeAlgebra.tower_terminal_scheme (SchemeAlgebra.scheme_transform T wed_100) (transformed_ideal_sheaf_tower T wed_100 hinv A) hft
    [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T wed_100 hinv A) (SchemeAlgebra.normalized_gap_ideal T wed_100)]
    (SchemeAlgebra.scheme_transform T wed_100).boundary.length

theorem induction_of_splitting_height (h_loc_6437 : ProperCenterCondition.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → scheme_parameter_type.{u})
    (B : scheme_parameter_type.{u}) (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (T : SchemeOverField.{u}) (h : SchemeConstructions_1.CubicSplittingHeightData P T)
    (j : ℕ) (hj : j ≤ (SchemeAlgebra.scheme_transform T h.valid).boundary.length) :
    tower_stage_condition (SchemeAlgebra.scheme_transform T h.valid)
      (SchemeAlgebra.normalized_gap_ideal T h.valid) (transformed_ideal_tower_1 T h.valid hinv A j) j := by
  revert hj
  induction j with
  | zero =>
      intro _
      have h0 : transformed_ideal_tower_1 T h.valid hinv A 0
          = ideal_sheaf_tower (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec
              (SchemeAlgebra.scheme_transform T h.valid).ideal
              (SchemeAlgebra.scheme_transform T h.valid).mult
              (SchemeAlgebra.scheme_transform T h.valid).boundary :=
        SchemeAlgebra.specialization_induction_step hinv T (SchemeConstructions_1.specialization_by_dimension A T)
          (SchemeAlgebra.scheme_transform T h.valid)
      refine And.intro ?_ (And.intro ?_ ?_)
      · intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · rw [h0]
        intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · exact initial_transform_over_field (SchemeAlgebra.scheme_transform T h.valid)
          (transformed_ideal_tower_1 T h.valid hinv A 0) (SchemeAlgebra.normalized_gap_ideal T h.valid)
          (normalized_affine_cover_reduction h_loc_6437 P T h)
  | succ n ih =>
      intro hj
      have hn : n < (SchemeAlgebra.scheme_transform T h.valid).boundary.length := hj
      have h_gt_5 := ih (Nat.le_of_succ_le hj)
      have hsucc : transformed_ideal_tower_1 T h.valid hinv A (n + 1)
          = SchemeGeometry_1.extend_tower_with_ideals hinv T (SchemeConstructions_1.specialization_by_dimension A T)
              (SchemeAlgebra.scheme_transform T h.valid) (transformed_ideal_tower_1 T h.valid hinv A n) [] 0 n :=
        SchemeAlgebra.boundary_specialization_induction_step hinv T (SchemeConstructions_1.specialization_by_dimension A T)
          (SchemeAlgebra.scheme_transform T h.valid) n
      rw [hsucc]
      exact boundary_base_change_sequence h_loc_6437 hinv P hmono A B hspec T h.dimension_condition
        (SchemeAlgebra.scheme_transform T h.valid) (gap_ideal_center_admissibility h_loc_6437 P T h)
        (transform_order_le_mult h_loc_6437 P T h) (h_loc_6437.transform_dim_le T h.valid)
        (SchemeAlgebra.normalized_gap_ideal T h.valid) (normalized_affine_cover_reduction h_loc_6437 P T h)
        (transformed_ideal_tower_1 T h.valid hinv A n) n hn h_gt_5

private theorem forall_mem_take {α : Type*} (Q : α → Prop) :
    ∀ (L : List α) (n : ℕ),
      (∀ i : ℕ, i < n → ∀ hi : i < L.length, Q (L.get ⟨i, hi⟩)) → ∀ a ∈ L.take n, Q a := by
  intro L
  induction L with
  | nil =>
      intro n _ a ha
      simp at ha
  | cons b L ih =>
      intro n hQ a ha
      cases n with
      | zero => simp at ha
      | succ m =>
          have ha' : a ∈ b :: L.take m := ha
          rcases List.mem_cons.mp ha' with rfl | ha''
          · exact hQ 0 (Nat.succ_pos m) (by simp)
          · exact ih m
              (fun i has_fderiv_at_im_of_has_deriv_at hi => hQ (i + 1) (Nat.succ_lt_succ has_fderiv_at_im_of_has_deriv_at) (Nat.succ_lt_succ hi)) a ha''

theorem splitting_height_specialization (h_loc_6437 : ProperCenterCondition.{u}) (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → scheme_parameter_type.{u})
    (B : scheme_parameter_type.{u}) (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (T : SchemeOverField.{u}) (h : SchemeConstructions_1.CubicSplittingHeightData P T) :
    ∃ hft : AlgebraicGeometry.LocallyOfFiniteType
        ((transformed_ideal_sheaf_tower T h.valid hinv A).proj (transformed_ideal_sheaf_tower T h.valid hinv A).length ≫
          (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec),
      ∃ _hV : (finite_type_blowup_projection T h.valid hinv A hft).theta_value_entry_nonvanishing,
        P (finite_type_blowup_projection T h.valid hinv A hft).dim ∧
        ∃ uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.to_scheme_tower
            (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1).SchemeTowerIdealConditions
            ((transformed_ideal_sheaf_tower T h.valid hinv A).proj (transformed_ideal_sheaf_tower T h.valid hinv A).length ≫
              (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec)
            ((transformed_ideal_sheaf_tower T h.valid hinv A).ideal (transformed_ideal_sheaf_tower T h.valid hinv A).length)
            (SchemeAlgebra.scheme_transform T h.valid).mult
            ((transformed_ideal_sheaf_tower T h.valid hinv A).boundary
              (transformed_ideal_sheaf_tower T h.valid hinv A).length),
          SchemeAlgebra.transformed_ideal_tower T h.valid hinv (SchemeConstructions_1.specialization_by_dimension A T) =
              (transformed_ideal_sheaf_tower T h.valid hinv A).append_reindexed_tower_maps
                (terminal_tower_data (SchemeAlgebra.scheme_transform T h.valid)
                  (transformed_ideal_sheaf_tower T h.valid hinv A)
                  hft
                  [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
                    (SchemeAlgebra.normalized_gap_ideal T h.valid)]
                  (SchemeAlgebra.scheme_transform T h.valid).boundary.length
                  (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) uniform_intermediate_valuation_condition_1) hinv ∧
            ∀ i ≤ (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1.length,
              order_at_least_locus
                  ((SchemeTowerOver.to_scheme_tower
                      (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1).ideal_transform_tower
                    ((transformed_ideal_sheaf_tower T h.valid hinv A).ideal
                      (transformed_ideal_sheaf_tower T h.valid hinv A).length)
                    (SchemeAlgebra.scheme_transform T h.valid).mult i)
                  (SchemeAlgebra.scheme_transform T h.valid).mult =
                order_at_least_locus ((A 0 (finite_type_blowup_projection T h.valid hinv A hft)).ideal i)
                  (multiplicity_bound (SchemeAlgebra.scheme_transform T h.valid).mult) := by
  have hV : (SchemeAlgebra.scheme_transform T h.valid).theta_value_entry_nonvanishing := gap_ideal_center_admissibility h_loc_6437 P T h
  have hO : ∀ x : ↥(SchemeAlgebra.scheme_transform T h.valid).scheme,
      ideal_order_at (SchemeAlgebra.scheme_transform T h.valid).ideal x ≤
        ((SchemeAlgebra.scheme_transform T h.valid).mult : ℕ∞) :=
    transform_order_le_mult h_loc_6437 P T h
  have hft : AlgebraicGeometry.LocallyOfFiniteType
      ((transformed_ideal_sheaf_tower T h.valid hinv A).proj (transformed_ideal_sheaf_tower T h.valid hinv A).length ≫
        (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec) :=
    projection_locally_of_finite_type h_loc_6437 (SchemeAlgebra.scheme_transform T h.valid) hV
      (transformed_ideal_sheaf_tower T h.valid hinv A) (transformed_ideal_sheaf_tower T h.valid hinv A).length (le_refl _)
  have hadm := gap_basis_membership h_loc_6437 P T h
  have house_zero_2 := initial_transform_over_field (SchemeAlgebra.scheme_transform T h.valid)
    (transformed_ideal_sheaf_tower T h.valid hinv A) (SchemeAlgebra.normalized_gap_ideal T h.valid)
    (normalized_affine_cover_reduction h_loc_6437 P T h)
  have h_loc_23664 := proper_center_of_order_condition h_loc_6437 (SchemeAlgebra.scheme_transform T h.valid)
    hV hO (SchemeAlgebra.normalized_gap_ideal T h.valid) hadm (transformed_ideal_sheaf_tower T h.valid hinv A) house_zero_2
    (transformed_ideal_sheaf_tower T h.valid hinv A).length (le_refl _)
  have h_loc_352 : ideal_sheaves_over_field
      ((transformed_ideal_sheaf_tower T h.valid hinv A).proj (transformed_ideal_sheaf_tower T h.valid hinv A).length ≫
        (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec)
      ([SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
          (SchemeAlgebra.normalized_gap_ideal T h.valid)] ++
        ((transformed_ideal_sheaf_tower T h.valid hinv A).boundary
          (transformed_ideal_sheaf_tower T h.valid hinv A).length).drop
            (SchemeAlgebra.scheme_transform T h.valid).boundary.length) := by
    exact h_loc_23664
  have hVc : (finite_type_blowup_projection T h.valid hinv A hft).theta_value_entry_nonvanishing :=
    tower_boundary_extension h_loc_6437 (SchemeAlgebra.scheme_transform T h.valid) hV
      (transformed_ideal_sheaf_tower T h.valid hinv A) hft
      [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)]
      (SchemeAlgebra.scheme_transform T h.valid).boundary.length h_loc_352
  have hdim : (finite_type_blowup_projection T h.valid hinv A hft).dim ≤ T.dim := by
    have h1 := h_loc_6437.specialization_stage_spec (SchemeAlgebra.scheme_transform T h.valid) hV
      (transformed_ideal_sheaf_tower T h.valid hinv A).boundary_tower_of_maximal (transformed_ideal_sheaf_tower T h.valid hinv A).length
      (le_refl _)
    have h2 := h_loc_6437.transform_dim_le T h.valid
    have h3 : (finite_type_blowup_projection T h.valid hinv A hft).dim ≤
        (SchemeAlgebra.scheme_transform T h.valid).dim := by
      with_unfolding_all exact h1
    exact le_trans h3 h2
  have hP : P (finite_type_blowup_projection T h.valid hinv A hft).dim := hmono _ _ hdim h.dimension_condition
  have hj : 0 < ([SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)] ++
      ((transformed_ideal_sheaf_tower T h.valid hinv A).boundary
        (transformed_ideal_sheaf_tower T h.valid hinv A).length).drop
          (SchemeAlgebra.scheme_transform T h.valid).boundary.length).length := by
    rw [List.singleton_append, List.length_cons]
    omega
  have h_gt_5 := induction_of_splitting_height h_loc_6437 hinv P hmono A B hspec T h
    (SchemeAlgebra.scheme_transform T h.valid).boundary.length (le_refl _)
  have htop : tower_stage_condition_1 (SchemeAlgebra.scheme_transform T h.valid) (transformed_ideal_sheaf_tower T h.valid hinv A)
      (SchemeAlgebra.scheme_transform T h.valid).boundary.length := And.left h_gt_5
  have hsep : ∀ D ∈ ((transformed_ideal_sheaf_tower T h.valid hinv A).boundary
        (transformed_ideal_sheaf_tower T h.valid hinv A).length).take
          (SchemeAlgebra.scheme_transform T h.valid).boundary.length,
      order_at_least_locus ((transformed_ideal_sheaf_tower T h.valid hinv A).ideal
            (transformed_ideal_sheaf_tower T h.valid hinv A).length)
          (SchemeAlgebra.scheme_transform T h.valid).mult ∩
        ((D.support : Set ↥((transformed_ideal_sheaf_tower T h.valid hinv A).obj
          (transformed_ideal_sheaf_tower T h.valid hinv A).length))) = ∅ :=
    forall_mem_take _ _ _ htop
  obtain ⟨uniform_intermediate_valuation_condition_1, heq, hcos⟩ := SchemeConstructions.specialization_by_dimension_induction h_loc_6437 hinv T P A B 0 (hspec 0)
    (SchemeConstructions_1.specialization_by_dimension A T) (fun _ _ _ => rfl)
    (SchemeAlgebra.scheme_transform T h.valid) hV hV.one_le_mult hO
    (transformed_ideal_sheaf_tower T h.valid hinv A)
    [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
      (SchemeAlgebra.normalized_gap_ideal T h.valid)]
    (SchemeAlgebra.scheme_transform T h.valid).boundary.length hft hdim hP hVc hj hsep
  have hcover : SchemeAlgebra.transformed_ideal_tower T h.valid hinv (SchemeConstructions_1.specialization_by_dimension A T) =
      SchemeGeometry_1.extend_tower_with_ideals hinv T (SchemeConstructions_1.specialization_by_dimension A T)
        (SchemeAlgebra.scheme_transform T h.valid) (transformed_ideal_sheaf_tower T h.valid hinv A)
        [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
          (SchemeAlgebra.normalized_gap_ideal T h.valid)]
        (SchemeAlgebra.scheme_transform T h.valid).boundary.length 0 :=
    SchemeAlgebra.invariant_tower_eq_extension hinv T (SchemeConstructions_1.specialization_by_dimension A T)
      (SchemeAlgebra.scheme_transform T h.valid) (SchemeAlgebra.normalized_gap_ideal T h.valid)
  refine ⟨hft, hVc, hP, uniform_intermediate_valuation_condition_1, ?_, hcos⟩
  rw [hcover]
  exact heq

end BlowupSequence_2

end SchemeGeometry_7

end
