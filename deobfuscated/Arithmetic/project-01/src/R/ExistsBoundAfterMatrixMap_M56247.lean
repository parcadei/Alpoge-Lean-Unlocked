import Mathlib
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.StableUnderBaseChangedEndomorphism_M91027
import R.BoundaryOpennessCriterion_M48496
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.BoundaryIdealsEq_M76172
import R.NoetherianSchemeCondition_M87560
import R.CubicSplittingHeightTransfer_M17238
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem take_cons_eq_implies_head_tail_eq {α : Type*} (j : ℕ) (a b : α) (t₁ t₂ : List α)
    (h : List.take (j + 1) (a :: t₁) = List.take (j + 1) (b :: t₂)) :
    a = b ∧ List.take j t₁ = List.take j t₂ :=
  Eq.mp (List.cons.injEq a (List.take j t₁) b (List.take j t₂)) h

private theorem get_eq_of_list_eq {α : Type*} :
    ∀ (j : ℕ) (l₁ l₂ : List α), List.take (j + 1) l₁ = List.take (j + 1) l₂ →
      ∀ (h₁ : j < l₁.length) (h₂ : j < l₂.length), l₁.get ⟨j, h₁⟩ = l₂.get ⟨j, h₂⟩ := by
  intro j
  induction j with
  | zero =>
    intro l₁ l₂ h_loc_24431 h₁ h₂
    cases l₁ with
    | nil => exact absurd h₁ (Nat.not_lt_zero 0)
    | cons a t₁ =>
      cases l₂ with
      | nil => exact absurd h₂ (Nat.not_lt_zero 0)
      | cons b t₂ => exact (take_cons_eq_implies_head_tail_eq 0 a b t₁ t₂ h_loc_24431).1
  | succ j ih =>
    intro l₁ l₂ h_loc_24431 h₁ h₂
    cases l₁ with
    | nil => exact absurd h₁ (Nat.not_lt_zero (j + 1))
    | cons a t₁ =>
      cases l₂ with
      | nil => exact absurd h₂ (Nat.not_lt_zero (j + 1))
      | cons b t₂ =>
        exact ih t₁ t₂ (take_cons_eq_implies_head_tail_eq (j + 1) a b t₁ t₂ h_loc_24431).2
          (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

theorem get_eq_of_take_eq {α : Type*} (l₁ l₂ : List α) (j : ℕ)
    (h_loc_24431 : List.take (j + 1) l₁ = List.take (j + 1) l₂)
    (h₁ : j < l₁.length) (h₂ : j < l₂.length) :
    l₁.get ⟨j, h₁⟩ = l₂.get ⟨j, h₂⟩ :=
  get_eq_of_list_eq j l₁ l₂ h_loc_24431 h₁ h₂

private theorem transform_map_comap_transform {X Y : Scheme.{u}} (f : Y ⟶ X)
    (l : List X.IdealSheafData) :
    SchemeOverField.transform_ideal_sheaves (l.map fun D => D.comap f) =
      SchemeOverField.transform_ideal_sheaves ((SchemeOverField.transform_ideal_sheaves l).map fun D => D.comap f) := by
  unfold SchemeOverField.transform_ideal_sheaves
  induction l with
  | nil => simp
  | cons D l ih =>
    by_cases hD : D = ⊤
    · subst hD
      simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_top, ih]
    · simp [List.filter_cons, hD, ih]

theorem SchemeOverField.boundary_list_relation.exi_108 {X Y : Scheme.{u}} (f : Y ⟶ X)
    {E E' : List X.IdealSheafData} (h : SchemeOverField.boundary_list_relation E E') :
    SchemeOverField.boundary_list_relation (E.map fun D => D.comap f) (E'.map fun D => D.comap f) := by
  rw [SchemeOverField.boundary_relation_iff_transform_eq] at h ⊢
  rw [transform_map_comap_transform f E, transform_map_comap_transform f E', h]

private theorem transform_cons_congr {X : Scheme.{u}} {a : X.IdealSheafData}
    {s t : List X.IdealSheafData}
    (h : SchemeOverField.transform_ideal_sheaves s = SchemeOverField.transform_ideal_sheaves t) :
    SchemeOverField.transform_ideal_sheaves (a :: s) = SchemeOverField.transform_ideal_sheaves (a :: t) := by
  simp only [SchemeOverField.transform_ideal_sheaves] at h
  simp only [SchemeOverField.transform_ideal_sheaves]
  rw [List.filter_cons, List.filter_cons, h]

private theorem transform_eq_of_related {X : Scheme.{u}} {a : X.IdealSheafData}
    {s t : List X.IdealSheafData}
    (h : SchemeOverField.transform_ideal_sheaves (a :: s) = SchemeOverField.transform_ideal_sheaves (a :: t)) :
    SchemeOverField.transform_ideal_sheaves s = SchemeOverField.transform_ideal_sheaves t := by
  simp only [SchemeOverField.transform_ideal_sheaves] at h
  simp only [SchemeOverField.transform_ideal_sheaves]
  rw [List.filter_cons, List.filter_cons] at h
  split_ifs at h with hp
  · simpa using h
  · exact h

private theorem transform_erase_congr {X : Scheme.{u}} (j : ℕ) :
    ∀ E E' : List X.IdealSheafData,
      SchemeOverField.transform_ideal_sheaves E = SchemeOverField.transform_ideal_sheaves E' →
      List.take (j + 1) E = List.take (j + 1) E' →
      SchemeOverField.transform_ideal_sheaves (E.eraseIdx j) = SchemeOverField.transform_ideal_sheaves (E'.eraseIdx j) := by
  induction j with
  | zero =>
    intro E E' h h_loc_24431
    cases E with
    | nil =>
      cases E' with
      | nil => rfl
      | cons b t => simp at h_loc_24431
    | cons a s =>
      cases E' with
      | nil => simp at h_loc_24431
      | cons b t =>
        rw [List.take_succ_cons, List.take_succ_cons, List.cons.injEq] at h_loc_24431
        obtain ⟨hab, -⟩ := h_loc_24431
        subst hab
        exact transform_eq_of_related h
  | succ j ih =>
    intro E E' h h_loc_24431
    cases E with
    | nil =>
      cases E' with
      | nil => rfl
      | cons b t => simp at h_loc_24431
    | cons a s =>
      cases E' with
      | nil => simp at h_loc_24431
      | cons b t =>
        rw [List.take_succ_cons, List.take_succ_cons, List.cons.injEq] at h_loc_24431
        obtain ⟨hab, core_of_structural_hypotheses⟩ := h_loc_24431
        subst hab
        exact transform_cons_congr (ih s t (transform_eq_of_related h) core_of_structural_hypotheses)

theorem SchemeOverField.boundary_list_relation.boundary_relation_erase {X : Scheme.{u}} {E E' : List X.IdealSheafData}
    (h : SchemeOverField.boundary_list_relation E E') (j : ℕ)
    (h_loc_24431 : List.take (j + 1) E = List.take (j + 1) E') :
    SchemeOverField.boundary_list_relation (E.eraseIdx j) (E'.eraseIdx j) :=
  (SchemeOverField.boundary_relation_iff_transform_eq _ _).2
    (transform_erase_congr j E E' ((SchemeOverField.boundary_relation_iff_transform_eq _ _).1 h) h_loc_24431)

theorem pullback_fst_surjective {X Y S S' : Scheme.{u}} (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X)
    (ψ : S' ⟶ S) [AlgebraicGeometry.Surjective φ] (hpb : IsPullback σ' ψ φ σ) :
    AlgebraicGeometry.Surjective ψ := by
  have hφ : AlgebraicGeometry.Surjective φ := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb hφ

namespace SchemeGeometry

private theorem ker_le_of_comap_eq {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) :
    Scheme.Hom.ker D.subschemeι ≤ Scheme.Hom.ker (D'.subschemeι ≫ h) := by
  subst hD
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, AlgebraicGeometry.Scheme.Hom.ker_comp,
    AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι]
  exact AlgebraicGeometry.Scheme.IdealSheafData.le_map_comap D h

private theorem exists_subscheme_map_compatible {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) :
    ∃ g : D'.subscheme ⟶ D.subscheme,
      g ≫ D.subschemeι = D'.subschemeι ≫ h ∧
        ∀ I₀ : X.IdealSheafData,
          (I₀.comap D.subschemeι).comap g = (I₀.comap h).comap D'.subschemeι := by
  have hsq : AlgebraicGeometry.IsClosedImmersion.lift D.subschemeι (D'.subschemeι ≫ h)
      (ker_le_of_comap_eq h D D' hD) ≫ D.subschemeι = D'.subschemeι ≫ h :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac ..
  refine ⟨AlgebraicGeometry.IsClosedImmersion.lift D.subschemeι (D'.subschemeι ≫ h)
      (ker_le_of_comap_eq h D D' hD), hsq, fun I₀ => ?_⟩
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hsq,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]

def eventual_measure_preserving_hom {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData) (D' : Y.IdealSheafData)
    (hD : D' = D.comap h) : D'.subscheme ⟶ D.subscheme :=
  (exists_subscheme_map_compatible h D D' hD).choose

theorem subscheme_map_comp {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) :
    eventual_measure_preserving_hom h D D' hD ≫ D.subschemeι = D'.subschemeι ≫ h :=
  (exists_subscheme_map_compatible h D D' hD).choose_spec.1

theorem subscheme_comap_naturality {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) (I₀ : X.IdealSheafData) :
    (I₀.comap D.subschemeι).comap (eventual_measure_preserving_hom h D D' hD) = (I₀.comap h).comap D'.subschemeι :=
  (exists_subscheme_map_compatible h D D' hD).choose_spec.2 I₀

private theorem map_comap_subscheme_comm {X Y : Scheme.{u}} (h : Y ⟶ X)
    (D : X.IdealSheafData) (D' : Y.IdealSheafData) (hD : D' = D.comap h)
    (M : List X.IdealSheafData) :
    ((M.map fun I => I.comap h).map fun I => I.comap D'.subschemeι)
      = (M.map fun I => I.comap D.subschemeι).map fun I => I.comap (eventual_measure_preserving_hom h D D' hD) := by
  induction M with
  | nil => rfl
  | cons I t ih =>
    simp only [List.map_cons]
    rw [subscheme_comap_naturality h D D' hD I, ih]

theorem boundary_relation_comap {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) (M : List X.IdealSheafData)
    (M' : List Y.IdealSheafData)
    (hM : SchemeOverField.boundary_list_relation M' (M.map fun I => I.comap h)) :
    SchemeOverField.boundary_list_relation (M'.map fun I => I.comap D'.subschemeι)
      ((M.map fun I => I.comap D.subschemeι).map fun I => I.comap (eventual_measure_preserving_hom h D D' hD)) := by
  rw [← map_comap_subscheme_comm h D D' hD M]
  exact hM.exi_108 D'.subschemeι

def modify_ideal_along_divisor {X : Scheme.{u}} (I : X.IdealSheafData) (m : ℕ) (D : X.IdealSheafData) :
    X.IdealSheafData :=
  @dite X.IdealSheafData
    (IsOpen {x : ↥D.subscheme | connectedComponent x ⊆ ⇑D.subschemeι ⁻¹' order_at_least_locus I m})
    (Classical.propDecidable _)
    (fun pri_108 =>
      Scheme.Hom.ker
        (Scheme.Opens.ι
            ({ carrier := {x : ↥D.subscheme |
                  connectedComponent x ⊆ ⇑D.subschemeι ⁻¹' order_at_least_locus I m},
                is_open' := pri_108 } : D.subscheme.Opens) ≫
          D.subschemeι))
    (fun _ => ⊤)

theorem boundary_ideal_eq (T : SchemeOverField.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    boundary_ideal_sheaf T j hj = modify_ideal_along_divisor T.ideal T.mult (T.boundary.get ⟨j, hj⟩) := by
  unfold modify_ideal_along_divisor
  split_ifs with h
  · exact boundary_ideal_eq_of_locus_1 T j hj h
  · exact boundary_eq_of_order_locus T j hj h

structure IdealSheafPullbackLaws : Prop where
  comap_ne_top : ∀ (X Y : Scheme.{u}) (h : Y ⟶ X) [AlgebraicGeometry.Surjective h]
    (Z : X.IdealSheafData), Z ≠ ⊤ → Z.comap h ≠ ⊤
  order_at_least_locus_comap_smooth : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structure_morphism_to_spec = q →
      ∀ m : ℕ, order_at_least_locus (T.ideal.comap h) m = ⇑h ⁻¹' order_at_least_locus T.ideal m
  is_pullback_subscheme_comap : ∀ (X Y : Scheme.{u}) (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h),
      IsPullback (eventual_measure_preserving_hom h D D' hD) D'.subschemeι D.subschemeι h
  smooth_of_is_pullback : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X)
    (ψ : S' ⟶ S), IsPullback σ' ψ φ σ → AlgebraicGeometry.Smooth φ → AlgebraicGeometry.Smooth ψ
  normalized_gap_assumption : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structure_morphism_to_spec = q →
      ∀ (E' : List Y.IdealSheafData),
        SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (h_le_5530 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.pullback_scheme_data Y q h).boundary →
          ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing →
          T.admissible_scheme_with_ideal →
          boundary_ideal_sheaf ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530 = (boundary_ideal_sheaf T j hj).comap h →
            boundary_ideal ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530 =
              (boundary_ideal T j hj).comap h
  normalized_gap_criterion_1 : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structure_morphism_to_spec = q →
      ∀ (E' : List Y.IdealSheafData),
        SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (h_le_5530 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.pullback_scheme_data Y q h).boundary →
          ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing →
          T.admissible_scheme_with_ideal →
          boundary_ideal_sheaf ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530 = (boundary_ideal_sheaf T j hj).comap h →
            SchemeOverField.boundary_list_relation
              (List.take (E'.length - 1)
                ((boundary_at_index ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530).eraseIdx j))
              (List.map (fun D => D.comap h)
                (List.take (T.boundary.length - 1) ((boundary_at_index T j hj).eraseIdx j)))
  normalized_gap_property : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structure_morphism_to_spec = q →
      ∀ (E' : List Y.IdealSheafData),
        SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (h_le_5530 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.pullback_scheme_data Y q h).boundary →
          ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing →
            boundary_ideal_sheaf ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530 = (boundary_ideal_sheaf T j hj).comap h

def boundary_pullback_data (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData) (Y : Scheme.{u})
    (h : Y ⟶ T.scheme) (D' : Y.IdealSheafData) (hD : D' = (T.boundary.get ⟨j, hj⟩).comap h) :
    D'.subscheme ⟶ (replace_boundary_data T j hj I₀ E₀).scheme :=
  eventual_measure_preserving_hom h (T.boundary.get ⟨j, hj⟩) D' hD

theorem boundary_pullback_congr (hbc : IdealSheafPullbackLaws.{u}) (T : SchemeOverField.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (Y : Scheme.{u}) (h : Y ⟶ T.scheme)
    (D' : Y.IdealSheafData) (hD : D' = (T.boundary.get ⟨j, hj⟩).comap h) :
    IsPullback (boundary_pullback_data T j hj I₀ E₀ Y h D' hD) D'.subschemeι
      (T.boundary.get ⟨j, hj⟩).subschemeι h :=
  hbc.is_pullback_subscheme_comap _ _ h _ D' hD

theorem boundary_of_take_eq (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (h_le_5530 : j < E'.length)
    (h_loc_24431 : List.take (j + 1) E' = List.take (j + 1) (T.pullback_scheme_data Y q h).boundary) :
    E'.get ⟨j, h_le_5530⟩ = (T.boundary.get ⟨j, hj⟩).comap h := by
  have hb : (T.pullback_scheme_data Y q h).boundary = List.map (fun D => D.comap h) T.boundary :=
    SchemeOverField.pullback_boundary_eq_map T Y q h
  have h_loc_6194 : List.take (j + 1) E' =
      List.take (j + 1) (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) := by
    rw [h_loc_24431, hb]
    rfl
  have hlen : j < (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary).length := by
    simpa using hj
  rw [get_eq_of_take_eq E'
    (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) j h_loc_6194 h_le_5530 hlen]
  simp

private theorem ideal_operation_congr_right {X : Scheme.{u}} (I : X.IdealSheafData) (m : ℕ)
    {D D' : X.IdealSheafData} (hD : D = D') :
    modify_ideal_along_divisor I m D = modify_ideal_along_divisor I m D' := by
  rw [hD]

theorem pullback_boundary_prefix (T : SchemeOverField.{u}) (j : ℕ) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (h_le_5530 : j < E'.length) (hj' : j < (T.pullback_scheme_data Y q h).boundary.length)
    (h_loc_24431 : List.take (j + 1) E' = List.take (j + 1) (T.pullback_scheme_data Y q h).boundary) :
    boundary_ideal_sheaf ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530 =
      boundary_ideal_sheaf (T.pullback_scheme_data Y q h) j hj' := by
  have h_loc_13102 : E'.get ⟨j, h_le_5530⟩ = ((T.pullback_scheme_data Y q h).boundary).get ⟨j, hj'⟩ :=
    get_eq_of_take_eq E' ((T.pullback_scheme_data Y q h).boundary) j h_loc_24431 h_le_5530 hj'
  rw [boundary_ideal_eq ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530,
    boundary_ideal_eq (T.pullback_scheme_data Y q h) j hj']
  exact ideal_operation_congr_right _ _ h_loc_13102

theorem comap_ne_top_1 (hbc : IdealSheafPullbackLaws.{u}) {X Y : Scheme.{u}} (h : Y ⟶ X)
    [AlgebraicGeometry.Surjective h] (Z : X.IdealSheafData) (int_109 : Z ≠ ⊤) : Z.comap h ≠ ⊤ :=
  hbc.comap_ne_top _ _ h Z int_109

theorem smooth_pullback_boundary_condition (hbc : IdealSheafPullbackLaws.{u}) (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structure_morphism_to_spec = q) (E' : List Y.IdealSheafData)
    (m : ℕ) :
    order_at_least_locus ((T.pullback_scheme_data Y q h).with_boundary E').ideal m = ⇑h ⁻¹' order_at_least_locus T.ideal m :=
  hbc.order_at_least_locus_comap_smooth T hV Y q h hq m

theorem distinguished_ideal_pullback (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData) :
    distinguished_ideal ((T.pullback_scheme_data Y q h).with_boundary E') = (distinguished_ideal T).comap h := by
  have h1 : ((T.pullback_scheme_data Y q h).with_boundary E').ideal = (T.pullback_scheme_data Y q h).ideal :=
    SchemeOverField.with_boundary_ideal (T.pullback_scheme_data Y q h) E'
  have h2 : (T.pullback_scheme_data Y q h).ideal = T.ideal.comap h :=
    SchemeOverField.pullback_scheme_data_ideal T Y q h
  simp [distinguished_ideal, h1, h2]
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id ..

private theorem take_length_pred_erase_idx {α : Type*} (l : List α) (j : ℕ) (hj : j < l.length) :
    List.take (l.length - 1) (l.eraseIdx j) = l.eraseIdx j := by
  refine List.take_of_length_le ?_
  have h2 := List.length_eraseIdx_add_one hj
  omega

theorem pullback_boundary_relation_compatibility (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (E' : List Y.IdealSheafData)
    (h_loc_14001 : SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E')
    (h_loc_24431 : List.take (j + 1) E' = List.take (j + 1) (T.pullback_scheme_data Y q h).boundary)
    (h_le_5530 : j < E'.length) :
    SchemeOverField.boundary_list_relation
      (List.take (E'.length - 1)
        ((boundary_ideals ((T.pullback_scheme_data Y q h).with_boundary E')).eraseIdx j))
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) ((boundary_ideals T).eraseIdx j))) := by
  have hpb : List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary
      = ((T.pullback_scheme_data Y q h).boundary : List Y.IdealSheafData) :=
    (SchemeOverField.pullback_boundary_eq_map T Y q h).symm
  have h_loc_20109 : SchemeOverField.boundary_list_relation
      (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) E' :=
    (SchemeOverField.boundary_relation_iff_transform_eq _ _).2
      ((congrArg (fun l : List Y.IdealSheafData => SchemeOverField.transform_ideal_sheaves l) hpb).trans
        ((SchemeOverField.boundary_relation_iff_transform_eq _ _).1 h_loc_14001))
  have h_loc_6194 : List.take (j + 1) E'
      = List.take (j + 1) (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) :=
    h_loc_24431.trans (congrArg (fun l : List Y.IdealSheafData => List.take (j + 1) l) hpb.symm)
  have hmid : SchemeOverField.transform_ideal_sheaves (E'.eraseIdx j)
      = SchemeOverField.transform_ideal_sheaves
        ((List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary).eraseIdx j) :=
    (SchemeOverField.boundary_relation_iff_transform_eq _ _).1 (h_loc_20109.symm.boundary_relation_erase j h_loc_6194)
  have is_unit_of_matrix_base_change : (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary).eraseIdx j
      = List.map (fun D : T.scheme.IdealSheafData => D.comap h) (T.boundary.eraseIdx j) :=
    List.eraseIdx_map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary j
  have h_ne_zero_861 : ((boundary_ideals ((T.pullback_scheme_data Y q h).with_boundary E')) : List Y.IdealSheafData)
      = E' :=
    (boundary_ideals_eq ((T.pullback_scheme_data Y q h).with_boundary E')).trans
      (SchemeOverField.with_boundary_boundary (T.pullback_scheme_data Y q h) E')
  have h_loc_2546 : List.take (E'.length - 1)
        (((boundary_ideals ((T.pullback_scheme_data Y q h).with_boundary E')) :
          List Y.IdealSheafData).eraseIdx j)
      = E'.eraseIdx j :=
    (congrArg (fun l : List Y.IdealSheafData =>
        List.take (E'.length - 1) (l.eraseIdx j)) h_ne_zero_861).trans
      (take_length_pred_erase_idx E' j h_le_5530)
  have h_loc_20057 : List.take (T.boundary.length - 1) ((boundary_ideals T).eraseIdx j)
      = T.boundary.eraseIdx j :=
    (congrArg (fun l : List T.scheme.IdealSheafData =>
        List.take (T.boundary.length - 1) (l.eraseIdx j)) (boundary_ideals_eq T)).trans
      (take_length_pred_erase_idx T.boundary j hj)
  exact (SchemeOverField.boundary_relation_iff_transform_eq _ _).2
    (((congrArg (fun l : List Y.IdealSheafData => SchemeOverField.transform_ideal_sheaves l) h_loc_2546).trans
        (hmid.trans
          (congrArg (fun l : List Y.IdealSheafData => SchemeOverField.transform_ideal_sheaves l) is_unit_of_matrix_base_change))).trans
      (congrArg (fun l : List T.scheme.IdealSheafData =>
          SchemeOverField.transform_ideal_sheaves
            (List.map (fun D : T.scheme.IdealSheafData => D.comap h) l)) h_loc_20057.symm))

theorem smooth_pullback_scheme_condition (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition) (j : ℕ)
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.structure_morphism_to_spec = q) (E' : List Y.IdealSheafData)
    (h_loc_24431 : List.take (j + 1) E' = List.take (j + 1) (T.pullback_scheme_data Y q h).boundary)
    (hV' : (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing) (hj : j < T.boundary.length) (h_le_5530 : j < E'.length)
    (hj' : j < (T.pullback_scheme_data Y q h).boundary.length) :
    boundary_ideal_sheaf ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530 = (boundary_ideal_sheaf T j hj).comap h :=
  (pullback_boundary_prefix T j Y q h E' h_le_5530 hj' h_loc_24431).trans
    (h_gt_5.normalized_gap_condition_2 T hV Y q h hq hV' j hj hj')

theorem normalized_pullback_with_boundary (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition) (j : ℕ)
    (T : SchemeOverField.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hV' : ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing) (hj : j < T.boundary.length)
    (h_le_5530 : j < E'.length)
    (heq : boundary_ideal_sheaf ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530 = (boundary_ideal_sheaf T j hj).comap h) :
    ideal_morphism_condition (𝟙 Y) ((boundary_ideal_sheaf T j hj).comap h) := by
  rw [← heq]
  exact h_gt_5.identity_boundary_condition _ hV' j h_le_5530

private theorem tower_heq_of_scheme_eq (L : scheme_parameter_type.{u}) {S₁ S₂ : SchemeOverField.{u}}
    (hS : S₁ = S₂) : HEq (L S₁).toBlowupSequence_1 (L S₂).toBlowupSequence_1 := by
  cases hS
  exact HEq.refl _

private theorem scheme_data_compatible_of_heq {X' X : Scheme.{u}} (φ : X' ⟶ X) (B : BlowupSequence_1 X)
    {B₁ B₂ : BlowupSequence_1 X'} (hB : HEq B₁ B₂) (h : scheme_data_compatible φ B₁ B) :
    scheme_data_compatible φ B₂ B := by
  have hB' : B₁ = B₂ := eq_of_heq hB
  rw [← hB']
  exact h

theorem normalized_gap_basis_induction (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition) (n : ℕ)
    (L O : scheme_parameter_type.{u}) (hL : MarkedReductionCertificate (fun d => d < n) L O) (j : ℕ)
    (hbc : IdealSheafPullbackLaws.{u}) (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n)
    (hO : T.admissible_scheme_with_ideal) (h_loc_16078 : T.finite_type_ideal_condition hV.membership_eq)
    (hj : j < T.boundary.length) (hcs : (order_at_least_locus T.ideal T.mult).Nonempty) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    [AlgebraicGeometry.Surjective h] (hq : h ≫ T.structure_morphism_to_spec = q) (E' : List Y.IdealSheafData)
    (h_loc_14001 : SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E')
    (h_loc_24431 : List.take (j + 1) E' = List.take (j + 1) (T.pullback_scheme_data Y q h).boundary)
    (hV' : ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing)
    (h_le_52 : ((T.pullback_scheme_data Y q h).with_boundary E').dim ≤ n)
    (h_loc_12522 : ((T.pullback_scheme_data Y q h).with_boundary E').admissible_scheme_with_ideal)
    (h_loc_14862 : ((T.pullback_scheme_data Y q h).with_boundary E').finite_type_ideal_condition hV'.membership_eq)
    (h_le_5530 : j < E'.length)
    (hcs' : (order_at_least_locus ((T.pullback_scheme_data Y q h).with_boundary E').ideal T.mult).Nonempty)
    (int_109 : boundary_ideal_sheaf T j hj = ⊤)
    (hZ' : boundary_ideal_sheaf ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530 = ⊤) :
    scheme_data_compatible
      (boundary_pullback_data T j hj (distinguished_ideal T) (boundary_ideals T) Y h (E'.get ⟨j, h_le_5530⟩)
        (boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431))
      (L (boundary_stage_1 ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530)).toBlowupSequence_1
      (L (boundary_stage_1 T j hj)).toBlowupSequence_1 := by
  have hD : E'.get ⟨j, h_le_5530⟩ = (T.boundary.get ⟨j, hj⟩).comap h :=
    boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431
  have hpb : IsPullback
      (boundary_pullback_data T j hj (distinguished_ideal T) (boundary_ideals T) Y h (E'.get ⟨j, h_le_5530⟩) hD)
      (E'.get ⟨j, h_le_5530⟩).subschemeι (T.boundary.get ⟨j, hj⟩).subschemeι h :=
    boundary_pullback_congr hbc T j hj (distinguished_ideal T) (boundary_ideals T) Y h
      (E'.get ⟨j, h_le_5530⟩) hD
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth
      (boundary_pullback_data T j hj (distinguished_ideal T) (boundary_ideals T) Y h (E'.get ⟨j, h_le_5530⟩) hD) :=
    hbc.smooth_of_is_pullback T.scheme Y (T.boundary.get ⟨j, hj⟩).subscheme
      (E'.get ⟨j, h_le_5530⟩).subscheme (T.boundary.get ⟨j, hj⟩).subschemeι
      (E'.get ⟨j, h_le_5530⟩).subschemeι h
      (boundary_pullback_data T j hj (distinguished_ideal T) (boundary_ideals T) Y h (E'.get ⟨j, h_le_5530⟩) hD)
      hpb.flip inferInstance
  have hsj : AlgebraicGeometry.Surjective
      (boundary_pullback_data T j hj (distinguished_ideal T) (boundary_ideals T) Y h (E'.get ⟨j, h_le_5530⟩) hD) :=
    pullback_fst_surjective (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_le_5530⟩).subschemeι h
      (boundary_pullback_data T j hj (distinguished_ideal T) (boundary_ideals T) Y h (E'.get ⟨j, h_le_5530⟩) hD)
      hpb.flip
  have hq₀ : (boundary_pullback_data T j hj (distinguished_ideal T) (boundary_ideals T) Y h
        (E'.get ⟨j, h_le_5530⟩) hD) ≫ (boundary_stage_1 T j hj).structure_morphism_to_spec
      = (E'.get ⟨j, h_le_5530⟩).subschemeι ≫ q := by
    have key : eventual_measure_preserving_hom h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_le_5530⟩) hD ≫
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec)
          = (E'.get ⟨j, h_le_5530⟩).subschemeι ≫ q := by
      rw [← Category.assoc, subscheme_map_comp, Category.assoc, hq]
    exact key
  have h_loc_13933 : ((boundary_stage_1 T j hj).ideal).comap
        (boundary_pullback_data T j hj (distinguished_ideal T) (boundary_ideals T) Y h (E'.get ⟨j, h_le_5530⟩) hD)
      = (distinguished_ideal ((T.pullback_scheme_data Y q h).with_boundary E')).comap
          (E'.get ⟨j, h_le_5530⟩).subschemeι := by
    rw [distinguished_ideal_pullback T Y q h E']
    exact subscheme_comap_naturality h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_le_5530⟩) hD (distinguished_ideal T)
  have h_loc_653 : ((boundary_stage_1 T j hj).pullback_scheme_data (E'.get ⟨j, h_le_5530⟩).subscheme
        ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ q)
        (boundary_pullback_data T j hj (distinguished_ideal T) (boundary_ideals T) Y h
          (E'.get ⟨j, h_le_5530⟩) hD)).with_boundary
        ((boundary_stage_1 ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530).boundary)
      = boundary_stage_1 ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530 :=
    congrArg
      (fun J => T.subst (E'.get ⟨j, h_le_5530⟩).subscheme ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ q) J
        ((boundary_stage_1 ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530).boundary)) h_loc_13933
  have h_loc_7763 : SchemeOverField.boundary_list_relation
      (((boundary_stage_1 T j hj).pullback_scheme_data (E'.get ⟨j, h_le_5530⟩).subscheme
          ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ q)
          (boundary_pullback_data T j hj (distinguished_ideal T) (boundary_ideals T) Y h
            (E'.get ⟨j, h_le_5530⟩) hD)).boundary)
      ((boundary_stage_1 ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530).boundary) := by
    rw [SchemeOverField.pullback_boundary_eq_map]
    exact (boundary_relation_comap h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_le_5530⟩) hD
      (List.take (T.boundary.length - 1) ((boundary_ideals T).eraseIdx j))
      (List.take (E'.length - 1)
        ((boundary_ideals ((T.pullback_scheme_data Y q h).with_boundary E')).eraseIdx j))
      (pullback_boundary_relation_compatibility T j hj Y q h E' h_loc_14001 h_loc_24431 h_le_5530)).symm
  have h_loc_12573 : (((boundary_stage_1 T j hj).pullback_scheme_data (E'.get ⟨j, h_le_5530⟩).subscheme
        ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ q)
        (boundary_pullback_data T j hj (distinguished_ideal T) (boundary_ideals T) Y h
          (E'.get ⟨j, h_le_5530⟩) hD)).with_boundary
        ((boundary_stage_1 ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530).boundary)).theta_value_entry_nonvanishing := by
    rw [h_loc_653]
    exact h_gt_5.normalized_gap_reduction ((T.pullback_scheme_data Y q h).with_boundary E') hV' h_loc_12522 h_loc_14862 j h_le_5530 hZ'
  have h_loc_2674 : (((boundary_stage_1 T j hj).pullback_scheme_data (E'.get ⟨j, h_le_5530⟩).subscheme
        ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ q)
        (boundary_pullback_data T j hj (distinguished_ideal T) (boundary_ideals T) Y h
          (E'.get ⟨j, h_le_5530⟩) hD)).with_boundary
        ((boundary_stage_1 ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530).boundary)).dim < n := by
    rw [h_loc_653]
    exact lt_of_lt_of_le
      (h_gt_5.boundary_step_spec ((T.pullback_scheme_data Y q h).with_boundary E') hV' hcs' j h_le_5530
        (distinguished_ideal ((T.pullback_scheme_data Y q h).with_boundary E'))
        (boundary_ideals ((T.pullback_scheme_data Y q h).with_boundary E'))) h_le_52
  have h_loc_3471 := hL.char_zero_scheme_condition (boundary_stage_1 T j hj)
    (h_gt_5.normalized_gap_reduction T hV hO h_loc_16078 j hj int_109)
    (lt_of_lt_of_le (h_gt_5.boundary_step_spec T hV hcs j hj (distinguished_ideal T) (boundary_ideals T))
      hdim)
    (E'.get ⟨j, h_le_5530⟩).subscheme ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ q)
    (boundary_pullback_data T j hj (distinguished_ideal T) (boundary_ideals T) Y h (E'.get ⟨j, h_le_5530⟩) hD)
    hq₀ ((boundary_stage_1 ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530).boundary) h_loc_7763 h_loc_12573 h_loc_2674
  exact scheme_data_compatible_of_heq _ _ (tower_heq_of_scheme_eq L h_loc_653) h_loc_3471

theorem normalized_gap_basis_step (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition) (n : ℕ)
    (L O : scheme_parameter_type.{u}) (hL : MarkedReductionCertificate (fun d => d < n) L O) (j : ℕ)
    (hbc : IdealSheafPullbackLaws.{u}) (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n)
    (hO : T.admissible_scheme_with_ideal) (h_loc_16078 : T.finite_type_ideal_condition hV.membership_eq)
    (hj : j < T.boundary.length) (hcs : (order_at_least_locus T.ideal T.mult).Nonempty) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    [AlgebraicGeometry.Surjective h] (hq : h ≫ T.structure_morphism_to_spec = q) (E' : List Y.IdealSheafData)
    (h_loc_14001 : SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E')
    (h_loc_24431 : List.take (j + 1) E' = List.take (j + 1) (T.pullback_scheme_data Y q h).boundary)
    (hV' : ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing)
    (h_le_52 : ((T.pullback_scheme_data Y q h).with_boundary E').dim ≤ n)
    (h_loc_12522 : ((T.pullback_scheme_data Y q h).with_boundary E').admissible_scheme_with_ideal)
    (h_loc_14862 : ((T.pullback_scheme_data Y q h).with_boundary E').finite_type_ideal_condition hV'.membership_eq)
    (h_le_5530 : j < E'.length)
    (hcs' : (order_at_least_locus ((T.pullback_scheme_data Y q h).with_boundary E').ideal T.mult).Nonempty)
    (int_109 : boundary_ideal_sheaf T j hj ≠ ⊤)
    (hZ' : boundary_ideal_sheaf ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530 =
      (boundary_ideal_sheaf T j hj).comap h) :
    scheme_data_compatible
      (boundary_pullback_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) Y h (E'.get ⟨j, h_le_5530⟩)
        (boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431))
      (L (boundary_stage ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530)).toBlowupSequence_1
      (L (boundary_stage T j hj)).toBlowupSequence_1 := by
  have hD : E'.get ⟨j, h_le_5530⟩ = (T.boundary.get ⟨j, hj⟩).comap h :=
    boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431
  have h_ne_24 : boundary_ideal_sheaf ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530 ≠ ⊤ := by
    rw [hZ']
    exact comap_ne_top_1 hbc h (boundary_ideal_sheaf T j hj) int_109
  have hpb : IsPullback
      (boundary_pullback_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) Y h
        (E'.get ⟨j, h_le_5530⟩) hD)
      (E'.get ⟨j, h_le_5530⟩).subschemeι (T.boundary.get ⟨j, hj⟩).subschemeι h :=
    boundary_pullback_congr hbc T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) Y h
      (E'.get ⟨j, h_le_5530⟩) hD
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth
      (boundary_pullback_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) Y h
        (E'.get ⟨j, h_le_5530⟩) hD) :=
    hbc.smooth_of_is_pullback T.scheme Y (T.boundary.get ⟨j, hj⟩).subscheme
      (E'.get ⟨j, h_le_5530⟩).subscheme (T.boundary.get ⟨j, hj⟩).subschemeι
      (E'.get ⟨j, h_le_5530⟩).subschemeι h
      (boundary_pullback_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) Y h
        (E'.get ⟨j, h_le_5530⟩) hD)
      hpb.flip inferInstance
  have hsj : AlgebraicGeometry.Surjective
      (boundary_pullback_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) Y h
        (E'.get ⟨j, h_le_5530⟩) hD) :=
    pullback_fst_surjective (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_le_5530⟩).subschemeι h
      (boundary_pullback_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) Y h
        (E'.get ⟨j, h_le_5530⟩) hD)
      hpb.flip
  have hq₀ : (boundary_pullback_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) Y h
        (E'.get ⟨j, h_le_5530⟩) hD) ≫ (boundary_stage T j hj).structure_morphism_to_spec
      = (E'.get ⟨j, h_le_5530⟩).subschemeι ≫ q := by
    have key : eventual_measure_preserving_hom h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_le_5530⟩) hD ≫
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec)
          = (E'.get ⟨j, h_le_5530⟩).subschemeι ≫ q := by
      rw [← Category.assoc, subscheme_map_comp, Category.assoc, hq]
    exact key
  have h_loc_13933 : ((boundary_stage T j hj).ideal).comap
        (boundary_pullback_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) Y h
          (E'.get ⟨j, h_le_5530⟩) hD)
      = (boundary_ideal ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530).comap
          (E'.get ⟨j, h_le_5530⟩).subschemeι := by
    rw [hbc.normalized_gap_assumption T hV Y q h hq E' h_loc_14001 j hj h_le_5530 h_loc_24431 hV' hO hZ']
    exact subscheme_comap_naturality h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_le_5530⟩) hD (boundary_ideal T j hj)
  have h_loc_653 : ((boundary_stage T j hj).pullback_scheme_data (E'.get ⟨j, h_le_5530⟩).subscheme
        ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ q)
        (boundary_pullback_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) Y h
          (E'.get ⟨j, h_le_5530⟩) hD)).with_boundary
        ((boundary_stage ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530).boundary)
      = boundary_stage ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530 :=
    congrArg
      (fun J => T.subst (E'.get ⟨j, h_le_5530⟩).subscheme ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ q) J
        ((boundary_stage ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530).boundary)) h_loc_13933
  have h_loc_7763 : SchemeOverField.boundary_list_relation
      (((boundary_stage T j hj).pullback_scheme_data (E'.get ⟨j, h_le_5530⟩).subscheme
          ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ q)
          (boundary_pullback_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) Y h
            (E'.get ⟨j, h_le_5530⟩) hD)).boundary)
      ((boundary_stage ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530).boundary) := by
    rw [SchemeOverField.pullback_boundary_eq_map]
    exact (boundary_relation_comap h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_le_5530⟩) hD
      (List.take (T.boundary.length - 1) ((boundary_at_index T j hj).eraseIdx j))
      (List.take (E'.length - 1)
        ((boundary_at_index ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530).eraseIdx j))
      (hbc.normalized_gap_criterion_1 T hV Y q h hq E' h_loc_14001 j hj h_le_5530 h_loc_24431 hV' hO hZ')).symm
  have h_loc_12573 : (((boundary_stage T j hj).pullback_scheme_data (E'.get ⟨j, h_le_5530⟩).subscheme
        ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ q)
        (boundary_pullback_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) Y h
          (E'.get ⟨j, h_le_5530⟩) hD)).with_boundary
        ((boundary_stage ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530).boundary)).theta_value_entry_nonvanishing := by
    rw [h_loc_653]
    exact h_gt_5.normalized_gap_basis_criterion_1 ((T.pullback_scheme_data Y q h).with_boundary E') hV' h_loc_12522 h_loc_14862 j h_le_5530 h_ne_24
  have h_loc_2674 : (((boundary_stage T j hj).pullback_scheme_data (E'.get ⟨j, h_le_5530⟩).subscheme
        ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ q)
        (boundary_pullback_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) Y h
          (E'.get ⟨j, h_le_5530⟩) hD)).with_boundary
        ((boundary_stage ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530).boundary)).dim < n := by
    rw [h_loc_653]
    exact lt_of_lt_of_le
      (h_gt_5.boundary_step_spec ((T.pullback_scheme_data Y q h).with_boundary E') hV' hcs' j h_le_5530
        (boundary_ideal ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530)
        (boundary_at_index ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530)) h_le_52
  have h_loc_3471 := hL.char_zero_scheme_condition (boundary_stage T j hj)
    (h_gt_5.normalized_gap_basis_criterion_1 T hV hO h_loc_16078 j hj int_109)
    (lt_of_lt_of_le
      (h_gt_5.boundary_step_spec T hV hcs j hj (boundary_ideal T j hj) (boundary_at_index T j hj))
      hdim)
    (E'.get ⟨j, h_le_5530⟩).subscheme ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ q)
    (boundary_pullback_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) Y h (E'.get ⟨j, h_le_5530⟩) hD)
    hq₀ ((boundary_stage ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530).boundary) h_loc_7763 h_loc_12573 h_loc_2674
  exact scheme_data_compatible_of_heq _ _ (tower_heq_of_scheme_eq L h_loc_653) h_loc_3471

end SchemeGeometry

end SchemeGeometry_7

end
