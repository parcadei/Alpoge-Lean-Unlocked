import Mathlib
import R.ExistsCommonNumberField_M94334
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.SchemeTowerOver_M88987
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem ideal_morphism_condition.ideal_morphism_transport {A A' B B' : Scheme.{u}} {π : A ⟶ B} {J : B.IdealSheafData}
    (h : ideal_morphism_condition π J) (hA : A = A') (hB : B = B') :
    ideal_morphism_condition (eqToHom hA.symm ≫ π ≫ eqToHom hB) (J.comap (eqToHom hB.symm)) := by
  subst hA
  subst hB
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using h

namespace SchemeTowerOver

variable {X : Scheme.{u}}

theorem projection_eq_of_pairings_eq (d : SchemeTowerOver X) {n n' : ℕ} (h : n = n') :
    proj d n = eqToHom (congrArg d.obj h) ≫ proj d n' := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

variable (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))

def tower_scheme (i : ℕ) : Scheme.{u} :=
  if i ≤ s.length then s.obj i else t.obj (i - s.length)

theorem concat_obj_of_le_length {i : ℕ} (h : i ≤ s.length) : tower_scheme s t i = s.obj i := if_pos h

theorem concat_obj_of_length_lt {i : ℕ} (h : s.length < i) :
    tower_scheme s t i = t.obj (i - s.length) := if_neg (not_le.2 h)

theorem append_object_zero : tower_scheme s t 0 = s.obj 0 := concat_obj_of_le_length s t (Nat.zero_le _)

theorem append_obj_succ_of_lt {i : ℕ} (h : i < s.length) :
    tower_scheme s t (i + 1) = s.obj (i + 1) :=
  concat_obj_of_le_length s t (by omega)

theorem append_obj_at_length {i : ℕ} (h : i = s.length) : tower_scheme s t i = s.obj s.length := by
  subst h
  exact concat_obj_of_le_length s t le_rfl

theorem append_obj_succ_of_eq {i : ℕ} (h : i = s.length) :
    tower_scheme s t (i + 1) = t.obj 1 := by
  subst h
  have h2 : s.length + 1 - s.length = 1 := by omega
  rw [concat_obj_of_length_lt s t (by omega), h2]

theorem append_obj_succ_of_gt {i : ℕ} (h : s.length < i) :
    tower_scheme s t (i + 1) = t.obj (i - s.length + 1) := by
  have h2 : i + 1 - s.length = i - s.length + 1 := by omega
  rw [concat_obj_of_length_lt s t (by omega), h2]

def composite_tower_stage (i : ℕ) : tower_scheme s t (i + 1) ⟶ tower_scheme s t i :=
  if h : i < s.length then
    eqToHom (append_obj_succ_of_lt s t h) ≫ s.map i ≫ eqToHom (concat_obj_of_le_length s t (le_of_lt h)).symm
  else if h2 : s.length < i then
    eqToHom (append_obj_succ_of_gt s t h2) ≫ t.map (i - s.length) ≫
      eqToHom (concat_obj_of_length_lt s t h2).symm
  else
    eqToHom (append_obj_succ_of_eq s t (by omega)) ≫ t.map 0 ≫ t.isoZero.hom ≫
      eqToHom (append_obj_at_length s t (by omega)).symm

def append_stage_ideal (i : ℕ) : (tower_scheme s t i).IdealSheafData :=
  if h : i < s.length then (s.center i).comap (eqToHom (concat_obj_of_le_length s t (le_of_lt h)))
  else if h2 : s.length < i then (t.center (i - s.length)).comap (eqToHom (concat_obj_of_length_lt s t h2))
  else ((t.center 0).comap t.isoZero.inv).comap (eqToHom (append_obj_at_length s t (by omega)))

theorem append_ideal_morphism_condition (i : ℕ) (hi : i < s.length + t.length) :
    ideal_morphism_condition (composite_tower_stage s t i) (append_stage_ideal s t i) := by
  rcases lt_trichotomy i s.length with h | h | h
  · have is_unit_of_matrix_base_change : composite_tower_stage s t i =
        eqToHom (append_obj_succ_of_lt s t h) ≫ s.map i ≫
          eqToHom (concat_obj_of_le_length s t (le_of_lt h)).symm := dif_pos h
    have center_eq_comap_1 : append_stage_ideal s t i =
        (s.center i).comap (eqToHom (concat_obj_of_le_length s t (le_of_lt h))) := dif_pos h
    rw [is_unit_of_matrix_base_change, center_eq_comap_1]
    exact ideal_morphism_condition.ideal_morphism_transport (s.boundary_lt_eq i h) (append_obj_succ_of_lt s t h).symm
      (concat_obj_of_le_length s t (le_of_lt h)).symm
  · subst h
    have ht : 0 < t.length := by omega
    have is_unit_of_matrix_base_change : composite_tower_stage s t s.length =
        eqToHom (append_obj_succ_of_eq s t (rfl : s.length = s.length)) ≫ t.map 0 ≫
          t.isoZero.hom ≫
            eqToHom (append_obj_at_length s t (rfl : s.length = s.length)).symm :=
      (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))
    have center_eq_comap_1 : append_stage_ideal s t s.length =
        ((t.center 0).comap t.isoZero.inv).comap
          (eqToHom (append_obj_at_length s t (rfl : s.length = s.length))) :=
      (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))
    rw [is_unit_of_matrix_base_change, center_eq_comap_1, ← Category.assoc (t.map 0) t.isoZero.hom]
    exact ideal_morphism_condition.ideal_morphism_transport (ideal_morphism_condition.ideal_morphism_comp_iso (t.boundary_lt_eq 0 ht) t.isoZero)
      (append_obj_succ_of_eq s t (rfl : s.length = s.length)).symm
      (append_obj_at_length s t (rfl : s.length = s.length)).symm
  · have hlt : i - s.length < t.length := by omega
    have is_unit_of_matrix_base_change : composite_tower_stage s t i =
        eqToHom (append_obj_succ_of_gt s t h) ≫             t.map (i - s.length) ≫
          eqToHom (concat_obj_of_length_lt s t h).symm :=
      (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)
    have center_eq_comap_1 : append_stage_ideal s t i =
        (t.center (i - s.length)).comap (eqToHom (concat_obj_of_length_lt s t h)) :=
      (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)
    rw [is_unit_of_matrix_base_change, center_eq_comap_1]
    exact ideal_morphism_condition.ideal_morphism_transport (t.boundary_lt_eq (i - s.length) hlt)
      (append_obj_succ_of_gt s t h).symm (concat_obj_of_length_lt           s t h).symm

def append_reindexed_tower_maps : SchemeTowerOver X where
  length := s.length + t.length
  obj := tower_scheme s t
  map := composite_tower_stage s t
  isoZero := eqToIso (append_object_zero s t) ≪≫ s.isoZero
  center := append_stage_ideal s t
  boundary_lt_eq := fun i hi => append_ideal_morphism_condition s t i hi

@[simp]
theorem append_length : (s.append_reindexed_tower_maps t).length = s.length + t.length := rfl

theorem append_tower_obj_of_le {i : ℕ} (h : i ≤ s.length) : (s.append_reindexed_tower_maps t).obj i = s.obj i :=
  concat_obj_of_le_length s t h

theorem append_tower_obj_of_gt {i : ℕ} (h : s.length < i) :
    (s.append_reindexed_tower_maps t).obj i = t.obj (i - s.length) :=
  concat_obj_of_length_lt s t h

theorem append_obj_zero : (s.append_reindexed_tower_maps t).obj 0 = s.obj 0 := append_object_zero s t

theorem append_object_succ_left {i : ℕ} (h : i < s.length) :
    (s.append_reindexed_tower_maps t).obj (i + 1) = s.obj (i + 1) :=
  append_obj_succ_of_lt s t h

theorem append_obj_succ_of_length_lt {i : ℕ} (h : s.length < i) :
    (s.append_reindexed_tower_maps t).obj (i + 1) = t.obj (i - s.length + 1) :=
  append_obj_succ_of_gt s t h

theorem append_obj_length_succ : (s.append_reindexed_tower_maps t).obj (s.length + 1) = t.obj 1 :=
  append_obj_succ_of_eq s t rfl

theorem append_object_terminal (h : 0 < t.length) :
    (s.append_reindexed_tower_maps t).obj (s.length + t.length) = t.obj t.length := by
  have h2 : s.length + t.length - s.length = t.length := by omega
  show tower_scheme s t (s.length + t.length) = t.obj t.length
  rw [concat_obj_of_length_lt s t (by omega), h2]

theorem append_iso_zero_hom :
    (s.append_reindexed_tower_maps t).isoZero.hom = eqToHom (append_obj_zero s t) ≫ s.isoZero.hom := rfl

theorem append_map_of_lt_1 {i : ℕ} (h : i < s.length) :
    (s.append_reindexed_tower_maps t).map i =
      eqToHom (append_object_succ_left s t h) ≫ s.map i ≫
        eqToHom (append_tower_obj_of_le s t (le_of_lt h)).symm := by
  exact dif_pos h

theorem append_map_of_length_lt {i : ℕ} (h : s.length < i) :
    (s.append_reindexed_tower_maps t).map i =
      eqToHom (append_obj_succ_of_length_lt s t h) ≫ t.map (i - s.length) ≫
        eqToHom (append_tower_obj_of_gt s t h).symm := by
  exact (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)

theorem append_tower_map_at_join :
    (s.append_reindexed_tower_maps t).map s.length =
      eqToHom (append_obj_length_succ s t) ≫ t.map 0 ≫ t.isoZero.hom ≫
        eqToHom (append_tower_obj_of_le s t (le_refl s.length)).symm := by
  exact (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))

theorem append_tower_center_of_lt {i : ℕ} (h : i < s.length) :
    (s.append_reindexed_tower_maps t).center i = (s.center i).comap (eqToHom (append_tower_obj_of_le s t (le_of_lt h))) := by
  exact dif_pos h

theorem append_center_of_length_lt {i : ℕ} (h : s.length < i) :
    (s.append_reindexed_tower_maps t).center i =
      (t.center (i - s.length)).comap (eqToHom (append_tower_obj_of_gt s t h)) := by
  exact (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)

theorem append_center_at_length :
    (s.append_reindexed_tower_maps t).center s.length =
      ((t.center 0).comap t.isoZero.inv).comap
        (eqToHom (append_tower_obj_of_le s t (le_refl s.length))) := by
  exact (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))

theorem append_proj_of_le_length {i : ℕ} (h : i ≤ s.length) :
    proj (s.append_reindexed_tower_maps t) i = eqToHom (append_tower_obj_of_le s t h) ≫ proj s i := by
  revert h
  induction i with
  | zero =>
    intro _
    rfl
  | succ n ih =>
    intro h
    have hn : n < s.length := h
    rw [proj_succ, ih (le_of_lt hn), append_map_of_lt_1 s t hn, proj_succ]
    simp

private theorem tower_map_congr_1 {Y : Scheme.{u}} (d : SchemeTowerOver Y) {n n' : ℕ} (h : n = n')
    (e1 : d.obj (n + 1) = d.obj (n' + 1)) (e2 : d.obj n' = d.obj n) :
    d.map n = eqToHom e1 ≫ d.map n' ≫ eqToHom e2 := by
  subst h
  simp

private theorem append_obj_right_succ {Y : Scheme.{u}} (a : SchemeTowerOver Y)
    (b : SchemeTowerOver (a.obj a.length)) (i j : ℕ) (h : i = a.length + j + 1) :
    (a.append_reindexed_tower_maps b).obj i = b.obj (j + 1) := by
  subst h
  have hgt : a.length < a.length + j + 1 := by omega
  have hsub : a.length + j + 1 - a.length = j + 1 := by omega
  rw [append_tower_obj_of_gt a b hgt, hsub]

private theorem append_map_eq {Y : Scheme.{u}} (a : SchemeTowerOver Y)
    (b : SchemeTowerOver (a.obj a.length)) (i j : ℕ) (h : i = a.length + j + 1)
    (e1 : (a.append_reindexed_tower_maps b).obj (i + 1) = b.obj (j + 1 + 1))
    (e2 : b.obj (j + 1) = (a.append_reindexed_tower_maps b).obj i) :
    (a.append_reindexed_tower_maps b).map i = eqToHom e1 ≫ b.map (j + 1) ≫ eqToHom e2 := by
  subst h
  have hgt : a.length < a.length + j + 1 := by omega
  have hsub : a.length + j + 1 - a.length = j + 1 := by omega
  rw [append_map_of_length_lt a b hgt, tower_map_congr_1 b hsub (by rw [hsub]) (by rw [hsub])]
  simp

private theorem append_proj_succ_factorization {Y : Scheme.{u}} (a : SchemeTowerOver Y)
    (b : SchemeTowerOver (a.obj a.length)) :
    ∀ (j i : ℕ), i = a.length + j + 1 → ∀ (e : (a.append_reindexed_tower_maps b).obj i = b.obj (j + 1)),
      proj (a.append_reindexed_tower_maps b) i = eqToHom e ≫ proj b (j + 1) ≫ proj a a.length := by
  intro j
  induction j with
  | zero =>
      intro i hi e
      have hi' : i = a.length + 1 := by omega
      subst hi'
      rw [proj_succ (a.append_reindexed_tower_maps b) a.length, append_tower_map_at_join a b,
        append_proj_of_le_length a b le_rfl, proj_succ b 0, proj_zero_1 b]
      simp
  | succ n ih =>
      intro i hi e
      have hi' : i = a.length + n + 1 + 1 := by omega
      subst hi'
      rw [proj_succ (a.append_reindexed_tower_maps b) (a.length + n + 1),
        append_map_eq a b (a.length + n + 1) n rfl
          (append_obj_right_succ a b (a.length + n + 1 + 1) (n + 1) (by omega))
          (append_obj_right_succ a b (a.length + n + 1) n rfl).symm,
        ih (a.length + n + 1) rfl (append_obj_right_succ a b (a.length + n + 1) n rfl),
        proj_succ b (n + 1)]
      simp

theorem append_proj_of_length_lt {i : ℕ} (h : s.length < i) :
    proj (s.append_reindexed_tower_maps t) i =
      eqToHom (append_tower_obj_of_gt s t h) ≫ proj t (i - s.length) ≫ proj s s.length := by
  obtain ⟨j, rfl⟩ : ∃ j, i = s.length + j + 1 := ⟨i - s.length - 1, by omega⟩
  have hsub : s.length + j + 1 - s.length = j + 1 := by omega
  rw [projection_eq_of_pairings_eq t hsub,
    append_proj_succ_factorization s t j (s.length + j + 1) rfl
      (append_obj_right_succ s t (s.length + j + 1) j rfl)]
  simp

end SchemeTowerOver

structure IdealSheafLocusInvariance : Prop where
  order_at_least_locus_comap_smooth : ∀ {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) (n : ℕ),
    order_at_least_locus (J.comap e.hom) n = ⇑e.hom.base ⁻¹' order_at_least_locus J n
  ideal_condition_smooth_pullback : ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData)
    (F : List Y.IdealSheafData), boundary_resolution_condition q Z F →
      boundary_resolution_condition (e.hom ≫ q) (Z.comap e.hom) (F.map (fun D => D.comap e.hom))
  scheme_pair_condition : ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData),
    AlgebraicGeometry.Smooth (Z.subschemeι ≫ q) →
      AlgebraicGeometry.Smooth ((Z.comap e.hom).subschemeι ≫ e.hom ≫ q)
  iso_compatibility : ∀ {X X₁ Y : Scheme.{u}} (π : X₁ ⟶ X) (e : X ≅ Y)
    (Z D : Y.IdealSheafData),
    transform_ideal_sheaf (π ≫ e.hom) Z D = transform_ideal_sheaf π (Z.comap e.hom) (D.comap e.hom)

namespace IdealSheafTowerWithProjections

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

variable (s : IdealSheafTowerWithProjections p I m E)
  (t : IdealSheafTowerWithProjections (s.proj s.toSchemeTowerOver.length ≫ p) (s.ideal s.toSchemeTowerOver.length) m
    (s.boundary s.toSchemeTowerOver.length))

def initial_scheme_tower : SchemeTowerOver X := s.toSchemeTowerOver.append_reindexed_tower_maps t.toSchemeTowerOver

@[simp]
theorem initial_append_length :
    (s.initial_scheme_tower t).length = s.toSchemeTowerOver.length + t.toSchemeTowerOver.length := rfl

theorem extend_obj_of_le_length {i : ℕ} (h : i ≤ s.toSchemeTowerOver.length) :
    (s.initial_scheme_tower t).obj i = s.toSchemeTowerOver.obj i :=
  SchemeTowerOver.append_tower_obj_of_le s.toSchemeTowerOver t.toSchemeTowerOver h

theorem concat_obj_of_length_lt_1 {i : ℕ} (h : s.toSchemeTowerOver.length < i) :
    (s.initial_scheme_tower t).obj i = t.toSchemeTowerOver.obj (i - s.toSchemeTowerOver.length) :=
  SchemeTowerOver.append_tower_obj_of_gt s.toSchemeTowerOver t.toSchemeTowerOver h

theorem initial_append_obj_zero : (s.initial_scheme_tower t).obj 0 = s.toSchemeTowerOver.obj 0 :=
  SchemeTowerOver.append_obj_zero s.toSchemeTowerOver t.toSchemeTowerOver

theorem initial_tower_obj_succ {i : ℕ} (h : i < s.toSchemeTowerOver.length) :
    (s.initial_scheme_tower t).obj (i + 1) = s.toSchemeTowerOver.obj (i + 1) :=
  SchemeTowerOver.append_object_succ_left s.toSchemeTowerOver t.toSchemeTowerOver h

theorem concat_obj_succ_of_length_lt {i : ℕ} (h : s.toSchemeTowerOver.length < i) :
    (s.initial_scheme_tower t).obj (i + 1) =
      t.toSchemeTowerOver.obj (i - s.toSchemeTowerOver.length + 1) :=
  SchemeTowerOver.append_obj_succ_of_length_lt s.toSchemeTowerOver t.toSchemeTowerOver h

theorem initial_tower_obj_succ_length :
    (s.initial_scheme_tower t).obj (s.toSchemeTowerOver.length + 1) = t.toSchemeTowerOver.obj 1 :=
  SchemeTowerOver.append_obj_length_succ s.toSchemeTowerOver t.toSchemeTowerOver

theorem append_obj_last (h : 0 < t.toSchemeTowerOver.length) :
    (s.initial_scheme_tower t).obj (s.toSchemeTowerOver.length + t.toSchemeTowerOver.length) =
      t.toSchemeTowerOver.obj t.toSchemeTowerOver.length :=
  SchemeTowerOver.append_object_terminal s.toSchemeTowerOver t.toSchemeTowerOver h

theorem initial_tower_iso_zero_hom :
    (s.initial_scheme_tower t).isoZero.hom =
      eqToHom (initial_append_obj_zero s t) ≫ s.toSchemeTowerOver.isoZero.hom := rfl

theorem append_map_of_lt {i : ℕ} (h : i < s.toSchemeTowerOver.length) :
    (s.initial_scheme_tower t).map i =
      eqToHom (initial_tower_obj_succ s t h) ≫ s.toSchemeTowerOver.map i ≫
        eqToHom (extend_obj_of_le_length s t (le_of_lt h)).symm :=
  SchemeTowerOver.append_map_of_lt_1 s.toSchemeTowerOver t.toSchemeTowerOver h

theorem concat_map_of_length_lt {i : ℕ} (h : s.toSchemeTowerOver.length < i) :
    (s.initial_scheme_tower t).map i =
      eqToHom (concat_obj_succ_of_length_lt s t h) ≫
        t.toSchemeTowerOver.map (i - s.toSchemeTowerOver.length) ≫
        eqToHom (concat_obj_of_length_lt_1 s t h).symm :=
  SchemeTowerOver.append_map_of_length_lt s.toSchemeTowerOver t.toSchemeTowerOver h

theorem concat_map_at_length :
    (s.initial_scheme_tower t).map s.toSchemeTowerOver.length =
      eqToHom (initial_tower_obj_succ_length s t) ≫ t.toSchemeTowerOver.map 0 ≫
        t.toSchemeTowerOver.isoZero.hom ≫
        eqToHom (extend_obj_of_le_length s t (le_refl s.toSchemeTowerOver.length)).symm :=
  SchemeTowerOver.append_tower_map_at_join s.toSchemeTowerOver t.toSchemeTowerOver

theorem append_center_of_lt_length {i : ℕ} (h : i < s.toSchemeTowerOver.length) :
    (s.initial_scheme_tower t).center i =
      (s.toSchemeTowerOver.center i).comap (eqToHom (extend_obj_of_le_length s t (le_of_lt h))) :=
  SchemeTowerOver.append_tower_center_of_lt s.toSchemeTowerOver t.toSchemeTowerOver h

theorem concat_center_of_length_lt {i : ℕ} (h : s.toSchemeTowerOver.length < i) :
    (s.initial_scheme_tower t).center i =
      (t.toSchemeTowerOver.center (i - s.toSchemeTowerOver.length)).comap
        (eqToHom (concat_obj_of_length_lt_1 s t h)) :=
  SchemeTowerOver.append_center_of_length_lt s.toSchemeTowerOver t.toSchemeTowerOver h

theorem append_center_at_length_2 :
    (s.initial_scheme_tower t).center s.toSchemeTowerOver.length =
      ((t.toSchemeTowerOver.center 0).comap t.toSchemeTowerOver.isoZero.inv).comap
        (eqToHom (extend_obj_of_le_length s t (le_refl s.toSchemeTowerOver.length))) :=
  SchemeTowerOver.append_center_at_length s.toSchemeTowerOver t.toSchemeTowerOver

def tower_projection (i : ℕ) : (s.initial_scheme_tower t).obj i ⟶ X :=
  if h : i ≤ s.toSchemeTowerOver.length then
    eqToHom (extend_obj_of_le_length s t h) ≫ s.proj i
  else
    eqToHom (concat_obj_of_length_lt_1 s t (not_le.1 h)) ≫ t.proj (i - s.toSchemeTowerOver.length) ≫
      s.proj s.toSchemeTowerOver.length

theorem extend_proj_of_le_length {i : ℕ} (h : i ≤ s.toSchemeTowerOver.length) :
    s.tower_projection t i = eqToHom (extend_obj_of_le_length s t h) ≫ s.proj i :=
  dif_pos h

theorem concat_proj_of_length_lt {i : ℕ} (h : s.toSchemeTowerOver.length < i) :
    s.tower_projection t i =
      eqToHom (concat_obj_of_length_lt_1 s t h) ≫ t.proj (i - s.toSchemeTowerOver.length) ≫
        s.proj s.toSchemeTowerOver.length :=
  dif_neg (not_le.2 h)

def initial_tower_ideal (i : ℕ) : ((s.initial_scheme_tower t).obj i).IdealSheafData :=
  if h : i ≤ s.toSchemeTowerOver.length then
    (s.ideal i).comap (eqToHom (extend_obj_of_le_length s t h))
  else
    (t.ideal (i - s.toSchemeTowerOver.length)).comap (eqToHom (concat_obj_of_length_lt_1 s t (not_le.1 h)))

theorem extend_ideal_of_le_length {i : ℕ} (h : i ≤ s.toSchemeTowerOver.length) :
    s.initial_tower_ideal t i = (s.ideal i).comap (eqToHom (extend_obj_of_le_length s t h)) :=
  dif_pos h

theorem concat_ideal_after_length {i : ℕ} (h : s.toSchemeTowerOver.length < i) :
    s.initial_tower_ideal t i =
      (t.ideal (i - s.toSchemeTowerOver.length)).comap (eqToHom (concat_obj_of_length_lt_1 s t h)) :=
  dif_neg (not_le.2 h)

private theorem comap_eq_to_hom_congr {A : Scheme.{u}} (F : ℕ → Scheme.{u})
    (G : ∀ n : ℕ, (F n).IdealSheafData) {i j : ℕ} (hij : i = j)
    (hi : A = F i) (hj : A = F j) :
    (G i).comap (eqToHom hi) = (G j).comap (eqToHom hj) := by
  subst hij
  rfl

theorem append_ideal_succ :
    s.initial_tower_ideal t (s.toSchemeTowerOver.length + 1) =
      (t.ideal 1).comap (eqToHom (initial_tower_obj_succ_length s t)) := by
  have hlt : s.toSchemeTowerOver.length < s.toSchemeTowerOver.length + 1 := Nat.lt_succ_self _
  refine (concat_ideal_after_length s t hlt).trans ?_
  exact comap_eq_to_hom_congr (fun n => t.toSchemeTowerOver.obj n)
    (fun n => t.ideal n) (by omega) (concat_obj_of_length_lt_1 s t hlt)
    (initial_tower_obj_succ_length s t)

def initial_tower_boundary (i : ℕ) : List ((s.initial_scheme_tower t).obj i).IdealSheafData :=
  if h : i ≤ s.toSchemeTowerOver.length then
    (s.boundary i).map (fun D => D.comap (eqToHom (extend_obj_of_le_length s t h)))
  else
    (t.boundary (i - s.toSchemeTowerOver.length)).map
      (fun D => D.comap (eqToHom (concat_obj_of_length_lt_1 s t (not_le.1 h))))

theorem extend_boundary_of_le {i : ℕ} (h : i ≤ s.toSchemeTowerOver.length) :
    s.initial_tower_boundary t i =
      (s.boundary i).map (fun D => D.comap (eqToHom (extend_obj_of_le_length s t h))) :=
  dif_pos h

theorem concat_boundary_of_length_lt {i : ℕ} (h : s.toSchemeTowerOver.length < i) :
    s.initial_tower_boundary t i =
      (t.boundary (i - s.toSchemeTowerOver.length)).map
        (fun D => D.comap (eqToHom (concat_obj_of_length_lt_1 s t h))) :=
  dif_neg (not_le.2 h)

private theorem boundary_comap_congr {A : Scheme.{u}}
    {F : ℕ → Scheme.{u}} (B : ∀ n : ℕ, List (F n).IdealSheafData) (i j : ℕ) (hij : i = j)
    (e : A = F i) (e' : A = F j) :
    (B i).map (fun D => D.comap (eqToHom e)) = (B j).map (fun D => D.comap (eqToHom e')) := by
  subst hij
  rfl

theorem append_boundary_succ :
    s.initial_tower_boundary t (s.toSchemeTowerOver.length + 1) =
      (t.boundary 1).map (fun D => D.comap (eqToHom (initial_tower_obj_succ_length s t))) := by
  have hlt : s.toSchemeTowerOver.length < s.toSchemeTowerOver.length + 1 := Nat.lt_succ_self _
  refine (concat_boundary_of_length_lt s t hlt).trans ?_
  exact boundary_comap_congr
    (A := (s.initial_scheme_tower t).obj (s.toSchemeTowerOver.length + 1))
    (F := fun n => t.toSchemeTowerOver.obj n) (fun n => t.boundary n)
    (s.toSchemeTowerOver.length + 1 - s.toSchemeTowerOver.length) 1 (by omega)
    (concat_obj_of_length_lt_1 s t hlt) (initial_tower_obj_succ_length s t)

theorem append_proj_zero : s.tower_projection t 0 = (s.initial_scheme_tower t).isoZero.hom := by
  rw [extend_proj_of_le_length s t (Nat.zero_le _), initial_tower_iso_zero_hom, s.proj_zero]

private theorem projection_congr (d : IdealSheafTowerWithProjections p I m E) {i j : ℕ} (h : i = j) :
    d.proj i = eqToHom (congrArg d.toSchemeTowerOver.obj h) ≫ d.proj j := by
  subst h
  simp

theorem append_proj_succ (i : ℕ) :
    s.tower_projection t (i + 1) = (s.initial_scheme_tower t).map i ≫ s.tower_projection t i := by
  rcases lt_trichotomy i s.toSchemeTowerOver.length with h | h | h
  · have h1 : i + 1 ≤ s.toSchemeTowerOver.length := by omega
    rw [extend_proj_of_le_length s t h1, append_map_of_lt s t             h, extend_proj_of_le_length s t (le_of_lt h),
      s.proj_succ i]
    simp
  · subst h
    have hlt : s.toSchemeTowerOver.length < s.toSchemeTowerOver.length + 1 := by omega
    have hsub : s.toSchemeTowerOver.length + 1 - s.toSchemeTowerOver.length = 1 := by omega
    have hp1 : t.proj 1 = t.toSchemeTowerOver.map 0 ≫ t.proj 0 := t.proj_succ 0
    rw [concat_proj_of_length_lt s t hlt, concat_map_at_length s t,
      extend_proj_of_le_length s t (le_refl s.toSchemeTowerOver.length),
      projection_congr t hsub, hp1, t.proj_zero]
    simp
  · have h1 : s.toSchemeTowerOver.length < i + 1 := by omega
    have hsub : i + 1 - s.toSchemeTowerOver.length = (i - s.toSchemeTowerOver.length) + 1 := by omega
    have hp1 : t.proj (i - s.toSchemeTowerOver.length + 1) =
        t.toSchemeTowerOver.map (i - s.toSchemeTowerOver.length) ≫ t.proj (i - s.toSchemeTowerOver.length) :=
      t.proj_succ _
    rw [concat_proj_of_length_lt s t h1, concat_map_of_length_lt s t             h, concat_proj_of_length_lt s t h,
      projection_congr t hsub, hp1]
    simp

theorem append_ideal_zero : s.initial_tower_ideal t 0 = I.comap (s.initial_scheme_tower t).isoZero.hom := by
  rw [extend_ideal_of_le_length s t (Nat.zero_le _), s.eq_zero_of_pderiv_closed, initial_tower_iso_zero_hom]
  exact (AlgebraicGeometry.Scheme.IdealSheafData.comap_comp ..).symm

private theorem comap_list_eq_to_hom_trans {A B C : Scheme.{u}} (h : A = B) (g : B ⟶ C)
    (L : List C.IdealSheafData) :
    (L.map (fun D => D.comap g)).map (fun D => D.comap (eqToHom h)) =
      L.map (fun D => D.comap (eqToHom h ≫ g)) := by
  subst h
  simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

theorem append_boundary_zero :
    s.initial_tower_boundary t 0 = E.map (fun D => D.comap (s.initial_scheme_tower t).isoZero.hom) := by
  rw [extend_boundary_of_le s t (Nat.zero_le _), initial_tower_iso_zero_hom, s.boundary_zero]
  exact comap_list_eq_to_hom_trans (extend_obj_of_le_length s t (Nat.zero_le _))
    s.toSchemeTowerOver.isoZero.hom E

theorem initial_tower_order_locus_subset (hinv : IdealSheafLocusInvariance.{u}) (i : ℕ)
    (hi : i < (s.initial_scheme_tower t).length) :
    (((s.initial_scheme_tower t).center i).support : Set ↥((s.initial_scheme_tower t).obj i)) ⊆
      order_at_least_locus (s.initial_tower_ideal t i) m := by
  have hi' : i < s.toSchemeTowerOver.length + t.toSchemeTowerOver.length := hi
  have hcomp : ∀ (V W T : Scheme.{u}) (f : V ⟶ W) (g : W ⟶ T) (J : T.IdealSheafData),
      J.comap (f ≫ g) = (J.comap g).comap f := by
    intro V W T f g J
    simp only [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  have key : ∀ (A B : Scheme.{u}) (hAB : A = B) (C K : B.IdealSheafData),
      ((C.support : Set ↥B) ⊆ order_at_least_locus K m) →
      (((C.comap (eqToHom hAB)).support : Set ↥A) ⊆ order_at_least_locus (K.comap (eqToHom hAB)) m) := by
    intro A B hAB C K h
    subst hAB
    simpa only [eqToHom_refl, AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using h
  have h_loc_8388 : ∀ (A B : Scheme.{u}) (e : A ≅ B) (C : A.IdealSheafData) (K : B.IdealSheafData),
      ((C.support : Set ↥A) ⊆ order_at_least_locus (K.comap e.hom) m) →
      (((C.comap e.inv).support : Set ↥B) ⊆ order_at_least_locus K m) := by
    intro A B e C K h
    have hK : (K.comap e.hom).comap e.inv = K := by
      rw [← hcomp, e.inv_hom_id, AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
    have h2 : order_at_least_locus ((K.comap e.hom).comap e.inv) m
        = ⇑e.inv.base ⁻¹' order_at_least_locus (K.comap e.hom) m :=
      hinv.order_at_least_locus_comap_smooth e.symm (K.comap e.hom) m
    rw [hK] at h2
    have hsupp : ((C.comap e.inv).support : Set ↥B) = ⇑e.inv.base ⁻¹' (C.support : Set ↥A) := by
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
    rw [hsupp, h2]
    exact Set.preimage_mono h
  rcases lt_trichotomy i s.toSchemeTowerOver.length with h | h | h
  · rw [append_center_of_lt_length s t h, extend_ideal_of_le_length s t (le_of_lt h)]
    exact key _ _ (extend_obj_of_le_length s t (le_of_lt h)) (s.toSchemeTowerOver.center i) (s.ideal i)
      (s.invariant_boundary_lt_eq i h)
  · subst h
    have exc_101 : 0 < t.toSchemeTowerOver.length := by omega
    have hb := t.invariant_boundary_lt_eq 0 exc_101
    rw [t.eq_zero_of_pderiv_closed] at hb
    have hbase := h_loc_8388 _ _ t.toSchemeTowerOver.isoZero (t.toSchemeTowerOver.center 0)
      (s.ideal s.toSchemeTowerOver.length) hb
    rw [append_center_at_length_2 s t,
      extend_ideal_of_le_length s t (le_refl s.toSchemeTowerOver.length)]
    exact key _ _ (extend_obj_of_le_length s t (le_refl s.toSchemeTowerOver.length))
      ((t.toSchemeTowerOver.center 0).comap t.toSchemeTowerOver.isoZero.inv)
      (s.ideal s.toSchemeTowerOver.length) hbase
  · have hsub : i - s.toSchemeTowerOver.length < t.toSchemeTowerOver.length := by omega
    rw [concat_center_of_length_lt s t h, concat_ideal_after_length s t h]
    exact key _ _ (concat_obj_of_length_lt_1 s t h)
      (t.toSchemeTowerOver.center (i - s.toSchemeTowerOver.length))
      (t.ideal (i - s.toSchemeTowerOver.length))
      (t.invariant_boundary_lt_eq (i - s.toSchemeTowerOver.length) hsub)

private theorem smooth_append_center (hinv : IdealSheafLocusInvariance.{u}) (i : ℕ)
    (hi : i < (s.initial_scheme_tower t).length) :
    AlgebraicGeometry.Smooth
      (((s.initial_scheme_tower t).center i).subschemeι ≫ s.tower_projection t i ≫ p) := by
  have hi' : i < s.toSchemeTowerOver.length + t.toSchemeTowerOver.length := hi
  rcases lt_trichotomy i s.toSchemeTowerOver.length with h | h | h
  · rw [extend_proj_of_le_length s t (le_of_lt h), append_center_of_lt_length s t h]
    have hA := hinv.scheme_pair_condition (s.proj i ≫ p)
      (eqToIso (extend_obj_of_le_length s t (le_of_lt h))) (s.toSchemeTowerOver.center i)
      (s.smooth_boundary_strata i h)
    simpa only [eqToIso.hom, Category.assoc] using hA
  · subst h
    have exc_101 : 0 < t.toSchemeTowerOver.length := by omega
    have eval2_smul_of_is_homogeneous := t.smooth_boundary_strata 0 exc_101
    rw [t.proj_zero] at eval2_smul_of_is_homogeneous
    have hT := hinv.scheme_pair_condition
      (t.toSchemeTowerOver.isoZero.hom ≫ s.proj s.toSchemeTowerOver.length ≫ p)
      t.toSchemeTowerOver.isoZero.symm (t.toSchemeTowerOver.center 0) eval2_smul_of_is_homogeneous
    simp only [Iso.symm_hom, Iso.inv_hom_id_assoc] at hT
    rw [extend_proj_of_le_length s t (le_refl s.toSchemeTowerOver.length), append_center_at_length_2 s t]
    have hB := hinv.scheme_pair_condition (s.proj s.toSchemeTowerOver.length ≫ p)
      (eqToIso (extend_obj_of_le_length s t (le_refl s.toSchemeTowerOver.length)))
      ((t.toSchemeTowerOver.center 0).comap t.toSchemeTowerOver.isoZero.inv) hT
    simpa only [eqToIso.hom, Category.assoc] using hB
  · rw [concat_proj_of_length_lt s t h, concat_center_of_length_lt s t h]
    have hC := hinv.scheme_pair_condition
      (t.proj (i - s.toSchemeTowerOver.length) ≫ s.proj s.toSchemeTowerOver.length ≫ p)
      (eqToIso (concat_obj_of_length_lt_1 s t h))
      (t.toSchemeTowerOver.center (i - s.toSchemeTowerOver.length))
      (t.smooth_boundary_strata (i - s.toSchemeTowerOver.length) (by omega))
    simpa only [eqToIso.hom, Category.assoc] using hC

private theorem comap_iso_hom_inv_3 {A B : Scheme.{u}} (e : A ≅ B)
    (D : B.IdealSheafData) : (D.comap e.hom).comap e.inv = D := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.inv_hom_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

private theorem map_comap_iso_hom_inv {A B : Scheme.{u}} (e : A ≅ B)
    (F : List B.IdealSheafData) :
    ((F.map fun D => D.comap e.hom).map fun D => D.comap e.inv) = F := by
  induction F with
  | nil => rfl
  | cons D L ih => simp only [List.map_cons, ih, comap_iso_hom_inv_3]

private theorem boundary_resolution_transport {K : Type u} [Field K] {A B : Scheme.{u}}
    (h : A = B) (q : B ⟶ Spec (CommRingCat.of K)) (Z : B.IdealSheafData)
    (F : List B.IdealSheafData) (int_109 : boundary_resolution_condition q Z F) :
    boundary_resolution_condition (eqToHom h ≫ q) (Z.comap (eqToHom h))
      (F.map fun D => D.comap (eqToHom h)) := by
  subst h
  simpa [AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using int_109

private theorem boundary_resolution_of_iso_1 {K : Type u} [Field K] {A B : Scheme.{u}}
    (hinv : IdealSheafLocusInvariance.{u}) (e : A ≅ B) (q : B ⟶ Spec (CommRingCat.of K))
    (Z : A.IdealSheafData) (F : List B.IdealSheafData)
    (int_109 : boundary_resolution_condition (e.hom ≫ q) Z (F.map fun D => D.comap e.hom)) :
    boundary_resolution_condition q (Z.comap e.inv) F := by
  have h2 := hinv.ideal_condition_smooth_pullback (e.hom ≫ q) e.symm Z (F.map fun D => D.comap e.hom) int_109
  rw [Iso.symm_hom, Iso.inv_hom_id_assoc, map_comap_iso_hom_inv e F] at h2
  exact h2

private theorem append_boundary_resolution (hinv : IdealSheafLocusInvariance.{u}) (i : ℕ)
    (hi : i < (s.initial_scheme_tower t).length) :
    boundary_resolution_condition (s.tower_projection t i ≫ p) ((s.initial_scheme_tower t).center i)
      (s.initial_tower_boundary t i) := by
  have hlen : i < s.toSchemeTowerOver.length + t.toSchemeTowerOver.length := hi
  rcases lt_trichotomy i s.toSchemeTowerOver.length with h | h | h
  · rw [extend_proj_of_le_length s t (le_of_lt h), append_center_of_lt_length s t h,
      extend_boundary_of_le s t (le_of_lt h)]
    simp only [Category.assoc]
    exact boundary_resolution_transport (extend_obj_of_le_length s t (le_of_lt h)) (s.proj i ≫ p)
      (s.toSchemeTowerOver.center i) (s.boundary i) (s.boundary_open_subscheme_property i h)
  · subst h
    have ht : 0 < t.toSchemeTowerOver.length := by omega
    have H0 := t.boundary_open_subscheme_property 0 ht
    rw [t.proj_zero, t.boundary_zero] at H0
    have H1 := boundary_resolution_of_iso_1 hinv t.toSchemeTowerOver.isoZero
      (s.proj s.toSchemeTowerOver.length ≫ p) (t.toSchemeTowerOver.center 0)
      (s.boundary s.toSchemeTowerOver.length) H0
    rw [extend_proj_of_le_length s t (le_refl s.toSchemeTowerOver.length), append_center_at_length_2 s t,
      extend_boundary_of_le s t (le_refl s.toSchemeTowerOver.length)]
    simp only [Category.assoc]
    exact boundary_resolution_transport
      (extend_obj_of_le_length s t (le_refl s.toSchemeTowerOver.length))
      (s.proj s.toSchemeTowerOver.length ≫ p)
      ((t.toSchemeTowerOver.center 0).comap t.toSchemeTowerOver.isoZero.inv)
      (s.boundary s.toSchemeTowerOver.length) H1
  · have hsub : i - s.toSchemeTowerOver.length < t.toSchemeTowerOver.length := by omega
    rw [concat_proj_of_length_lt s t h, concat_center_of_length_lt s t h, concat_boundary_of_length_lt                      s t h]
    simp only [Category.assoc]
    exact boundary_resolution_transport (concat_obj_of_length_lt_1 s t h)
      (t.proj (i - s.toSchemeTowerOver.length) ≫ s.proj s.toSchemeTowerOver.length ≫ p)
      (t.toSchemeTowerOver.center (i - s.toSchemeTowerOver.length))
      (t.boundary (i - s.toSchemeTowerOver.length))
      (t.boundary_open_subscheme_property (i - s.toSchemeTowerOver.length) hsub)

private theorem comap_iso_inv_hom_1 {A B : Scheme.{u}} (e : A ≅ B) (D : A.IdealSheafData) :
    (D.comap e.inv).comap e.hom = D := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.hom_inv_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

private theorem pullback_power_identity_transport {A A' B B' : Scheme.{u}} (eA : A = A')
    (eB : B = B') (g : A' ⟶ B') (Z J : B'.IdealSheafData) (J' : A'.IdealSheafData) (n : ℕ)
    (h : pullback_ideal_sheaf g Z ^ n * J' = J.comap g) :
    pullback_ideal_sheaf (eqToHom eA ≫ g ≫ eqToHom eB.symm) (Z.comap (eqToHom eB)) ^ n *
        J'.comap (eqToHom eA) =
      (J.comap (eqToHom eB)).comap (eqToHom eA ≫ g ≫ eqToHom eB.symm) := by
  subst eA
  subst eB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  exact h

theorem initial_tower_ideal_succ (h_arg_6652 : IdealSheafLocusInvariance.{u}) (i : ℕ)
    (hi : i < (s.initial_scheme_tower t).length) :
    pullback_ideal_sheaf ((s.initial_scheme_tower t).map i) ((s.initial_scheme_tower t).center i) ^ m *
        s.initial_tower_ideal t (i + 1) =
      (s.initial_tower_ideal t i).comap ((s.initial_scheme_tower t).map i) := by
  have hi' : i < s.toSchemeTowerOver.length + t.toSchemeTowerOver.length := hi
  rcases lt_trichotomy i s.toSchemeTowerOver.length with h | h | h
  · have h1 : i + 1 ≤ s.toSchemeTowerOver.length := h
    rw [append_map_of_lt s t h, append_center_of_lt_length s t h, extend_ideal_of_le_length s t h1,
      extend_ideal_of_le_length s t (le_of_lt h)]
    exact pullback_power_identity_transport (initial_tower_obj_succ s t h)
      (extend_obj_of_le_length s t (le_of_lt h)) (s.toSchemeTowerOver.map i) (s.toSchemeTowerOver.center i)
      (s.ideal i) (s.ideal (i + 1)) m (s.boundary_index_lt_1 i h)
  · subst h
    have exc_101 : 0 < t.toSchemeTowerOver.length := by omega
    have h_loc_9143 : pullback_ideal_sheaf (t.toSchemeTowerOver.map 0 ≫ t.toSchemeTowerOver.isoZero.hom)
        ((t.toSchemeTowerOver.center 0).comap t.toSchemeTowerOver.isoZero.inv) ^ m * t.ideal 1 =
        (s.ideal s.toSchemeTowerOver.length).comap
          (t.toSchemeTowerOver.map 0 ≫ t.toSchemeTowerOver.isoZero.hom) := by
      rw [ideal_sheaf_pullback_eq_comap,
        AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
        AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
        comap_iso_inv_hom_1 t.toSchemeTowerOver.isoZero (t.toSchemeTowerOver.center 0),
        ← t.eq_zero_of_pderiv_closed]
      simpa only [ideal_sheaf_pullback_eq_comap, zero_add] using t.boundary_index_lt_1 0 exc_101
    rw [concat_map_at_length s t, append_center_at_length_2 s t,
      append_ideal_succ s t, extend_ideal_of_le_length s t (le_refl s.toSchemeTowerOver.length),
      ← Category.assoc (t.toSchemeTowerOver.map 0) t.toSchemeTowerOver.isoZero.hom]
    exact pullback_power_identity_transport (initial_tower_obj_succ_length s t)
      (extend_obj_of_le_length s t (le_refl s.toSchemeTowerOver.length))
      (t.toSchemeTowerOver.map 0 ≫ t.toSchemeTowerOver.isoZero.hom)
      ((t.toSchemeTowerOver.center 0).comap t.toSchemeTowerOver.isoZero.inv)
      (s.ideal s.toSchemeTowerOver.length) (t.ideal 1) m h_loc_9143
  · have h1 : s.toSchemeTowerOver.length < i + 1 := by omega
    have hsub : i - s.toSchemeTowerOver.length < t.toSchemeTowerOver.length := by omega
    have hidx : s.initial_tower_ideal t (i + 1) =
        (t.ideal (i - s.toSchemeTowerOver.length + 1)).comap
          (eqToHom (concat_obj_succ_of_length_lt s t h))             := by
      rw [concat_ideal_after_length s t h1]
      exact comap_eq_to_hom_congr (fun n => t.toSchemeTowerOver.obj   n)
        (fun n => t.ideal n) (by omega) (concat_obj_of_length_lt_1 s t h1)
        (concat_obj_succ_of_length_lt s t h)
    rw [concat_map_of_length_lt s t h, concat_center_of_length_lt                  s t h, hidx, concat_ideal_after_length s t h]
    exact pullback_power_identity_transport (concat_obj_succ_of_length_lt                      s t h)
      (concat_obj_of_length_lt_1 s t h)
      (t.toSchemeTowerOver.map (i - s.toSchemeTowerOver.length))
      (t.toSchemeTowerOver.center (i - s.toSchemeTowerOver.length))
      (t.ideal (i - s.toSchemeTowerOver.length))
      (t.ideal (i - s.toSchemeTowerOver.length + 1)) m
      (t.boundary_index_lt_1 (i - s.toSchemeTowerOver.length) hsub)

private theorem transformed_boundary_transport {A A' B B' : Scheme.{u}}
    (hA : A = A') (hB : B = B') (f : A' ⟶ B') (Z : B'.IdealSheafData)
    (MinimalPole : List B'.IdealSheafData) (h_arg_9927 : List A'.IdealSheafData)
    (hL : h_arg_9927 = MinimalPole.map (transform_ideal_sheaf f Z) ++ [pullback_ideal_sheaf f Z]) :
    h_arg_9927.map (fun D => D.comap (eqToHom hA)) =
      (MinimalPole.map (fun D => D.comap (eqToHom hB))).map
          (transform_ideal_sheaf (eqToHom hA ≫ f ≫ eqToHom hB.symm) (Z.comap (eqToHom hB))) ++
        [pullback_ideal_sheaf (eqToHom hA ≫ f ≫ eqToHom hB.symm) (Z.comap (eqToHom hB))] := by
  subst hA
  subst hB
  subst hL
  simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

private theorem boundary_transport_iso (hinv : IdealSheafLocusInvariance.{u}) {A B C : Scheme.{u}}
    (f : A ⟶ B) (e : B ≅ C) (Z : B.IdealSheafData) (MinimalPole : List C.IdealSheafData)
    (h_arg_9927 : List A.IdealSheafData)
    (coefficient_norm_4 : h_arg_9927 = (MinimalPole.map (fun D => D.comap e.hom)).map (transform_ideal_sheaf f Z) ++
      [pullback_ideal_sheaf f Z]) :
    h_arg_9927 = MinimalPole.map (transform_ideal_sheaf (f ≫ e.hom) (Z.comap e.inv)) ++
      [pullback_ideal_sheaf (f ≫ e.hom) (Z.comap e.inv)] := by
  have int_109 : (Z.comap e.inv).comap e.hom = Z := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.hom_inv_id,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  have h_loc_24996 : (transform_ideal_sheaf f Z) ∘ (fun D : C.IdealSheafData => D.comap e.hom) =
      transform_ideal_sheaf (f ≫ e.hom) (Z.comap e.inv) := by
    funext D
    show transform_ideal_sheaf f Z (D.comap e.hom) =
      transform_ideal_sheaf (f ≫ e.hom) (Z.comap e.inv) D
    rw [hinv.iso_compatibility f e (Z.comap e.inv) D, int_109]
  have h_loc_16384 : pullback_ideal_sheaf (f ≫ e.hom) (Z.comap e.inv) = pullback_ideal_sheaf f Z := by
    rw [ideal_sheaf_pullback_eq_comap, ideal_sheaf_pullback_eq_comap,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, int_109]
  rw [coefficient_norm_4, List.map_map, h_loc_24996, h_loc_16384]

private theorem append_boundary_step (hinv : IdealSheafLocusInvariance.{u}) (i : ℕ)
    (hi : i < (s.initial_scheme_tower t).length) :
    s.initial_tower_boundary t (i + 1) =
      (s.initial_tower_boundary t i).map
          (transform_ideal_sheaf ((s.initial_scheme_tower t).map i) ((s.initial_scheme_tower t).center i)) ++
        [pullback_ideal_sheaf ((s.initial_scheme_tower t).map i) ((s.initial_scheme_tower t).center i)] := by
  have hi' : i < s.toSchemeTowerOver.length + t.toSchemeTowerOver.length := hi
  rcases lt_trichotomy i s.toSchemeTowerOver.length with h | h | h
  · have h1 : i + 1 ≤ s.toSchemeTowerOver.length := by omega
    rw [extend_boundary_of_le s t h1, extend_boundary_of_le                 s t (le_of_lt h),
      append_map_of_lt s t h, append_center_of_lt_length                    s t h]
    exact transformed_boundary_transport (initial_tower_obj_succ                      s t h)
      (extend_obj_of_le_length s t (le_of_lt h)) (s.toSchemeTowerOver.map i) (s.toSchemeTowerOver.center i)
      (s.boundary i) (s.boundary (i + 1)) (s.local_index_lt i h)
  · subst h
    have exc_101 : 0 < t.toSchemeTowerOver.length := by omega
    have hbs : t.boundary 1 =
        (t.boundary 0).map
            (transform_ideal_sheaf (t.toSchemeTowerOver.map 0) (t.toSchemeTowerOver.center 0)) ++
          [pullback_ideal_sheaf (t.toSchemeTowerOver.map 0) (t.toSchemeTowerOver.center 0)] :=
      t.local_index_lt 0 exc_101
    have coefficient_norm_4 : t.boundary 1 =
        ((s.boundary s.toSchemeTowerOver.length).map
            (fun D => D.comap t.toSchemeTowerOver.isoZero.hom)).map
            (transform_ideal_sheaf (t.toSchemeTowerOver.map 0) (t.toSchemeTowerOver.center 0)) ++
          [pullback_ideal_sheaf (t.toSchemeTowerOver.map 0) (t.toSchemeTowerOver.center 0)] := by
      rw [hbs, t.boundary_zero]
    have hb1 := boundary_transport_iso hinv (t.toSchemeTowerOver.map 0) t.toSchemeTowerOver.isoZero
      (t.toSchemeTowerOver.center 0) (s.boundary s.toSchemeTowerOver.length) (t.boundary 1) coefficient_norm_4
    rw [append_boundary_succ s t,
      extend_boundary_of_le s t (le_refl s.toSchemeTowerOver.length),
      concat_map_at_length s t, append_center_at_length_2 s t,
      ← Category.assoc (t.toSchemeTowerOver.map 0) t.toSchemeTowerOver.isoZero.hom]
    exact transformed_boundary_transport (initial_tower_obj_succ_length s t)
      (extend_obj_of_le_length s t (le_refl s.toSchemeTowerOver.length))
      (t.toSchemeTowerOver.map 0 ≫ t.toSchemeTowerOver.isoZero.hom)
      ((t.toSchemeTowerOver.center 0).comap t.toSchemeTowerOver.isoZero.inv)
      (s.boundary s.toSchemeTowerOver.length) (t.boundary 1) hb1
  · have hlt : i - s.toSchemeTowerOver.length < t.toSchemeTowerOver.length := by omega
    have hsucc : s.toSchemeTowerOver.length < i + 1 := by omega
    have hidx : i + 1 - s.toSchemeTowerOver.length = i - s.toSchemeTowerOver.length + 1 := by omega
    rw [concat_boundary_of_length_lt s t hsucc, concat_boundary_of_length_lt s t h,
      concat_map_of_length_lt s t h, concat_center_of_length_lt s t h,
      boundary_comap_congr (A := (s.initial_scheme_tower t).obj (i + 1))
        (F := t.toSchemeTowerOver.obj) t.boundary
        (i + 1 - s.toSchemeTowerOver.length) (i - s.toSchemeTowerOver.length + 1) hidx
        (concat_obj_of_length_lt_1 s t hsucc) (concat_obj_succ_of_length_lt s t h)]
    exact transformed_boundary_transport (concat_obj_succ_of_length_lt s                                      t h)
      (concat_obj_of_length_lt_1 s t h) (t.toSchemeTowerOver.map (i - s.toSchemeTowerOver.length))
      (t.toSchemeTowerOver.center (i - s.toSchemeTowerOver.length))
      (t.boundary (i - s.toSchemeTowerOver.length))
      (t.boundary (i - s.toSchemeTowerOver.length + 1))
      (t.local_index_lt (i - s.toSchemeTowerOver.length) hlt)

def append_reindexed_tower_maps (hinv : IdealSheafLocusInvariance.{u}) : IdealSheafTowerWithProjections p I m E where
  toSchemeTowerOver := s.initial_scheme_tower t
  proj := s.tower_projection t
  proj_zero := append_proj_zero s t
  proj_succ := append_proj_succ s t
  ideal := s.initial_tower_ideal t
  boundary := s.initial_tower_boundary t
  eq_zero_of_pderiv_closed := append_ideal_zero s t
  boundary_zero := append_boundary_zero s t
  invariant_boundary_lt_eq := fun i hi => initial_tower_order_locus_subset s t hinv i hi
  smooth_boundary_strata := fun i hi => smooth_append_center s t hinv i hi
  boundary_open_subscheme_property := fun i hi => append_boundary_resolution s t hinv i hi
  boundary_index_lt_1 := fun i hi => initial_tower_ideal_succ s t hinv i hi
  local_index_lt := fun i hi => append_boundary_step s t hinv i hi

@[simp]
theorem append_underlying_tower (hinv : IdealSheafLocusInvariance.{u}) :
    (s.append_reindexed_tower_maps t hinv).toSchemeTowerOver = s.initial_scheme_tower t := rfl

@[simp]
theorem append_length (hinv : IdealSheafLocusInvariance.{u}) :
    (s.append_reindexed_tower_maps t hinv).toSchemeTowerOver.length =
      s.toSchemeTowerOver.length + t.toSchemeTowerOver.length := rfl

@[simp]
theorem boundary_tower_append_length (hinv : IdealSheafLocusInvariance.{u}) :
    (s.append_reindexed_tower_maps t hinv).boundary_tower_of_maximal.toBlowupSequence_1.length =
      s.toSchemeTowerOver.length + t.toSchemeTowerOver.length := rfl

theorem append_tower_proj (hinv : IdealSheafLocusInvariance.{u}) (i : ℕ) :
    (s.append_reindexed_tower_maps t hinv).proj i = s.tower_projection t i := rfl

theorem append_ideal_eq (hinv : IdealSheafLocusInvariance.{u}) (i : ℕ) :
    (s.append_reindexed_tower_maps t hinv).ideal i = s.initial_tower_ideal t i := rfl

theorem append_tower_boundary (hinv : IdealSheafLocusInvariance.{u}) (i : ℕ) :
    (s.append_reindexed_tower_maps t hinv).boundary i = s.initial_tower_boundary t i := rfl

theorem append_tower_obj_of_le (hinv : IdealSheafLocusInvariance.{u}) {i : ℕ} (h : i ≤ s.toSchemeTowerOver.length) :
    (s.append_reindexed_tower_maps t hinv).toSchemeTowerOver.obj i = s.toSchemeTowerOver.obj i :=
  extend_obj_of_le_length s t h

theorem append_tower_obj_of_gt (hinv : IdealSheafLocusInvariance.{u}) {i : ℕ} (h : s.toSchemeTowerOver.length < i) :
    (s.append_reindexed_tower_maps t hinv).toSchemeTowerOver.obj i =
      t.toSchemeTowerOver.obj (i - s.toSchemeTowerOver.length) :=
  concat_obj_of_length_lt_1 s t h

theorem append_object_terminal (hinv : IdealSheafLocusInvariance.{u}) (h : 0 < t.toSchemeTowerOver.length) :
    (s.append_reindexed_tower_maps t hinv).toSchemeTowerOver.obj
        (s.toSchemeTowerOver.length + t.toSchemeTowerOver.length) =
      t.toSchemeTowerOver.obj t.toSchemeTowerOver.length :=
  append_obj_last s t h

theorem concat_terminal_ideal (hinv : IdealSheafLocusInvariance.{u}) (h : 0 < t.toSchemeTowerOver.length) :
    (s.append_reindexed_tower_maps t hinv).ideal (s.toSchemeTowerOver.length + t.toSchemeTowerOver.length) =
      (t.ideal t.toSchemeTowerOver.length).comap (eqToHom (append_obj_last s t h)) := by
  have hgt : s.toSchemeTowerOver.length < s.toSchemeTowerOver.length + t.toSchemeTowerOver.length := by omega
  have key : s.initial_tower_ideal t (s.toSchemeTowerOver.length + t.toSchemeTowerOver.length) =
      (t.ideal t.toSchemeTowerOver.length).comap (eqToHom (append_obj_last s t h)) := by
    rw [concat_ideal_after_length s t hgt]
    exact comap_eq_to_hom_congr (fun n => t.toSchemeTowerOver.obj n)
      (fun n => t.ideal n) (by omega) (concat_obj_of_length_lt_1 s t hgt)
      (append_obj_last s t h)
  exact key

theorem append_terminal_boundary (hinv : IdealSheafLocusInvariance.{u}) (h : 0 < t.toSchemeTowerOver.length) :
    (s.append_reindexed_tower_maps t hinv).boundary (s.toSchemeTowerOver.length + t.toSchemeTowerOver.length) =
      (t.boundary t.toSchemeTowerOver.length).map
        (fun D => D.comap (eqToHom (append_obj_last s t h))) := by
  have hgt : s.toSchemeTowerOver.length < s.toSchemeTowerOver.length + t.toSchemeTowerOver.length := by omega
  show s.initial_tower_boundary t (s.toSchemeTowerOver.length + t.toSchemeTowerOver.length) =
      (t.boundary t.toSchemeTowerOver.length).map
        (fun D => D.comap (eqToHom (append_obj_last s t h)))
  refine (concat_boundary_of_length_lt s t hgt).trans ?_
  exact boundary_comap_congr
    (A := (s.initial_scheme_tower t).obj (s.toSchemeTowerOver.length + t.toSchemeTowerOver.length))
    (F := fun n => t.toSchemeTowerOver.obj n) (fun n => t.boundary n)
    (s.toSchemeTowerOver.length + t.toSchemeTowerOver.length - s.toSchemeTowerOver.length)
    t.toSchemeTowerOver.length (by omega)
    (concat_obj_of_length_lt_1 s t hgt) (append_obj_last s t h)

end IdealSheafTowerWithProjections

end SchemeGeometry_7

end
