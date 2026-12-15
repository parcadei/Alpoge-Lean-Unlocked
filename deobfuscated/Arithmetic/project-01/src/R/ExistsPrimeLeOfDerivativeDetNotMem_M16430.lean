import Mathlib
import R.LiftUnique_M92452
import R.TransitionIsBlowup_M98547
import R.FlatBaseChangeCompatible_M04576
import R.MemSupportComapOfMemSupport_M17658
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

namespace SchemeGeometry_7

namespace SchemeTowerOver

variable {X : Scheme.{u}}

def exists_prime_le_of_derivative_det_not_mem (d : SchemeTowerOver X) {i i' : ℕ} (h : i ≤ i') : d.obj i' ⟶ d.obj i :=
  d.blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem h

theorem tower_of_centers_descend (d : SchemeTowerOver X) {i i' : ℕ} (h : i ≤ i') :
    d.blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem h = d.exists_prime_le_of_derivative_det_not_mem h := rfl

theorem transition_comp (d : SchemeTowerOver X) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    d.exists_prime_le_of_derivative_det_not_mem hjl ≫ d.exists_prime_le_of_derivative_det_not_mem hij = d.exists_prime_le_of_derivative_det_not_mem (hij.trans hjl) :=
  d.blowup_sequence_of_tower_with_centers.transition_comp_1 hij hjl

theorem transition_refl (d : SchemeTowerOver X) (i : ℕ) : d.exists_prime_le_of_derivative_det_not_mem (le_refl i) = 𝟙 (d.obj i) := by
  exact d.blowup_sequence_of_tower_with_centers.transition_self_eq_identity (le_refl i)

theorem transition_succ_eq_map (d : SchemeTowerOver X) (i : ℕ) : d.exists_prime_le_of_derivative_det_not_mem (Nat.le_succ i) = d.map i := by
  have h1 : d.blowup_sequence_of_tower_with_centers.transition_map i = d.map i := d.tower_of_centers_transition_map i
  have h2 : d.blowup_sequence_of_tower_with_centers.transition_map i = d.blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem (Nat.le_succ i) :=
    d.blowup_sequence_of_tower_with_centers.transition_map_eq_descend i
  exact h2.symm.trans h1

@[reassoc]
theorem descend_zero_comp_iso (d : SchemeTowerOver X) (n : ℕ) :
    d.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le n) ≫ d.isoZero.hom = d.proj n := by
  have h := d.blowup_sequence_of_tower_with_centers.structure_morphism_eq_descend n
  rw [SchemeTowerOver.structure_morphism_eq_proj, SchemeTowerOver.tower_of_centers_descend, SchemeTowerOver.tower_of_centers_iso_zero] at h
  exact h.symm

private theorem append_obj_length_add_zero (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length)) :
    (s.append_reindexed_tower_maps t).obj (s.length + 0) = s.obj s.length := by
  have h : s.length + 0 ≤ s.length := le_of_eq (Nat.add_zero _)
  exact (append_tower_obj_of_le s t h).trans (congrArg s.obj (Nat.add_zero _))

private theorem append_obj_add_succ (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (i : ℕ) : (s.append_reindexed_tower_maps t).obj (s.length + (i + 1)) = t.obj (i + 1) := by
  have h : s.length < s.length + (i + 1) := by omega
  have h2 : s.length + (i + 1) - s.length = i + 1 := by omega
  rw [append_tower_obj_of_gt s t h, h2]

def append_obj_add_iso (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length)) :
    ∀ i : ℕ, (s.append_reindexed_tower_maps t).obj (s.length + i) ≅ t.obj i
  | 0 => eqToIso (append_obj_length_add_zero s t) ≪≫ t.isoZero.symm
  | (i + 1) => eqToIso (append_obj_add_succ s t i)

private theorem tower_map_zero_cancel_iso {Y : Scheme.{u}} (d : SchemeTowerOver Y) {U V : Scheme.{u}}
    (h1 : U = d.obj 1) (h2 : Y = V) (h3 : V = Y) (h4 : U = d.obj 1) :
    (eqToHom h1 ≫ d.map 0 ≫ d.isoZero.hom ≫ eqToHom h2) ≫ eqToHom h3 ≫ d.isoZero.inv =
      eqToHom h4 ≫ d.map 0 := by
  subst h2
  simp

private theorem tower_map_transport_1 {Y : Scheme.{u}} (d : SchemeTowerOver Y) {a b : ℕ} (hab : a = b)
    {U V : Scheme.{u}} (hU : U = d.obj (a + 1)) (hV : V = d.obj a)
    (e1 : V = d.obj b) (e2 : U = d.obj (b + 1)) :
    (eqToHom hU ≫ d.map a ≫ eqToHom hV.symm) ≫ eqToHom e1 = eqToHom e2 ≫ d.map b := by
  subst hab
  subst hU
  subst hV
  simp

private theorem append_map_seam (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length)) :
    (s.append_reindexed_tower_maps t).map s.length ≫ (append_obj_add_iso s t 0).hom =
      (append_obj_add_iso s t 1).hom ≫ t.map 0 := by
  rw [append_tower_map_at_join s t]
  exact tower_map_zero_cancel_iso t (append_obj_length_succ s t)
    (append_tower_obj_of_le s t (le_refl s.length)).symm (append_obj_length_add_zero s t)
    (append_obj_add_succ s t 0)

private theorem append_map_succ (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length)) (k : ℕ) :
    (s.append_reindexed_tower_maps t).map (s.length + (k + 1)) ≫ (append_obj_add_iso s t (k + 1)).hom =
      (append_obj_add_iso s t (k + 1 + 1)).hom ≫ t.map (k + 1) := by
  have hgt : s.length < s.length + (k + 1) := by omega
  have hab : s.length + (k + 1) - s.length = k + 1 := by omega
  rw [append_map_of_length_lt s t hgt]
  exact tower_map_transport_1 t hab (append_obj_succ_of_length_lt s t hgt) (append_tower_obj_of_gt s t hgt)
    (append_obj_add_succ s t k) (append_obj_add_succ s t (k + 1))

@[reassoc]
theorem append_map_add (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length)) (i : ℕ) :
    (s.append_reindexed_tower_maps t).map (s.length + i) ≫ (append_obj_add_iso s t i).hom =
      (append_obj_add_iso s t (i + 1)).hom ≫ t.map i := by
  cases i with
  | zero => exact append_map_seam s t
  | succ k => exact append_map_succ s t k

@[reassoc]
theorem append_descend_add (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length)) {i i' : ℕ}
    (h : i ≤ i') :
    (s.append_reindexed_tower_maps t).exists_prime_le_of_derivative_det_not_mem (Nat.add_le_add_left h s.length) ≫ (append_obj_add_iso s t i).hom =
      (append_obj_add_iso s t i').hom ≫ t.exists_prime_le_of_derivative_det_not_mem h := by
  induction i', h using Nat.le_induction with
  | base =>
      rw [transition_refl, transition_refl, Category.id_comp, Category.comp_id]
  | succ n hn ih =>
      have e1 : (s.append_reindexed_tower_maps t).exists_prime_le_of_derivative_det_not_mem (Nat.le_succ (s.length + n)) ≫
            (s.append_reindexed_tower_maps t).exists_prime_le_of_derivative_det_not_mem (Nat.add_le_add_left hn s.length) =
          (s.append_reindexed_tower_maps t).exists_prime_le_of_derivative_det_not_mem (Nat.add_le_add_left (Nat.le_succ_of_le hn) s.length) :=
        (s.append_reindexed_tower_maps t).transition_comp (Nat.add_le_add_left hn s.length) (Nat.le_succ (s.length + n))
      have e2 : (s.append_reindexed_tower_maps t).exists_prime_le_of_derivative_det_not_mem (Nat.le_succ (s.length + n)) =
          (s.append_reindexed_tower_maps t).map (s.length + n) :=
        (s.append_reindexed_tower_maps t).transition_succ_eq_map (s.length + n)
      have spe_100 : t.exists_prime_le_of_derivative_det_not_mem (Nat.le_succ n) ≫ t.exists_prime_le_of_derivative_det_not_mem hn = t.exists_prime_le_of_derivative_det_not_mem (Nat.le_succ_of_le hn) :=
        t.transition_comp hn (Nat.le_succ n)
      have finite_prime_condition_of_max_valuation_diff : t.exists_prime_le_of_derivative_det_not_mem (Nat.le_succ n) = t.map n := t.transition_succ_eq_map n
      calc (s.append_reindexed_tower_maps t).exists_prime_le_of_derivative_det_not_mem (Nat.add_le_add_left (Nat.le_succ_of_le hn) s.length) ≫
            (append_obj_add_iso s t i).hom
          = ((s.append_reindexed_tower_maps t).map (s.length + n) ≫
              (s.append_reindexed_tower_maps t).exists_prime_le_of_derivative_det_not_mem (Nat.add_le_add_left hn s.length)) ≫
              (append_obj_add_iso s t i).hom := by
            rw [← e2, e1]
        _ = (s.append_reindexed_tower_maps t).map (s.length + n) ≫
              ((s.append_reindexed_tower_maps t).exists_prime_le_of_derivative_det_not_mem (Nat.add_le_add_left hn s.length) ≫ (append_obj_add_iso s t i).hom) :=
            Category.assoc _ _ _
        _ = (s.append_reindexed_tower_maps t).map (s.length + n) ≫ ((append_obj_add_iso s t n).hom ≫ t.exists_prime_le_of_derivative_det_not_mem hn) := by
            rw [ih]
        _ = ((s.append_reindexed_tower_maps t).map (s.length + n) ≫ (append_obj_add_iso s t n).hom) ≫ t.exists_prime_le_of_derivative_det_not_mem hn :=
            (Category.assoc _ _ _).symm
        _ = ((append_obj_add_iso s t (n + 1)).hom ≫ t.map n) ≫ t.exists_prime_le_of_derivative_det_not_mem hn := by
            rw [append_map_add]
        _ = (append_obj_add_iso s t (n + 1)).hom ≫ (t.map n ≫ t.exists_prime_le_of_derivative_det_not_mem hn) := Category.assoc _ _ _
        _ = (append_obj_add_iso s t (n + 1)).hom ≫ t.exists_prime_le_of_derivative_det_not_mem (Nat.le_succ_of_le hn) := by
            rw [← finite_prime_condition_of_max_valuation_diff, spe_100]

end SchemeTowerOver

structure ReindexedSchemeTowerMap {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequence_1 X')
    (s : BlowupSequence_1 X) where
  idx : ℕ → ℕ
  map : ∀ j : ℕ, j ≤ s'.length → (s'.extend_by_product j ⟶ s.extend_by_product (idx j))
  scheme_eq : idx s'.length = s.length
  scheme_bound : ∀ j : ℕ, j < s'.length → idx j < s.length
  scheme_dimension_bound : ∀ j : ℕ, j < s'.length → idx j < idx (j + 1)
  isPullback : ∀ (j : ℕ) (hj : j ≤ s'.length),
    IsPullback (map j hj) (s'.structure_morphism_to_spec j) (s.structure_morphism_to_spec (idx j)) φ
  step : ∀ (j : ℕ) (hj : j < s'.length),
    s'.transition_map j ≫ map j (le_of_lt hj) =
      map (j + 1) hj ≫ s.exists_prime_le_of_derivative_det_not_mem (le_of_lt (scheme_dimension_bound j hj))
  comap_eq_center : ∀ (j : ℕ) (hj : j < s'.length),
    s'.center j = (s.center (idx j)).comap (map j (le_of_lt hj))
  finite_type_scheme_reduction : ∀ j : ℕ, j < s'.length → s'.center j ≠ ⊤
  omitted : ∀ (i : ℕ), i < s.length → (∀ j : ℕ, j < s'.length → idx j ≠ i) →
    ∀ z : ↥(s.extend_by_product i), z ∈ (s.center i).support → ∀ x' : ↥X',
      φ.base x' ≠ (s.structure_morphism_to_spec i).base z

namespace ReindexedSchemeTowerMap

variable {X X' : Scheme.{u}} {φ : X' ⟶ X}

def terminal_tower_map {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X} (c : ReindexedSchemeTowerMap φ s' s) :
    s'.extend_by_product s'.length ⟶ s.extend_by_product s.length :=
  c.map s'.length le_rfl ≫ eqToHom (congrArg s.extend_by_product c.scheme_eq)

private theorem pullback_transport_stage {A B Y : Scheme.{u}} {ψ : B ⟶ A} {t : BlowupSequence_1 A}
    {n m : ℕ} (hn : n = m) (f : Y ⟶ t.extend_by_product n) (g : Y ⟶ B)
    (h : IsPullback f g (t.structure_morphism_to_spec n) ψ) :
    IsPullback (f ≫ eqToHom (congrArg t.extend_by_product hn)) g (t.structure_morphism_to_spec m) ψ := by
  subst hn
  rw [eqToHom_refl, Category.comp_id]
  exact h

theorem terminal_square_is_pullback {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (c : ReindexedSchemeTowerMap φ s' s) :
    IsPullback c.terminal_tower_map (s'.structure_morphism_to_spec s'.length) (s.structure_morphism_to_spec s.length) φ := by
  show IsPullback (c.map s'.length le_rfl ≫ eqToHom (congrArg s.extend_by_product c.scheme_eq))
      (s'.structure_morphism_to_spec s'.length) (s.structure_morphism_to_spec s.length) φ
  exact pullback_transport_stage c.scheme_eq _ _ (c.isPullback s'.length le_rfl)

private theorem reindex_strict_mono_on_stages {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (c : ReindexedSchemeTowerMap φ s' s) :
    ∀ i j : ℕ, j ≤ s'.length → i < j → c.idx i < c.idx j := by
  intro i j
  induction j with
  | zero => intro _ h; exact absurd h (Nat.not_lt_zero i)
  | succ n ih =>
      intro hn hij
      have hn' : n < s'.length := Nat.lt_of_succ_le hn
      have exists_square_parameter_configuration : c.idx n < c.idx (n + 1) := c.scheme_dimension_bound n hn'
      by_cases h_mem_2233 : i < n
      · exact lt_trans (ih (le_of_lt hn') h_mem_2233) exists_square_parameter_configuration
      · have h_loc_7060 : i = n := by omega
        subst h_loc_7060
        exact exists_square_parameter_configuration

private theorem pullback_point_commutes {Y Z W : Scheme.{u}} (f : Y ⟶ W) (g : Z ⟶ W)
    (x : ↥(pullback f g)) :
    f.base ((pullback.fst f g).base x) = g.base ((pullback.snd f g).base x) := by
  have h : (pullback.fst f g ≫ f).base x = (pullback.snd f g ≫ g).base x := by
    rw [pullback.condition]
  simpa using h

private theorem exists_mem_support_of_ne_top {Y : Scheme.{u}} (J : Y.IdealSheafData) (h : J ≠ ⊤) :
    ∃ x : ↥Y, x ∈ J.support := by
  by_contra hc
  push Not at hc
  have hb : J.support = ⊥ := by
    ext y
    simpa using hc y
  exact h ((AlgebraicGeometry.Scheme.IdealSheafData.support_eq_bot_iff J).mp hb)

private def tower_pullback_iso {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X} (c : ReindexedSchemeTowerMap φ s' s)
    (i : ℕ) (hi : i ≤ s'.length) : s'.extend_by_product i ≅ pullback φ (s.structure_morphism_to_spec (c.idx i)) :=
  ((c.isPullback i hi).flip).isoPullback

private theorem tower_pullback_iso_fst {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (c : ReindexedSchemeTowerMap φ s' s) (i : ℕ) (hi : i ≤ s'.length) :
    (tower_pullback_iso c i hi).hom ≫ pullback.fst φ (s.structure_morphism_to_spec (c.idx i)) = s'.structure_morphism_to_spec i :=
  IsPullback.isoPullback_hom_fst _

private theorem comparison_hom_comp_snd {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (c : ReindexedSchemeTowerMap φ s' s) (i : ℕ) (hi : i ≤ s'.length) :
    (tower_pullback_iso c i hi).hom ≫ pullback.snd φ (s.structure_morphism_to_spec (c.idx i)) = c.map i hi :=
  IsPullback.isoPullback_hom_snd _

theorem compatible_blowups_of_reindexed_map {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (c : ReindexedSchemeTowerMap φ s' s) : compatible_blowup_sequences φ s' s := by
  refine ⟨c.idx, fun i hi => tower_pullback_iso c i hi, c.scheme_bound, reindex_strict_mono_on_stages c, c.scheme_eq,
    ?_, ?_, ?_, ?_⟩
  · intro i hi
    constructor
    · rintro ⟨x, hx⟩
      by_contra hcon
      push Not at hcon
      exact c.omitted i hi hcon _ (Scheme.IdealSheafData.mem_support_comap_of_mem_support.mp hx) _
        (pullback_point_commutes φ (s.structure_morphism_to_spec i) x)
    · rintro ⟨j, hj, rfl⟩
      refine exists_mem_support_of_ne_top _ ?_
      intro htop
      refine c.finite_type_scheme_reduction j hj ?_
      rw [c.comap_eq_center j hj, ← comparison_hom_comp_snd c j (le_of_lt hj),
        Scheme.IdealSheafData.comap_comp, htop,
        AlgebraicGeometry.Scheme.IdealSheafData.comap_top]
  · intro i hi
    exact tower_pullback_iso_fst c i hi
  · intro i hi hr
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, tower_pullback_iso_fst, Category.assoc, BlowupSequence_1.pullback_transition_fst,
        tower_pullback_iso_fst, BlowupSequence_1.transition_map_eq_descend, BlowupSequence_1.transition_comp_structure_morphism]
    · rw [Category.assoc, comparison_hom_comp_snd, Category.assoc, BlowupSequence_1.pullback_transition_snd,
        ← Category.assoc, comparison_hom_comp_snd]
      exact c.step i hi
  · intro i hi
    rw [comparison_hom_comp_snd]
    exact c.comap_eq_center i hi

theorem reindexed_stage_lt_length {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (j : ℕ) (hj : j < d'.length) :
    c.idx j < d.length := by
  have h : j < d'.blowup_sequence_of_tower_with_centers.length := by
    rw [SchemeTowerOver.scheme_tower_of_centers_length]
    exact hj
  have h2 := c.scheme_bound j h
  rwa [SchemeTowerOver.scheme_tower_of_centers_length] at h2

theorem tower_index_lt_succ {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (j : ℕ) (hj : j < d'.length) :
    c.idx j < c.idx (j + 1) :=
  c.scheme_dimension_bound j (by rw [SchemeTowerOver.scheme_tower_of_centers_length]; exact hj)

theorem reindex_length_1 {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) : c.idx d'.length = d.length := by
  simpa only [SchemeTowerOver.scheme_tower_of_centers_length] using c.scheme_eq

@[reassoc]
theorem reindexed_map_naturality {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (j : ℕ) (hj : j < d'.length) :
    d'.map j ≫ c.map j (le_of_lt hj) =
      c.map (j + 1) hj ≫ d.exists_prime_le_of_derivative_det_not_mem (le_of_lt (c.tower_index_lt_succ j hj)) := by
  have hj' : j < d'.blowup_sequence_of_tower_with_centers.length := by
    rw [SchemeTowerOver.scheme_tower_of_centers_length]
    exact hj
  have h := c.step j hj'
  rw [SchemeTowerOver.tower_of_centers_transition_map] at h
  exact h

section h_arg_5450

def concat_tower_index (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (j : ℕ) : ℕ :=
  if j < s'.length then c.idx j else s.length + e.idx (j - s'.length)

theorem concat_index_of_lt (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (j : ℕ) (h : j < s'.length) :
    concat_tower_index s t s' t' c e j = c.idx j := if_pos h

theorem concat_index_of_ge (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (j : ℕ) (h : s'.length ≤ j) :
    concat_tower_index s t s' t' c e j = s.length + e.idx (j - s'.length) := if_neg (not_lt.2 h)

private theorem concat_comparison_before_length (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (j : ℕ) (h : j < s'.length) :
    s.obj (c.idx j) = (s.append_reindexed_tower_maps t).obj (concat_tower_index s t s' t' c e j) := by
  rw [concat_index_of_lt s t s' t' c e j h]
  exact (SchemeTowerOver.append_tower_obj_of_le s t (le_of_lt (c.reindexed_stage_lt_length j h))).symm

private theorem append_obj_eq_offset (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (j : ℕ) (h : s'.length ≤ j) :
    (s'.append_reindexed_tower_maps t').obj j = (s'.append_reindexed_tower_maps t').obj (s'.length + (j - s'.length)) := by
  have h2 : s'.length + (j - s'.length) = j := by omega
  rw [h2]

private theorem append_index_of_length_le (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (j : ℕ) (h : s'.length ≤ j) :
    (s.append_reindexed_tower_maps t).obj (s.length + e.idx (j - s'.length)) =
      (s.append_reindexed_tower_maps t).obj (concat_tower_index s t s' t' c e j) := by
  rw [concat_index_of_ge s t s' t' c e j h]

private theorem stage_sub_length_le_tail_length (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (j : ℕ) (hj : j ≤ s'.length + t'.length) : j - s'.length ≤ t'.length := by
  omega

def append_reindexed_stage_map (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (j : ℕ) (h : j < s'.length) :
    (s'.append_reindexed_tower_maps t').obj j ⟶ (s.append_reindexed_tower_maps t).obj (concat_tower_index s t s' t' c e j) :=
  eqToHom (SchemeTowerOver.append_tower_obj_of_le s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) ≫
    eqToHom (concat_comparison_before_length s t s' t' c e j h)

def append_tail_morphism (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (i : ℕ) (hi : i ≤ t'.length) :
    (s'.append_reindexed_tower_maps t').obj (s'.length + i) ⟶ (s.append_reindexed_tower_maps t).obj (s.length + e.idx i) :=
  (SchemeTowerOver.append_obj_add_iso s' t' i).hom ≫ e.map i hi ≫ (SchemeTowerOver.append_obj_add_iso s t (e.idx i)).inv

def composite_tower_stage (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) :
    (s'.append_reindexed_tower_maps t').obj j ⟶ (s.append_reindexed_tower_maps t).obj (concat_tower_index s t s' t' c e j) :=
  if h : j < s'.length then append_reindexed_stage_map s t s' t' c e j h
  else
    eqToHom (append_obj_eq_offset s' t' j (not_lt.1 h)) ≫
      append_tail_morphism s t s' t' c e (j - s'.length) (stage_sub_length_le_tail_length s' t' j hj) ≫
      eqToHom (append_index_of_length_le s t s' t' c e j (not_lt.1 h))

private theorem concat_index_terminal (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) :
    concat_tower_index s t s' t' c e (s'.length + t'.length) = s.length + t.length := by
  rw [concat_index_of_ge s t s' t' c e (s'.length + t'.length) (Nat.le_add_right _ _)]
  have h : s'.length + t'.length - s'.length = t'.length := by omega
  rw [h, e.reindex_length_1]

private theorem concat_index_strict_step (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    concat_tower_index s t s' t' c e j < s.length + t.length := by
  by_cases h : j < s'.length
  · rw [concat_index_of_lt s t s' t' c e j h]
    have hc := c.reindexed_stage_lt_length j h
    omega
  · have has_independent_restrictions : s'.length ≤ j := not_lt.1 h
    rw [concat_index_of_ge s t s' t' c e j has_independent_restrictions]
    have hlt : j - s'.length < t'.length := by omega
    have he := e.reindexed_stage_lt_length (j - s'.length) hlt
    omega

private theorem append_reindex_lt_succ (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    concat_tower_index s t s' t' c e j < concat_tower_index s t s' t' c e (j + 1) := by
  by_cases h : j < s'.length
  · rw [concat_index_of_lt s t s' t' c e j h]
    by_cases h2 : j + 1 < s'.length
    · rw [concat_index_of_lt s t s' t' c e (j + 1) h2]
      exact c.tower_index_lt_succ j h
    · rw [concat_index_of_ge s t s' t' c e (j + 1) (by omega)]
      have hlt : c.idx j < s.length := c.reindexed_stage_lt_length j h
      omega
  · have has_independent_restrictions : s'.length ≤ j := by omega
    rw [concat_index_of_ge s t s' t' c             e j has_independent_restrictions,
      concat_index_of_ge s t s' t' c e             (j + 1) (by omega)]
    have hsub : j + 1 - s'.length =     (j - s'.length) + 1 := by omega
    rw [hsub]
    have hlt : j - s'.length < t'.length := by omega
    have exists_square_parameter_configuration : e.idx (j - s'.length) < e.idx ((j - s'.length) + 1) :=
      e.tower_index_lt_succ (j - s'.length)         hlt
    omega

private theorem is_pullback_precompose_iso {A A' B Y Z : Scheme.{u}} (u : A' ≅ A)
    {f : A ⟶ B} {g : A ⟶ Y} {k : B ⟶ Z} {ψ : Y ⟶ Z} (h : IsPullback f g k ψ) :
    IsPullback (u.hom ≫ f) (u.hom ≫ g) k ψ := by
  have h1 : IsPullback u.hom (u.hom ≫ g) g (𝟙 Y) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have h2 := h1.paste_horiz h
  simpa using h2

private theorem pullback_comp_iso {A B B' Y Z : Scheme.{u}} (v : B ≅ B')
    {f : A ⟶ B} {g : A ⟶ Y} {k : B ⟶ Z} {ψ : Y ⟶ Z} (h : IsPullback f g k ψ) :
    IsPullback (f ≫ v.hom) g (v.inv ≫ k) ψ := by
  have h1 : IsPullback v.hom k (v.inv ≫ k) (𝟙 Z) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have h2 := h.paste_horiz h1
  simpa using h2

private theorem pullback_of_iso_transport {A A' B B' Y Z : Scheme.{u}} (u : A' ≅ A) (v : B ≅ B')
    {f : A ⟶ B} {g : A ⟶ Y} {k : B ⟶ Z} {ψ : Y ⟶ Z}
    {F : A' ⟶ B'} {G : A' ⟶ Y} {K : B' ⟶ Z} (h : IsPullback f g k ψ)
    (hF : F = u.hom ≫ f ≫ v.hom) (hG : G = u.hom ≫ g) (hK : K = v.inv ≫ k) :
    IsPullback F G K ψ := by
  subst hF
  subst hG
  subst hK
  exact is_pullback_precompose_iso u (pullback_comp_iso v h)

private theorem reassoc_five_morphisms {A B C D E F : Scheme.{u}} (p : A ⟶ B) (q : B ⟶ C)
    (f : C ⟶ D) (g : D ⟶ E) (w : E ⟶ F) :
    p ≫ (q ≫ f ≫ g) ≫ w = (p ≫ q) ≫ f ≫ g ≫ w := by
  simp

private theorem append_proj_add_zero {Y : Scheme.{u}} (a : SchemeTowerOver Y)
    (b : SchemeTowerOver (a.obj a.length)) :
    (a.append_reindexed_tower_maps b).proj (a.length + 0) =
      (SchemeTowerOver.append_obj_add_iso a b 0).hom ≫ b.proj 0 ≫ a.proj a.length := by
  have h1 := SchemeTowerOver.append_proj_of_le_length a b (le_refl a.length)
  have h2 : (SchemeTowerOver.append_obj_add_iso a b 0).hom =
      eqToHom (SchemeTowerOver.append_obj_length_add_zero a b) ≫ b.isoZero.inv := rfl
  show (a.append_reindexed_tower_maps b).proj a.length =
      (SchemeTowerOver.append_obj_add_iso a b 0).hom ≫ b.proj 0 ≫ a.proj a.length
  rw [h1, h2, b.proj_zero_1]
  simp

private theorem append_proj_add_succ {Y : Scheme.{u}} (a : SchemeTowerOver Y)
    (b : SchemeTowerOver (a.obj a.length)) (n : ℕ) :
    (a.append_reindexed_tower_maps b).proj (a.length + (n + 1)) =
      (SchemeTowerOver.append_obj_add_iso a b (n + 1)).hom ≫ b.proj (n + 1) ≫ a.proj a.length := by
  have hgt : a.length < a.length + (n + 1) := by omega
  have hsub : a.length + (n + 1) - a.length = n + 1 := by omega
  have h1 := SchemeTowerOver.append_proj_of_length_lt a b hgt
  have h2 := SchemeTowerOver.projection_eq_of_pairings_eq b hsub
  have h3 : (SchemeTowerOver.append_obj_add_iso a b (n + 1)).hom =
      eqToHom (SchemeTowerOver.append_obj_add_succ a b n) := rfl
  rw [h1, h2, h3]
  simp

private theorem append_proj_succ_factorization {Y : Scheme.{u}} (a : SchemeTowerOver Y)
    (b : SchemeTowerOver (a.obj a.length)) (i : ℕ) :
    (a.append_reindexed_tower_maps b).proj (a.length + i) =
      (SchemeTowerOver.append_obj_add_iso a b i).hom ≫ b.proj i ≫ a.proj a.length := by
  cases i with
  | zero => exact append_proj_add_zero a b
  | succ n => exact append_proj_add_succ a b n

private theorem append_projection_of_le {Y : Scheme.{u}} (a : SchemeTowerOver Y)
    (b : SchemeTowerOver (a.obj a.length)) {n i : ℕ} (hni : n = i) (hi : i ≤ a.length)
    (hobj : a.obj i = (a.append_reindexed_tower_maps b).obj n) :
    (a.append_reindexed_tower_maps b).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec n = eqToHom hobj.symm ≫ a.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec i := by
  subst hni
  have h1 := SchemeTowerOver.append_proj_of_le_length a b hi
  simp only [SchemeTowerOver.structure_morphism_eq_proj, h1]
  rfl

private theorem append_projection_of_ge {Y : Scheme.{u}} (a : SchemeTowerOver Y)
    (b : SchemeTowerOver (a.obj a.length)) {n i : ℕ} (hni : n = a.length + i)
    (hobj : (a.append_reindexed_tower_maps b).obj n = (a.append_reindexed_tower_maps b).obj (a.length + i)) :
    (a.append_reindexed_tower_maps b).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec n =
      (eqToHom hobj ≫ (SchemeTowerOver.append_obj_add_iso a b i).hom) ≫
        b.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec i ≫ a.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec a.length := by
  subst hni
  simp only [SchemeTowerOver.structure_morphism_eq_proj, append_proj_succ_factorization a b i, eqToHom_refl, Category.id_comp]
  rfl

private theorem concat_index_le_length (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) :
    IsPullback (composite_tower_stage s t s' t' c e j hj) ((s'.append_reindexed_tower_maps t').blowup_sequence_of_tower_with_centers.structure_morphism_to_spec j)
      ((s.append_reindexed_tower_maps t).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec (concat_tower_index s t s' t' c e j)) φ := by
  by_cases h : j < s'.length
  · have is_unit_of_matrix_base_change : composite_tower_stage s t s' t' c e j hj = append_reindexed_stage_map s t s' t' c e j h := dif_pos h
    have hidx : concat_tower_index s t s' t' c e j = c.idx j := concat_index_of_lt s t s' t' c e j h
    have hobj : s.obj (c.idx j) = (s.append_reindexed_tower_maps t).obj (concat_tower_index s t s' t' c e j) :=
      concat_comparison_before_length s t s' t' c e j h
    refine pullback_of_iso_transport (eqToIso (SchemeTowerOver.append_tower_obj_of_le s' t' (le_of_lt h)))
      (eqToIso hobj) (c.isPullback j (le_of_lt h)) ?_ ?_ ?_
    · exact is_unit_of_matrix_base_change
    · exact append_projection_of_le s' t' (show j = j from rfl) (le_of_lt h)
        (SchemeTowerOver.append_tower_obj_of_le s' t' (le_of_lt h)).symm
    · exact append_projection_of_le s t hidx (le_of_lt (c.reindexed_stage_lt_length j h)) hobj
  · have has_independent_restrictions : s'.length ≤ j := not_lt.1 h
    have hji : j = s'.length + (j - s'.length) := by omega
    have hidx : concat_tower_index s t s' t' c e j = s.length + e.idx (j - s'.length) :=
      concat_index_of_ge s t s' t' c e j has_independent_restrictions
    have is_unit_of_matrix_base_change : composite_tower_stage s t s' t' c e j hj =
        eqToHom (append_obj_eq_offset s' t' j has_independent_restrictions) ≫
          append_tail_morphism s t s' t' c e (j - s'.length) (stage_sub_length_le_tail_length s' t' j hj) ≫
          eqToHom (append_index_of_length_le s t s' t' c e j has_independent_restrictions) := dif_neg h
    refine pullback_of_iso_transport
      (eqToIso (append_obj_eq_offset s' t' j has_independent_restrictions) ≪≫
        SchemeTowerOver.append_obj_add_iso s' t' (j - s'.length))
      ((SchemeTowerOver.append_obj_add_iso s t (e.idx (j - s'.length))).symm ≪≫
        eqToIso (append_index_of_length_le s t s' t' c e j has_independent_restrictions))
      ((e.isPullback (j - s'.length) (stage_sub_length_le_tail_length s' t' j hj)).paste_vert
        c.terminal_square_is_pullback) ?_ ?_ ?_
    · rw [is_unit_of_matrix_base_change]
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
      exact reassoc_five_morphisms _ _ _ _ _
    · exact append_projection_of_ge s' t' hji (append_obj_eq_offset s' t' j has_independent_restrictions)
    · exact append_projection_of_ge s t hidx (append_index_of_length_le s t s' t' c e j has_independent_restrictions).symm

private theorem reassoc_middle_composite {A B C D E F : Scheme.{u}}
    (f1 : A ⟶ B) (f2 : B ⟶ C) (map_ring_bifiltration_exp_mul_exp : C ⟶ D) (lie_bracket_matrix_intertwine : D ⟶ E) (bracket_eq_zero_of_fixed : E ⟶ F) :
    f1 ≫ f2 ≫ map_ring_bifiltration_exp_mul_exp ≫ lie_bracket_matrix_intertwine ≫ bracket_eq_zero_of_fixed = f1 ≫ (f2 ≫ map_ring_bifiltration_exp_mul_exp) ≫ lie_bracket_matrix_intertwine ≫ bracket_eq_zero_of_fixed := by
  rw [Category.assoc]

private def reindexed_stage_morphism_1 {s' : SchemeTowerOver X'} {s : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers) (j : ℕ) (hj : j ≤ s'.length) :
    s'.obj j ⟶ s.obj (c.idx j) := c.map j hj

private def tower_stage_map {s' : SchemeTowerOver X'} {s : SchemeTowerOver X}
    {t' : SchemeTowerOver (s'.obj s'.length)} {t : SchemeTowerOver (s.obj s.length)}
    {c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers}
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (i : ℕ) (hi : i ≤ t'.length) :
    t'.obj i ⟶ t.obj (e.idx i) := e.map i hi

private theorem reindexed_map_transition {s' : SchemeTowerOver X'} {s : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers) (j : ℕ) (hj : j < s'.length) :
    s'.map j ≫ reindexed_stage_morphism_1 c j (le_of_lt hj) =
      reindexed_stage_morphism_1 c (j + 1) hj ≫ s.exists_prime_le_of_derivative_det_not_mem (le_of_lt (c.tower_index_lt_succ j hj)) :=
  c.reindexed_map_naturality j hj

private theorem reindexed_step_commutes {s' : SchemeTowerOver X'} {s : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers) (j : ℕ) (hj : j < s'.length)
    {W : Scheme.{u}} (g : s.obj (c.idx j) ⟶ W) :
    s'.map j ≫ reindexed_stage_morphism_1 c j (le_of_lt hj) ≫ g =
      reindexed_stage_morphism_1 c (j + 1) hj ≫ s.exists_prime_le_of_derivative_det_not_mem (le_of_lt (c.tower_index_lt_succ j hj)) ≫ g := by
  rw [← Category.assoc, reindexed_map_transition, Category.assoc]

private theorem reindexed_map_transport {s' : SchemeTowerOver X'} {s : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers) {a b : ℕ} (hab : a = b)
    (ha : a ≤ s'.length) (hb : b ≤ s'.length)
    (decode_assignment : s'.obj a = s'.obj b) (E2 : s.obj (c.idx b) = s.obj (c.idx a)) :
    reindexed_stage_morphism_1 c a ha = eqToHom decode_assignment ≫ reindexed_stage_morphism_1 c b hb ≫ eqToHom E2 := by
  subst hab
  simp

private theorem terminal_map_eq_stage_map {s' : SchemeTowerOver X'} {s : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (E : s.obj (c.idx s'.length) = s.obj s.length) :
    c.terminal_tower_map = reindexed_stage_morphism_1 c s'.length le_rfl ≫ eqToHom E := rfl

private theorem tail_transition_commutes {s' : SchemeTowerOver X'} {s : SchemeTowerOver X}
    {t' : SchemeTowerOver (s'.obj s'.length)} {t : SchemeTowerOver (s.obj s.length)}
    {c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers}
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (i : ℕ) (hi : i < t'.length) :
    t'.map i ≫ tower_stage_map e i (le_of_lt hi) =
      tower_stage_map e (i + 1) hi ≫ t.exists_prime_le_of_derivative_det_not_mem (le_of_lt (e.tower_index_lt_succ i hi)) :=
  e.reindexed_map_naturality i hi

private theorem tail_transition_commutes_assoc {s' : SchemeTowerOver X'} {s : SchemeTowerOver X}
    {t' : SchemeTowerOver (s'.obj s'.length)} {t : SchemeTowerOver (s.obj s.length)}
    {c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers}
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (i : ℕ) (hi : i < t'.length)
    {W : Scheme.{u}} (g : t.obj (e.idx i) ⟶ W) :
    t'.map i ≫ tower_stage_map e i (le_of_lt hi) ≫ g =
      tower_stage_map e (i + 1) hi ≫ t.exists_prime_le_of_derivative_det_not_mem (le_of_lt (e.tower_index_lt_succ i hi)) ≫ g := by
  rw [← Category.assoc, tail_transition_commutes, Category.assoc]

private theorem tail_map_zero_comp_iso {s' : SchemeTowerOver X'} {s : SchemeTowerOver X}
    {t' : SchemeTowerOver (s'.obj s'.length)} {t : SchemeTowerOver (s.obj s.length)}
    {c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers}
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) :
    tower_stage_map e 0 (Nat.zero_le _) ≫ t.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom =
      t'.isoZero.hom ≫ c.terminal_tower_map := by
  have e1 : t.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom = t.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec (e.idx 0) :=
    (SchemeTowerOver.descend_zero_comp_iso t (e.idx 0)).trans
      (SchemeTowerOver.structure_morphism_eq_proj t (e.idx 0)).symm
  have e2 : t'.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec 0 = t'.isoZero.hom :=
    (SchemeTowerOver.structure_morphism_eq_proj t' 0).trans (SchemeTowerOver.proj_zero_1 t')
  have hw := (e.isPullback 0 (Nat.zero_le _)).w
  have A : tower_stage_map e 0 (Nat.zero_le _) ≫ t.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom =
      e.map 0 (Nat.zero_le _) ≫ t.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec (e.idx 0) :=
    congrArg (fun g => e.map 0 (Nat.zero_le _) ≫ g) e1
  have B : t'.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec 0 ≫ c.terminal_tower_map = t'.isoZero.hom ≫ c.terminal_tower_map :=
    congrArg (fun g => g ≫ c.terminal_tower_map) e2
  exact A.trans (hw.trans B)

private theorem tail_map_zero_comp_assoc {s' : SchemeTowerOver X'} {s : SchemeTowerOver X}
    {t' : SchemeTowerOver (s'.obj s'.length)} {t : SchemeTowerOver (s.obj s.length)}
    {c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers}
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) {W : Scheme.{u}}
    (g : s.obj s.length ⟶ W) :
    tower_stage_map e 0 (Nat.zero_le _) ≫ t.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom ≫ g =
      t'.isoZero.hom ≫ c.terminal_tower_map ≫ g := by
  have h := tail_map_zero_comp_iso e
  calc tower_stage_map e 0 (Nat.zero_le _) ≫ t.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom ≫ g
      = (tower_stage_map e 0 (Nat.zero_le _) ≫ t.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le (e.idx 0)) ≫
          t.isoZero.hom) ≫ g := by
        simp only [Category.assoc]
    _ = (t'.isoZero.hom ≫ c.terminal_tower_map) ≫ g := congrArg (fun m => m ≫ g) h
    _ = t'.isoZero.hom ≫ c.terminal_tower_map ≫ g := Category.assoc _ _ _

private theorem descent_map_congr {Y : Scheme.{u}} (d : SchemeTowerOver Y) {a b a' b' : ℕ}
    (ha : a = a') (hb : b = b') (h : a ≤ b) (h' : a' ≤ b')
    (decode_assignment : d.obj b = d.obj b') (E2 : d.obj a' = d.obj a) :
    d.exists_prime_le_of_derivative_det_not_mem h = eqToHom decode_assignment ≫ d.exists_prime_le_of_derivative_det_not_mem h' ≫ eqToHom E2 := by
  subst ha
  subst hb
  simp

private theorem append_descend_of_le {Y : Scheme.{u}} (s : SchemeTowerOver Y)
    (t : SchemeTowerOver (s.obj s.length)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ s.length) :
    (s.append_reindexed_tower_maps t).exists_prime_le_of_derivative_det_not_mem hab =
      eqToHom (SchemeTowerOver.append_tower_obj_of_le s t hb) ≫ s.exists_prime_le_of_derivative_det_not_mem hab ≫
        eqToHom (SchemeTowerOver.append_tower_obj_of_le s t (le_trans hab hb)).symm := by
  revert hb
  induction b, hab using Nat.le_induction with
  | base =>
      intro hb
      rw [SchemeTowerOver.transition_refl, SchemeTowerOver.transition_refl]
      simp
  | succ m hm ih =>
      intro hb
      have h_lt_1267 : m < s.length := hb
      have hm' : m ≤ s.length := le_of_lt h_lt_1267
      rw [← SchemeTowerOver.transition_comp (s.append_reindexed_tower_maps t) hm (Nat.le_succ m), SchemeTowerOver.transition_succ_eq_map,
        SchemeTowerOver.append_map_of_lt_1 s t h_lt_1267, ih hm', ← SchemeTowerOver.transition_comp s hm (Nat.le_succ m),
        ← SchemeTowerOver.transition_succ_eq_map s m]
      simp

private theorem append_descend_add_1 {Y : Scheme.{u}} (s : SchemeTowerOver Y)
    (t : SchemeTowerOver (s.obj s.length)) {a b : ℕ} (h : a ≤ b) (hd : s.length + a ≤ s.length + b) :
    (SchemeTowerOver.append_obj_add_iso s t b).inv ≫ (s.append_reindexed_tower_maps t).exists_prime_le_of_derivative_det_not_mem hd =
      t.exists_prime_le_of_derivative_det_not_mem h ≫ (SchemeTowerOver.append_obj_add_iso s t a).inv := by
  have key := SchemeTowerOver.append_descend_add s t h
  calc (SchemeTowerOver.append_obj_add_iso s t b).inv ≫ (s.append_reindexed_tower_maps t).exists_prime_le_of_derivative_det_not_mem hd
      = (SchemeTowerOver.append_obj_add_iso s t b).inv ≫
          ((s.append_reindexed_tower_maps t).exists_prime_le_of_derivative_det_not_mem hd ≫ (SchemeTowerOver.append_obj_add_iso s t a).hom) ≫
            (SchemeTowerOver.append_obj_add_iso s t a).inv := by simp
    _ = (SchemeTowerOver.append_obj_add_iso s t b).inv ≫
          ((SchemeTowerOver.append_obj_add_iso s t b).hom ≫ t.exists_prime_le_of_derivative_det_not_mem h) ≫
            (SchemeTowerOver.append_obj_add_iso s t a).inv := by rw [key]
    _ = t.exists_prime_le_of_derivative_det_not_mem h ≫ (SchemeTowerOver.append_obj_add_iso s t a).inv := by simp

private theorem append_iso_inv_transport {Y : Scheme.{u}} (s : SchemeTowerOver Y)
    (t : SchemeTowerOver (s.obj s.length)) {a b : ℕ} (h : a ≤ b) (hd : s.length + a ≤ s.length + b)
    {W : Scheme.{u}} (g : (s.append_reindexed_tower_maps t).obj (s.length + a) ⟶ W) :
    (SchemeTowerOver.append_obj_add_iso s t b).inv ≫ (s.append_reindexed_tower_maps t).exists_prime_le_of_derivative_det_not_mem hd ≫ g =
      t.exists_prime_le_of_derivative_det_not_mem h ≫ (SchemeTowerOver.append_obj_add_iso s t a).inv ≫ g := by
  rw [← Category.assoc, append_descend_add_1 s t h hd, Category.assoc]

private theorem append_descend_to_seam {Y : Scheme.{u}} (s : SchemeTowerOver Y)
    (t : SchemeTowerOver (s.obj s.length)) {m i : ℕ} (hm : m ≤ s.length) (h : m ≤ s.length + i) :
    (SchemeTowerOver.append_obj_add_iso s t i).inv ≫ (s.append_reindexed_tower_maps t).exists_prime_le_of_derivative_det_not_mem h =
      t.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le i) ≫ t.isoZero.hom ≫ s.exists_prime_le_of_derivative_det_not_mem hm ≫
        eqToHom (SchemeTowerOver.append_tower_obj_of_le s t hm).symm := by
  have h2 : (SchemeTowerOver.append_obj_add_iso s t 0).inv =
      t.isoZero.hom ≫ eqToHom (SchemeTowerOver.append_tower_obj_of_le s t (le_refl s.length)).symm := rfl
  have h1 : (SchemeTowerOver.append_obj_add_iso s t i).inv ≫ (s.append_reindexed_tower_maps t).exists_prime_le_of_derivative_det_not_mem (Nat.le_add_right s.length i) =
      t.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le i) ≫ (SchemeTowerOver.append_obj_add_iso s t 0).inv :=
    append_descend_add_1 s t (Nat.zero_le i) (Nat.le_add_right s.length i)
  have h3 : (s.append_reindexed_tower_maps t).exists_prime_le_of_derivative_det_not_mem hm =
      eqToHom (SchemeTowerOver.append_tower_obj_of_le s t (le_refl s.length)) ≫ s.exists_prime_le_of_derivative_det_not_mem hm ≫
        eqToHom (SchemeTowerOver.append_tower_obj_of_le s t hm).symm :=
    append_descend_of_le s t hm (le_refl s.length)
  calc (SchemeTowerOver.append_obj_add_iso s t i).inv ≫ (s.append_reindexed_tower_maps t).exists_prime_le_of_derivative_det_not_mem h
      = (SchemeTowerOver.append_obj_add_iso s t i).inv ≫
          (s.append_reindexed_tower_maps t).exists_prime_le_of_derivative_det_not_mem (Nat.le_add_right s.length i) ≫ (s.append_reindexed_tower_maps t).exists_prime_le_of_derivative_det_not_mem hm := by
        rw [SchemeTowerOver.transition_comp]
    _ = (t.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le i) ≫ (SchemeTowerOver.append_obj_add_iso s t 0).inv) ≫
          (s.append_reindexed_tower_maps t).exists_prime_le_of_derivative_det_not_mem hm := by
        rw [← Category.assoc, h1]
    _ = t.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le i) ≫ t.isoZero.hom ≫ s.exists_prime_le_of_derivative_det_not_mem hm ≫
          eqToHom (SchemeTowerOver.append_tower_obj_of_le s t hm).symm := by
        rw [h2, h3]
        simp

private theorem append_iso_inv_descend {Y : Scheme.{u}} (s : SchemeTowerOver Y)
    (t : SchemeTowerOver (s.obj s.length)) {m i : ℕ} (hm : m ≤ s.length) (h : m ≤ s.length + i)
    {W : Scheme.{u}} (g : (s.append_reindexed_tower_maps t).obj m ⟶ W) :
    (SchemeTowerOver.append_obj_add_iso s t i).inv ≫ (s.append_reindexed_tower_maps t).exists_prime_le_of_derivative_det_not_mem h ≫ g =
      t.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le i) ≫ t.isoZero.hom ≫ s.exists_prime_le_of_derivative_det_not_mem hm ≫
        eqToHom (SchemeTowerOver.append_tower_obj_of_le s t hm).symm ≫ g := by
  rw [← Category.assoc, append_descend_to_seam s t hm h]
  simp

private theorem append_obj_add_iso_zero {Y : Scheme.{u}} (s : SchemeTowerOver Y)
    (t : SchemeTowerOver (s.obj s.length)) :
    (SchemeTowerOver.append_obj_add_iso s t 0).hom =
      eqToHom (SchemeTowerOver.append_obj_length_add_zero s t) ≫ t.isoZero.inv := rfl

private def append_tower_component (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (i : ℕ) (hi : i ≤ t'.length) :
    (s'.append_reindexed_tower_maps t').obj (s'.length + i) ⟶ (s.append_reindexed_tower_maps t).obj (s.length + e.idx i) :=
  (SchemeTowerOver.append_obj_add_iso s' t' i).hom ≫ tower_stage_map e i hi ≫
    (SchemeTowerOver.append_obj_add_iso s t (e.idx i)).inv

private theorem concat_stage_map_transport (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) {j r q : ℕ} (hr : r = q)
    (h_le_7653 : r ≤ t'.length) (hq : q ≤ t'.length)
    (A : (s'.append_reindexed_tower_maps t').obj j = (s'.append_reindexed_tower_maps t').obj (s'.length + r))
    (B : (s.append_reindexed_tower_maps t).obj (s.length + e.idx r) = (s.append_reindexed_tower_maps t).obj (concat_tower_index s t s' t' c e j))
    (decode_assignment : (s'.append_reindexed_tower_maps t').obj j = (s'.append_reindexed_tower_maps t').obj (s'.length + q))
    (E2 : (s.append_reindexed_tower_maps t).obj (s.length + e.idx q) =
      (s.append_reindexed_tower_maps t).obj (concat_tower_index s t s' t' c e j)) :
    eqToHom A ≫ append_tower_component s t s' t' c e r h_le_7653 ≫ eqToHom B =
      eqToHom decode_assignment ≫ append_tower_component s t s' t' c e q hq ≫ eqToHom E2 := by
  subst hr
  rfl

private theorem append_tower_map_index (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) (h : j < s'.length)
    (A : (s'.append_reindexed_tower_maps t').obj j = s'.obj j)
    (B : s.obj (c.idx j) = (s.append_reindexed_tower_maps t).obj (concat_tower_index s t s' t' c e j)) :
    composite_tower_stage s t s' t' c e j hj = eqToHom A ≫ reindexed_stage_morphism_1 c j (le_of_lt h) ≫ eqToHom B :=
  dif_pos h

private theorem append_tower_map_shift (s : SchemeTowerOver X)
    (t : SchemeTowerOver (s.obj s.length)) (s' : SchemeTowerOver X')
    (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (j q : ℕ)
    (hj : j ≤ s'.length + t'.length) (has_independent_restrictions : s'.length ≤ j) (h_mem_1544 : j - s'.length = q)
    (hq : q ≤ t'.length)
    (decode_assignment : (s'.append_reindexed_tower_maps t').obj j = (s'.append_reindexed_tower_maps t').obj (s'.length + q))
    (E2 : (s.append_reindexed_tower_maps t).obj (s.length + e.idx q) =
      (s.append_reindexed_tower_maps t).obj (concat_tower_index s t s' t' c e j)) :
    composite_tower_stage s t s' t' c e j hj =
      eqToHom decode_assignment ≫ append_tower_component s t s' t' c e q hq ≫ eqToHom E2 := by
  have h0 : composite_tower_stage s t s' t' c e j hj =
      eqToHom (append_obj_eq_offset s' t' j has_independent_restrictions) ≫
        append_tower_component s t s' t' c e (j - s'.length) (stage_sub_length_le_tail_length s' t' j hj) ≫
        eqToHom (append_index_of_length_le s t s' t' c e j has_independent_restrictions) := dif_neg (not_lt.2 has_independent_restrictions)
  exact h0.trans (concat_stage_map_transport s t s' t' c e h_mem_1544 (stage_sub_length_le_tail_length s' t' j hj) hq
    (append_obj_eq_offset s' t' j has_independent_restrictions) (append_index_of_length_le s t s' t' c e j has_independent_restrictions) decode_assignment E2)

private theorem concat_transition_head (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (j : ℕ)
    (hj : j < s'.length + t'.length)
    (hd : concat_tower_index s t s' t' c e j ≤ concat_tower_index s t s' t' c e (j + 1)) :
    (s'.append_reindexed_tower_maps t').map j ≫ composite_tower_stage s t s' t' c e j (le_of_lt hj) =
      composite_tower_stage s t s' t' c e (j + 1) hj ≫ (s.append_reindexed_tower_maps t).exists_prime_le_of_derivative_det_not_mem hd := by
  by_cases hlt : j < s'.length
  · by_cases h1 : j + 1 < s'.length
    · have hcj : c.idx j < s.length := c.reindexed_stage_lt_length j hlt
      have hc1 : c.idx (j + 1) < s.length := c.reindexed_stage_lt_length (j + 1) h1
      have hmono : c.idx j ≤ c.idx (j + 1) := le_of_lt (c.tower_index_lt_succ j hlt)
      rw [SchemeTowerOver.append_map_of_lt_1 s' t' hlt,
        append_tower_map_index s t s' t' c e j (le_of_lt hj) hlt
          (SchemeTowerOver.append_tower_obj_of_le s' t' (le_of_lt hlt))
          (concat_comparison_before_length s t s' t' c e j hlt),
        append_tower_map_index s t s' t' c e (j + 1) hj h1
          (SchemeTowerOver.append_tower_obj_of_le s' t' (le_of_lt h1))
          (concat_comparison_before_length s t s' t' c e (j + 1) h1),
        descent_map_congr (s.append_reindexed_tower_maps t) (concat_index_of_lt s t s' t' c e j hlt)
          (concat_index_of_lt s t s' t' c e (j + 1) h1) hd hmono
          (congrArg (s.append_reindexed_tower_maps t).obj (concat_index_of_lt s t s' t' c e (j + 1) h1))
          (congrArg (s.append_reindexed_tower_maps t).obj (concat_index_of_lt s t s' t' c e j hlt)).symm,
        append_descend_of_le s t hmono (le_of_lt hc1)]
      simp [reindexed_step_commutes c j hlt]
    · have hjn : j + 1 = s'.length := by omega
      have hcj : c.idx j < s.length := c.reindexed_stage_lt_length j hlt
      have h_loc_20172 : c.idx s'.length = s.length := c.reindex_length_1
      have h_loc_24973 : c.idx (j + 1) = s.length := by rw [hjn]; exact h_loc_20172
      have h_lt_733 : concat_tower_index s t s' t' c e j = c.idx j := concat_index_of_lt s t s' t' c e j hlt
      have hidx1 : concat_tower_index s t s' t' c e  (j + 1) = s.length + e.idx 0 := by
        rw [concat_index_of_ge s t s' t' c e         (j + 1) (le_of_eq hjn.symm),
          show j + 1 - s'.length = 0 by omega]
      have h_le_4336 : c.idx j ≤ s.length + e.idx 0 :=
        le_trans (le_of_lt hcj) (Nat.le_add_right _ _)
      rw [SchemeTowerOver.append_map_of_lt_1 s' t' hlt,
        append_tower_map_index s t s' t' c               e j (le_of_lt hj) hlt
          (SchemeTowerOver.append_tower_obj_of_le s' t'          (le_of_lt hlt))
          (concat_comparison_before_length s t s' t' c e          j hlt),
        append_tower_map_shift s t s'                    t' c e (j + 1) 0 hj (le_of_eq hjn.symm)
          (show j + 1 - s'.length = 0 by omega) (Nat.zero_le _)
          (congrArg (s'.append_reindexed_tower_maps t').obj (show j + 1 = s'.length + 0 by omega))
          (congrArg (s.append_reindexed_tower_maps t).obj hidx1.symm),
        descent_map_congr (s.append_reindexed_tower_maps t) h_lt_733 hidx1 hd h_le_4336
          (congrArg (s.append_reindexed_tower_maps t).obj hidx1)
          (congrArg (s.append_reindexed_tower_maps t).obj h_lt_733).symm]
      simp only [append_tower_component, append_obj_add_iso_zero,        Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
      rw [append_iso_inv_descend                         s t (le_of_lt hcj) h_le_4336, tail_map_zero_comp_assoc e,
        reindexed_step_commutes c j hlt,
        reindexed_map_transport c hjn hlt le_rfl (congrArg s'.obj hjn)
          (congrArg (fun n => s.obj (c.idx n)) hjn.symm),
        descent_map_congr s (rfl : c.idx j = c.idx  j) h_loc_24973
          (le_of_lt (c.tower_index_lt_succ j          hlt)) (le_of_lt hcj)
          (congrArg s.obj h_loc_24973) rfl,
        terminal_map_eq_stage_map c (congrArg s.obj         h_loc_20172)]
      simp
      all_goals exact reassoc_middle_composite _ _         _ _ _
  · have has_independent_restrictions : s'.length ≤ j := not_lt.1 hlt
    obtain ⟨q, rfl⟩ : ∃ q, j = s'.length + q := ⟨j - s'.length, by omega⟩
    have tangent_size_one_of_height_axioms : q < t'.length := by omega
    have hmono : e.idx q < e.idx (q + 1) := e.tower_index_lt_succ q tangent_size_one_of_height_axioms
    have h_loc_17911 : concat_tower_index s t s' t' c e (s'.length + q) = s.length + e.idx q := by
      rw [concat_index_of_ge s t s' t' c e (s'.length + q) (Nat.le_add_right _ _),
        show s'.length + q - s'.length = q by omega]
    have h_loc_18348 : concat_tower_index s t s' t' c e (s'.length + q + 1) = s.length + e.idx (q + 1) := by
      rw [concat_index_of_ge s t s' t' c e (s'.length + q + 1) (by omega),
        show s'.length + q + 1 - s'.length = q + 1 by omega]
    rw [append_tower_map_shift s t s' t' c e (s'.length + q) q (le_of_lt hj)
        (Nat.le_add_right _ _)
        (show s'.length + q - s'.length = q by omega) (le_of_lt tangent_size_one_of_height_axioms) rfl
        (congrArg (s.append_reindexed_tower_maps t).obj h_loc_17911.symm),
      append_tower_map_shift s t s' t' c e (s'.length + q + 1) (q + 1) hj (by omega)
        (show s'.length + q + 1 - s'.length = q + 1 by omega) tangent_size_one_of_height_axioms rfl
        (congrArg (s.append_reindexed_tower_maps t).obj h_loc_18348.symm),
      descent_map_congr (s.append_reindexed_tower_maps t) h_loc_17911 h_loc_18348 hd
        (show s.length + e.idx q ≤ s.length + e.idx (q + 1) by omega)
        (congrArg (s.append_reindexed_tower_maps t).obj h_loc_18348) (congrArg (s.append_reindexed_tower_maps t).obj h_loc_17911).symm]
    simp only [append_tower_component, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [SchemeTowerOver.append_map_add_assoc, tail_transition_commutes_assoc e q tangent_size_one_of_height_axioms,
      append_iso_inv_transport s t (le_of_lt hmono)]

private theorem concat_transition_tail (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    (s'.append_reindexed_tower_maps t').blowup_sequence_of_tower_with_centers.transition_map j ≫ composite_tower_stage s t s' t' c e j (le_of_lt hj) =
      composite_tower_stage s t s' t' c e (j + 1) hj ≫
        (s.append_reindexed_tower_maps t).blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem (le_of_lt (append_reindex_lt_succ s t s' t' c e j hj)) := by
  rw [SchemeTowerOver.tower_of_centers_transition_map]
  exact concat_transition_head s t s' t' c e j hj _

private theorem comp_inv_hom_cancel_1 {A B C D : Scheme.{u}} (g : A ⟶ B) (m : B ⟶ C) (ι : D ≅ C) :
    (g ≫ m ≫ ι.inv) ≫ ι.hom = g ≫ m := by
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem comp_opposite_transports_cancel {A B C D : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C)
    (h1 : C = D) (h2 : D = C) :
    (g ≫ f ≫ eqToHom h1) ≫ eqToHom h2 = g ≫ f := by
  subst h1
  simp only [eqToHom_refl, Category.comp_id]

private theorem concat_stage_map_add (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (i : ℕ) (hi : i ≤ t'.length) :
    append_tail_morphism s t s' t' c e i hi ≫ (SchemeTowerOver.append_obj_add_iso s t (e.idx i)).hom =
      (SchemeTowerOver.append_obj_add_iso s' t' i).hom ≫ e.map i hi :=
  comp_inv_hom_cancel_1 (SchemeTowerOver.append_obj_add_iso s' t' i).hom (e.map i hi)
    (SchemeTowerOver.append_obj_add_iso s t (e.idx i))

private theorem center_comap_congr {Y : Scheme.{u}} (d : SchemeTowerOver Y) {a b : ℕ}
    (hab : a = b) {W : Scheme.{u}} (hW : W = d.obj a) (hW' : W = d.obj b) :
    (d.center a).comap (eqToHom hW) = (d.center b).comap (eqToHom hW') := by
  subst hab
  rfl

private theorem center_comap_comp_transport {Y : Scheme.{u}} (d : SchemeTowerOver Y) {a b : ℕ}
    (hab : a = b) {Z Z' W : Scheme.{u}} (p : Z ⟶ Z') (f : Z' ⟶ W)
    (hW : W = d.obj a) (hW' : W = d.obj b) :
    (d.center a).comap (p ≫ f ≫ eqToHom hW) = (d.center b).comap (p ≫ f ≫ eqToHom hW') := by
  subst hab
  rfl

private theorem center_comap_transport_1 {Y : Scheme.{u}} (d : SchemeTowerOver Y) {a b : ℕ}
    (hab : b = a) {Z : Scheme.{u}} (v : Z ⟶ d.obj b) (q : d.obj b = d.obj a) :
    (d.center a).comap (v ≫ eqToHom q) = (d.center b).comap v := by
  subst hab
  simp

private theorem append_center_add (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (n : ℕ) :
    (s.append_reindexed_tower_maps t).center (s.length + n) =
      (t.center n).comap (SchemeTowerOver.append_obj_add_iso s t n).hom := by
  cases n with
  | zero =>
    refine Eq.trans (SchemeTowerOver.append_center_at_length s t) ?_
    exact (Scheme.IdealSheafData.comap_comp (t.center 0)
      (eqToHom (SchemeTowerOver.append_tower_obj_of_le s t (le_refl s.length))) t.isoZero.inv).symm
  | succ k =>
    have hlt : s.length < s.length + (k + 1) := by omega
    have hsub : s.length + (k + 1) - s.length = k + 1 := by omega
    refine Eq.trans (SchemeTowerOver.append_center_of_length_lt s t hlt) ?_
    exact center_comap_congr t hsub (SchemeTowerOver.append_tower_obj_of_gt s t hlt)
      (SchemeTowerOver.append_obj_add_succ s t k)

private theorem tail_stage_map_congr (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) {a b : ℕ} (hab : a = b)
    (ha : a ≤ t'.length) (hb : b ≤ t'.length) {W : Scheme.{u}}
    (h1 : (s'.append_reindexed_tower_maps t').obj (s'.length + b) = (s'.append_reindexed_tower_maps t').obj (s'.length + a))
    (h2 : (s.append_reindexed_tower_maps t).obj (s.length + e.idx a) = W)
    (h2' : (s.append_reindexed_tower_maps t).obj (s.length + e.idx b) = W) :
    eqToHom h1 ≫ append_tail_morphism s t s' t' c e a ha ≫ eqToHom h2 =
      append_tail_morphism s t s' t' c e b hb ≫ eqToHom h2' := by
  subst hab
  rw [eqToHom_refl, Category.id_comp]

private theorem concat_stage_projection (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) (h : j < s'.length) :
    composite_tower_stage s t s' t' c e j hj =
      eqToHom (SchemeTowerOver.append_tower_obj_of_le s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) ≫
        eqToHom (concat_comparison_before_length s t s' t' c e j h) := dif_pos h

private theorem concat_stage_transition (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    (s'.append_reindexed_tower_maps t').blowup_sequence_of_tower_with_centers.center j =
      ((s.append_reindexed_tower_maps t).blowup_sequence_of_tower_with_centers.center (concat_tower_index s t s' t' c e j)).comap
        (composite_tower_stage s t s' t' c e j (le_of_lt hj)) := by
  show (s'.append_reindexed_tower_maps t').center j =
      ((s.append_reindexed_tower_maps t).center (concat_tower_index s t s' t' c e j)).comap
        (composite_tower_stage s t s' t' c e j (le_of_lt hj))
  by_cases h : j < s'.length
  · have hci : c.idx j < s.length := c.reindexed_stage_lt_length j h
    have h_loc_9587 : concat_tower_index s t s' t' c e j = c.idx j := concat_index_of_lt s t s' t' c e j h
    have hc : s'.center j = (s.center (c.idx j)).comap (c.map j (le_of_lt h)) :=
      c.comap_eq_center j (by rw [SchemeTowerOver.scheme_tower_of_centers_length]; exact h)
    have h_le_8298 : (eqToHom (SchemeTowerOver.append_tower_obj_of_le s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) ≫
          eqToHom (SchemeTowerOver.append_tower_obj_of_le s t (le_of_lt hci)).symm) ≫
          eqToHom (SchemeTowerOver.append_tower_obj_of_le s t (le_of_lt hci)) =
        eqToHom (SchemeTowerOver.append_tower_obj_of_le s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) :=
      comp_opposite_transports_cancel _ _ _ _
    rw [concat_stage_projection s t s' t' c e j (le_of_lt hj) h,
      center_comap_comp_transport (s.append_reindexed_tower_maps t) h_loc_9587
        (eqToHom (SchemeTowerOver.append_tower_obj_of_le s' t' (le_of_lt h))) (c.map j (le_of_lt h))
        (concat_comparison_before_length s t s' t' c e j h)
        (SchemeTowerOver.append_tower_obj_of_le s t (le_of_lt hci)).symm,
      SchemeTowerOver.append_tower_center_of_lt s t hci, ← Scheme.IdealSheafData.comap_comp, h_le_8298,
      SchemeTowerOver.append_tower_center_of_lt s' t' h, hc]
    exact (Scheme.IdealSheafData.comap_comp _ _ _).symm
  · have has_independent_restrictions : s'.length ≤ j := not_lt.1 h
    obtain ⟨i, rfl⟩ : ∃ i, j = s'.length + i := ⟨j - s'.length, by omega⟩
    have exists_strip_exp_power : i < t'.length := by omega
    have h_le_8743 : i ≤ t'.length := le_of_lt exists_strip_exp_power
    have hsub : s'.length + i - s'.length = i := by omega
    have hidx : concat_tower_index s t s' t' c e (s'.length + i) = s.length + e.idx i := by
      rw [concat_index_of_ge s t s' t' c e (s'.length + i) has_independent_restrictions, hsub]
    have h_loc_5805 : composite_tower_stage s t s' t' c e (s'.length + i) (le_of_lt hj) =
        eqToHom (append_obj_eq_offset s' t' (s'.length + i) has_independent_restrictions) ≫
          append_tail_morphism s t s' t' c e (s'.length + i - s'.length)
            (stage_sub_length_le_tail_length s' t' (s'.length + i) (le_of_lt hj)) ≫
          eqToHom (append_index_of_length_le s t s' t' c e (s'.length + i) has_independent_restrictions) :=
      dif_neg (not_lt.2 has_independent_restrictions)
    have hshift := tail_stage_map_congr s t s' t' c e hsub
      (stage_sub_length_le_tail_length s' t' (s'.length + i) (le_of_lt hj)) h_le_8743
      (append_obj_eq_offset s' t' (s'.length + i) has_independent_restrictions)
      (append_index_of_length_le s t s' t' c e (s'.length + i) has_independent_restrictions)
      (congrArg (s.append_reindexed_tower_maps t).obj hidx.symm)
    have h_loc_13633 : append_tail_morphism s t s' t' c e i h_le_8743 ≫ (SchemeTowerOver.append_obj_add_iso s t (e.idx i)).hom =
        (SchemeTowerOver.append_obj_add_iso s' t' i).hom ≫ e.map i h_le_8743 :=
      concat_stage_map_add s t s' t' c e i h_le_8743
    have center_eq_comap_1 : t'.center i = (t.center (e.idx i)).comap (e.map i h_le_8743) :=
      e.comap_eq_center i (by rw [SchemeTowerOver.scheme_tower_of_centers_length]; exact exists_strip_exp_power)
    rw [h_loc_5805, hshift,
      center_comap_transport_1 (s.append_reindexed_tower_maps t) hidx.symm (append_tail_morphism s t s' t' c e i h_le_8743)
        (congrArg (s.append_reindexed_tower_maps t).obj hidx.symm),
      append_center_add s t (e.idx i), ← Scheme.IdealSheafData.comap_comp, h_loc_13633,
      append_center_add s' t' i, center_eq_comap_1]
    exact (Scheme.IdealSheafData.comap_comp _ _ _).symm

private theorem comap_iso_ne_top {Y Z : Scheme.{u}} (g : Y ≅ Z) (J : Z.IdealSheafData)
    (blo_104 : J ≠ ⊤) : J.comap g.hom ≠ ⊤ := by
  obtain ⟨x, hx⟩ := exists_mem_support_of_ne_top J blo_104
  have h1 : (g.inv ≫ g.hom).base x ∈ J.support := by
    rw [g.inv_hom_id]
    simpa using hx
  have h2 : g.hom.base (g.inv.base x) ∈ J.support := by simpa using h1
  exact AlgebraicGeometry.Scheme.IdealSheafData.ne_top_of_mem_support (J.comap g.hom)
    (g.inv.base x) (AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_of_mem_support.mpr h2)

private theorem comap_eq_to_hom_ne_top {Y Z : Scheme.{u}} (h : Y = Z) (J : Z.IdealSheafData)
    (blo_104 : J ≠ ⊤) : J.comap (eqToHom h) ≠ ⊤ :=
  comap_iso_ne_top (eqToIso h) J blo_104

private theorem concat_center_comap (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (j : ℕ)
    (hj : j < s'.length + t'.length) : (s'.append_reindexed_tower_maps t').blowup_sequence_of_tower_with_centers.center j ≠ ⊤ := by
  show (s'.append_reindexed_tower_maps t').center j ≠ ⊤
  rcases lt_trichotomy j s'.length with h | h | h
  · have eva_108 : s'.center j ≠ ⊤ :=
      c.finite_type_scheme_reduction j (by rw [SchemeTowerOver.scheme_tower_of_centers_length]; exact h)
    rw [SchemeTowerOver.append_tower_center_of_lt s' t' h]
    exact comap_eq_to_hom_ne_top _ _ eva_108
  · subst h
    have ht : 0 < t'.length := by omega
    have h0 : t'.center 0 ≠ ⊤ :=
      e.finite_type_scheme_reduction 0 (by rw [SchemeTowerOver.scheme_tower_of_centers_length]; exact ht)
    have h2' : (t'.center 0).comap t'.isoZero.inv ≠ ⊤ :=
      comap_iso_ne_top t'.isoZero.symm (t'.center 0) h0
    rw [SchemeTowerOver.append_center_at_length s' t']
    exact comap_eq_to_hom_ne_top _ _ h2'
  · have hsub : j - s'.length < t'.length := by omega
    have eva_108 : t'.center (j - s'.length) ≠ ⊤ :=
      e.finite_type_scheme_reduction (j - s'.length) (by rw [SchemeTowerOver.scheme_tower_of_centers_length]; exact hsub)
    rw [SchemeTowerOver.append_center_of_length_lt s' t' h]
    exact comap_eq_to_hom_ne_top _ _ eva_108

private theorem exists_pullback_point_2 {A A' Z Z' : Scheme.{u}} {p : A' ⟶ A} {q : A' ⟶ Z'}
    {f : A ⟶ Z} {g : Z' ⟶ Z} (h : IsPullback p q f g) (a : ↥A) (b : ↥Z')
    (hab : f.base a = g.base b) : ∃ a' : ↥A', p.base a' = a := by
  obtain ⟨w, hw1, h_arg_14234⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback a b hab
  refine ⟨h.isoPullback.inv.base w, ?_⟩
  have h2 : h.isoPullback.hom ≫ pullback.fst f g = p := h.isoPullback_hom_fst
  have key : h.isoPullback.inv ≫ p = pullback.fst f g := by
    calc h.isoPullback.inv ≫ p
        = h.isoPullback.inv ≫ h.isoPullback.hom ≫ pullback.fst f g := by rw [h2]
      _ = pullback.fst f g := by rw [Iso.inv_hom_id_assoc]
  calc p.base (h.isoPullback.inv.base w)
      = (h.isoPullback.inv ≫ p).base w := rfl
    _ = (pullback.fst f g).base w := by rw [key]
    _ = a := hw1

private theorem mem_tower_center_support {Y : Scheme.{u}} (d : SchemeTowerOver Y) (i : ℕ)
    (w : ↥(d.blowup_sequence_of_tower_with_centers.extend_by_product i)) (hw : w ∈ (d.center i).support) :
    w ∈ (d.blowup_sequence_of_tower_with_centers.center i).support := by
  rw [SchemeTowerOver.tower_center_eq]
  exact hw

private theorem append_proj_seam_transport {Y : Scheme.{u}} (s : SchemeTowerOver Y)
    (t : SchemeTowerOver (s.obj s.length))
    (h1 : (s.append_reindexed_tower_maps t).obj (s.length + 0) = s.obj (s.length + 0))
    (h2 : (s.append_reindexed_tower_maps t).obj (s.length + 0) = s.obj s.length) :
    eqToHom h1 ≫ s.proj (s.length + 0) = eqToHom h2 ≫ s.proj s.length := rfl

private theorem append_proj_add {Y : Scheme.{u}} (s : SchemeTowerOver Y)
    (t : SchemeTowerOver (s.obj s.length)) (n : ℕ) :
    (s.append_reindexed_tower_maps t).proj (s.length + n) =
      (SchemeTowerOver.append_obj_add_iso s t n).hom ≫ t.proj n ≫ s.proj s.length := by
  induction n with
  | zero =>
      have hA : (SchemeTowerOver.append_obj_add_iso s t 0).hom ≫ t.proj 0 ≫ s.proj s.length =
          eqToHom (SchemeTowerOver.append_obj_length_add_zero s t) ≫ s.proj s.length := by
        rw [append_obj_add_iso_zero, SchemeTowerOver.proj_zero_1, Category.assoc, Iso.inv_hom_id_assoc]
      exact ((SchemeTowerOver.append_proj_of_le_length s t (le_of_eq (Nat.add_zero s.length))).trans
        (append_proj_seam_transport s t _ _)).trans hA.symm
  | succ n ih =>
      have hs : (s.append_reindexed_tower_maps t).proj (s.length + (n + 1)) =
          (s.append_reindexed_tower_maps t).map (s.length + n) ≫ (s.append_reindexed_tower_maps t).proj (s.length + n) :=
        SchemeTowerOver.proj_succ (s.append_reindexed_tower_maps t) (s.length + n)
      rw [hs, ih, SchemeTowerOver.append_map_add_assoc, ← Category.assoc (t.map n),
        ← SchemeTowerOver.proj_succ]

private theorem concat_tower_stage_condition (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) (i : ℕ)
    (hi : i < s.length + t.length)
    (h_loc_19713 : ∀ j : ℕ, j < s'.length + t'.length → concat_tower_index s t s' t' c e j ≠ i)
    (z : ↥((s.append_reindexed_tower_maps t).blowup_sequence_of_tower_with_centers.extend_by_product i)) (hz : z ∈ ((s.append_reindexed_tower_maps t).blowup_sequence_of_tower_with_centers.center i).support)
    (x' : ↥X') :
    φ.base x' ≠ ((s.append_reindexed_tower_maps t).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec i).base z := by
  intro heq
  have bounded_integral_weighted_coeff : z ∈ ((s.append_reindexed_tower_maps t).center i).support := by
    rw [SchemeTowerOver.tower_center_eq] at hz
    exact hz
  have h_mem_1454 : φ.base x' = ((s.append_reindexed_tower_maps t).proj i).base z :=
    heq.trans (congrArg (fun m : (s.append_reindexed_tower_maps t).blowup_sequence_of_tower_with_centers.extend_by_product i ⟶ X => m.base z)
      (SchemeTowerOver.structure_morphism_eq_proj (s.append_reindexed_tower_maps t) i))
  by_cases hlt : i < s.length
  · have hobj : (s.append_reindexed_tower_maps t).obj i = s.obj i := SchemeTowerOver.append_tower_obj_of_le s t (le_of_lt hlt)
    rw [SchemeTowerOver.append_tower_center_of_lt s t hlt] at bounded_integral_weighted_coeff
    have hzs : (eqToHom hobj).base z ∈ (s.center i).support :=
      Scheme.IdealSheafData.mem_support_comap_of_mem_support.mp bounded_integral_weighted_coeff
    have heq2 : φ.base x' = (s.proj i).base ((eqToHom hobj).base z) :=
      (h_mem_1454.trans (congrArg (fun m : (s.append_reindexed_tower_maps t).obj i ⟶ X => m.base z)
          (SchemeTowerOver.append_proj_of_le_length s t (le_of_lt hlt)))).trans rfl
    refine c.omitted i ?_ ?_ ((eqToHom hobj).base z) ?_ x' ?_
    · rw [SchemeTowerOver.scheme_tower_of_centers_length]
      exact hlt
    · intro j hj hji
      rw [SchemeTowerOver.scheme_tower_of_centers_length] at hj
      exact h_loc_19713 j (by omega) ((concat_index_of_lt s t s' t' c e j hj).trans hji)
    · exact mem_tower_center_support s i _ hzs
    · exact heq2.trans (congrArg (fun m : s.obj i ⟶ X => m.base ((eqToHom hobj).base z))
        (SchemeTowerOver.structure_morphism_eq_proj s i)).symm
  · have has_independent_restrictions : s.length ≤ i := not_lt.1 hlt
    obtain ⟨n, rfl⟩ : ∃ n, i = s.length + n := ⟨i - s.length, by omega⟩
    have hn : n < t.length := by omega
    rw [append_center_add s t n] at bounded_integral_weighted_coeff
    have hzt : ((SchemeTowerOver.append_obj_add_iso s t n).hom).base z ∈ (t.center n).support :=
      Scheme.IdealSheafData.mem_support_comap_of_mem_support.mp bounded_integral_weighted_coeff
    have heq2 : φ.base x' =
        (s.proj s.length).base ((t.proj n).base (((SchemeTowerOver.append_obj_add_iso s t n).hom).base z)) :=
      (h_mem_1454.trans (congrArg (fun m : (s.append_reindexed_tower_maps t).obj (s.length + n) ⟶ X => m.base z)
          (append_proj_add s t n))).trans rfl
    have eval2_smul_of_is_homogeneous : (s.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec s.blowup_sequence_of_tower_with_centers.length).base
        ((t.proj n).base (((SchemeTowerOver.append_obj_add_iso s t n).hom).base z)) = φ.base x' :=
      (congrArg (fun m : s.obj s.length ⟶ X =>
          m.base ((t.proj n).base (((SchemeTowerOver.append_obj_add_iso s t n).hom).base z)))
        (SchemeTowerOver.structure_morphism_eq_proj s s.blowup_sequence_of_tower_with_centers.length)).trans heq2.symm
    obtain ⟨a', ha'⟩ := exists_pullback_point_2 c.terminal_square_is_pullback
      ((t.proj n).base (((SchemeTowerOver.append_obj_add_iso s t n).hom).base z)) x' eval2_smul_of_is_homogeneous
    refine e.omitted n ?_ ?_ (((SchemeTowerOver.append_obj_add_iso s t n).hom).base z) ?_ a' ?_
    · rw [SchemeTowerOver.scheme_tower_of_centers_length]
      exact hn
    · intro m hm hmn
      rw [SchemeTowerOver.scheme_tower_of_centers_length] at hm
      refine h_loc_19713 (s'.length + m) (by omega) ?_
      rw [concat_index_of_ge s t s' t' c e (s'.length + m) (Nat.le_add_right _ _),
        show s'.length + m - s'.length = m by omega, hmn]
    · exact mem_tower_center_support t n _ hzt
    · exact ha'.trans (congrArg (fun m : t.obj n ⟶ s.obj s.length =>
        m.base (((SchemeTowerOver.append_obj_add_iso s t n).hom).base z))
        (SchemeTowerOver.structure_morphism_eq_proj t n)).symm

def append_reindexed_tower_maps (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (s' : SchemeTowerOver X') (t' : SchemeTowerOver (s'.obj s'.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) :
    ReindexedSchemeTowerMap φ (s'.append_reindexed_tower_maps t').blowup_sequence_of_tower_with_centers (s.append_reindexed_tower_maps t).blowup_sequence_of_tower_with_centers where
  idx := concat_tower_index s t s' t' c e
  map := composite_tower_stage s t s' t' c e
  scheme_eq := concat_index_terminal s t s' t' c e
  scheme_bound := concat_index_strict_step s t s' t' c e
  scheme_dimension_bound := append_reindex_lt_succ s t s' t' c e
  isPullback := concat_index_le_length s t s' t' c e
  step := concat_transition_tail s t s' t' c e
  comap_eq_center := concat_stage_transition s t s' t' c e
  finite_type_scheme_reduction := concat_center_comap s t s' t' c e
  omitted := concat_tower_stage_condition s t s' t' c e

end h_arg_5450

end ReindexedSchemeTowerMap

theorem compatible_blowup_sequences.nonempty_reindexed_tower_map {X X' : Scheme.{u}} {φ : X' ⟶ X}
    {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X} (h : compatible_blowup_sequences φ s' s) :
    Nonempty (ReindexedSchemeTowerMap φ s' s) := by
  obtain ⟨idx, e, hlt, hmono, hlen, hsup, hfst, exists_square_parameter_configuration, center_eq_comap_1⟩ := h
  refine ⟨{
    idx := idx
    map := fun j hj => (e j hj).hom ≫ pullback.snd φ (s.structure_morphism_to_spec (idx j))
    scheme_eq := hlen
    scheme_bound := hlt
    scheme_dimension_bound := fun j hj => hmono j (j + 1) hj (Nat.lt_succ_self j)
    isPullback := ?_
    step := ?_
    comap_eq_center := ?_
    finite_type_scheme_reduction := ?_
    omitted := ?_ }⟩
  · intro j hj
    have hp : IsPullback ((e j hj).hom ≫ pullback.snd φ (s.structure_morphism_to_spec (idx j)))
        ((e j hj).hom ≫ pullback.fst φ (s.structure_morphism_to_spec (idx j))) (s.structure_morphism_to_spec (idx j)) φ :=
      ReindexedSchemeTowerMap.is_pullback_precompose_iso (e j hj)
        (IsPullback.of_hasPullback φ (s.structure_morphism_to_spec (idx j))).flip
    rw [hfst j hj] at hp
    exact hp
  · intro j hj
    have hr : idx j ≤ idx (j + 1) := le_of_lt (hmono j (j + 1) hj (Nat.lt_succ_self j))
    have det_eq_weight_two_minor : (s'.transition_map j ≫ (e j (le_of_lt hj)).hom) ≫
          pullback.snd φ (s.structure_morphism_to_spec (idx j)) =
        ((e (j + 1) hj).hom ≫ s.pullback_transition φ hr) ≫ pullback.snd φ (s.structure_morphism_to_spec (idx j)) :=
      congrArg (fun m => m ≫ pullback.snd φ (s.structure_morphism_to_spec (idx j))) (exists_square_parameter_configuration j hj hr)
    calc s'.transition_map j ≫ ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.structure_morphism_to_spec (idx j)))
        = (s'.transition_map j ≫ (e j (le_of_lt hj)).hom) ≫
            pullback.snd φ (s.structure_morphism_to_spec (idx j)) := (Category.assoc _ _ _).symm
      _ = ((e (j + 1) hj).hom ≫ s.pullback_transition φ hr) ≫
            pullback.snd φ (s.structure_morphism_to_spec (idx j)) := det_eq_weight_two_minor
      _ = (e (j + 1) hj).hom ≫
            (s.pullback_transition φ hr ≫ pullback.snd φ (s.structure_morphism_to_spec (idx j))) := Category.assoc _ _ _
      _ = (e (j + 1) hj).hom ≫
            (pullback.snd φ (s.structure_morphism_to_spec (idx (j + 1))) ≫ s.exists_prime_le_of_derivative_det_not_mem hr) := by
              rw [BlowupSequence_1.pullback_transition_snd]
      _ = ((e (j + 1) hj).hom ≫ pullback.snd φ (s.structure_morphism_to_spec (idx (j + 1)))) ≫
            s.exists_prime_le_of_derivative_det_not_mem hr := (Category.assoc _ _ _).symm
  · exact center_eq_comap_1
  · intro j hj htop
    obtain ⟨x, hx⟩ := (hsup (idx j) (hlt j hj)).mpr ⟨j, hj, rfl⟩
    refine AlgebraicGeometry.Scheme.IdealSheafData.ne_top_of_mem_support _ x hx ?_
    have h1 : (s.center (idx j)).comap
        ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.structure_morphism_to_spec (idx j))) = ⊤ :=
      (center_eq_comap_1 j hj).symm.trans htop
    have h2 : ((s.center (idx j)).comap
          ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.structure_morphism_to_spec (idx j)))).comap
          (e j (le_of_lt hj)).inv =
        (⊤ : (s'.extend_by_product j).IdealSheafData).comap (e j (le_of_lt hj)).inv := by
      rw [h1]
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id_assoc,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_top] at h2
    exact h2
  · intro i hi h_loc_19713 z hz x' heq
    obtain ⟨w, _, exists_norm_reduction⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback x' z heq
    have hmem : w ∈ ((s.center i).comap (pullback.snd φ (s.structure_morphism_to_spec i))).support := by
      have hw : (pullback.snd φ (s.structure_morphism_to_spec i)).base w ∈ (s.center i).support := by
        rw [exists_norm_reduction]
        exact hz
      exact AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_of_mem_support.mpr hw
    obtain ⟨j, hj, hji⟩ := (hsup i hi).mp ⟨w, hmem⟩
    exact h_loc_19713 j hj hji

theorem blowup_sequence_base_change_compatibility {k : Type u} [Field k] {X X' : Scheme.{u}} (φ : X' ⟶ X)
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData}
    {p' : X' ⟶ Spec (CommRingCat.of k)} {I' : X'.IdealSheafData} {m' : ℕ}
    {E' : List X'.IdealSheafData}
    (S : IdealSheafTowerWithProjections p I m E)
    (T : IdealSheafTowerWithProjections (S.proj S.toSchemeTowerOver.length ≫ p) (S.ideal S.toSchemeTowerOver.length) m
      (S.boundary S.toSchemeTowerOver.length))
    (S' : IdealSheafTowerWithProjections p' I' m' E')
    (T' : IdealSheafTowerWithProjections (S'.proj S'.toSchemeTowerOver.length ≫ p') (S'.ideal S'.toSchemeTowerOver.length)
      m' (S'.boundary S'.toSchemeTowerOver.length))
    (hinv : IdealSheafLocusInvariance.{u})
    (c : ReindexedSchemeTowerMap φ S'.toSchemeTowerOver.blowup_sequence_of_tower_with_centers S.toSchemeTowerOver.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map T'.toSchemeTowerOver.blowup_sequence_of_tower_with_centers T.toSchemeTowerOver.blowup_sequence_of_tower_with_centers) :
    compatible_blowup_sequences φ (S'.append_reindexed_tower_maps T' hinv).boundary_tower_of_maximal.toBlowupSequence_1
      (S.append_reindexed_tower_maps T hinv).boundary_tower_of_maximal.toBlowupSequence_1 := by
  have C : ReindexedSchemeTowerMap φ (S'.toSchemeTowerOver.append_reindexed_tower_maps T'.toSchemeTowerOver).blowup_sequence_of_tower_with_centers
      (S.toSchemeTowerOver.append_reindexed_tower_maps T.toSchemeTowerOver).blowup_sequence_of_tower_with_centers :=
    ReindexedSchemeTowerMap.append_reindexed_tower_maps S.toSchemeTowerOver T.toSchemeTowerOver S'.toSchemeTowerOver T'.toSchemeTowerOver c e
  have h1 : (S.append_reindexed_tower_maps T hinv).boundary_tower_of_maximal.toBlowupSequence_1 =
      (S.toSchemeTowerOver.append_reindexed_tower_maps T.toSchemeTowerOver).blowup_sequence_of_tower_with_centers :=
    IdealSheafTowerWithProjections.maximal_boundary_tower (S.append_reindexed_tower_maps T hinv)
  have h2 : (S'.append_reindexed_tower_maps T' hinv).boundary_tower_of_maximal.toBlowupSequence_1 =
      (S'.toSchemeTowerOver.append_reindexed_tower_maps T'.toSchemeTowerOver).blowup_sequence_of_tower_with_centers :=
    IdealSheafTowerWithProjections.maximal_boundary_tower (S'.append_reindexed_tower_maps T' hinv)
  rw [h1, h2]
  exact C.compatible_blowups_of_reindexed_map

theorem base_change_ideal_compatibility {k k' : Type u} [Field k] [Field k']
    {X X' : Scheme.{u}} (φ : X' ⟶ X)
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData}
    {p' : X' ⟶ Spec (CommRingCat.of k')} {I' : X'.IdealSheafData} {m' : ℕ}
    {E' : List X'.IdealSheafData}
    (S : IdealSheafTowerWithProjections p I m E)
    (T : IdealSheafTowerWithProjections (S.proj S.toSchemeTowerOver.length ≫ p) (S.ideal S.toSchemeTowerOver.length) m
      (S.boundary S.toSchemeTowerOver.length))
    (S' : IdealSheafTowerWithProjections p' I' m' E')
    (T' : IdealSheafTowerWithProjections (S'.proj S'.toSchemeTowerOver.length ≫ p') (S'.ideal S'.toSchemeTowerOver.length)
      m' (S'.boundary S'.toSchemeTowerOver.length))
    (hinv : IdealSheafLocusInvariance.{u})
    (c : ReindexedSchemeTowerMap φ S'.toSchemeTowerOver.blowup_sequence_of_tower_with_centers S.toSchemeTowerOver.blowup_sequence_of_tower_with_centers)
    (e : ReindexedSchemeTowerMap c.terminal_tower_map T'.toSchemeTowerOver.blowup_sequence_of_tower_with_centers T.toSchemeTowerOver.blowup_sequence_of_tower_with_centers) :
    compatible_blowup_sequences φ (S'.append_reindexed_tower_maps T' hinv).boundary_tower_of_maximal.toBlowupSequence_1
      (S.append_reindexed_tower_maps T hinv).boundary_tower_of_maximal.toBlowupSequence_1 := by
  have C : ReindexedSchemeTowerMap φ (S'.toSchemeTowerOver.append_reindexed_tower_maps T'.toSchemeTowerOver).blowup_sequence_of_tower_with_centers
      (S.toSchemeTowerOver.append_reindexed_tower_maps T.toSchemeTowerOver).blowup_sequence_of_tower_with_centers :=
    ReindexedSchemeTowerMap.append_reindexed_tower_maps S.toSchemeTowerOver T.toSchemeTowerOver S'.toSchemeTowerOver T'.toSchemeTowerOver c e
  have h1 : (S.append_reindexed_tower_maps T hinv).boundary_tower_of_maximal.toBlowupSequence_1 =
      (S.toSchemeTowerOver.append_reindexed_tower_maps T.toSchemeTowerOver).blowup_sequence_of_tower_with_centers :=
    IdealSheafTowerWithProjections.maximal_boundary_tower (S.append_reindexed_tower_maps T hinv)
  have h2 : (S'.append_reindexed_tower_maps T' hinv).boundary_tower_of_maximal.toBlowupSequence_1 =
      (S'.toSchemeTowerOver.append_reindexed_tower_maps T'.toSchemeTowerOver).blowup_sequence_of_tower_with_centers :=
    IdealSheafTowerWithProjections.maximal_boundary_tower (S'.append_reindexed_tower_maps T' hinv)
  rw [h1, h2]
  exact C.compatible_blowups_of_reindexed_map

end SchemeGeometry_7

end
