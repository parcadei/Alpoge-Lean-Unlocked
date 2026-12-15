import Mathlib
import R.LiftUnique_M92452
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.FlatBaseChangeCompatible_M04576
import R.CartesianSchemeTowerMap_M00782
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.FiniteBlowupSequenceOfRelation_M95276
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeTowerOver

theorem tower_iso_of_compatible_steps {X : Scheme.{u}} (d d' : SchemeTowerOver X)
    (hlen : d.length = d'.length)
    (e : ∀ i : ℕ, i ≤ d.length → (d.obj i ≅ d'.obj i))
    (house_zero_2 : (e 0 (Nat.zero_le _)).hom ≫ d'.isoZero.hom = d.isoZero.hom)
    (is_unit_of_matrix_base_change : ∀ (i : ℕ) (hi : i < d.length),
      (e (i + 1) hi).hom ≫ d'.map i = d.map i ≫ (e i hi.le).hom)
    (h_exists_50 : ∀ (i : ℕ) (hi : i < d.length),
      (d'.center i).comap (e i hi.le).hom = d.center i) :
    d.blowup_sequence_of_tower_with_centers.isomorphic_blowup_sequences d'.blowup_sequence_of_tower_with_centers := by
  refine ⟨?_, fun i hi => e i (hi.trans_eq d.scheme_tower_of_centers_length), ?_, ?_, ?_⟩
  · rw [d.scheme_tower_of_centers_length, d'.scheme_tower_of_centers_length]
    exact hlen
  · rw [d'.tower_of_centers_iso_zero, d.tower_of_centers_iso_zero]
    exact house_zero_2
  · intro i hi
    rw [d'.tower_of_centers_transition_map, d.tower_of_centers_transition_map]
    exact is_unit_of_matrix_base_change i (lt_of_lt_of_eq hi d.scheme_tower_of_centers_length)
  · intro i hi
    rw [d'.tower_center_eq, d.tower_center_eq]
    exact h_exists_50 i (lt_of_lt_of_eq hi d.scheme_tower_of_centers_length)

theorem tower_of_centers_compatible {X : Scheme.{u}} (s : BlowupSequence_1 X) :
    (to_scheme_tower s).blowup_sequence_of_tower_with_centers.isomorphic_blowup_sequences s := by
  refine ⟨(scheme_tower_of_centers_length (to_scheme_tower s)).trans (to_scheme_tower_length s), fun i _ => Iso.refl _, ?_, ?_, ?_⟩
  · have h_loc_8439 : (to_scheme_tower s).blowup_sequence_of_tower_with_centers.isoZero = s.isoZero :=
      (tower_of_centers_iso_zero (to_scheme_tower s)).trans (tower_iso_zero s)
    have hz : (to_scheme_tower s).blowup_sequence_of_tower_with_centers.isoZero.hom = s.isoZero.hom :=
      congrArg (fun e : (to_scheme_tower s).blowup_sequence_of_tower_with_centers.extend_by_product 0 ≅ X => e.hom) h_loc_8439
    exact (Category.id_comp s.isoZero.hom).trans hz.symm
  · intro i _
    have hb : (to_scheme_tower s).blowup_sequence_of_tower_with_centers.transition_map i = s.transition_map i :=
      (tower_of_centers_transition_map (to_scheme_tower s) i).trans (to_scheme_tower_map s i)
    exact (Category.id_comp (s.transition_map i)).trans
      ((Category.comp_id ((to_scheme_tower s).blowup_sequence_of_tower_with_centers.transition_map i)).trans hb).symm
  · intro i _
    have hc : (to_scheme_tower s).blowup_sequence_of_tower_with_centers.center i = s.center i :=
      (tower_center_eq (to_scheme_tower s) i).trans (to_scheme_tower_center s i)
    rw [hc]
    show (s.center i).comap (𝟙 (s.extend_by_product i)) = s.center i
    simp

@[reducible]
def empty (X : Scheme.{u}) : SchemeTowerOver X := trivial_scheme_tower X

@[simp]
theorem empty_length (X : Scheme.{u}) : (empty X).length = 0 :=
  empty_tower_length_1 X

@[simp]
theorem empty_tower_obj (X : Scheme.{u}) (i : ℕ) : (empty X).obj i = X :=
  constant_tower_obj X i

@[simp]
theorem empty_tower_iso_zero (X : Scheme.{u}) : (empty X).isoZero = Iso.refl X :=
  constant_tower_iso_zero X

theorem append_obj_at_length_1 {X : Scheme.{u}} (s : SchemeTowerOver X)
    (t : SchemeTowerOver (s.obj s.length)) {j : ℕ} (h : j = s.length) :
    (s.append_reindexed_tower_maps t).obj j = s.obj s.length := by
  subst h
  exact append_tower_obj_of_le s t le_rfl

theorem append_obj_right {X : Scheme.{u}} (s : SchemeTowerOver X)
    (t : SchemeTowerOver (s.obj s.length)) {i j : ℕ} (hi : 0 < i) (h : j = s.length + i) :
    (s.append_reindexed_tower_maps t).obj j = t.obj i := by
  have h2 : j - s.length = i := by omega
  rw [append_tower_obj_of_gt s t (by omega), h2]

def append_obj_iso_right {X : Scheme.{u}} (s : SchemeTowerOver X) (t : SchemeTowerOver (s.obj s.length))
    (i j : ℕ) (h : j = s.length + i) : (s.append_reindexed_tower_maps t).obj j ≅ t.obj i :=
  if hi : 0 < i then eqToIso (append_obj_right s t hi h)
  else
    eqToIso (append_obj_at_length_1 s t (by omega)) ≪≫ t.isoZero.symm ≪≫
      eqToIso (congrArg (fun n => t.obj n) (show (0 : ℕ) = i by omega))

theorem append_right_iso_comp_iso_zero {X : Scheme.{u}} (s : SchemeTowerOver X)
    (t : SchemeTowerOver (s.obj s.length)) :
    (s.append_obj_iso_right t 0 s.length (Nat.add_zero s.length).symm).hom ≫ t.isoZero.hom =
      eqToHom (append_obj_at_length_1 s t rfl) := by
  unfold append_obj_iso_right
  rw [dif_neg (Nat.lt_irrefl 0)]
  simp

private theorem append_obj_iso_right_hom {X : Scheme.{u}} (s : SchemeTowerOver X)
    (t : SchemeTowerOver (s.obj s.length)) (i j : ℕ) (hi : 0 < i) (h : j = s.length + i) :
    (s.append_obj_iso_right t i j h).hom = eqToHom (append_obj_right s t hi h) := by
  unfold append_obj_iso_right
  rw [dif_pos hi, eqToIso.hom]

private theorem append_right_iso_succ_hom {X : Scheme.{u}} (s : SchemeTowerOver X)
    (t : SchemeTowerOver (s.obj s.length)) (i j : ℕ) (h : j + 1 = s.length + (i + 1)) :
    (s.append_obj_iso_right t (i + 1) (j + 1) h).hom =
      eqToHom (append_obj_right s t (Nat.succ_pos i) h) :=
  append_obj_iso_right_hom s t (i + 1) (j + 1) (Nat.succ_pos i) h

private theorem append_right_iso_zero_hom {X : Scheme.{u}} (s : SchemeTowerOver X)
    (t : SchemeTowerOver (s.obj s.length)) (j : ℕ) (h : j = s.length + 0) :
    (s.append_obj_iso_right t 0 j h).hom =
      eqToHom (append_obj_at_length_1 s t (show j = s.length by omega)) ≫ t.isoZero.inv := by
  unfold append_obj_iso_right
  rw [dif_neg (Nat.lt_irrefl 0)]
  simp

private theorem tower_map_transport {Y : Scheme.{u}} (d : SchemeTowerOver Y) {a b : ℕ}
    (hab : a = b) :
    d.map a = eqToHom (congrArg d.obj (congrArg (fun n => n + 1) hab)) ≫ d.map b ≫
      eqToHom (congrArg d.obj hab.symm) := by
  subst hab
  simp

theorem right_obj_iso_comp_map {X : Scheme.{u}} (s : SchemeTowerOver X)
    (t : SchemeTowerOver (s.obj s.length)) (i j : ℕ) (h : j = s.length + i) :
    (s.append_reindexed_tower_maps t).map j ≫ (s.append_obj_iso_right t i j h).hom =
      (s.append_obj_iso_right t (i + 1) (j + 1) (by omega)).hom ≫ t.map i := by
  by_cases hi : 0 < i
  · have hgt : s.length < j := by omega
    rw [append_obj_iso_right_hom s                  t i j hi h,
      append_right_iso_succ_hom s t i                j (by omega),
      append_map_of_length_lt s t hgt,
      tower_map_transport t (show j -          s.length = i by omega)]
    simp
  · have mul_vec_mem_kernel : i = 0 := by omega
    subst mul_vec_mem_kernel
    have hj : j = s.length :=   by omega
    subst hj
    rw [append_right_iso_zero_hom                 s t s.length h,
      append_right_iso_succ_hom                   s t 0 s.length (by omega),
      append_tower_map_at_join s                 t]
    simp

private theorem center_comap_congr {Z Y : Scheme.{u}} (t : SchemeTowerOver Z)
    {a b : ℕ} (e : a = b) (h1 : Y = t.obj a) (h2 : Y = t.obj b) :
    (t.center a).comap (eqToHom h1) = (t.center b).comap (eqToIso h2).hom := by
  subst e
  rfl

private theorem comap_transport {A B C : Scheme.{u}} (e : A = B)
    (f : B ⟶ C) (I : C.IdealSheafData) (e' : A = B) :
    (I.comap f).comap (eqToHom e') = I.comap (eqToHom e ≫ f) := by
  subst e
  simp

theorem append_center_right {X : Scheme.{u}} (s : SchemeTowerOver X)
    (t : SchemeTowerOver (s.obj s.length)) (i j : ℕ) (h : j = s.length + i) :
    (s.append_reindexed_tower_maps t).center j = (t.center i).comap (s.append_obj_iso_right t i j h).hom := by
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    obtain rfl : j = s.length := by omega
    have hiso : (s.append_obj_iso_right t 0 s.length h).hom =
        eqToHom (append_obj_at_length_1 s t rfl) ≫ t.isoZero.inv := by
      unfold append_obj_iso_right
      rw [dif_neg (Nat.lt_irrefl 0)]
      simp
    rw [append_center_at_length, hiso]
    exact comap_transport _ _ _ _
  · have hj : s.length < j := by omega
    have hiso : s.append_obj_iso_right t       i j h = eqToIso (append_obj_right s t hi h) := by
      unfold append_obj_iso_right
      exact dif_pos hi
    rw [append_center_of_length_lt s t hj, hiso]
    exact center_comap_congr                 t (show j - s.length = i by omega) _ _

def product_stage_morphism {X' X : Scheme.{u}} (d' : SchemeTowerOver X') (d : SchemeTowerOver X)
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i)) (i : ℕ)
    (hi : i ≤ d'.blowup_sequence_of_tower_with_centers.length) : d'.blowup_sequence_of_tower_with_centers.extend_by_product i ⟶ d.blowup_sequence_of_tower_with_centers.extend_by_product i :=
  eqToHom (tower_of_centers_obj_1 d' i) ≫ c i (hi.trans_eq (scheme_tower_of_centers_length d')) ≫
    eqToHom (tower_of_centers_obj_1 d i).symm

private theorem tower_length_eq_1 {X' X : Scheme.{u}} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (hlen : d'.length = d.length) : d'.blowup_sequence_of_tower_with_centers.length = d.blowup_sequence_of_tower_with_centers.length := by
  rw [scheme_tower_of_centers_length, scheme_tower_of_centers_length]
  exact hlen

private theorem stage_map_zero {X' X : Scheme.{u}} {g : X' ⟶ X} {d' : SchemeTowerOver X'}
    {d : SchemeTowerOver X} (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (house_zero_2 : c 0 (Nat.zero_le _) ≫ d.isoZero.hom = d'.isoZero.hom ≫ g) :
    product_stage_morphism d' d c 0 (Nat.zero_le _) ≫ d.blowup_sequence_of_tower_with_centers.isoZero.hom = d'.blowup_sequence_of_tower_with_centers.isoZero.hom ≫ g := by
  have hp : product_stage_morphism d' d c 0 (Nat.zero_le _) = c 0 (Nat.zero_le _) :=
    (Category.id_comp (c 0 (Nat.zero_le _) ≫ 𝟙 (d.obj 0))).trans (Category.comp_id _)
  have hz : d.blowup_sequence_of_tower_with_centers.isoZero.hom = d.isoZero.hom :=
    congrArg (fun e : d.blowup_sequence_of_tower_with_centers.extend_by_product 0 ≅ X => e.hom) (tower_of_centers_iso_zero d)
  have hz' : d'.blowup_sequence_of_tower_with_centers.isoZero.hom = d'.isoZero.hom :=
    congrArg (fun e : d'.blowup_sequence_of_tower_with_centers.extend_by_product 0 ≅ X' => e.hom) (tower_of_centers_iso_zero d')
  rw [hp, hz, hz']
  exact house_zero_2

private theorem stage_map_pullback_of_levelwise {X' X : Scheme.{u}} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (hpb : ∀ (i : ℕ) (hi : i < d'.length),
      IsPullback (c (i + 1) hi) (d'.map i) (d.map i) (c i hi.le))
    (i : ℕ) (hi : i < d'.blowup_sequence_of_tower_with_centers.length) :
    IsPullback (product_stage_morphism d' d c (i + 1) hi) (d'.blowup_sequence_of_tower_with_centers.transition_map i) (d.blowup_sequence_of_tower_with_centers.transition_map i)
      (product_stage_morphism d' d c i hi.le) := by
  have hi' : i < d'.length := hi.trans_eq (scheme_tower_of_centers_length d')
  have h1 : product_stage_morphism d' d c (i + 1) hi = c (i + 1) hi' := by
    show 𝟙 (d'.obj (i + 1)) ≫ c (i + 1) hi' ≫ 𝟙 (d.obj (i + 1)) = c (i + 1) hi'
    rw [Category.id_comp, Category.comp_id]
  have h2 : product_stage_morphism d' d c i hi.le = c i hi'.le := by
    show 𝟙 (d'.obj i) ≫ c i hi'.le ≫ 𝟙 (d.obj i) = c i hi'.le
    rw [Category.id_comp, Category.comp_id]
  rw [h1, h2, tower_of_centers_transition_map, tower_of_centers_transition_map]
  exact hpb i hi'

private theorem comap_eq_of_heq_1 {A A' B B' : Scheme.{u}} (e1 : A = A') (e2 : B = B')
    (f : A' ⟶ B') (I : B.IdealSheafData) (I' : B'.IdealSheafData)
    (J : A.IdealSheafData) (J' : A'.IdealSheafData)
    (hI : HEq I I') (blo_104 : HEq J J') (h : J' = I'.comap f) :
    J = I.comap (eqToHom e1 ≫ f ≫ eqToHom e2.symm) := by
  subst e1
  subst e2
  have hI2 : I = I' := eq_of_heq hI
  have hJ2 : J = J' := eq_of_heq blo_104
  rw [hI2, hJ2, h]
  simp

private theorem stage_center_comap {X' X : Scheme.{u}} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (hc : ∀ (i : ℕ) (hi : i < d'.length), d'.center i = (d.center i).comap (c i hi.le))
    (i : ℕ) (hi : i < d'.blowup_sequence_of_tower_with_centers.length) :
    d'.blowup_sequence_of_tower_with_centers.center i = (d.blowup_sequence_of_tower_with_centers.center i).comap (product_stage_morphism d' d c i hi.le) := by
  have h1 : i < d'.length := lt_of_lt_of_eq hi (scheme_tower_of_centers_length d')
  have key := comap_eq_of_heq_1 (tower_of_centers_obj_1 d' i) (tower_of_centers_obj_1 d i) (c i h1.le)
    (d.blowup_sequence_of_tower_with_centers.center i) (d.center i) (d'.blowup_sequence_of_tower_with_centers.center i) (d'.center i)
    (heq_of_eq (tower_center_eq d i)) (heq_of_eq (tower_center_eq d' i)) (hc i h1)
  exact key

def tower_map_condition {X' X : Scheme.{u}} (g : X' ⟶ X) (d' : SchemeTowerOver X')
    (d : SchemeTowerOver X) (hlen : d'.length = d.length)
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (house_zero_2 : c 0 (Nat.zero_le _) ≫ d.isoZero.hom = d'.isoZero.hom ≫ g)
    (hpb : ∀ (i : ℕ) (hi : i < d'.length),
      IsPullback (c (i + 1) hi) (d'.map i) (d.map i) (c i hi.le))
    (hc : ∀ (i : ℕ) (hi : i < d'.length), d'.center i = (d.center i).comap (c i hi.le)) :
    CartesianSchemeTowerMap g d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers where
  comp := product_stage_morphism d' d c
  comp_zero := stage_map_zero c house_zero_2
  pullback := stage_map_pullback_of_levelwise c hpb
  length_eq := tower_length_eq_1 hlen
  center_eq := stage_center_comap c hc

end SchemeTowerOver

namespace CartesianSchemeTowerMap

def terminal_tower_map {X' X : Scheme.{u}} {g : X' ⟶ X} {t : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (D : CartesianSchemeTowerMap g t s) : t.extend_by_product t.length ⟶ s.extend_by_product s.length :=
  D.comp t.length le_rfl ≫ eqToHom (congrArg (fun n => s.extend_by_product n) D.length_eq)

theorem terminal_tower_map_eq {X' X : Scheme.{u}} {g : X' ⟶ X} {t : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (D : CartesianSchemeTowerMap g t s) :
    D.terminal_tower_map = D.comp t.length le_rfl ≫ eqToHom (congrArg (fun n => s.extend_by_product n) D.length_eq) :=
  rfl

end CartesianSchemeTowerMap

namespace SchemeTowerOver

def append_tower_maps {X' X : Scheme.{u}} (g : X' ⟶ X) (s : SchemeTowerOver X)
    (t : SchemeTowerOver (s.obj s.length)) (s' : SchemeTowerOver X')
    (t' : SchemeTowerOver (s'.obj s'.length))
    (D : CartesianSchemeTowerMap g s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (D' : CartesianSchemeTowerMap D.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers)
    (i : ℕ) (hi : i ≤ (s'.append_reindexed_tower_maps t').length) :
    (s'.append_reindexed_tower_maps t').obj i ⟶ (s.append_reindexed_tower_maps t).obj i :=
  have hlen : s'.length = s.length :=
    (scheme_tower_of_centers_length s').symm.trans (D.length_eq.trans (scheme_tower_of_centers_length s))
  have norm_inv_two_mul_i_le_one : i ≤ s'.length + t'.length := hi
  if h : i ≤ s'.length then
    eqToHom (append_tower_obj_of_le s' t' h) ≫ eqToHom (tower_of_centers_obj_1 s' i).symm ≫
      D.comp i (h.trans_eq (scheme_tower_of_centers_length s').symm) ≫ eqToHom (tower_of_centers_obj_1 s i) ≫
        eqToHom (append_tower_obj_of_le s t (show i ≤ s.length by omega)).symm
  else
    (s'.append_obj_iso_right t' (i - s'.length) i (by omega)).hom ≫
      eqToHom (tower_of_centers_obj_1 t' (i - s'.length)).symm ≫
        D'.comp (i - s'.length)
            ((show i - s'.length ≤ t'.length by omega).trans_eq (scheme_tower_of_centers_length t').symm) ≫
          eqToHom (tower_of_centers_obj_1 t (i - s'.length)) ≫
            (s.append_obj_iso_right t (i - s'.length) i (by omega)).inv

theorem append_terminal_pullback {X' X : Scheme.{u}} (g : X' ⟶ X) (s : SchemeTowerOver X)
    (t : SchemeTowerOver (s.obj s.length)) (s' : SchemeTowerOver X')
    (t' : SchemeTowerOver (s'.obj s'.length))
    (D : CartesianSchemeTowerMap g s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (D' : CartesianSchemeTowerMap D.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) :
    (s'.append_reindexed_tower_maps t').length = (s.append_reindexed_tower_maps t).length := by
  have h1 : s'.length = s.length :=
    (scheme_tower_of_centers_length s').symm.trans (D.length_eq.trans (scheme_tower_of_centers_length s))
  have h2 : t'.length = t.length :=
    (scheme_tower_of_centers_length t').symm.trans (D'.length_eq.trans (scheme_tower_of_centers_length t))
  show s'.length + t'.length = s.length + t.length
  omega

private theorem pullback_congr_heq {P Q Q' R R' S X' X : Scheme.{u}}
    (a₁ : P = Q) (a₂ : Q = Q') (a₃ : R' = R) (a₄ : R = S) (a₅ : S = R)
    (u : Q' ⟶ R') (h_arg_12774 : R ⟶ X) (h_arg_8934 : R' ⟶ X) (h_arg_2467 : Q ⟶ X') (h_arg_4459 : Q' ⟶ X')
    (g : X' ⟶ X) (h1 : HEq h_arg_8934 h_arg_12774) (h2 : HEq h_arg_4459 h_arg_2467)
    (key : u ≫ h_arg_8934 = h_arg_4459 ≫ g) :
    (eqToHom a₁ ≫ eqToHom a₂ ≫ u ≫ eqToHom a₃ ≫ eqToHom a₄) ≫ eqToHom a₅ ≫ h_arg_12774 =
      (eqToHom a₁ ≫ h_arg_2467) ≫ g := by
  subst a₄
  subst a₃
  subst a₂
  subst a₁
  have e1 : h_arg_8934 = h_arg_12774 := eq_of_heq h1
  have e2 : h_arg_4459 = h_arg_2467 := eq_of_heq h2
  subst e1
  subst e2
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact key

private theorem append_terminal_compatibility {X' X : Scheme.{u}} (g : X' ⟶ X) (s : SchemeTowerOver X)
    (t : SchemeTowerOver (s.obj s.length)) (s' : SchemeTowerOver X')
    (t' : SchemeTowerOver (s'.obj s'.length))
    (D : CartesianSchemeTowerMap g s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (D' : CartesianSchemeTowerMap D.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) :
    append_tower_maps g s t s' t' D D' 0 (Nat.zero_le _) ≫ (s.append_reindexed_tower_maps t).isoZero.hom =
      (s'.append_reindexed_tower_maps t').isoZero.hom ≫ g := by
  rw [append_iso_zero_hom s t, append_iso_zero_hom s' t']
  refine pullback_congr_heq (append_tower_obj_of_le s' t' (Nat.zero_le _))
    (tower_of_centers_obj_1 s' 0).symm (tower_of_centers_obj_1 s 0) (append_tower_obj_of_le s t (Nat.zero_le _)).symm
    (append_obj_zero s t) (D.comp 0 (Nat.zero_le _)) s.isoZero.hom s.blowup_sequence_of_tower_with_centers.isoZero.hom
    s'.isoZero.hom s'.blowup_sequence_of_tower_with_centers.isoZero.hom g ?_ ?_ D.comp_zero
  · exact heq_of_eq (congrArg (fun e : s.blowup_sequence_of_tower_with_centers.extend_by_product 0 ≅ X => e.hom) (tower_of_centers_iso_zero s))
  · exact heq_of_eq (congrArg (fun e : s'.blowup_sequence_of_tower_with_centers.extend_by_product 0 ≅ X' => e.hom) (tower_of_centers_iso_zero s'))

private theorem pullback_of_projection_eq {has_bounded_polynomial_representation MatrixModules weierstrass_index_1 coordinate_coefficient_family Int_100 SiegelGeometryCoreHypotheses rank_bound AnalyticActionHypotheses : Scheme.{u}}
    {fst : has_bounded_polynomial_representation ⟶ MatrixModules} {snd : has_bounded_polynomial_representation ⟶ weierstrass_index_1} {f : MatrixModules ⟶ coordinate_coefficient_family} {gg : weierstrass_index_1 ⟶ coordinate_coefficient_family}
    (h : IsPullback fst snd f gg)
    (component_mul_projection_apply : has_bounded_polynomial_representation ≅ Int_100) (eA : MatrixModules ≅ SiegelGeometryCoreHypotheses) (eB : weierstrass_index_1 ≅ rank_bound) (assemble_modular_levels : coordinate_coefficient_family ≅ AnalyticActionHypotheses)
    {padic_complex_valuation_fst : Int_100 ⟶ SiegelGeometryCoreHypotheses} {snd_padic_complex_valuation : Int_100 ⟶ rank_bound} {f' : SiegelGeometryCoreHypotheses ⟶ AnalyticActionHypotheses} {h_loc_7749 : rank_bound ⟶ AnalyticActionHypotheses}
    (h1 : padic_complex_valuation_fst = component_mul_projection_apply.inv ≫ fst ≫ eA.hom) (h2 : snd_padic_complex_valuation = component_mul_projection_apply.inv ≫ snd ≫ eB.hom)
    (h3 : f' = eA.inv ≫ f ≫ assemble_modular_levels.hom) (h4 : h_loc_7749 = eB.inv ≫ gg ≫ assemble_modular_levels.hom) :
    IsPullback padic_complex_valuation_fst snd_padic_complex_valuation f' h_loc_7749 := by
  subst h1
  subst h2
  subst h3
  subst h4
  refine h.of_iso component_mul_projection_apply eA eB assemble_modular_levels ?_ ?_ ?_ ?_ <;> simp

private theorem pullback_transport {has_bounded_polynomial_representation MatrixModules weierstrass_index_1 coordinate_coefficient_family Int_100 SiegelGeometryCoreHypotheses rank_bound AnalyticActionHypotheses : Scheme.{u}}
    {fst : has_bounded_polynomial_representation ⟶ MatrixModules} {snd : has_bounded_polynomial_representation ⟶ weierstrass_index_1} {f : MatrixModules ⟶ coordinate_coefficient_family} {gg : weierstrass_index_1 ⟶ coordinate_coefficient_family}
    (h : IsPullback fst snd f gg)
    (f670928 : Int_100 = has_bounded_polynomial_representation) (ex : MatrixModules = SiegelGeometryCoreHypotheses) (specialize_coefficients : weierstrass_index_1 = rank_bound) (specialize_integer_variables : coordinate_coefficient_family = AnalyticActionHypotheses)
    {padic_complex_valuation_fst : Int_100 ⟶ SiegelGeometryCoreHypotheses} {snd_padic_complex_valuation : Int_100 ⟶ rank_bound} {f' : SiegelGeometryCoreHypotheses ⟶ AnalyticActionHypotheses} {h_loc_7749 : rank_bound ⟶ AnalyticActionHypotheses}
    (h1 : padic_complex_valuation_fst = eqToHom f670928 ≫ fst ≫ eqToHom ex)
    (h2 : snd_padic_complex_valuation = eqToHom f670928 ≫ snd ≫ eqToHom specialize_coefficients)
    (h3 : f' = eqToHom ex.symm ≫ f ≫ eqToHom specialize_integer_variables)
    (h4 : h_loc_7749 = eqToHom specialize_coefficients.symm ≫ gg ≫ eqToHom specialize_integer_variables) :
    IsPullback padic_complex_valuation_fst snd_padic_complex_valuation f' h_loc_7749 := by
  subst f670928
  subst ex
  subst specialize_coefficients
  subst specialize_integer_variables
  subst h1
  subst h2
  subst h3
  subst h4
  simpa using h

private theorem pullback_of_factor_eq {has_bounded_polynomial_representation MatrixModules weierstrass_index_1 coordinate_coefficient_family Int_100 SiegelGeometryCoreHypotheses rank_bound AnalyticActionHypotheses : Scheme.{u}}
    {fst : has_bounded_polynomial_representation ⟶ MatrixModules} {snd : has_bounded_polynomial_representation ⟶ weierstrass_index_1} {f : MatrixModules ⟶ coordinate_coefficient_family} {gg : weierstrass_index_1 ⟶ coordinate_coefficient_family}
    (h : IsPullback fst snd f gg)
    (f670928 : Int_100 = has_bounded_polynomial_representation) (ex : MatrixModules = SiegelGeometryCoreHypotheses) (specialize_coefficients : weierstrass_index_1 ≅ rank_bound) (specialize_integer_variables : coordinate_coefficient_family ≅ AnalyticActionHypotheses)
    {padic_complex_valuation_fst : Int_100 ⟶ SiegelGeometryCoreHypotheses} {snd_padic_complex_valuation : Int_100 ⟶ rank_bound} {f' : SiegelGeometryCoreHypotheses ⟶ AnalyticActionHypotheses} {h_loc_7749 : rank_bound ⟶ AnalyticActionHypotheses}
    (h1 : padic_complex_valuation_fst = eqToHom f670928 ≫ fst ≫ eqToHom ex)
    (h2 : snd_padic_complex_valuation = eqToHom f670928 ≫ snd ≫ specialize_coefficients.hom)
    (h3 : f' = eqToHom ex.symm ≫ f ≫ specialize_integer_variables.hom)
    (h4 : h_loc_7749 = specialize_coefficients.inv ≫ gg ≫ specialize_integer_variables.hom) :
    IsPullback padic_complex_valuation_fst snd_padic_complex_valuation f' h_loc_7749 := by
  subst f670928
  subst ex
  subst h1
  subst h2
  subst h3
  subst h4
  refine pullback_of_projection_eq h (Iso.refl _) (Iso.refl _) specialize_coefficients specialize_integer_variables ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp

private theorem pullback_congr_left {A B maximal_valuation_difference h_arg_1875 has_prescribed_valuation_weights_1 h_arg_4626 C DomainScaleBound : Scheme.{u}} (f : maximal_valuation_difference ⟶ has_prescribed_valuation_weights_1)
    (a1 : A = B) (a2 : B = h_arg_1875) (e1 : h_arg_1875 = maximal_valuation_difference) (e2 : has_prescribed_valuation_weights_1 = h_arg_4626) (evr_100 : h_arg_4626 = C) (blm_100 : C = DomainScaleBound)
    (c1 : A = maximal_valuation_difference) (c2 : has_prescribed_valuation_weights_1 = DomainScaleBound) :
    eqToHom a1 ≫ eqToHom a2 ≫ (eqToHom e1 ≫ f ≫ eqToHom e2) ≫ eqToHom evr_100 ≫ eqToHom blm_100
      = eqToHom c1 ≫ f ≫ eqToHom c2 := by
  subst a1
  subst a2
  subst e1
  subst e2
  subst evr_100
  subst blm_100
  simp

private theorem pullback_congr_right {P Q maximal_valuation_difference has_prescribed_valuation_weights_1 S1 paired_coordinate_locus_1 : Scheme.{u}}
    (tm : maximal_valuation_difference ⟶ has_prescribed_valuation_weights_1) (map_zeta_ratio_inv_action : S1 ≅ maximal_valuation_difference) (determinant_product_equations_of_fintype : paired_coordinate_locus_1 ≅ has_prescribed_valuation_weights_1) (u : S1 ⟶ paired_coordinate_locus_1)
    (hz : u ≫ determinant_product_equations_of_fintype.hom = map_zeta_ratio_inv_action.hom ≫ tm)
    (c1 : maximal_valuation_difference = P) (c2 : has_prescribed_valuation_weights_1 = Q) (lhs : P ⟶ Q)
    (hl : lhs = eqToHom c1.symm ≫ tm ≫ eqToHom c2) :
    lhs = (map_zeta_ratio_inv_action ≪≫ eqToIso c1).inv ≫ u ≫ (determinant_product_equations_of_fintype ≪≫ eqToIso c2).hom := by
  subst c1
  subst c2
  subst hl
  simp only [Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rw [hz]
  simp

private theorem tower_stage_is_pullback {Y' Y : Scheme.{u}} {gg : Y' ⟶ Y} {d' : SchemeTowerOver Y'}
    {d : SchemeTowerOver Y} (E : CartesianSchemeTowerMap gg d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (i : ℕ)
    (hi : i < d'.blowup_sequence_of_tower_with_centers.length) (h1 : i + 1 ≤ d'.blowup_sequence_of_tower_with_centers.length) (h2 : i ≤ d'.blowup_sequence_of_tower_with_centers.length) :
    IsPullback ((E.comp (i + 1) h1 : d'.obj (i + 1) ⟶ d.obj (i + 1))) (d'.map i) (d.map i)
      ((E.comp i h2 : d'.obj i ⟶ d.obj i)) := by
  rw [← tower_of_centers_transition_map d' i, ← tower_of_centers_transition_map d i]
  exact E.pullback i hi

private theorem comp_stage_pullback {Y' Y : Scheme.{u}} {gg : Y' ⟶ Y} {d' : SchemeTowerOver Y'}
    {d : SchemeTowerOver Y} (E : CartesianSchemeTowerMap gg d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers)
    (hi : 0 < d'.blowup_sequence_of_tower_with_centers.length) (h1 : 1 ≤ d'.blowup_sequence_of_tower_with_centers.length) (h2 : 0 ≤ d'.blowup_sequence_of_tower_with_centers.length) :
    IsPullback ((E.comp 1 h1 : d'.obj 1 ⟶ d.obj 1)) (d'.map 0) (d.map 0)
      ((E.comp 0 h2 : d'.obj 0 ⟶ d.obj 0)) :=
  tower_stage_is_pullback E 0 hi h1 h2

private theorem tower_map_cast_congr {Y : Scheme.{u}} (d : SchemeTowerOver Y) {a b : ℕ} (hab : a = b)
    {A B : Scheme.{u}} (e1 : A = d.obj (a + 1)) (e2 : d.obj a = B)
    (f1 : A = d.obj (b + 1)) (f2 : d.obj b = B) :
    eqToHom e1 ≫ d.map a ≫ eqToHom e2 = eqToHom f1 ≫ d.map b ≫ eqToHom f2 := by
  subst hab
  rfl

private theorem transition_transport {X' X : Scheme.{u}} {g : X' ⟶ X} {u : BlowupSequence_1 X'}
    {v : BlowupSequence_1 X} (D : CartesianSchemeTowerMap g u v) {a b : ℕ} (hab : a = b)
    (ha : a ≤ u.length) (hb : b ≤ u.length)
    {A A2 differential_field_condition_11 B : Scheme.{u}} (e1 : A = A2) (e2 : A2 = u.extend_by_product a) (spe_100 : v.extend_by_product a = differential_field_condition_11) (finite_prime_condition_of_max_valuation_diff : differential_field_condition_11 = B)
    (f1 : A = u.extend_by_product b) (f2 : v.extend_by_product b = B) :
    eqToHom e1 ≫ eqToHom e2 ≫ D.comp a ha ≫ eqToHom spe_100 ≫ eqToHom finite_prime_condition_of_max_valuation_diff
      = eqToHom f1 ≫ D.comp b hb ≫ eqToHom f2 := by
  subst hab
  subst e1
  subst e2
  subst spe_100
  subst finite_prime_condition_of_max_valuation_diff
  simp

private theorem append_obj_iso_right_inv {X : Scheme.{u}} (s : SchemeTowerOver X)
    (t : SchemeTowerOver (s.obj s.length)) (i j : ℕ) (hi : 0 < i) (h : j = s.length + i) :
    (s.append_obj_iso_right t i j h).inv = eqToHom (append_obj_right s t hi h).symm := by
  unfold append_obj_iso_right
  rw [dif_pos hi, eqToIso.inv]

private theorem append_map_right {X : Scheme.{u}} (s : SchemeTowerOver X)
    (t : SchemeTowerOver (s.obj s.length)) (j : ℕ) (hj : j = s.length)
    (f1 : (s.append_reindexed_tower_maps t).obj (j + 1) = t.obj 1) (f2 : s.obj s.length = (s.append_reindexed_tower_maps t).obj j) :
    (s.append_reindexed_tower_maps t).map j = eqToHom f1 ≫ t.map 0 ≫ t.isoZero.hom ≫ eqToHom f2 := by
  subst hj
  exact append_tower_map_at_join s t

private theorem comp_eq_of_eq_1 {A B C : Scheme.{u}} {u : A ⟶ B} {p p' : B ⟶ C}
    {q q' : A ⟶ C} (h : u ≫ p = q) (hp : p = p') (hq : q = q') : u ≫ p' = q' := by
  subst hp
  subst hq
  exact h

private theorem terminal_map_transport {X' X : Scheme.{u}} {g : X' ⟶ X} {u : BlowupSequence_1 X'}
    {v : BlowupSequence_1 X} (D : CartesianSchemeTowerMap g u v) (a : ℕ) (ha : a ≤ u.length)
    (h : a = u.length) :
    D.comp a ha = eqToHom (congrArg u.extend_by_product h) ≫ D.terminal_tower_map ≫
      eqToHom (congrArg v.extend_by_product (h.trans D.length_eq)).symm := by
  subst h
  rw [CartesianSchemeTowerMap.terminal_tower_map_eq]
  simp

private theorem append_terminal_map_compatible {X' X : Scheme.{u}} (g : X' ⟶ X) (s : SchemeTowerOver X)
    (t : SchemeTowerOver (s.obj s.length)) (s' : SchemeTowerOver X')
    (t' : SchemeTowerOver (s'.obj s'.length))
    (D : CartesianSchemeTowerMap g s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (D' : CartesianSchemeTowerMap D.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers)
    (i : ℕ) (hi : i ≤ (s'.append_reindexed_tower_maps t').length) (h : i ≤ s'.length) (h2 : i ≤ s.length)
    (h3 : i ≤ s'.blowup_sequence_of_tower_with_centers.length) :
    append_tower_maps g s t s' t' D D' i hi =
      eqToHom (append_tower_obj_of_le s' t' h) ≫ eqToHom (tower_of_centers_obj_1 s' i).symm ≫
        D.comp i h3 ≫ eqToHom (tower_of_centers_obj_1 s i) ≫ eqToHom (append_tower_obj_of_le s t h2).symm := by
  unfold append_tower_maps
  exact dif_pos h

private theorem append_terminal_map_pullback {X' X : Scheme.{u}} (g : X' ⟶ X) (s : SchemeTowerOver X)
    (t : SchemeTowerOver (s.obj s.length)) (s' : SchemeTowerOver X')
    (t' : SchemeTowerOver (s'.obj s'.length))
    (D : CartesianSchemeTowerMap g s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (D' : CartesianSchemeTowerMap D.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers)
    (i a : ℕ) (hi : i ≤ (s'.append_reindexed_tower_maps t').length) (h : ¬ i ≤ s'.length)
    (ha : i - s'.length = a) (coordinate_field_of_hypersurface_1 : i = s'.length + a) (pf2 : a ≤ t'.blowup_sequence_of_tower_with_centers.length)
    (h_arg_13813 : i = s.length + a) :
    append_tower_maps g s t s' t' D D' i hi =
      (s'.append_obj_iso_right t' a i coordinate_field_of_hypersurface_1).hom ≫ eqToHom (tower_of_centers_obj_1 t' a).symm ≫
        D'.comp a pf2 ≫ eqToHom (tower_of_centers_obj_1 t a) ≫ (s.append_obj_iso_right t a i h_arg_13813).inv := by
  subst ha
  unfold append_tower_maps
  exact dif_neg h

private theorem append_terminal_map_commutes {X' X : Scheme.{u}} (g : X' ⟶ X) (s : SchemeTowerOver X)
    (t : SchemeTowerOver (s.obj s.length)) (s' : SchemeTowerOver X')
    (t' : SchemeTowerOver (s'.obj s'.length))
    (D : CartesianSchemeTowerMap g s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (D' : CartesianSchemeTowerMap D.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers)
    (i : ℕ) (hi : i < (s'.append_reindexed_tower_maps t').length) :
    IsPullback (append_tower_maps g s t s' t' D D' (i + 1) hi) ((s'.append_reindexed_tower_maps t').map i)
      ((s.append_reindexed_tower_maps t).map i) (append_tower_maps g s t s' t' D D' i hi.le) := by
  have hlen : s'.length = s.length :=
    (scheme_tower_of_centers_length s').symm.trans (D.length_eq.trans (scheme_tower_of_centers_length s))
  have h_loc_9391 : t'.length = t.length :=
    (scheme_tower_of_centers_length t').symm.trans (D'.length_eq.trans (scheme_tower_of_centers_length t))
  have exists_bounded_automorphy_factor_1 : s'.blowup_sequence_of_tower_with_centers.length = s'.length := scheme_tower_of_centers_length s'
  have core_of_structural_hypotheses : t'.blowup_sequence_of_tower_with_centers.length = t'.length := scheme_tower_of_centers_length t'
  have hlt : i < s'.length + t'.length := hi
  rcases lt_trichotomy i s'.length with hc | hc | hc
  · have hiS : i < s.length := by omega
    have h_loc_4419 : i + 1 ≤ s'.length := hc
    have h_le_983 : i + 1 ≤ s.length := by omega
    have h_le_5494 : i ≤ s'.length := hc.le
    have h_le_8284 : i ≤ s.length := by omega
    have h_le_7705 : i + 1 ≤ s'.blowup_sequence_of_tower_with_centers.length := by omega
    have h_le_2891 : i ≤ s'.blowup_sequence_of_tower_with_centers.length := by omega
    have hlt' : i < s'.blowup_sequence_of_tower_with_centers.length := by omega
    have hpb := tower_stage_is_pullback            D i hlt' h_le_7705 h_le_2891
    refine pullback_transport                 hpb (append_tower_obj_of_le s' t' h_loc_4419)
      (append_tower_obj_of_le s t h_le_983).symm   (append_tower_obj_of_le s' t' h_le_5494).symm
      (append_tower_obj_of_le s t h_le_8284).symm   ?_ ?_ ?_ ?_
    · rw [append_terminal_map_compatible g s t s'         t' D D' (i + 1) hi h_loc_4419 h_le_983 h_le_7705]
      exact transition_transport D (rfl         : i + 1 = i + 1) h_le_7705 h_le_7705 _ _ _ _ _ _
    · exact append_map_of_lt_1 s' t' hc
    · exact append_map_of_lt_1 s t hiS
    · rw [append_terminal_map_compatible g s t s'         t' D D' i hi.le h_le_5494 h_le_8284 h_le_2891]
      exact transition_transport D (rfl         : i = i) h_le_2891 h_le_2891 _ _ _ _ _ _
  · have exc_101 : 0 < t'.length := by omega
    have height_linear_forms_le : ¬ (i + 1 ≤ s'.length) := by omega
    have harnack_imaginary_part : i + 1 - s'.length = 1 := by omega
    have coordinate_field_of_hypersurface : i + 1 = s'.length + 1 := by omega
    have exists_presentation_with_degree_bounds : i + 1 = s.length + 1 := by omega
    have h_loc_28 : (1 : ℕ) ≤ t'.blowup_sequence_of_tower_with_centers.length := by omega
    have h_loc_19828 : (0 : ℕ) ≤ t'.blowup_sequence_of_tower_with_centers.length := Nat.zero_le _
    have h_lt_1285 : (0 : ℕ) < t'.blowup_sequence_of_tower_with_centers.length := by omega
    have h_le_1117 : i ≤ s'.blowup_sequence_of_tower_with_centers.length := by omega
    have h_le_7351 : i ≤ s.length := by   omega
    have hpb := comp_stage_pullback                 D' h_lt_1285 h_loc_28 h_loc_19828
    have h_loc_7232 : t.blowup_sequence_of_tower_with_centers.isoZero.hom = t.isoZero.hom :=
      congrArg (fun e : t.blowup_sequence_of_tower_with_centers.extend_by_product 0 ≅ s.obj s.length => e.hom) (tower_of_centers_iso_zero t)
    have h_loc_7528 : t'.blowup_sequence_of_tower_with_centers.isoZero.hom = t'.isoZero.hom :=
      congrArg (fun e : t'.blowup_sequence_of_tower_with_centers.extend_by_product 0 ≅ s'.obj s'.length => e.hom) (tower_of_centers_iso_zero t')
    have hz : D'.comp 0 h_loc_19828 ≫ t.isoZero.hom = t'.isoZero.hom ≫ D.terminal_tower_map :=
      comp_eq_of_eq_1 D'.comp_zero              h_loc_7232 (congrArg (fun x => x ≫ D.terminal_tower_map) h_loc_7528)
    have hcomp : D.comp i h_le_1117
        = eqToHom (congrArg s'.blowup_sequence_of_tower_with_centers.extend_by_product (hc.trans exists_bounded_automorphy_factor_1.symm)) ≫ D.terminal_tower_map ≫
          eqToHom (congrArg s.blowup_sequence_of_tower_with_centers.extend_by_product ((hc.trans exists_bounded_automorphy_factor_1.symm).trans D.length_eq)).symm :=
      terminal_map_transport D i h_le_1117               (hc.trans exists_bounded_automorphy_factor_1.symm)
    refine pullback_of_factor_eq                      hpb
      (append_obj_right s' t' Nat.one_pos        coordinate_field_of_hypersurface)
      (append_obj_right s t Nat.one_pos          exists_presentation_with_degree_bounds).symm
      (t'.isoZero ≪≫ eqToIso (append_obj_at_length_1   s' t' hc).symm)
      (t.isoZero ≪≫ eqToIso (append_obj_at_length_1    s t (hc.trans hlen)).symm) ?_ ?_ ?_ ?_
    · rw [append_terminal_map_pullback g s t                 s' t' D D' (i + 1) 1 hi height_linear_forms_le harnack_imaginary_part coordinate_field_of_hypersurface h_loc_28 exists_presentation_with_degree_bounds,
        append_obj_iso_right_hom s'                      t' 1 (i + 1) Nat.one_pos coordinate_field_of_hypersurface,
        append_obj_iso_right_inv s                       t 1 (i + 1) Nat.one_pos exists_presentation_with_degree_bounds]
      exact transition_transport D' (rfl             : (1 : ℕ) = 1) h_loc_28 h_loc_28 _ _ _ _ _ _
    · rw [Iso.trans_hom, eqToIso.hom]
      exact append_map_right s'                  t' i hc _ _
    · rw [Iso.trans_hom, eqToIso.hom]
      exact append_map_right s                   t i (hc.trans hlen) _ _
    · have hl : append_tower_maps g s t s'        t' D D' i hi.le =
          eqToHom (append_obj_at_length_1              s' t' hc) ≫ D.terminal_tower_map ≫
            eqToHom (append_obj_at_length_1            s t (hc.trans hlen)).symm := by
        rw [append_terminal_map_compatible g s t s'            t' D D' i hi.le hc.le h_le_7351 h_le_1117, hcomp]
        exact pullback_congr_left D.terminal_tower_map         _ _ _ _ _ _ _ _
      exact pullback_congr_right D.terminal_tower_map           t'.isoZero t.isoZero (D'.comp 0 h_loc_19828) hz
        (append_obj_at_length_1 s' t'                  hc).symm (append_obj_at_length_1 s t (hc.trans hlen)).symm _ hl
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, i = s'.length + (a + 1) := ⟨i - s'.length - 1, by omega⟩
    have h_lt_797 : s'.length < s'.length + (a + 1) := by omega
    have h_lt_487 : s.length < s'.length + (a + 1) := by omega
    have eva_108 : ¬ (s'.length + (a + 1) ≤ s'.length) := by omega
    have hne1 : ¬ (s'.length + (a + 1) + 1 ≤ s'.length) := by omega
    have hA : s'.length + (a + 1) - s'.length = a + 1 := by omega
    have hA2 : s'.length + (a + 1) + 1 - s'.length = a + 1 + 1 := by omega
    have hB : s'.length + (a + 1) - s.length = a + 1 := by omega
    have h_loc_24554 : s'.length + (a + 1) = s'.length + (a + 1) := rfl
    have h_loc_21007 : s'.length + (a + 1) + 1 = s'.length + (a + 1 + 1) := by omega
    have h_loc_5978 : s'.length + (a + 1) = s.length + (a + 1) := by omega
    have h_loc_21094 : s'.length + (a + 1) + 1 = s.length + (a + 1 + 1) := by omega
    have pfT : a + 1 ≤ t'.blowup_sequence_of_tower_with_centers.length := by omega
    have h_le_6127 : a + 1 + 1 ≤ t'.blowup_sequence_of_tower_with_centers.length := by omega
    have halt : a + 1 < t'.blowup_sequence_of_tower_with_centers.length := by omega
    have hpb := tower_stage_is_pullback D' (a + 1) halt h_le_6127 pfT
    refine pullback_transport hpb
      (append_obj_right s' t' (Nat.succ_pos (a + 1)) h_loc_21007)
      (append_obj_right s t (Nat.succ_pos (a + 1)) h_loc_21094).symm
      (append_obj_right s' t' (Nat.succ_pos a) h_loc_24554).symm
      (append_obj_right s t (Nat.succ_pos a) h_loc_5978).symm ?_ ?_ ?_ ?_
    · rw [append_terminal_map_pullback g s t s' t' D D' (s'.length + (a + 1) + 1) (a + 1 + 1) hi hne1
          hA2 h_loc_21007 h_le_6127 h_loc_21094,
        append_obj_iso_right_hom s' t' (a + 1 + 1) (s'.length + (a + 1) + 1)
          (Nat.succ_pos (a + 1)) h_loc_21007,
        append_obj_iso_right_inv s t (a + 1 + 1) (s'.length + (a + 1) + 1)
          (Nat.succ_pos (a + 1)) h_loc_21094]
      exact transition_transport D' (rfl : a + 1 + 1 = a + 1 + 1) h_le_6127 h_le_6127 _ _ _ _ _ _
    · rw [append_map_of_length_lt s' t' h_lt_797]
      exact tower_map_cast_congr t' hA _ _ _ _
    · rw [append_map_of_length_lt s t h_lt_487]
      exact tower_map_cast_congr t hB _ _ _ _
    · rw [append_terminal_map_pullback g s t s' t' D D' (s'.length + (a + 1)) (a + 1) hi.le eva_108 hA h_loc_24554
          pfT h_loc_5978,
        append_obj_iso_right_hom s' t' (a + 1) (s'.length + (a + 1)) (Nat.succ_pos a) h_loc_24554,
        append_obj_iso_right_inv s t (a + 1) (s'.length + (a + 1)) (Nat.succ_pos a) h_loc_5978]
      exact transition_transport D' (rfl : a + 1 = a + 1) pfT pfT _ _ _ _ _ _

private theorem eq_to_hom_comp_cancel {A A₁ A₂ B₂ B₁ B : Scheme.{u}}
    (a1 : A = A₁) (a2 : A₁ = A₂) (evr_100 : B₂ = B₁) (blm_100 : B₁ = B)
    (a : A = A₂) (b : B₂ = B) (c : A₂ ⟶ B₂) :
    eqToHom a1 ≫ eqToHom a2 ≫ c ≫ eqToHom evr_100 ≫ eqToHom blm_100 =
      eqToHom a ≫ c ≫ eqToHom b := by
  subst a1
  subst a2
  subst evr_100
  subst blm_100
  simp

private theorem eq_to_hom_comp_congr {A A₁ A₂ B₂ B₃ B₁ B : Scheme.{u}}
    (a1 : A = A₁) (a2 : A₁ = A₂) (evr_100 : B₂ = B₁) (blm_100 : B₁ = B)
    (a : A = A₂) (def_100 : B₂ = B₃) (par_102 : B₃ = B) (c : A₂ ⟶ B₂) :
    eqToHom a1 ≫ eqToHom a2 ≫ c ≫ eqToHom evr_100 ≫ eqToHom blm_100 =
      eqToHom a ≫ (c ≫ eqToHom def_100) ≫ eqToHom par_102 := by
  subst a1
  subst a2
  subst evr_100
  subst blm_100
  subst def_100
  simp

private theorem comap_cast_congr {A A₁ B B₁ : Scheme.{u}} (e1 : A = A₁) (e2 : B = B₁)
    (c : A₁ ⟶ B₁) (f : A ⟶ B) (hf : f = eqToHom e1 ≫ c ≫ eqToHom e2.symm)
    (J : A₁.IdealSheafData) (K : B₁.IdealSheafData) (blo_104 : J = K.comap c) :
    J.comap (eqToHom e1) = (K.comap (eqToHom e2)).comap f := by
  subst hf
  subst blo_104
  subst e1
  subst e2
  simp

private theorem comap_iso_hom_comp {A A₁ B B₁ : Scheme.{u}} (u : A ⟶ A₁) (β : B ≅ B₁)
    (c : A₁ ⟶ B₁) (J : A₁.IdealSheafData) (K : B₁.IdealSheafData) (blo_104 : J = K.comap c)
    (p1 : A₁ = A₁) (p2 : B₁ = B₁) :
    J.comap u = (K.comap β.hom).comap (u ≫ eqToHom p1 ≫ c ≫ eqToHom p2 ≫ β.inv) := by
  subst blo_104
  have hb : u ≫ eqToHom p1 ≫ c ≫ eqToHom p2 ≫ β.inv = u ≫ c ≫ β.inv := by simp
  have hb2 : (u ≫ c ≫ β.inv) ≫ β.hom = u ≫ c := by simp
  rw [hb, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hb2]

private theorem comap_iso_inv_square {P Q A B : Scheme.{u}} (u : P ⟶ Q)
    (α : P ≅ A) (β : Q ≅ B) (G : A ⟶ B)
    (hz : u ≫ β.hom = α.hom ≫ G)
    (J : P.IdealSheafData) (K : Q.IdealSheafData) (blo_104 : J = K.comap u) :
    J.comap α.inv = (K.comap β.inv).comap G := by
  have h1 : α.inv ≫ u ≫ β.hom = G := by
    rw [hz, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hlo_102 : α.inv ≫ u = G ≫ β.inv := by
    rw [← h1, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  subst blo_104
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hlo_102]

private theorem append_center_at_length_1 {X : Scheme.{u}} (s : SchemeTowerOver X)
    (t : SchemeTowerOver (s.obj s.length)) (j : ℕ) (hj : j = s.length) :
    (s.append_reindexed_tower_maps t).center j =
      ((t.center 0).comap t.isoZero.inv).comap (eqToHom (append_obj_at_length_1 s t hj)) := by
  subst hj
  exact append_center_at_length s t

private theorem cartesian_tower_append_map {X' X : Scheme.{u}} (g : X' ⟶ X) (s : SchemeTowerOver X)
    (t : SchemeTowerOver (s.obj s.length)) (s' : SchemeTowerOver X')
    (t' : SchemeTowerOver (s'.obj s'.length))
    (D : CartesianSchemeTowerMap g s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (D' : CartesianSchemeTowerMap D.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers)
    (i : ℕ) (hi : i ≤ (s'.append_reindexed_tower_maps t').length)
    (hlen : s'.length = s.length) (norm_inv_two_mul_i_le_one : i ≤ s'.length + t'.length) :
    append_tower_maps g s t s' t' D D' i hi =
      (if h : i ≤ s'.length then
        eqToHom (append_tower_obj_of_le s' t' h) ≫ eqToHom (tower_of_centers_obj_1 s' i).symm ≫
          D.comp i (h.trans_eq (scheme_tower_of_centers_length s').symm) ≫ eqToHom (tower_of_centers_obj_1 s i) ≫
            eqToHom (append_tower_obj_of_le s t (show i ≤ s.length by omega)).symm
      else
        (s'.append_obj_iso_right t' (i - s'.length) i (by omega)).hom ≫
          eqToHom (tower_of_centers_obj_1 t' (i - s'.length)).symm ≫
            D'.comp (i - s'.length)
                ((show i - s'.length ≤ t'.length by omega).trans_eq (scheme_tower_of_centers_length t').symm) ≫
              eqToHom (tower_of_centers_obj_1 t (i - s'.length)) ≫
                (s.append_obj_iso_right t (i - s'.length) i (by omega)).inv) :=
  rfl

private theorem cartesian_tower_append_centers {X' X : Scheme.{u}} (g : X' ⟶ X) (s : SchemeTowerOver X)
    (t : SchemeTowerOver (s.obj s.length)) (s' : SchemeTowerOver X')
    (t' : SchemeTowerOver (s'.obj s'.length))
    (D : CartesianSchemeTowerMap g s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (D' : CartesianSchemeTowerMap D.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers)
    (i : ℕ) (hi : i < (s'.append_reindexed_tower_maps t').length) :
    (s'.append_reindexed_tower_maps t').center i =
      ((s.append_reindexed_tower_maps t).center i).comap (append_tower_maps g s t s' t' D D' i hi.le) := by
  have hlen : s'.length = s.length :=
    (scheme_tower_of_centers_length s').symm.trans (D.length_eq.trans (scheme_tower_of_centers_length s))
  have hilt : i < s'.length + t'.length := hi
  rw [cartesian_tower_append_map g s t s' t' D D' i hi.le hlen hilt.le]
  by_cases h : i ≤ s'.length
  · rw [dif_pos h]
    rcases h.lt_or_eq with hlt | heq
    · have hs : i < s.length := hlt.trans_eq hlen
      have hlt' : i < s'.blowup_sequence_of_tower_with_centers.length := hlt.trans_eq (scheme_tower_of_centers_length s').symm
      have blo_104 : s'.center i = (s.center i).comap (D.comp i hlt'.le) :=
        (tower_center_eq s' i).symm.trans
          ((D.center_eq i hlt').trans
            (congrArg (fun I : (s.blowup_sequence_of_tower_with_centers.extend_by_product i).IdealSheafData => I.comap (D.comp i hlt'.le))
              (tower_center_eq s i)))
      rw [append_tower_center_of_lt s' t' hlt, append_tower_center_of_lt s t hs]
      refine comap_cast_congr (append_tower_obj_of_le s' t' hlt.le)
        (append_tower_obj_of_le s t hs.le) (D.comp i hlt'.le) _ ?_ _ _ blo_104
      exact eq_to_hom_comp_cancel _ _ _ _ _ _ _
    · subst heq
      have h0 : (0 : ℕ) < t'.blowup_sequence_of_tower_with_centers.length := by
        rw [scheme_tower_of_centers_length]
        omega
      have coordinate_height_bound_one : t.blowup_sequence_of_tower_with_centers.isoZero.hom = t.isoZero.hom :=
        congrArg (fun e : t.blowup_sequence_of_tower_with_centers.extend_by_product 0 ≅ s.obj s.length => e.hom) (tower_of_centers_iso_zero t)
      have hz2 : t'.blowup_sequence_of_tower_with_centers.isoZero.hom = t'.isoZero.hom :=
        congrArg (fun e : t'.blowup_sequence_of_tower_with_centers.extend_by_product 0 ≅ s'.obj s'.length => e.hom) (tower_of_centers_iso_zero t')
      have hz : D'.comp 0 h0.le ≫ t.isoZero.hom = t'.isoZero.hom ≫ D.terminal_tower_map := by
        rw [← coordinate_height_bound_one, ← hz2]
        exact D'.comp_zero
      have hc0 : t'.center 0 = (t.center 0).comap (D'.comp 0 h0.le) :=
        (tower_center_eq t' 0).symm.trans
          ((D'.center_eq 0 h0).trans
            (congrArg (fun I : (t.blowup_sequence_of_tower_with_centers.extend_by_product 0).IdealSheafData => I.comap (D'.comp 0 h0.le))
              (tower_center_eq t 0)))
      obtain ⟨u, hzu, hcu⟩ : ∃ u : t'.obj 0 ⟶ t.obj 0,
          u ≫ t.isoZero.hom = t'.isoZero.hom ≫ D.terminal_tower_map ∧
            t'.center 0 = (t.center 0).comap u :=
        ⟨D'.comp 0 h0.le, hz, hc0⟩
      have blo_104 : (t'.center 0).comap t'.isoZero.inv =
          ((t.center 0).comap t.isoZero.inv).comap D.terminal_tower_map :=
        comap_iso_inv_square u t'.isoZero t.isoZero D.terminal_tower_map hzu (t'.center 0)
          (t.center 0) hcu
      rw [append_center_at_length_1 s' t' s'.length rfl,
        append_center_at_length_1 s t s'.length hlen]
      refine comap_cast_congr (append_obj_at_length_1 s' t' rfl)
        (append_obj_at_length_1 s t hlen) D.terminal_tower_map _ ?_ _ _ blo_104
      rw [CartesianSchemeTowerMap.terminal_tower_map_eq]
      exact eq_to_hom_comp_congr _ _ _ _ _ _ _ _
  · rw [dif_neg h]
    have val_151 : i = s'.length + (i - s'.length) := by omega
    have valuation_condition_of_analytic_hypotheses : i = s.length + (i - s'.length) := by omega
    have hk : i - s'.length < t'.blowup_sequence_of_tower_with_centers.length := by
      rw [scheme_tower_of_centers_length]
      omega
    have blo_104 : t'.center (i - s'.length) =
        (t.center (i - s'.length)).comap (D'.comp (i - s'.length) hk.le) :=
      (tower_center_eq t' (i - s'.length)).symm.trans
        ((D'.center_eq (i - s'.length) hk).trans
          (congrArg
            (fun I : (t.blowup_sequence_of_tower_with_centers.extend_by_product (i - s'.length)).IdealSheafData =>
              I.comap (D'.comp (i - s'.length) hk.le))
            (tower_center_eq t (i - s'.length))))
    rw [append_center_right s' t' (i - s'.length) i val_151,
      append_center_right s t (i - s'.length) i valuation_condition_of_analytic_hypotheses]
    exact comap_iso_hom_comp (s'.append_obj_iso_right t' (i - s'.length) i val_151).hom
      (s.append_obj_iso_right t (i - s'.length) i valuation_condition_of_analytic_hypotheses) (D'.comp (i - s'.length) hk.le)
      (t'.center (i - s'.length)) (t.center (i - s'.length)) blo_104
      (tower_of_centers_obj_1 t' (i - s'.length)).symm (tower_of_centers_obj_1 t (i - s'.length))

end SchemeTowerOver

namespace CartesianSchemeTowerMap

def append_reindexed_tower_maps {X' X : Scheme.{u}} {g : X' ⟶ X} (s : SchemeTowerOver X)
    (t : SchemeTowerOver (s.obj s.length)) (s' : SchemeTowerOver X')
    (t' : SchemeTowerOver (s'.obj s'.length))
    (D : CartesianSchemeTowerMap g s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (D' : CartesianSchemeTowerMap D.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) :
    CartesianSchemeTowerMap g (s'.append_reindexed_tower_maps t').blowup_sequence_of_tower_with_centers (s.append_reindexed_tower_maps t).blowup_sequence_of_tower_with_centers :=
  SchemeTowerOver.tower_map_condition g (s'.append_reindexed_tower_maps t') (s.append_reindexed_tower_maps t)
    (SchemeTowerOver.append_terminal_pullback g s t s' t' D D')
    (SchemeTowerOver.append_tower_maps g s t s' t' D D')
    (SchemeTowerOver.append_terminal_compatibility g s t s' t' D D')
    (SchemeTowerOver.append_terminal_map_commutes g s t s' t' D D')
    (SchemeTowerOver.cartesian_tower_append_centers g s t s' t' D D')

end CartesianSchemeTowerMap

theorem compare_ideal_boundary_towers {X' X : Scheme.{u}} {g : X' ⟶ X} (s : SchemeTowerOver X)
    (t : SchemeTowerOver (s.obj s.length)) (s' : SchemeTowerOver X')
    (t' : SchemeTowerOver (s'.obj s'.length))
    (D : CartesianSchemeTowerMap g s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (D' : CartesianSchemeTowerMap D.terminal_tower_map t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) :
    scheme_data_compatible g (s'.append_reindexed_tower_maps t').blowup_sequence_of_tower_with_centers (s.append_reindexed_tower_maps t).blowup_sequence_of_tower_with_centers :=
  (CartesianSchemeTowerMap.append_reindexed_tower_maps s t s' t' D D').blowup_sequence_pullback_compatibility

theorem ideal_tower_eq_empty {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (ideal_sheaf_tower p I m E).toSchemeTowerOver = SchemeTowerOver.empty X :=
  ideal_sheaf_tower_base p I m E

namespace IdealSheafTowerWithProjections

theorem tower_terminal_structure {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (t : IdealSheafTowerWithProjections
      ((ideal_sheaf_tower p I m E).proj (ideal_sheaf_tower p I m E).toSchemeTowerOver.length ≫ p)
      ((ideal_sheaf_tower p I m E).ideal (ideal_sheaf_tower p I m E).toSchemeTowerOver.length) m
      ((ideal_sheaf_tower p I m E).boundary (ideal_sheaf_tower p I m E).toSchemeTowerOver.length))
    (hinv : IdealSheafLocusInvariance.{u}) :
    ((ideal_sheaf_tower p I m E).append_reindexed_tower_maps t hinv).boundary_tower_of_maximal.toBlowupSequence_1.isomorphic_blowup_sequences
      t.boundary_tower_of_maximal.toBlowupSequence_1 := by
  have h0 : (ideal_sheaf_tower p I m E).toSchemeTowerOver.length = 0 :=
    ideal_sheaf_tower_length p I m E
  have hpf : ∀ i : ℕ, i = (ideal_sheaf_tower p I m E).toSchemeTowerOver.length + i := by
    intro i
    omega
  have hlen : ((ideal_sheaf_tower p I m E).append_reindexed_tower_maps t hinv).toSchemeTowerOver.length
      = t.toSchemeTowerOver.length := by
    have h1 : ((ideal_sheaf_tower p I m E).append_reindexed_tower_maps t hinv).toSchemeTowerOver.length
        = (ideal_sheaf_tower p I m E).toSchemeTowerOver.length + t.toSchemeTowerOver.length :=
      IdealSheafTowerWithProjections.append_length _ _ hinv
    omega
  have house_zero_2 : ((ideal_sheaf_tower p I m E).toSchemeTowerOver.append_obj_iso_right t.toSchemeTowerOver 0 0
        (hpf 0)).hom ≫ t.toSchemeTowerOver.isoZero.hom
      = eqToHom (SchemeTowerOver.append_obj_at_length_1 (ideal_sheaf_tower p I m E).toSchemeTowerOver
          t.toSchemeTowerOver h0.symm) := by
    rw [SchemeTowerOver.append_right_iso_zero_hom, Category.assoc, Iso.inv_hom_id]
    exact Category.comp_id _
  refine SchemeTowerOver.tower_iso_of_compatible_steps
    ((ideal_sheaf_tower p I m E).append_reindexed_tower_maps t hinv).toSchemeTowerOver t.toSchemeTowerOver hlen
    (fun i _ => (ideal_sheaf_tower p I m E).toSchemeTowerOver.append_obj_iso_right t.toSchemeTowerOver i i
      (hpf i)) ?_ ?_ ?_
  · exact house_zero_2.trans (Category.comp_id _).symm
  · intro i _
    exact (SchemeTowerOver.right_obj_iso_comp_map (ideal_sheaf_tower p I m E).toSchemeTowerOver t.toSchemeTowerOver
      i i (hpf i)).symm
  · intro i _
    exact (SchemeTowerOver.append_center_right (ideal_sheaf_tower p I m E).toSchemeTowerOver
      t.toSchemeTowerOver i i (hpf i)).symm

theorem extend_terminal_ideal_tower {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : IdealSheafTowerWithProjections p I m E)
    (T : IdealSheafTowerWithProjections (S.proj S.toSchemeTowerOver.length ≫ p) (S.ideal S.toSchemeTowerOver.length) m
      (S.boundary S.toSchemeTowerOver.length))
    (hinv : IdealSheafLocusInvariance.{u}) (h : T.toSchemeTowerOver.length = 0) :
    ((S.append_reindexed_tower_maps T hinv).boundary_tower_of_maximal.toBlowupSequence_1).isomorphic_blowup_sequences S.boundary_tower_of_maximal.toBlowupSequence_1 := by
  have hlen : (S.toSchemeTowerOver.append_reindexed_tower_maps T.toSchemeTowerOver).length = S.toSchemeTowerOver.length := by
    rw [SchemeTowerOver.append_length, h, Nat.add_zero]
  have key : (S.toSchemeTowerOver.append_reindexed_tower_maps T.toSchemeTowerOver).blowup_sequence_of_tower_with_centers.isomorphic_blowup_sequences S.toSchemeTowerOver.blowup_sequence_of_tower_with_centers := by
    refine SchemeTowerOver.tower_iso_of_compatible_steps (S.toSchemeTowerOver.append_reindexed_tower_maps T.toSchemeTowerOver) S.toSchemeTowerOver
      hlen
      (fun i hi => eqToIso (SchemeTowerOver.append_tower_obj_of_le S.toSchemeTowerOver T.toSchemeTowerOver
        (hi.trans_eq hlen))) ?_ ?_ ?_
    · simp only [eqToIso.hom]
      rw [SchemeTowerOver.append_iso_zero_hom]
    · intro i hi
      have hilt : i < S.toSchemeTowerOver.length := lt_of_lt_of_eq hi hlen
      simp only [eqToIso.hom]
      rw [SchemeTowerOver.append_map_of_lt_1 S.toSchemeTowerOver T.toSchemeTowerOver hilt]
      simp
    · intro i hi
      have hilt : i < S.toSchemeTowerOver.length := lt_of_lt_of_eq hi hlen
      simp only [eqToIso.hom]
      rw [SchemeTowerOver.append_tower_center_of_lt S.toSchemeTowerOver T.toSchemeTowerOver hilt]
  have e1 : (S.append_reindexed_tower_maps T hinv).boundary_tower_of_maximal.toBlowupSequence_1
      = (S.toSchemeTowerOver.append_reindexed_tower_maps T.toSchemeTowerOver).blowup_sequence_of_tower_with_centers :=
    IdealSheafTowerWithProjections.maximal_boundary_tower (S.append_reindexed_tower_maps T hinv)
  have e2 : S.boundary_tower_of_maximal.toBlowupSequence_1 = S.toSchemeTowerOver.blowup_sequence_of_tower_with_centers :=
    IdealSheafTowerWithProjections.maximal_boundary_tower S
  rw [e1, e2]
  exact key

theorem compare_ideal_boundary_towers {k : Type u} [Field k] {X' X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} (g : X' ⟶ X)
    (S : IdealSheafTowerWithProjections p I m E)
    (T : IdealSheafTowerWithProjections (S.proj S.toSchemeTowerOver.length ≫ p) (S.ideal S.toSchemeTowerOver.length) m
      (S.boundary S.toSchemeTowerOver.length))
    (S' : IdealSheafTowerWithProjections p' I' m E')
    (T' : IdealSheafTowerWithProjections (S'.proj S'.toSchemeTowerOver.length ≫ p')
      (S'.ideal S'.toSchemeTowerOver.length) m (S'.boundary S'.toSchemeTowerOver.length))
    (hinv : IdealSheafLocusInvariance.{u})
    (D : CartesianSchemeTowerMap g S'.boundary_tower_of_maximal.toBlowupSequence_1 S.boundary_tower_of_maximal.toBlowupSequence_1)
    (D' : CartesianSchemeTowerMap D.terminal_tower_map T'.boundary_tower_of_maximal.toBlowupSequence_1 T.boundary_tower_of_maximal.toBlowupSequence_1) :
    scheme_data_compatible g ((S'.append_reindexed_tower_maps T' hinv).boundary_tower_of_maximal.toBlowupSequence_1)
      ((S.append_reindexed_tower_maps T hinv).boundary_tower_of_maximal.toBlowupSequence_1) := by
  exact _root_.SchemeGeometry_7.compare_ideal_boundary_towers (g := g) S.toSchemeTowerOver T.toSchemeTowerOver
    S'.toSchemeTowerOver T'.toSchemeTowerOver D D'

end IdealSheafTowerWithProjections

end SchemeGeometry_7

end
