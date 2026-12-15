import Mathlib
import R.LiftUnique_M92452
import R.ExistsCommonNumberField_M94334
import R.TransitionIsBlowup_M98547
import R.ExistsPrimeLeOfDerivativeDetNotMem_M16430
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemeGeometry_7

namespace ReindexedSchemeTowerMap

private theorem scheme_comp_base_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by
  simp

private theorem eq_to_hom_base_trans {A B C : Scheme.{u}} (h : A = B) (h' : B = C)
    (x : ↥A) : (eqToHom h').base ((eqToHom h).base x) = (eqToHom (h.trans h')).base x := by
  subst h
  subst h'
  simp

private theorem eq_to_hom_base_apply {A : Scheme.{u}} (h : A = A) (x : ↥A) :
    (eqToHom h).base x = x := by
  simp

private theorem iso_inv_hom_base_apply {A B : Scheme.{u}} (e : A ≅ B) (x : ↥A) :
    e.inv.base (e.hom.base x) = x := by
  simp

private theorem center_support_transport {X : Scheme.{u}} (d : SchemeTowerOver X) {a b : ℕ}
    (hab : a = b) (h : d.obj a = d.obj b) (z : ↥(d.obj a))
    (hz : z ∈ (d.center a).support) : (eqToHom h).base z ∈ (d.center b).support := by
  subst hab
  simpa using hz

private theorem projection_transport {X : Scheme.{u}} (d : SchemeTowerOver X) {a b : ℕ}
    (hab : a = b) (h : d.obj a = d.obj b) (z : ↥(d.obj a)) :
    (d.proj b).base ((eqToHom h).base z) = (d.proj a).base z := by
  subst hab
  simp

section logarithmic_height_condition

private def product_tower_morphism {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemeTowerOver X) (t' : SchemeTowerOver Y)
    (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1) :
    (j : ℕ) → j ≤ t'.blowup_sequence_of_tower_with_centers.length → (t'.blowup_sequence_of_tower_with_centers.extend_by_product j ⟶ t.blowup_sequence_of_tower_with_centers.extend_by_product j)
  | 0, _ =>
      eqToHom (t'.tower_of_centers_obj_1 0) ≫ (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
        eqToHom (t.tower_of_centers_obj_1 0).symm
  | 1, _ => eqToHom (t'.tower_of_centers_obj_1 1) ≫ q ≫ eqToHom (t.tower_of_centers_obj_1 1).symm
  | (_ + 2), h => absurd h (by rw [SchemeTowerOver.scheme_tower_of_centers_length, ht']; omega)

private theorem centers_length_eq_of_one {X Y : Scheme.{u}} (t : SchemeTowerOver X) (t' : SchemeTowerOver Y)
    (ht : t.length = 1) (ht' : t'.length = 1) : t'.blowup_sequence_of_tower_with_centers.length = t.blowup_sequence_of_tower_with_centers.length := by
  rw [SchemeTowerOver.scheme_tower_of_centers_length, SchemeTowerOver.scheme_tower_of_centers_length, ht', ht]

private theorem lt_length_of_reindex {X Y : Scheme.{u}} (t : SchemeTowerOver X) (t' : SchemeTowerOver Y)
    (ht : t.length = 1) (ht' : t'.length = 1) :
    ∀ j : ℕ, j < t'.blowup_sequence_of_tower_with_centers.length → j < t.blowup_sequence_of_tower_with_centers.length := by
  intro j hj
  rw [centers_length_eq_of_one t t' ht ht'] at hj
  exact hj

private theorem stage_lt_succ {Y : Scheme.{u}} (t' : SchemeTowerOver Y)
    (h_arg_10889 : t'.length = 1) : ∀ j : ℕ, j < t'.blowup_sequence_of_tower_with_centers.length → j < j + 1 :=
  fun j _ => Nat.lt_succ_self j

private theorem tower_map_stage_compatibility {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemeTowerOver X)
    (t' : SchemeTowerOver Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j ≤ t'.blowup_sequence_of_tower_with_centers.length),
      IsPullback (product_tower_morphism g t t' ht' q j hj) (t'.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec j) (t.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec j) g := by
  have hlen : t'.blowup_sequence_of_tower_with_centers.length = 1 := by rw [SchemeTowerOver.scheme_tower_of_centers_length, ht']
  have house_zero_2 : IsPullback (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) t'.isoZero.hom
      t.isoZero.hom g := by
    have hsq : CommSq t'.isoZero.hom (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) g t.isoZero.hom := by
      constructor
      simp
    exact (IsPullback.of_horiz_isIso hsq).flip
  have h_ne_zero_1215 : t'.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec 0 = t'.isoZero.hom := by
    rw [SchemeTowerOver.structure_morphism_eq_proj, SchemeTowerOver.proj_zero_1]
  have hs0 : t.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec 0 = t.isoZero.hom := by
    rw [SchemeTowerOver.structure_morphism_eq_proj, SchemeTowerOver.proj_zero_1]
  have h_ne_zero_630 : t'.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec 1 = t'.map 0 ≫ t'.isoZero.hom := by
    rw [SchemeTowerOver.structure_morphism_eq_proj]
    show t'.proj (0 + 1) = t'.map 0 ≫ t'.isoZero.hom
    rw [SchemeTowerOver.proj_succ, SchemeTowerOver.proj_zero_1]
  have hs1 : t.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec 1 = t.map 0 ≫ t.isoZero.hom := by
    rw [SchemeTowerOver.structure_morphism_eq_proj]
    show t.proj (0 + 1) = t.map 0 ≫ t.isoZero.hom
    rw [SchemeTowerOver.proj_succ, SchemeTowerOver.proj_zero_1]
  intro j hj
  have hj1 : j = 0 ∨ j = 1 := by omega
  rcases hj1 with rfl | rfl
  · have is_unit_of_matrix_base_change : product_tower_morphism g t t' ht' q 0 hj = t'.isoZero.hom ≫ g ≫ t.isoZero.inv :=
      (Category.id_comp ((t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
          eqToHom (t.tower_of_centers_obj_1 0).symm)).trans
        (Category.comp_id (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    rw [is_unit_of_matrix_base_change, hs0, h_ne_zero_1215]
    exact house_zero_2
  · have is_unit_of_matrix_base_change : product_tower_morphism g t t' ht' q 1 hj = q :=
      (Category.id_comp (q ≫ eqToHom (t.tower_of_centers_obj_1 1).symm)).trans (Category.comp_id q)
    rw [is_unit_of_matrix_base_change, hs1, h_ne_zero_630]
    exact hq.paste_vert house_zero_2

private theorem tower_map_transition_compatibility {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemeTowerOver X)
    (t' : SchemeTowerOver Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j < t'.blowup_sequence_of_tower_with_centers.length),
      t'.blowup_sequence_of_tower_with_centers.transition_map j ≫ product_tower_morphism g t t' ht' q j (le_of_lt hj) =
        product_tower_morphism g t t' ht' q (j + 1) hj ≫
          t.blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem (le_of_lt (stage_lt_succ t' ht' j hj)) := by
  intro j hj
  have hlen : t'.blowup_sequence_of_tower_with_centers.length = t'.length := t'.scheme_tower_of_centers_length
  have hj0 : j = 0 := by omega
  subst hj0
  have h1 : t'.blowup_sequence_of_tower_with_centers.transition_map 0 = t'.map 0 := t'.tower_of_centers_transition_map 0
  have h2 : t.blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem (le_of_lt (stage_lt_succ t' ht' 0 hj)) = t.map 0 :=
    (t.blowup_sequence_of_tower_with_centers.transition_map_eq_descend 0).symm.trans (t.tower_of_centers_transition_map 0)
  rw [h1, h2]
  show t'.map 0 ≫ (𝟙 (t'.obj 0) ≫ (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫ 𝟙 (t.obj 0)) =
    (𝟙 (t'.obj 1) ≫ q ≫ 𝟙 (t.obj 1)) ≫ t.map 0
  simp only [Category.id_comp, Category.comp_id]
  exact hq.w.symm

private theorem center_comap_of_initial {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemeTowerOver X)
    (t' : SchemeTowerOver Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (center_eq_comap_1 : t'.center 0 = (t.center 0).comap (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j < t'.blowup_sequence_of_tower_with_centers.length),
      t'.blowup_sequence_of_tower_with_centers.center j = (t.blowup_sequence_of_tower_with_centers.center j).comap (product_tower_morphism g t t' ht' q j (le_of_lt hj)) := by
  have hlen : t'.blowup_sequence_of_tower_with_centers.length = 1 := by rw [SchemeTowerOver.scheme_tower_of_centers_length, ht']
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have is_unit_of_matrix_base_change : product_tower_morphism g t t' ht' q 0 (le_of_lt hj) =
      t'.isoZero.hom ≫ g ≫ t.isoZero.inv :=
    (Category.id_comp ((t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
        eqToHom (t.tower_of_centers_obj_1 0).symm)).trans
      (Category.comp_id (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
  rw [is_unit_of_matrix_base_change, SchemeTowerOver.tower_center_eq, SchemeTowerOver.tower_center_eq]
  exact center_eq_comap_1

private theorem center_ne_top_of_reindex_1 {Y : Scheme.{u}} (t' : SchemeTowerOver Y)
    (ht' : t'.length = 1) (eva_108 : t'.center 0 ≠ ⊤) :
    ∀ j : ℕ, j < t'.blowup_sequence_of_tower_with_centers.length → t'.blowup_sequence_of_tower_with_centers.center j ≠ ⊤ := by
  have hlen : t'.blowup_sequence_of_tower_with_centers.length = 1 := by rw [SchemeTowerOver.scheme_tower_of_centers_length, ht']
  intro j hj
  rw [hlen] at hj
  have hj0 : j = 0 := by omega
  subst hj0
  rw [SchemeTowerOver.tower_center_eq]
  exact eva_108

private theorem tower_center_support_condition {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemeTowerOver X)
    (t' : SchemeTowerOver Y) (ht : t.length = 1) (ht' : t'.length = 1) :
    ∀ i : ℕ, i < t.blowup_sequence_of_tower_with_centers.length → (∀ j : ℕ, j < t'.blowup_sequence_of_tower_with_centers.length → j ≠ i) →
      ∀ z : ↥(t.blowup_sequence_of_tower_with_centers.extend_by_product i), z ∈ (t.blowup_sequence_of_tower_with_centers.center i).support →
        ∀ x' : ↥Y, g.base x' ≠ (t.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec i).base z := by
  have hlen : t.blowup_sequence_of_tower_with_centers.length = 1 := t.scheme_tower_of_centers_length.trans ht
  have hlen' : t'.blowup_sequence_of_tower_with_centers.length = 1 := t'.scheme_tower_of_centers_length.trans ht'
  intro i hi h_loc_19713
  have mul_vec_mem_kernel : i = 0 := by omega
  have h0 : (0 : ℕ) < t'.blowup_sequence_of_tower_with_centers.length := by omega
  exact absurd mul_vec_mem_kernel.symm (h_loc_19713 0 h0)

def reindexed_tower_map_data {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemeTowerOver X) (t' : SchemeTowerOver Y)
    (ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    (center_eq_comap_1 : t'.center 0 = (t.center 0).comap (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    (eva_108 : t'.center 0 ≠ ⊤) :
    ReindexedSchemeTowerMap g t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers where
  idx := fun j => j
  map := product_tower_morphism g t t' ht' q
  scheme_eq := centers_length_eq_of_one t t' ht ht'
  scheme_bound := lt_length_of_reindex t t' ht ht'
  scheme_dimension_bound := stage_lt_succ t' ht'
  isPullback := tower_map_stage_compatibility g t t' ht ht' q hq
  step := tower_map_transition_compatibility g t t' ht ht' q hq
  comap_eq_center := center_comap_of_initial g t t' ht ht' q center_eq_comap_1
  finite_type_scheme_reduction := center_ne_top_of_reindex_1 t' ht' eva_108
  omitted := tower_center_support_condition g t t' ht ht'

end logarithmic_height_condition

theorem comap_eq_top_of_avoids_support {X Y T : Scheme.{u}} (g : Y ⟶ X) (π : T ⟶ X)
    (I : T.IdealSheafData)
    (h_loc_24891 : ∀ z : ↥T, z ∈ I.support → ∀ y : ↥Y, g.base y ≠ π.base z)
    (u : Y ⟶ T) (hu : IsPullback u (𝟙 Y) π g) : I.comap u = ⊤ := by
  have hcomm : u ≫ π = g := by
    have h := hu.w
    rwa [Category.id_comp] at h
  have hb : ∀ y : ↥Y, π.base (u.base y) = g.base y := by
    intro y
    have h1 : (u ≫ π).base y = g.base y := by rw [hcomm]
    simpa using h1
  have hsupp : (I.comap u).support = ⊥ := by
    rw [Scheme.IdealSheafData.support_comap]
    refine le_antisymm ?_ bot_le
    intro y hy
    have hz : u.base y ∈ I.support := hy
    exact absurd (hb y).symm (h_loc_24891 (u.base y) hz y)
  exact (Scheme.IdealSheafData.support_eq_bot_iff _).mp hsupp

section circuit_assignment_condition

private def circuit_assignment_condition {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemeTowerOver X) : Prop :=
  ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
    ∀ y : ↥Y, g.base y ≠ (t.proj i).base z

private theorem is_iso_pullback_snd_of_trivial_center {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : SchemeTowerOver X) (h_loc_24891 : circuit_assignment_condition g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) : IsIso (pullback.snd (t.map i) u) := by
  have hB : ideal_morphism_condition (t.map i) (t.center i) := t.boundary_lt_eq i hi
  have htop : (t.center i).comap u = ⊤ :=
    comap_eq_top_of_avoids_support g (t.proj i) (t.center i) (h_loc_24891 i hi) u hu
  have h_loc_9028 : ideal_sheaf_condition_3 ((t.center i).comap u) := by
    rw [htop]
    exact top_ideal_sheaf_condition Y
  obtain ⟨k, hk, -⟩ := hB.exists_unique_blowup_lift Y u h_loc_9028
  have hw : k ≫ t.map i = 𝟙 Y ≫ u := by rw [hk, Category.id_comp]
  have h_loc_18657 : ideal_sheaf_condition_3 ((t.center i).comap (pullback.snd (t.map i) u ≫ u)) := by
    have hc : (t.center i).comap (pullback.snd (t.map i) u ≫ u) =
        ((t.center i).comap u).comap (pullback.snd (t.map i) u) := by
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hc, htop]
    exact ideal_condition_comap_top _
  refine ⟨⟨pullback.lift k (𝟙 Y) hw, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      refine hB.lift_unique_1 h_loc_18657 ?_ pullback.condition
      rw [Category.assoc, hk]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  · rw [pullback.lift_snd]

private noncomputable def lift_to_next_stage {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : SchemeTowerOver X) (h_loc_24891 : circuit_assignment_condition g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) : Y ⟶ t.obj (i + 1) :=
  letI := is_iso_pullback_snd_of_trivial_center g t h_loc_24891 i hi u hu
  inv (pullback.snd (t.map i) u) ≫ pullback.fst (t.map i) u

private theorem stage_map_pullback {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : SchemeTowerOver X) (h_loc_24891 : circuit_assignment_condition g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) :
    IsPullback (lift_to_next_stage g t h_loc_24891 i hi u hu) (𝟙 Y) (t.proj (i + 1)) g := by
  have hiso : IsIso (pullback.snd (t.map i) u) := is_iso_pullback_snd_of_trivial_center g t h_loc_24891 i hi u hu
  have hsq : IsPullback (inv (pullback.snd (t.map i) u) ≫ pullback.fst (t.map i) u) (𝟙 Y)
      (t.map i) u := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso (pullback.snd (t.map i) u)).symm ?_ ?_
    · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc, Category.id_comp]
    · simp
    · simp
  have h_loc_19347 := hsq.paste_vert hu
  simp only [Category.comp_id] at h_loc_19347
  rw [SchemeTowerOver.proj_succ]
  exact h_loc_19347

private theorem is_pullback_stage_zero {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemeTowerOver X) :
    IsPullback (g ≫ t.isoZero.inv) (𝟙 Y) (t.proj 0) g := by
  have hiso : IsIso (t.proj 0) := by
    rw [t.proj_zero_1]
    infer_instance
  have hsq : CommSq (𝟙 Y) (g ≫ t.isoZero.inv) g (t.proj 0) := by
    constructor
    simp [t.proj_zero_1]
  exact (IsPullback.of_horiz_isIso hsq).flip

private noncomputable def stage_pullback_lift {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : SchemeTowerOver X) (h_loc_24891 : circuit_assignment_condition g t) :
    (i : ℕ) → i ≤ t.length → {u : Y ⟶ t.obj i // IsPullback u (𝟙 Y) (t.proj i) g}
  | 0, _ => ⟨g ≫ t.isoZero.inv, is_pullback_stage_zero g t⟩
  | (i + 1), h =>
      let hi : i < t.length := by omega
      let weighted_sequence_term := stage_pullback_lift g t h_loc_24891 i hi.le
      ⟨lift_to_next_stage g t h_loc_24891 i hi weighted_sequence_term.1 weighted_sequence_term.2, stage_map_pullback g t h_loc_24891 i hi weighted_sequence_term.1 weighted_sequence_term.2⟩

private noncomputable def terminal_tower_lift {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : SchemeTowerOver X) (h_loc_24891 : circuit_assignment_condition g t) : Y ⟶ t.obj t.length :=
  (stage_pullback_lift g t h_loc_24891 t.length le_rfl).1

private theorem empty_tower_stage_eq_zero {Y : Scheme.{u}} (e : SchemeTowerOver Y) (he : e.length = 0) (j : ℕ)
    (hj : j ≤ e.blowup_sequence_of_tower_with_centers.length) : e.blowup_sequence_of_tower_with_centers.extend_by_product j = e.obj 0 := by
  have hlen : e.blowup_sequence_of_tower_with_centers.length = 0 := e.scheme_tower_of_centers_length.trans he
  have hj0 : j = 0 := by omega
  subst hj0
  exact e.tower_of_centers_obj_1 0

private noncomputable def stage_to_terminal_map {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : SchemeTowerOver X) (h_loc_24891 : circuit_assignment_condition g t) (e : SchemeTowerOver Y) (he : e.length = 0)
    (j : ℕ) (hj : j ≤ e.blowup_sequence_of_tower_with_centers.length) : e.blowup_sequence_of_tower_with_centers.extend_by_product j ⟶ t.blowup_sequence_of_tower_with_centers.extend_by_product t.length :=
  eqToHom (empty_tower_stage_eq_zero e he j hj) ≫ e.isoZero.hom ≫ terminal_tower_lift g t h_loc_24891 ≫
    eqToHom (t.tower_of_centers_obj_1 t.length).symm

private theorem length_eq_centers_length {X : Scheme.{u}} (t : SchemeTowerOver X) :
    t.length = t.blowup_sequence_of_tower_with_centers.length := (t.scheme_tower_of_centers_length).symm

private theorem length_lt_of_extra_stage {X Y : Scheme.{u}} (t : SchemeTowerOver X) (e : SchemeTowerOver Y)
    (he : e.length = 0) : ∀ j : ℕ, j < e.blowup_sequence_of_tower_with_centers.length → t.length < t.blowup_sequence_of_tower_with_centers.length := by
  intro j hj
  rw [SchemeTowerOver.scheme_tower_of_centers_length, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem stage_bound_of_length_zero {X Y : Scheme.{u}} (t : SchemeTowerOver X) (e : SchemeTowerOver Y)
    (he : e.length = 0) : ∀ j : ℕ, j < e.blowup_sequence_of_tower_with_centers.length → t.length < t.length := by
  intro j hj
  rw [SchemeTowerOver.scheme_tower_of_centers_length, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem reindexed_stage_pullback {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : SchemeTowerOver X) (h_loc_24891 : circuit_assignment_condition g t) (e : SchemeTowerOver Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j ≤ e.blowup_sequence_of_tower_with_centers.length),
      IsPullback (stage_to_terminal_map g t h_loc_24891 e he j hj) (e.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec j)
        (t.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec t.length) g := by
  have hlen : e.blowup_sequence_of_tower_with_centers.length = 0 := e.scheme_tower_of_centers_length.trans he
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have hpb : IsPullback (terminal_tower_lift g t h_loc_24891) (𝟙 Y) (t.proj t.length) g :=
    (stage_pullback_lift g t h_loc_24891 t.length le_rfl).2
  have hiso : IsPullback e.isoZero.hom e.isoZero.hom (𝟙 Y) (𝟙 Y) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  have hcomp := hiso.paste_horiz hpb
  simp only [Category.id_comp] at hcomp
  have is_unit_of_matrix_base_change : stage_to_terminal_map g t h_loc_24891 e he 0 hj = e.isoZero.hom ≫ terminal_tower_lift g t h_loc_24891 := by
    show 𝟙 (e.obj 0) ≫ e.isoZero.hom ≫ terminal_tower_lift g t h_loc_24891 ≫ 𝟙 (t.obj t.length) =
      e.isoZero.hom ≫ terminal_tower_lift g t h_loc_24891
    simp
  have hs : e.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec 0 = e.isoZero.hom :=
    (e.structure_morphism_eq_proj 0).trans e.proj_zero_1
  have hf : t.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec t.length = t.proj t.length := t.structure_morphism_eq_proj t.length
  rw [is_unit_of_matrix_base_change, hs, hf]
  exact hcomp

private theorem reindexed_transition_square {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : SchemeTowerOver X) (h_loc_24891 : circuit_assignment_condition g t) (e : SchemeTowerOver Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.blowup_sequence_of_tower_with_centers.length),
      e.blowup_sequence_of_tower_with_centers.transition_map j ≫ stage_to_terminal_map g t h_loc_24891 e he j (le_of_lt hj) =
        stage_to_terminal_map g t h_loc_24891 e he (j + 1) hj ≫
          t.blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem (le_of_lt (stage_bound_of_length_zero t e he j hj)) := by
  intro j hj
  have hlen : e.blowup_sequence_of_tower_with_centers.length = 0 := e.scheme_tower_of_centers_length.trans he
  exact absurd hj (by rw [hlen]; exact Nat.not_lt_zero j)

private theorem reindexed_center_eq_comap_1 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : SchemeTowerOver X) (h_loc_24891 : circuit_assignment_condition g t) (e : SchemeTowerOver Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.blowup_sequence_of_tower_with_centers.length),
      e.blowup_sequence_of_tower_with_centers.center j =
        (t.blowup_sequence_of_tower_with_centers.center t.length).comap (stage_to_terminal_map g t h_loc_24891 e he j (le_of_lt hj)) := by
  have hlen : e.blowup_sequence_of_tower_with_centers.length = 0 := e.scheme_tower_of_centers_length.trans he
  intro j hj
  exact absurd hj (by omega)

private theorem empty_tower_center_ne_top {Y : Scheme.{u}} (e : SchemeTowerOver Y) (he : e.length = 0) :
    ∀ j : ℕ, j < e.blowup_sequence_of_tower_with_centers.length → e.blowup_sequence_of_tower_with_centers.center j ≠ ⊤ := by
  intro j hj
  rw [SchemeTowerOver.scheme_tower_of_centers_length, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem avoids_center_of_index_ne_length {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemeTowerOver X)
    (h_loc_24891 : circuit_assignment_condition g t) (e : SchemeTowerOver Y) (h_arg_6146 : e.length = 0) :
    ∀ i : ℕ, i < t.blowup_sequence_of_tower_with_centers.length → (∀ j : ℕ, j < e.blowup_sequence_of_tower_with_centers.length → t.length ≠ i) →
      ∀ z : ↥(t.blowup_sequence_of_tower_with_centers.extend_by_product i), z ∈ (t.blowup_sequence_of_tower_with_centers.center i).support →
        ∀ x' : ↥Y, g.base x' ≠ (t.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec i).base z := by
  intro i hi h_arg_12032 z hz x'
  have hi' : i < t.length := by
    rwa [SchemeTowerOver.scheme_tower_of_centers_length] at hi
  have hz' : z ∈ (t.center i).support := by
    rwa [SchemeTowerOver.tower_center_eq] at hz
  have eva_108 := h_loc_24891 i hi' z hz' x'
  rwa [SchemeTowerOver.structure_morphism_eq_proj]

noncomputable def tower_map_avoiding_centers {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : SchemeTowerOver X)
    (h_loc_24891 : ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z)
    (e : SchemeTowerOver Y) (he : e.length = 0) :
    ReindexedSchemeTowerMap g e.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers where
  idx := fun _ => t.length
  map := stage_to_terminal_map g t h_loc_24891 e he
  scheme_eq := length_eq_centers_length t
  scheme_bound := length_lt_of_extra_stage t e he
  scheme_dimension_bound := stage_bound_of_length_zero t e he
  isPullback := reindexed_stage_pullback g t h_loc_24891 e he
  step := reindexed_transition_square g t h_loc_24891 e he
  comap_eq_center := reindexed_center_eq_comap_1 g t h_loc_24891 e he
  finite_type_scheme_reduction := empty_tower_center_ne_top e he
  omitted := avoids_center_of_index_ne_length g t h_loc_24891 e he

end circuit_assignment_condition

section Tail

private theorem extend_tower_of_le {X' : Scheme.{u}} (s' : SchemeTowerOver X')
    (n : SchemeTowerOver (s'.obj s'.length)) (j : ℕ) (hj : j ≤ s'.blowup_sequence_of_tower_with_centers.length) :
    s'.blowup_sequence_of_tower_with_centers.extend_by_product j = (s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers.extend_by_product j := by
  rw [SchemeTowerOver.scheme_tower_of_centers_length] at hj
  rw [SchemeTowerOver.tower_of_centers_obj_1 s' j, SchemeTowerOver.tower_of_centers_obj_1 (s'.append_reindexed_tower_maps n) j,
    SchemeTowerOver.append_tower_obj_of_le s' n hj]

private theorem lintegral_weighted_measure_le {X' : Scheme.{u}} (s' : SchemeTowerOver X')
    (n : SchemeTowerOver (s'.obj s'.length)) (hn : n.length = 0) (j : ℕ) (hj : j ≤ s'.blowup_sequence_of_tower_with_centers.length) :
    j ≤ (s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers.length := by
  rw [SchemeTowerOver.scheme_tower_of_centers_length] at hj
  rw [SchemeTowerOver.scheme_tower_of_centers_length, SchemeTowerOver.append_length, hn]
  omega

private noncomputable def tower_map_of_zero_length_extension {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemeTowerOver X')
    (s : BlowupSequence_1 X) (n : SchemeTowerOver (s'.obj s'.length)) (hn : n.length = 0)
    (c : ReindexedSchemeTowerMap φ (s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers s) (j : ℕ) (hj : j ≤ s'.blowup_sequence_of_tower_with_centers.length) :
    s'.blowup_sequence_of_tower_with_centers.extend_by_product j ⟶ s.extend_by_product (c.idx j) :=
  eqToHom (extend_tower_of_le s' n j hj) ≫ c.map j (lintegral_weighted_measure_le s' n hn j hj)

private theorem idx_length {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemeTowerOver X')
    (s : BlowupSequence_1 X) (n : SchemeTowerOver (s'.obj s'.length)) (hn : n.length = 0)
    (c : ReindexedSchemeTowerMap φ (s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers s) : c.idx s'.blowup_sequence_of_tower_with_centers.length = s.length := by
  have h1 : (s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers.length = s'.blowup_sequence_of_tower_with_centers.length := by
    rw [SchemeTowerOver.scheme_tower_of_centers_length, SchemeTowerOver.scheme_tower_of_centers_length, SchemeTowerOver.append_length, hn]
    omega
  rw [← h1]
  exact c.scheme_eq

private theorem idx_lt_length_1 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemeTowerOver X')
    (s : BlowupSequence_1 X) (n : SchemeTowerOver (s'.obj s'.length)) (hn : n.length = 0)
    (c : ReindexedSchemeTowerMap φ (s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers s) :
    ∀ j : ℕ, j < s'.blowup_sequence_of_tower_with_centers.length → c.idx j < s.length := by
  intro j hj
  rw [SchemeTowerOver.scheme_tower_of_centers_length] at hj
  have h : j < (s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers.length := by
    rw [SchemeTowerOver.scheme_tower_of_centers_length, SchemeTowerOver.append_length, hn]
    omega
  exact c.scheme_bound j h

private theorem reindex_lt_succ_1 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemeTowerOver X')
    (s : BlowupSequence_1 X) (n : SchemeTowerOver (s'.obj s'.length)) (hn : n.length = 0)
    (c : ReindexedSchemeTowerMap φ (s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers s) :
    ∀ j : ℕ, j < s'.blowup_sequence_of_tower_with_centers.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  rw [SchemeTowerOver.scheme_tower_of_centers_length] at hj
  refine c.scheme_dimension_bound j ?_
  rw [SchemeTowerOver.scheme_tower_of_centers_length, SchemeTowerOver.append_length, hn]
  omega

private theorem eq_to_hom_cancel_comp {A B C : Scheme.{u}} (h : A = B) (h' : B = A)
    (g : A ⟶ C) : eqToHom h ≫ eqToHom h' ≫ g = g := by
  subst h
  simp

private theorem reindexed_structure_map {X' : Scheme.{u}} (s' : SchemeTowerOver X')
    (n : SchemeTowerOver (s'.obj s'.length)) (j : ℕ) (hj : j ≤ s'.blowup_sequence_of_tower_with_centers.length) :
    eqToHom (extend_tower_of_le s' n j hj) ≫ (s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec j = s'.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec j := by
  have hjl : j ≤ s'.length := by rwa [SchemeTowerOver.scheme_tower_of_centers_length] at hj
  have h1 : (s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec j = (s'.append_reindexed_tower_maps n).proj j :=
    SchemeTowerOver.structure_morphism_eq_proj (s'.append_reindexed_tower_maps n) j
  have h2 : s'.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec j = s'.proj j := SchemeTowerOver.structure_morphism_eq_proj s' j
  rw [h1, h2, SchemeTowerOver.append_proj_of_le_length s' n hjl]
  exact eq_to_hom_cancel_comp _ _ _

private theorem reindexed_structure_pullback {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemeTowerOver X')
    (s : BlowupSequence_1 X) (n : SchemeTowerOver (s'.obj s'.length)) (hn : n.length = 0)
    (c : ReindexedSchemeTowerMap φ (s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers s) :
    ∀ (j : ℕ) (hj : j ≤ s'.blowup_sequence_of_tower_with_centers.length),
      IsPullback (tower_map_of_zero_length_extension φ s' s n hn c j hj) (s'.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec j) (s.structure_morphism_to_spec (c.idx j)) φ := by
  intro j hj
  have hc := c.isPullback j (lintegral_weighted_measure_le s' n hn j hj)
  have hsq : CommSq (eqToHom (extend_tower_of_le s' n j hj)) (s'.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec j)
      ((s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec j) (𝟙 X') := by
    constructor
    rw [Category.comp_id]
    exact reindexed_structure_map s' n j hj
  have hiso : IsPullback (eqToHom (extend_tower_of_le s' n j hj)) (s'.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec j)
      ((s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec j) (𝟙 X') := IsPullback.of_horiz_isIso hsq
  have h_loc_19347 := hiso.paste_horiz hc
  rw [Category.id_comp] at h_loc_19347
  exact h_loc_19347

private theorem eq_to_hom_commute {A B A' B' : Scheme.{u}} (f : A ⟶ B) (f' : A' ⟶ B')
    (hA : A = A') (hB : B = B') (h : f' = eqToHom hA.symm ≫ f ≫ eqToHom hB) :
    f ≫ eqToHom hB = eqToHom hA ≫ f' := by
  subst hA
  subst hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  exact h.symm

private theorem tower_stage_map_compatibility {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemeTowerOver X')
    (s : BlowupSequence_1 X) (n : SchemeTowerOver (s'.obj s'.length)) (hn : n.length = 0)
    (c : ReindexedSchemeTowerMap φ (s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers s) :
    ∀ (j : ℕ) (hj : j < s'.blowup_sequence_of_tower_with_centers.length),
      s'.blowup_sequence_of_tower_with_centers.transition_map j ≫ tower_map_of_zero_length_extension φ s' s n hn c j (le_of_lt hj) =
        tower_map_of_zero_length_extension φ s' s n hn c (j + 1) hj ≫
          s.exists_prime_le_of_derivative_det_not_mem (le_of_lt (reindex_lt_succ_1 φ s' s n hn c j hj)) := by
  intro j hj
  have hjl : j < s'.length := by rwa [SchemeTowerOver.scheme_tower_of_centers_length] at hj
  have hjc : j < (s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers.length := by
    rw [SchemeTowerOver.scheme_tower_of_centers_length, SchemeTowerOver.append_length, hn]
    omega
  have hlo_102 : s'.blowup_sequence_of_tower_with_centers.transition_map j ≫ eqToHom (extend_tower_of_le s' n j (le_of_lt hj)) =
      eqToHom (extend_tower_of_le s' n (j + 1) hj) ≫ (s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers.transition_map j := by
    refine eq_to_hom_commute (s'.blowup_sequence_of_tower_with_centers.transition_map j) ((s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers.transition_map j)
      (extend_tower_of_le s' n (j + 1) hj) (extend_tower_of_le s' n j (le_of_lt hj)) ?_
    rw [SchemeTowerOver.tower_of_centers_transition_map, SchemeTowerOver.tower_of_centers_transition_map]
    exact SchemeTowerOver.append_map_of_lt_1 s' n hjl
  have exists_square_parameter_configuration : (s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers.transition_map j ≫ c.map j (lintegral_weighted_measure_le s' n hn j (le_of_lt hj)) =
      c.map (j + 1) (lintegral_weighted_measure_le s' n hn (j + 1) hj) ≫
        s.exists_prime_le_of_derivative_det_not_mem (le_of_lt (reindex_lt_succ_1 φ s' s n hn c j hj)) := c.step j hjc
  show s'.blowup_sequence_of_tower_with_centers.transition_map j ≫
      eqToHom (extend_tower_of_le s' n j (le_of_lt hj)) ≫ c.map j (lintegral_weighted_measure_le s' n hn j (le_of_lt hj)) =
    (eqToHom (extend_tower_of_le s' n (j + 1) hj) ≫ c.map (j + 1) (lintegral_weighted_measure_le s' n hn (j + 1) hj)) ≫
      s.exists_prime_le_of_derivative_det_not_mem (le_of_lt (reindex_lt_succ_1 φ s' s n hn c j hj))
  rw [← Category.assoc, hlo_102, Category.assoc, exists_square_parameter_configuration, Category.assoc]

private theorem comap_eq_to_hom_cancel {A B : Scheme.{u}} (h : A = B) (h' : B = A)
    (I : A.IdealSheafData) : (I.comap (eqToHom h')).comap (eqToHom h) = I := by
  subst h
  simp

private theorem center_eq_comap_reindexed {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemeTowerOver X')
    (s : BlowupSequence_1 X) (n : SchemeTowerOver (s'.obj s'.length)) (hn : n.length = 0)
    (c : ReindexedSchemeTowerMap φ (s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers s) :
    ∀ (j : ℕ) (hj : j < s'.blowup_sequence_of_tower_with_centers.length),
      s'.blowup_sequence_of_tower_with_centers.center j = (s.center (c.idx j)).comap (tower_map_of_zero_length_extension φ s' s n hn c j (le_of_lt hj)) := by
  intro j hj
  have hjl : j < s'.length := by rwa [SchemeTowerOver.scheme_tower_of_centers_length] at hj
  have hj' : j < (s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers.length := by
    rw [SchemeTowerOver.scheme_tower_of_centers_length, SchemeTowerOver.append_length, hn]
    omega
  have hc : (s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers.center j =
      (s.center (c.idx j)).comap (c.map j (lintegral_weighted_measure_le s' n hn j (le_of_lt hj))) :=
    c.comap_eq_center j hj'
  show s'.blowup_sequence_of_tower_with_centers.center j =
      (s.center (c.idx j)).comap
        (eqToHom (extend_tower_of_le s' n j (le_of_lt hj)) ≫ c.map j (lintegral_weighted_measure_le s' n hn j (le_of_lt hj)))
  rw [Scheme.IdealSheafData.comap_comp, ← hc, SchemeTowerOver.tower_center_eq s' j,
    SchemeTowerOver.tower_center_eq (s'.append_reindexed_tower_maps n) j, SchemeTowerOver.append_tower_center_of_lt s' n hjl]
  exact (comap_eq_to_hom_cancel _ _ _).symm

private theorem reindexed_center_ne_top {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemeTowerOver X')
    (s : BlowupSequence_1 X) (n : SchemeTowerOver (s'.obj s'.length)) (hn : n.length = 0)
    (c : ReindexedSchemeTowerMap φ (s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers s) :
    ∀ j : ℕ, j < s'.blowup_sequence_of_tower_with_centers.length → s'.blowup_sequence_of_tower_with_centers.center j ≠ ⊤ := by
  intro j hj
  have hjl : j < s'.length := by rwa [SchemeTowerOver.scheme_tower_of_centers_length] at hj
  have hjc : j < (s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers.length := by
    rw [SchemeTowerOver.scheme_tower_of_centers_length, SchemeTowerOver.append_length, hn]
    omega
  have eva_108 := c.finite_type_scheme_reduction j hjc
  rw [SchemeTowerOver.tower_center_eq, SchemeTowerOver.append_tower_center_of_lt s' n hjl] at eva_108
  rw [SchemeTowerOver.tower_center_eq]
  intro htop
  rw [htop] at eva_108
  exact eva_108 (Scheme.IdealSheafData.comap_top _)

private theorem skipped_center_condition {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemeTowerOver X')
    (s : BlowupSequence_1 X) (n : SchemeTowerOver (s'.obj s'.length)) (hn : n.length = 0)
    (c : ReindexedSchemeTowerMap φ (s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers s) :
    ∀ i : ℕ, i < s.length → (∀ j : ℕ, j < s'.blowup_sequence_of_tower_with_centers.length → c.idx j ≠ i) →
      ∀ z : ↥(s.extend_by_product i), z ∈ (s.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ (s.structure_morphism_to_spec i).base z := by
  intro i hi h_loc_19713
  refine c.omitted i hi ?_
  intro j hj
  refine h_loc_19713 j ?_
  rw [SchemeTowerOver.scheme_tower_of_centers_length, SchemeTowerOver.append_length, hn] at hj
  rw [SchemeTowerOver.scheme_tower_of_centers_length]
  omega

noncomputable def reindexed_tower_map_of_append {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemeTowerOver X')
    (s : BlowupSequence_1 X) (n : SchemeTowerOver (s'.obj s'.length)) (hn : n.length = 0)
    (c : ReindexedSchemeTowerMap φ (s'.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers s) :
    ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s where
  idx := c.idx
  map := tower_map_of_zero_length_extension φ s' s n hn c
  scheme_eq := idx_length φ s' s n hn c
  scheme_bound := idx_lt_length_1 φ s' s n hn c
  scheme_dimension_bound := reindex_lt_succ_1 φ s' s n hn c
  isPullback := reindexed_structure_pullback φ s' s n hn c
  step := tower_stage_map_compatibility φ s' s n hn c
  comap_eq_center := center_eq_comap_reindexed φ s' s n hn c
  finite_type_scheme_reduction := reindexed_center_ne_top φ s' s n hn c
  omitted := skipped_center_condition φ s' s n hn c

end Tail

section Lifts

theorem pullback_snd_iso_of_comap_top {Y T T' : Scheme.{u}} {π : T' ⟶ T}
    {I : T.IdealSheafData} (hB : ideal_morphism_condition π I) (u : Y ⟶ T) (htop : I.comap u = ⊤) :
    IsIso (pullback.snd π u) := by
  have h_loc_9028 : ideal_sheaf_condition_3 (I.comap u) := by
    rw [htop]
    exact top_ideal_sheaf_condition Y
  obtain ⟨k, hk, -⟩ := hB.exists_unique_blowup_lift Y u h_loc_9028
  have hw : k ≫ π = 𝟙 Y ≫ u := by rw [hk, Category.id_comp]
  have h_loc_18657 : ideal_sheaf_condition_3 (I.comap (pullback.snd π u ≫ u)) := by
    have hc : I.comap (pullback.snd π u ≫ u) = (I.comap u).comap (pullback.snd π u) := by
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hc, htop]
    exact ideal_condition_comap_top _
  refine ⟨⟨pullback.lift k (𝟙 Y) hw, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      refine hB.lift_unique_1 h_loc_18657 ?_ pullback.condition
      rw [Category.assoc, hk]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  · rw [pullback.lift_snd]

theorem exists_pullback_lift_of_comap_top {Y T T' : Scheme.{u}} {π : T' ⟶ T}
    {I : T.IdealSheafData} (hB : ideal_morphism_condition π I) (u : Y ⟶ T) (htop : I.comap u = ⊤) :
    ∃ v : Y ⟶ T', IsPullback v (𝟙 Y) π u ∧ v ≫ π = u := by
  have hiso : IsIso (pullback.snd π u) := pullback_snd_iso_of_comap_top hB u htop
  refine ⟨inv (pullback.snd π u) ≫ pullback.fst π u, ?_, ?_⟩
  · refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso (pullback.snd π u)).symm ?_ ?_
    · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc, Category.id_comp]
    · simp
    · simp
  · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]

theorem exists_stage_pullback_lift {X Y : Scheme.{u}} (g : Y ⟶ X)
    (t : SchemeTowerOver X) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) (htop : (t.center i).comap u = ⊤) :
    ∃ v : Y ⟶ t.obj (i + 1), IsPullback v (𝟙 Y) (t.proj (i + 1)) g ∧ v ≫ t.map i = u := by
  obtain ⟨v, wed_100, hvc⟩ := exists_pullback_lift_of_comap_top (t.boundary_lt_eq i hi) u htop
  refine ⟨v, ?_, hvc⟩
  have h_loc_19347 := wed_100.paste_vert hu
  simp only [Category.comp_id] at h_loc_19347
  rw [SchemeTowerOver.proj_succ]
  exact h_loc_19347

theorem exists_stage_pullback_of_trivial_centers {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemeTowerOver X)
    (h : ∀ i : ℕ, i < t.length → ∀ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g →
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i ≤ t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g := by
  intro i
  induction i with
  | zero =>
      intro _
      exact ⟨g ≫ t.isoZero.inv, is_pullback_stage_zero g t⟩
  | succ i ih =>
      intro hi
      have hi' : i < t.length := by omega
      obtain ⟨u, hu⟩ := ih (le_of_lt hi')
      obtain ⟨v, wed_100, -⟩ :=
        exists_stage_pullback_lift g t i hi' u hu (h i hi' u hu)
      exact ⟨v, wed_100⟩

theorem pullback_centers_top_of_avoids_support {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : SchemeTowerOver X)
    (h_loc_24891 : ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z) :
    ∀ i : ℕ, i ≤ t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g := by
  intro i hi
  exact ⟨(stage_pullback_lift g t h_loc_24891 i hi).1, (stage_pullback_lift g t h_loc_24891 i hi).2⟩

theorem disjoint_center_images {X Y T : Scheme.{u}} (g : Y ⟶ X) (π : T ⟶ X)
    (I : T.IdealSheafData) (u : Y ⟶ T) (hu : IsPullback u (𝟙 Y) π g)
    (htop : I.comap u = ⊤) :
    ∀ z : ↥T, z ∈ I.support → ∀ y : ↥Y, g.base y ≠ π.base z := by
  intro z hz y hy
  obtain ⟨w, hw1, -⟩ := Scheme.Pullback.exists_preimage_pullback z y hy.symm
  have h5 : (hu.isoPullback.inv ≫ u).base w = (pullback.fst π g).base w :=
    congrArg (fun f : pullback π g ⟶ T => f.base w) hu.isoPullback_inv_fst
  have h4 : u.base (hu.isoPullback.inv.base w) = z :=
    ((scheme_comp_base_apply hu.isoPullback.inv u w).symm.trans h5).trans hw1
  have hmem : hu.isoPullback.inv.base w ∈ (I.comap u).support :=
    Scheme.IdealSheafData.mem_support_comap_of_mem_support.mpr (by rw [h4]; exact hz)
  have hsupp : (I.comap u).support = ⊥ :=
    (Scheme.IdealSheafData.support_eq_bot_iff _).mpr htop
  rw [hsupp] at hmem
  have h_loc_11548 : hu.isoPullback.inv.base w ∈ ((⊥ : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := hmem
  rw [TopologicalSpace.Closeds.coe_bot] at h_loc_11548
  simp at h_loc_11548

theorem tower_avoids_centers {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemeTowerOver X)
    (h : ∀ i : ℕ, i < t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g ∧
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z := by
  intro i hi
  obtain ⟨u, hu, htop⟩ := h i hi
  exact disjoint_center_images g (t.proj i) (t.center i) u hu htop

theorem avoids_support_of_pullback_centers_top {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemeTowerOver X)
    (h : ∀ i : ℕ, i < t.length → ∀ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g →
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z := by
  refine tower_avoids_centers g t ?_
  intro i hi
  obtain ⟨u, hu⟩ := exists_stage_pullback_of_trivial_centers g t h i (le_of_lt hi)
  exact ⟨u, hu, h i hi u hu⟩

end Lifts

section h_arg_6145

private theorem append_center_support_right {X : Scheme.{u}} (s : SchemeTowerOver X)
    (n : SchemeTowerOver (s.obj s.length)) :
    ∀ (i : ℕ) (z : ↥(n.obj i)), z ∈ (n.center i).support →
      ∃ z' : ↥((s.append_reindexed_tower_maps n).obj (s.length + i)),
        z' ∈ ((s.append_reindexed_tower_maps n).center (s.length + i)).support ∧
          ((s.append_reindexed_tower_maps n).proj (s.length + i)).base z' =
            (s.proj s.length).base ((n.proj i).base z) := by
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | h_loc_14757
  · intro z hz
    simp only [Nat.add_zero]
    have hh : (s.append_reindexed_tower_maps n).obj s.length = s.obj s.length :=
      SchemeTowerOver.append_tower_obj_of_le s n (le_refl s.length)
    refine ⟨(eqToHom hh.symm).base (n.isoZero.hom.base z), ?_, ?_⟩
    · rw [SchemeTowerOver.append_center_at_length]
      refine Scheme.IdealSheafData.mem_support_comap_of_mem_support.mpr ?_
      rw [eq_to_hom_base_trans, eq_to_hom_base_apply]
      refine Scheme.IdealSheafData.mem_support_comap_of_mem_support.mpr ?_
      rw [iso_inv_hom_base_apply]
      exact hz
    · rw [SchemeTowerOver.append_proj_of_le_length s n (le_refl s.length), scheme_comp_base_apply,
        eq_to_hom_base_trans, eq_to_hom_base_apply, SchemeTowerOver.proj_zero_1]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 1 := ⟨i - 1, by omega⟩
    intro z hz
    have hgt : s.length < s.length + (k + 1) := by omega
    have h1 : (s.append_reindexed_tower_maps n).obj (s.length + (k + 1)) =
        n.obj (s.length + (k + 1) - s.length) := SchemeTowerOver.append_tower_obj_of_gt s n hgt
    have hsub : s.length + (k + 1) - s.length = k + 1 := by omega
    have hobj : n.obj (k + 1) = (s.append_reindexed_tower_maps n).obj (s.length + (k + 1)) := by
      rw [h1, hsub]
    refine ⟨(eqToHom hobj).base z, ?_, ?_⟩
    · rw [SchemeTowerOver.append_center_of_length_lt s n hgt]
      refine Scheme.IdealSheafData.mem_support_comap_of_mem_support.mpr ?_
      rw [eq_to_hom_base_trans]
      exact center_support_transport n hsub.symm _ z hz
    · rw [SchemeTowerOver.append_proj_of_length_lt s n hgt, scheme_comp_base_apply, scheme_comp_base_apply,
        eq_to_hom_base_trans, projection_transport n hsub.symm]

private theorem append_center_support {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemeTowerOver X')
    (s : SchemeTowerOver X) (n : SchemeTowerOver (s.obj s.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (h_loc_19713 : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.append_reindexed_tower_maps n).obj i), z ∈ ((s.append_reindexed_tower_maps n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.append_reindexed_tower_maps n).proj i).base z) :
    circuit_assignment_condition c.terminal_tower_map n := by
  intro i hi z hz y h_loc_19086
  obtain ⟨z', hz', hp⟩ := append_center_support_right s n i z hz
  have hst : s.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec s.blowup_sequence_of_tower_with_centers.length = s.proj s.length :=
    SchemeTowerOver.structure_morphism_eq_proj s s.length
  have hw : c.terminal_tower_map ≫ s.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec s.blowup_sequence_of_tower_with_centers.length
      = s'.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec s'.blowup_sequence_of_tower_with_centers.length ≫ φ := c.terminal_square_is_pullback.w
  have h0 := congrArg (fun f : s'.blowup_sequence_of_tower_with_centers.extend_by_product s'.blowup_sequence_of_tower_with_centers.length ⟶ X => f.base y) hw
  have hA := scheme_comp_base_apply c.terminal_tower_map (s.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec s.blowup_sequence_of_tower_with_centers.length) y
  have hB := scheme_comp_base_apply (s'.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec s'.blowup_sequence_of_tower_with_centers.length) φ y
  have h1 : (s.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec s.blowup_sequence_of_tower_with_centers.length).base (c.terminal_tower_map.base y)
      = φ.base ((s'.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec s'.blowup_sequence_of_tower_with_centers.length).base y) :=
    hA.symm.trans (h0.trans hB)
  have h3 : (s.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec s.blowup_sequence_of_tower_with_centers.length).base (c.terminal_tower_map.base y)
      = (s.proj s.length).base (c.terminal_tower_map.base y) :=
    congrArg (fun f : s.obj s.length ⟶ X => f.base (c.terminal_tower_map.base y)) hst
  refine h_loc_19713 (s.length + i) (Nat.le_add_right _ _) (by omega) z' hz'
      ((s'.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec s'.blowup_sequence_of_tower_with_centers.length).base y) ?_
  exact (h1.symm.trans h3).trans
    ((congrArg (fun w : ↥(s.obj s.length) => (s.proj s.length).base w) h_loc_19086).trans hp.symm)

private theorem exists_terminal_pullback {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemeTowerOver X)
    (h_loc_24891 : circuit_assignment_condition g t) :
    ∃ u : Y ⟶ t.obj t.length, IsPullback u (𝟙 Y) (t.proj t.length) g :=
  exists_stage_pullback_of_trivial_centers g t
    (fun i hi u hu => comap_eq_top_of_avoids_support g (t.proj i) (t.center i) (h_loc_24891 i hi) u hu)
    t.length le_rfl

private noncomputable def lift_to_terminal_stage {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemeTowerOver X)
    (h_loc_24891 : circuit_assignment_condition g t) : Y ⟶ t.obj t.length :=
  (exists_terminal_pullback g t h_loc_24891).choose

private theorem terminal_lift_pullback {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemeTowerOver X)
    (h_loc_24891 : circuit_assignment_condition g t) :
    IsPullback (lift_to_terminal_stage g t h_loc_24891) (𝟙 Y) (t.proj t.length) g :=
  (exists_terminal_pullback g t h_loc_24891).choose_spec

private noncomputable def terminal_comparison_morphism {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemeTowerOver X)
    (h_loc_24891 : circuit_assignment_condition g t) (e : SchemeTowerOver Y) (he : e.length = 0)
    (j : ℕ) (hj : j ≤ e.blowup_sequence_of_tower_with_centers.length) : e.blowup_sequence_of_tower_with_centers.extend_by_product j ⟶ t.blowup_sequence_of_tower_with_centers.extend_by_product t.length :=
  eqToHom (empty_tower_stage_eq_zero e he j hj) ≫ e.isoZero.hom ≫ lift_to_terminal_stage g t h_loc_24891 ≫
    eqToHom (t.tower_of_centers_obj_1 t.length).symm

private theorem lift_structure_pullback {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemeTowerOver X)
    (h_loc_24891 : circuit_assignment_condition g t) (e : SchemeTowerOver Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j ≤ e.blowup_sequence_of_tower_with_centers.length),
      IsPullback (terminal_comparison_morphism g t h_loc_24891 e he j hj) (e.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec j)
        (t.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec t.length) g := by
  have hlen : e.blowup_sequence_of_tower_with_centers.length = 0 := e.scheme_tower_of_centers_length.trans he
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have hpb : IsPullback (lift_to_terminal_stage g t h_loc_24891) (𝟙 Y) (t.proj t.length) g :=
    terminal_lift_pullback g t h_loc_24891
  have hiso : IsPullback e.isoZero.hom e.isoZero.hom (𝟙 Y) (𝟙 Y) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  have hcomp := hiso.paste_horiz hpb
  simp only [Category.id_comp] at hcomp
  have is_unit_of_matrix_base_change : terminal_comparison_morphism g t h_loc_24891 e he 0 hj =
      e.isoZero.hom ≫ lift_to_terminal_stage g t h_loc_24891 := by
    show 𝟙 (e.obj 0) ≫ e.isoZero.hom ≫ lift_to_terminal_stage g t h_loc_24891 ≫ 𝟙 (t.obj t.length) =
      e.isoZero.hom ≫ lift_to_terminal_stage g t h_loc_24891
    simp
  have hs : e.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec 0 = e.isoZero.hom :=
    (e.structure_morphism_eq_proj 0).trans e.proj_zero_1
  have hf : t.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec t.length = t.proj t.length := t.structure_morphism_eq_proj t.length
  rw [is_unit_of_matrix_base_change, hs, hf]
  exact hcomp

private theorem lift_transition_commutes {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemeTowerOver X)
    (h_loc_24891 : circuit_assignment_condition g t) (e : SchemeTowerOver Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.blowup_sequence_of_tower_with_centers.length),
      e.blowup_sequence_of_tower_with_centers.transition_map j ≫ terminal_comparison_morphism g t h_loc_24891 e he j (le_of_lt hj) =
        terminal_comparison_morphism g t h_loc_24891 e he (j + 1) hj ≫
          t.blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem (le_of_lt (stage_bound_of_length_zero t e he j hj)) := by
  intro j hj
  have hlen : e.blowup_sequence_of_tower_with_centers.length = 0 := e.scheme_tower_of_centers_length.trans he
  exact absurd hj (by rw [hlen]; exact Nat.not_lt_zero j)

private theorem lift_center_comap {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemeTowerOver X)
    (h_loc_24891 : circuit_assignment_condition g t) (e : SchemeTowerOver Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.blowup_sequence_of_tower_with_centers.length),
      e.blowup_sequence_of_tower_with_centers.center j =
        (t.blowup_sequence_of_tower_with_centers.center t.length).comap (terminal_comparison_morphism g t h_loc_24891 e he j (le_of_lt hj)) := by
  have hlen : e.blowup_sequence_of_tower_with_centers.length = 0 := e.scheme_tower_of_centers_length.trans he
  intro j hj
  exact absurd hj (by omega)

private noncomputable def lift_reindexed_tower_map {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemeTowerOver X)
    (h_loc_24891 : circuit_assignment_condition g t) (e : SchemeTowerOver Y) (he : e.length = 0) :
    ReindexedSchemeTowerMap g e.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers where
  idx := fun _ => t.length
  map := terminal_comparison_morphism g t h_loc_24891 e he
  scheme_eq := length_eq_centers_length t
  scheme_bound := length_lt_of_extra_stage t e he
  scheme_dimension_bound := stage_bound_of_length_zero t e he
  isPullback := lift_structure_pullback g t h_loc_24891 e he
  step := lift_transition_commutes g t h_loc_24891 e he
  comap_eq_center := lift_center_comap g t h_loc_24891 e he
  finite_type_scheme_reduction := empty_tower_center_ne_top e he
  omitted := avoids_center_of_index_ne_length g t h_loc_24891 e he

theorem append_tail_point_condition {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemeTowerOver X')
    (s : SchemeTowerOver X) (n : SchemeTowerOver (s.obj s.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (h_loc_19713 : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.append_reindexed_tower_maps n).obj i), z ∈ ((s.append_reindexed_tower_maps n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.append_reindexed_tower_maps n).proj i).base z) :
    Nonempty (ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers (s.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers) := by
  have h_loc_24891 : circuit_assignment_condition c.terminal_tower_map n := append_center_support φ s' s n c h_loc_19713
  have hE : (trivial_scheme_tower (s'.obj s'.length)).length = 0 :=
    empty_tower_length_1 (s'.obj s'.length)
  have e₀ : ReindexedSchemeTowerMap c.terminal_tower_map (trivial_scheme_tower (s'.obj s'.length)).blowup_sequence_of_tower_with_centers n.blowup_sequence_of_tower_with_centers :=
    lift_reindexed_tower_map c.terminal_tower_map n h_loc_24891 (trivial_scheme_tower (s'.obj s'.length)) hE
  exact ⟨reindexed_tower_map_of_append φ s' (s.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers (trivial_scheme_tower (s'.obj s'.length)) hE
    (ReindexedSchemeTowerMap.append_reindexed_tower_maps s n s' (trivial_scheme_tower (s'.obj s'.length)) c e₀)⟩

noncomputable def append_tower_avoiding_centers {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemeTowerOver X')
    (s : SchemeTowerOver X) (n : SchemeTowerOver (s.obj s.length))
    (c : ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers)
    (h_loc_19713 : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.append_reindexed_tower_maps n).obj i), z ∈ ((s.append_reindexed_tower_maps n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.append_reindexed_tower_maps n).proj i).base z) :
    ReindexedSchemeTowerMap φ s'.blowup_sequence_of_tower_with_centers (s.append_reindexed_tower_maps n).blowup_sequence_of_tower_with_centers :=
  (append_tail_point_condition φ s' s n c h_loc_19713).some

end h_arg_6145

end ReindexedSchemeTowerMap

end SchemeGeometry_7

end
