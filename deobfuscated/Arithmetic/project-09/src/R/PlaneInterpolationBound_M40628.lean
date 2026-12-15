import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.TransitionIsBlowup_M98547
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.FiniteBlowupSequenceOfRelation_M95276
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

private theorem transition_refl_2 {X : Scheme.{u}} (u : BlowupSequence_1 X) {a : ℕ}
    (h : a ≤ a) : u.exists_prime_le_of_derivative_det_not_mem h = 𝟙 (u.extend_by_product a) := by
  have h0 : (CategoryTheory.homOfLE h).op = 𝟙 (Opposite.op a) := rfl
  rw [u.descend_eq_tower_map, h0, CategoryTheory.Functor.map_id]

theorem BlowupSequence_1.tower_iso_transition_compatibility {X : Scheme.{u}} (s t : BlowupSequence_1 X) (L : ℕ)
    (e : ∀ i : ℕ, i ≤ L → (s.extend_by_product i ≅ t.extend_by_product i))
    (exists_square_parameter_configuration : ∀ i : ℕ, ∀ hi : i < L,
      (e (i + 1) hi).hom ≫ t.transition_map i = s.transition_map i ≫ (e i hi.le).hom) :
    ∀ a b : ℕ, ∀ hab : a ≤ b, ∀ hb : b ≤ L,
      (e b hb).hom ≫ t.exists_prime_le_of_derivative_det_not_mem hab = s.exists_prime_le_of_derivative_det_not_mem hab ≫ (e a (hab.trans hb)).hom := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base =>
      intro hb
      have ht : t.exists_prime_le_of_derivative_det_not_mem (le_refl a) = 𝟙 (t.extend_by_product a) := transition_refl_2 t (le_refl a)
      have hs : s.exists_prime_le_of_derivative_det_not_mem (le_refl a) = 𝟙 (s.extend_by_product a) := transition_refl_2 s (le_refl a)
      rw [ht, hs, Category.comp_id, Category.id_comp]
  | succ n hn ih =>
      intro hb
      have hn' : n ≤ L := Nat.le_of_succ_le hb
      have h1 : n ≤ n + 1 := Nat.le_succ n
      rw [← t.transition_comp_1 hn h1, ← s.transition_comp_1 hn h1, ← t.transition_map_eq_descend n,
        ← s.transition_map_eq_descend n, ← Category.assoc, exists_square_parameter_configuration n hb, Category.assoc, ih hn']
      simp

theorem BlowupSequence_1.extended_sequence_iso_compatibility {X : Scheme.{u}} (s t : BlowupSequence_1 X) (L : ℕ)
    (e : ∀ i : ℕ, i ≤ L → (s.extend_by_product i ≅ t.extend_by_product i))
    (exists_square_parameter_configuration : ∀ i : ℕ, ∀ hi : i < L,
      (e (i + 1) hi).hom ≫ t.transition_map i = s.transition_map i ≫ (e i hi.le).hom)
    (house_zero_2 : (e 0 (Nat.zero_le _)).hom ≫ t.isoZero.hom = s.isoZero.hom) :
    ∀ b : ℕ, ∀ hb : b ≤ L, (e b hb).hom ≫ t.structure_morphism_to_spec b = s.structure_morphism_to_spec b := by
  intro b hb
  have hd := SchemeGeometry_7.BlowupSequence_1.tower_iso_transition_compatibility s t L e exists_square_parameter_configuration 0 b (Nat.zero_le b) hb
  have h0 : (e 0 ((Nat.zero_le b).trans hb)).hom ≫ t.isoZero.hom = s.isoZero.hom := house_zero_2
  rw [SchemeGeometry_7.BlowupSequence_1.structure_morphism_eq_descend, SchemeGeometry_7.BlowupSequence_1.structure_morphism_eq_descend, ← Category.assoc,
    hd, Category.assoc, h0]

theorem tower_pullback_induction {X' X : Scheme.{u}}
    (t : BlowupSequence_1 X') (s : BlowupSequence_1 X) (L : ℕ)
    (σ : ∀ i : ℕ, i ≤ L → (t.extend_by_product i ⟶ s.extend_by_product i))
    (exists_square_parameter_configuration : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (σ (i + 1) hi) (t.transition_map i) (s.transition_map i) (σ i hi.le)) :
    ∀ a b : ℕ, ∀ hab : a ≤ b, ∀ hb : b ≤ L,
      IsPullback (σ b hb) (t.exists_prime_le_of_derivative_det_not_mem hab) (s.exists_prime_le_of_derivative_det_not_mem hab) (σ a (hab.trans hb)) := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base =>
      intro hb
      rw [transition_refl_2, transition_refl_2]
      exact (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  | succ b hab ih =>
      intro hb
      have hlt : b < L := hb
      have key := (exists_square_parameter_configuration b hlt).paste_vert (ih hlt.le)
      have e₁ : t.transition_map b ≫ t.exists_prime_le_of_derivative_det_not_mem hab = t.exists_prime_le_of_derivative_det_not_mem (hab.trans (Nat.le_succ b)) := by
        rw [BlowupSequence_1.transition_map_eq_descend, BlowupSequence_1.transition_comp_1]
      have e₂ : s.transition_map b ≫ s.exists_prime_le_of_derivative_det_not_mem hab = s.exists_prime_le_of_derivative_det_not_mem (hab.trans (Nat.le_succ b)) := by
        rw [BlowupSequence_1.transition_map_eq_descend, BlowupSequence_1.transition_comp_1]
      rw [e₁, e₂] at key
      exact key

theorem tower_map_compatibility {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : BlowupSequence_1 X') (s : BlowupSequence_1 X) (L : ℕ)
    (σ : ∀ i : ℕ, i ≤ L → (t.extend_by_product i ⟶ s.extend_by_product i))
    (house_zero_2 : σ 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g)
    (exists_square_parameter_configuration : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (σ (i + 1) hi) (t.transition_map i) (s.transition_map i) (σ i hi.le)) :
    ∀ b : ℕ, ∀ hb : b ≤ L,
      IsPullback (σ b hb) (t.structure_morphism_to_spec b) (s.structure_morphism_to_spec b) g := by
  intro b hb
  have hA := tower_pullback_induction t s L σ exists_square_parameter_configuration 0 b (Nat.zero_le b) hb
  have hsq : CommSq t.isoZero.hom (σ 0 ((Nat.zero_le b).trans hb)) g s.isoZero.hom :=
    ⟨house_zero_2.symm⟩
  have hB : IsPullback (σ 0 ((Nat.zero_le b).trans hb)) t.isoZero.hom s.isoZero.hom g :=
    (IsPullback.of_horiz_isIso hsq).flip
  rw [t.structure_morphism_eq_descend b, s.structure_morphism_eq_descend b]
  exact hA.paste_vert hB

theorem tower_comparison_over_base {X' X : Scheme.{u}} (g : X' ⟶ X)
    [AlgebraicGeometry.Surjective g]
    (t : BlowupSequence_1 X') (s : BlowupSequence_1 X) (L : ℕ)
    (σ : ∀ i : ℕ, i ≤ L → (t.extend_by_product i ⟶ s.extend_by_product i))
    (house_zero_2 : σ 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g)
    (exists_square_parameter_configuration : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (σ (i + 1) hi) (t.transition_map i) (s.transition_map i) (σ i hi.le)) :
    ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Surjective (σ i hi) := by
  intro i hi
  have hsq : IsPullback (σ i hi) (t.structure_morphism_to_spec i) (s.structure_morphism_to_spec i) g :=
    tower_map_compatibility g t s L σ house_zero_2 exists_square_parameter_configuration i hi
  have hg : AlgebraicGeometry.Surjective g := inferInstance
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective) hsq.flip hg

namespace scheme_data_compatible

theorem comp {X'' X' X : Scheme.{u}} {ψ : X'' ⟶ X'} {φ : X' ⟶ X}
    {u : BlowupSequence_1 X''} {t : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (hu : scheme_data_compatible ψ u t) (ht : scheme_data_compatible φ t s) :
    scheme_data_compatible (ψ ≫ φ) u s := by
  obtain ⟨level_ne_one, σ, coordinate_height_bound_one, hp1, hc1⟩ := hu
  obtain ⟨exc_100, τ, hz2, hp2, nor_101⟩ := ht
  have hle : ∀ i : ℕ, i ≤ u.length → i ≤ t.length := fun i hi => by omega
  have hlt : ∀ i : ℕ, i < u.length → i < t.length := fun i hi => by omega
  refine ⟨level_ne_one.trans exc_100, fun i hi => σ i hi ≫ τ i (hle i hi), ?_, ?_, ?_⟩
  · rw [Category.assoc, hz2, ← Category.assoc, coordinate_height_bound_one, Category.assoc]
  · intro i hi
    exact (hp1 i hi).paste_horiz (hp2 i (hlt i hi))
  · intro i hi
    rw [hc1 i hi, nor_101 i (hlt i hi)]
    simp [Scheme.IdealSheafData.comap_comp]

theorem scheme_data_compatible_of_equivalent {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (h : scheme_data_compatible g t s) (he : t.isomorphic_blowup_sequences t') :
    scheme_data_compatible g t' s := by
  have hlen : t.length = s.length := h.1
  obtain ⟨σ, house_zero_2, hpb, center_eq_comap_1⟩ := h.2
  have hlen' : t.length = t'.length := he.1
  obtain ⟨e, h_arg_6602, h_arg_1716, h_arg_10612⟩ := he.2
  have hconv : ∀ i : ℕ, i ≤ t'.length → i ≤ t.length := fun i hi => by omega
  refine ⟨hlen'.symm.trans hlen,
    fun i hi => (e i (hconv i hi)).inv ≫ σ i (hconv i hi), ?_, ?_, ?_⟩
  · have key : ((e 0 (hconv 0 (Nat.zero_le t'.length))).inv ≫
        σ 0 (hconv 0 (Nat.zero_le t'.length))) ≫ s.isoZero.hom = t'.isoZero.hom ≫ g := by
      rw [Category.assoc, house_zero_2, Iso.inv_comp_eq, ← Category.assoc, h_arg_6602]
    exact key
  · intro i hi
    have hi' : i < t.length := by omega
    have hsq : CommSq (e (i + 1) hi').inv (t'.transition_map i) (t.transition_map i) (e i hi'.le).inv := by
      refine ⟨?_⟩
      rw [Iso.inv_comp_eq, ← Category.assoc, h_arg_1716 i hi', Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    exact (IsPullback.of_horiz_isIso hsq).paste_horiz (hpb i hi')
  · intro i hi
    have hi' : i < t.length := by omega
    have key : t'.center i = (s.center i).comap ((e i hi'.le).inv ≫ σ i hi'.le) := by
      rw [Scheme.IdealSheafData.comap_comp, ← center_eq_comap_1 i hi', ← h_arg_10612 i hi',
        ← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
    exact key

theorem scheme_data_of_compatible_sequence {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : BlowupSequence_1 X'} {s s' : BlowupSequence_1 X}
    (h : scheme_data_compatible g t s) (he : s.isomorphic_blowup_sequences s') :
    scheme_data_compatible g t s' := by
  obtain ⟨level_ne_one, σ, coordinate_height_bound_one, hp1, hc1⟩ := h
  obtain ⟨exc_100, e, hz2, hp2, nor_101⟩ := he
  have hle : ∀ i : ℕ, i ≤ t.length → i ≤ s.length := fun i hi => by omega
  have hlt : ∀ i : ℕ, i < t.length → i < s.length := fun i hi => by omega
  refine ⟨level_ne_one.trans exc_100, fun i hi => σ i hi ≫ (e i (hle i hi)).hom, ?_, ?_, ?_⟩
  · rw [Category.assoc, hz2]
    exact coordinate_height_bound_one
  · intro i hi
    refine (hp1 i hi).paste_horiz ?_
    exact IsPullback.of_horiz_isIso ⟨hp2 i (hlt i hi)⟩
  · intro i hi
    have h2 := nor_101 i (hlt i hi)
    rw [hc1 i hi, ← h2]
    simp [Scheme.IdealSheafData.comap_comp]

private theorem structure_morphism_zero_1 {X : Scheme.{u}} (s : BlowupSequence_1 X) :
    s.structure_morphism_to_spec 0 = s.isoZero.hom := by
  rw [BlowupSequence_1.structure_morphism_eq_descend, transition_refl_2 s (le_refl 0), Category.id_comp]

private theorem transition_comp_structure_morphism_1 {X : Scheme.{u}} (s : BlowupSequence_1 X) (i : ℕ) :
    s.transition_map i ≫ s.structure_morphism_to_spec i = s.structure_morphism_to_spec (i + 1) := by
  rw [BlowupSequence_1.transition_map_eq_descend, BlowupSequence_1.transition_comp_structure_morphism]

theorem plane_interpolation_bound {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (h : scheme_data_compatible g t s) (h' : scheme_data_compatible g t' s) :
    t.isomorphic_blowup_sequences t' := by
  obtain ⟨hl, σ, hz, hp, hc⟩ := h
  obtain ⟨hl', τ, hz', hp', hc'⟩ := h'
  have hlen : t.length ≤ t'.length := le_of_eq (hl.trans hl'.symm)
  have hA : ∀ i : ℕ, ∀ hi : i ≤ t.length,
      IsPullback (σ i hi) (t.structure_morphism_to_spec i) (s.structure_morphism_to_spec i) g :=
    tower_map_compatibility g t s t.length σ hz hp
  have hB : ∀ i : ℕ, ∀ hi : i ≤ t'.length,
      IsPullback (τ i hi) (t'.structure_morphism_to_spec i) (s.structure_morphism_to_spec i) g :=
    tower_map_compatibility g t' s t'.length τ hz' hp'
  have key : ∀ i : ℕ, ∀ hi : i ≤ t.length, ∃ e : t.extend_by_product i ≅ t'.extend_by_product i,
      e.hom ≫ τ i (hi.trans hlen) = σ i hi ∧ e.hom ≫ t'.structure_morphism_to_spec i = t.structure_morphism_to_spec i :=
    fun i hi =>
      ⟨(hA i hi).isoIsPullback _ _ (hB i (hi.trans hlen)),
        (hA i hi).isoIsPullback_hom_fst _ _ (hB i (hi.trans hlen)),
        (hA i hi).isoIsPullback_hom_snd _ _ (hB i (hi.trans hlen))⟩
  choose e he1 intertwine_transformed_operator using key
  refine ⟨hl.trans hl'.symm, e, ?_, ?_, ?_⟩
  · have h0 := intertwine_transformed_operator 0 (Nat.zero_le t.length)
    rwa [structure_morphism_zero_1 t', structure_morphism_zero_1 t] at h0
  · intro i hi
    have norm_inv_two_mul_i_le_one : i < t'.length := lt_of_lt_of_le hi hlen
    refine (hB i (hi.le.trans hlen)).hom_ext ?_ ?_
    · have tez_100 : τ (i + 1) norm_inv_two_mul_i_le_one ≫ s.transition_map i = t'.transition_map i ≫ τ i norm_inv_two_mul_i_le_one.le :=
        (hp' i norm_inv_two_mul_i_le_one).w
      have twm_100 : σ (i + 1) hi ≫ s.transition_map i = t.transition_map i ≫ σ i hi.le := (hp i hi).w
      rw [Category.assoc, Category.assoc, ← tez_100, he1 i hi.le, ← Category.assoc,
        he1 (i + 1) hi]
      exact twm_100
    · rw [Category.assoc, Category.assoc, transition_comp_structure_morphism_1 t' i,
        intertwine_transformed_operator (i + 1) hi, intertwine_transformed_operator i hi.le, transition_comp_structure_morphism_1 t i]
  · intro i hi
    have norm_inv_two_mul_i_le_one : i < t'.length := lt_of_lt_of_le hi hlen
    rw [hc' i norm_inv_two_mul_i_le_one, hc i hi, ← he1 i hi.le]
    simp [Scheme.IdealSheafData.comap_comp]

theorem center_eq_top_of_compatible {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (h : scheme_data_compatible g t s) (i : ℕ) (hi : i < s.length)
    (hs : s.center i = ⊤) : t.center i = ⊤ := by
  obtain ⟨hlen, σ, -, -, center_eq_comap_1⟩ := h
  have hi' : i < t.length := by omega
  rw [center_eq_comap_1 i hi', hs, Scheme.IdealSheafData.comap_top]

theorem center_ne_top_of_compatible {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (h : scheme_data_compatible g t s)
    (ht : ∀ i : ℕ, i < t.length → t.center i ≠ ⊤) :
    ∀ i : ℕ, i < s.length → s.center i ≠ ⊤ := by
  obtain ⟨hlen, _, _, _, center_eq_comap_1⟩ := h
  intro i hi htop
  have hi' : i < t.length := by omega
  refine ht i hi' ?_
  rw [center_eq_comap_1 i hi', htop]
  simp

private theorem eq_top_of_surjective_comap {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    [AlgebraicGeometry.Surjective f] (I : Z.IdealSheafData)
    (h : I.comap f = ⊤) : I = ⊤ := by
  refine (Scheme.IdealSheafData.support_eq_bot_iff I).mp ?_
  have hsup := Scheme.IdealSheafData.support_comap I f
  rw [h, Scheme.IdealSheafData.support_top] at hsup
  refine TopologicalSpace.Closeds.coe_eq_empty.mp (Set.eq_empty_of_forall_notMem ?_)
  intro z hz
  obtain ⟨y, hy⟩ := f.surjective z
  rw [← hy] at hz
  have h2 : y ∈ (⊥ : TopologicalSpace.Closeds ↥Y) := by
    rw [hsup]
    exact hz
  exact h2

theorem center_eq_top_iff_1 {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Surjective g]
    {t : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (h : scheme_data_compatible g t s) (i : ℕ) (hi : i < s.length) :
    t.center i = ⊤ ↔ s.center i = ⊤ := by
  refine ⟨?_, fun hs => center_eq_top_of_compatible h i hi hs⟩
  intro ht
  obtain ⟨hlen, σ, house_zero_2, hpb, center_eq_comap_1⟩ := h
  have hi' : i < t.length := by omega
  have hsurj : AlgebraicGeometry.Surjective (σ i hi'.le) :=
    tower_comparison_over_base g t s t.length σ house_zero_2 hpb i hi'.le
  have hc := center_eq_comap_1 i hi'
  rw [ht] at hc
  exact eq_top_of_surjective_comap (σ i hi'.le) (s.center i) hc.symm

end scheme_data_compatible

end SchemeGeometry_7
