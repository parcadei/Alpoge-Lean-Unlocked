import Mathlib
import R.LiftUnique_M92452
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.TransitionIsBlowup_M98547
import R.IdealMapEqKernel_M80447
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

structure BlowupSequenceEmbedding {S X : Scheme.{u}} (j : S ⟶ X) (series_evaluation_algebra : BlowupSequence_1 S) (B : BlowupSequence_1 X) where
  boundary_length_eq : series_evaluation_algebra.length = B.length
  σ : ∀ i : ℕ, i ≤ B.length → (series_evaluation_algebra.extend_by_product i ⟶ B.extend_by_product i)
  is_closed_immersion : ∀ (i : ℕ) (hi : i ≤ B.length), IsClosedImmersion (σ i hi)
  zero : σ 0 (Nat.zero_le B.length) ≫ B.isoZero.hom = series_evaluation_algebra.isoZero.hom ≫ j
  square : ∀ (i : ℕ) (hi : i < B.length),
    σ (i + 1) hi ≫ B.transition_map i = series_evaluation_algebra.transition_map i ≫ σ i hi.le
  center : ∀ (i : ℕ) (hi : i < B.length),
    B.center i = ideal_sheaf_image_1 (σ i hi.le) (series_evaluation_algebra.center i)

private theorem kernel_comp_eq_ideal_image {W A B : Scheme.{u}} (g : W ⟶ A) (w : A ⟶ B) :
    (g ≫ w).ker = ideal_sheaf_image_1 w g.ker :=
  Scheme.Hom.ker_comp g w

private theorem ideal_sheaf_image_comap {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (J : A.IdealSheafData) :
    (ideal_sheaf_image_1 f J).comap f = J := by
  rw [show ideal_sheaf_image_1 f J = J.map f from ideal_map_eq_image ..]
  exact map_comap_closed_immersion f J

private theorem exists_iso_product_step {X : Scheme.{u}} (B B' : BlowupSequence_1 X) (i : ℕ)
    (hi : i < B.length) (hi' : i < B'.length) (f : B.extend_by_product i ≅ B'.extend_by_product i)
    (hf : (B'.center i).comap f.hom = B.center i) :
    ∃ g : B.extend_by_product (i + 1) ≅ B'.extend_by_product (i + 1),
      g.hom ≫ B'.transition_map i = B.transition_map i ≫ f.hom := by
  have hB := B.transition_is_blowup i hi
  have hB' := B'.transition_is_blowup i hi'
  have coordinate_transform : ideal_sheaf_condition_3 ((B.center i).comap (B.transition_map i)) := hB.1
  have h_loc_4777 : ideal_sheaf_condition_3 ((B'.center i).comap (B'.transition_map i)) := hB'.1
  have hinv : (B.center i).comap f.inv = B'.center i := by
    rw [← hf, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  have c1 : ideal_sheaf_condition_3 ((B'.center i).comap (B.transition_map i ≫ f.hom)) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hf]
    exact coordinate_transform
  have c2 : ideal_sheaf_condition_3 ((B.center i).comap (B'.transition_map i ≫ f.inv)) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hinv]
    exact h_loc_4777
  obtain ⟨a, ha⟩ := (hB'.2 _ (B.transition_map i ≫ f.hom) c1).exists
  obtain ⟨b, hb⟩ := (hB.2 _ (B'.transition_map i ≫ f.inv) c2).exists
  have hab : a ≫ b = 𝟙 _ := by
    refine (hB.2 _ (B.transition_map i) coordinate_transform).unique ?_ ?_
    · rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    · rw [Category.id_comp]
  have hba : b ≫ a = 𝟙 _ := by
    refine (hB'.2 _ (B'.transition_map i) h_loc_4777).unique ?_ ?_
    · rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    · rw [Category.id_comp]
  exact ⟨⟨a, b, hab, hba⟩, ha⟩

private theorem blowup_embedding_stage_iso {S X : Scheme.{u}} {j : S ⟶ X}
    {series_evaluation_algebra : BlowupSequence_1 S} {B B' : BlowupSequence_1 X}
    (d : BlowupSequenceEmbedding j series_evaluation_algebra B) (d' : BlowupSequenceEmbedding j series_evaluation_algebra B')
    (i : ℕ) (hi : i < B.length) (hi' : i < B'.length)
    (f : B.extend_by_product i ≅ B'.extend_by_product i) (hf : d.σ i hi.le ≫ f.hom = d'.σ i hi'.le) :
    (B'.center i).comap f.hom = B.center i := by
  rw [d'.center i hi', ← hf, ideal_image_comp_1, ideal_sheaf_image_comap, d.center i hi]

namespace BlowupSequenceEmbedding

theorem nonempty_blowup_comparison {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {series_evaluation_algebra : BlowupSequence_1 S} {B : BlowupSequence_1 X} (h : blowup_sequences_compatible j series_evaluation_algebra B) :
    Nonempty (BlowupSequenceEmbedding j series_evaluation_algebra B) := by
  obtain ⟨hlen, σ, hci, h0, exists_square_parameter_configuration, h_loc_24000, exists_det_difference_representation⟩ := h
  refine ⟨⟨hlen, fun i hi => σ i (by omega), fun i hi => hci i _, ?_, ?_, ?_⟩⟩
  · exact h0
  · intro i hi
    exact exists_square_parameter_configuration i (by omega)
  · intro i hi
    exact h_loc_24000 i (by omega)

theorem compatible_length_eq {S X : Scheme.{u}} {j : S ⟶ X}
    {series_evaluation_algebra : BlowupSequence_1 S} {B B' : BlowupSequence_1 X}
    (d : BlowupSequenceEmbedding j series_evaluation_algebra B) (d' : BlowupSequenceEmbedding j series_evaluation_algebra B') :
    B.length = B'.length :=
  d.boundary_length_eq ▸ d'.boundary_length_eq

theorem option_equiv_marked_label {S X : Scheme.{u}} {j : S ⟶ X} [IsClosedImmersion j]
    {series_evaluation_algebra : BlowupSequence_1 S} {B B' : BlowupSequence_1 X}
    (d : BlowupSequenceEmbedding j series_evaluation_algebra B) (d' : BlowupSequenceEmbedding j series_evaluation_algebra B') :
    B.isomorphic_blowup_sequences B' := by
  have h_le_2234 : B.length = B'.length := compatible_length_eq d d'
  have special_linear : series_evaluation_algebra.length = B.length := d.boundary_length_eq
  have key : ∀ n : ℕ, n ≤ B.length →
      ∃ e : ∀ i : ℕ, i ≤ n → (B.extend_by_product i ≅ B'.extend_by_product i),
        (∀ (i : ℕ) (hi : i ≤ n) (h1 : i ≤ B.length) (h2 : i ≤ B'.length),
            d.σ i h1 ≫ (e i hi).hom = d'.σ i h2) ∧
        ((e 0 (Nat.zero_le n)).hom ≫ B'.isoZero.hom = B.isoZero.hom) ∧
        (∀ (i : ℕ) (hi : i + 1 ≤ n),
            (e (i + 1) hi).hom ≫ B'.transition_map i
              = B.transition_map i ≫ (e i (Nat.le_of_succ_le hi)).hom) := by
    intro n
    induction n with
    | zero =>
        intro _
        refine ⟨fun i hi => eqToIso (congrArg B.extend_by_product (Nat.le_zero.mp hi)) ≪≫
          (B.isoZero ≪≫ B'.isoZero.symm) ≪≫
          eqToIso (congrArg B'.extend_by_product (Nat.le_zero.mp hi).symm), ?_, ?_, ?_⟩
        · intro i hi h1 h2
          obtain rfl : i = 0 := Nat.le_zero.mp hi
          have hz : d.σ 0 h1 ≫ B.isoZero.hom = d'.σ 0 h2 ≫ B'.isoZero.hom :=
            d.zero.trans d'.zero.symm
          have hgoal : d.σ 0 h1 ≫ B.isoZero.hom ≫ B'.isoZero.inv = d'.σ 0 h2 := by
            rw [← Category.assoc, hz, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          simpa using hgoal
        · simp
        · intro i hi
          exact absurd hi (Nat.not_succ_le_zero i)
    | succ n ih =>
        intro hn1
        obtain ⟨e, hσ, h0, hsq⟩ := ih (by omega)
        have hnB : n < B.length := by omega
        have h_lt_152 : n < B'.length := by omega
        have hnS : n < series_evaluation_algebra.length := by omega
        have center_eq_comap_1 : (B'.center n).comap (e n le_rfl).hom = B.center n :=
          blowup_embedding_stage_iso d d' n hnB h_lt_152 (e n le_rfl)
            (hσ n le_rfl hnB.le h_lt_152.le)
        obtain ⟨g, hg⟩ := exists_iso_product_step B B' n hnB h_lt_152 (e n le_rfl) center_eq_comap_1
        refine ⟨fun i hi => if combine_arithmetic_bounds : i ≤ n then e i combine_arithmetic_bounds else
            eqToIso (congrArg B.extend_by_product (by omega : i = n + 1)) ≪≫ g ≪≫
              eqToIso (congrArg B'.extend_by_product (by omega : n + 1 = i)), ?_, ?_, ?_⟩
        · intro i hi h1 h2
          by_cases combine_arithmetic_bounds : i ≤ n
          · simp only [dif_pos combine_arithmetic_bounds]
            exact hσ i combine_arithmetic_bounds h1 h2
          · have h_loc_7060 : i = n + 1 := by omega
            subst h_loc_7060
            simp only [dif_neg combine_arithmetic_bounds, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
              Category.id_comp, Category.comp_id]
            have h_loc_5833 : (B'.center n).comap (d'.σ n h_lt_152.le) = series_evaluation_algebra.center n := by
              have := d'.is_closed_immersion            n h_lt_152.le
              rw [d'.center n h_lt_152, show ideal_sheaf_image_1 (d'.σ n h_lt_152.le) (series_evaluation_algebra.center n)
                  = (series_evaluation_algebra.center n).map (d'.σ n h_lt_152.le) from ideal_map_eq_image ..,
                map_comap_closed_immersion]
            have h_loc_21380 : ideal_sheaf_condition_3
                ((B'.center n).comap (series_evaluation_algebra.transition_map n ≫ d'.σ n h_lt_152.le)) := by
              rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, h_loc_5833]
              exact (series_evaluation_algebra.transition_is_blowup        n hnS).1
            have exists_square_parameter_configuration : (d.σ (n + 1) hnB ≫ g.hom) ≫ B'.transition_map n
                = series_evaluation_algebra.transition_map n ≫ d'.σ  n h_lt_152.le := by
              rw [Category.assoc, hg, ←     Category.assoc, d.square n hnB, Category.assoc,
                hσ n le_rfl hnB.le h_lt_152.le]
            exact ((B'.transition_is_blowup              n h_lt_152).2 _
              (series_evaluation_algebra.transition_map n ≫ d'.σ n h_lt_152.le) h_loc_21380).unique exists_square_parameter_configuration (d'.square n h_lt_152)
        · have h_loc_20426 : (0 : ℕ) ≤ n := Nat.zero_le n
          simp only [dif_pos h_loc_20426]
          exact h0
        · intro i hi
          by_cases combine_arithmetic_bounds : i + 1 ≤ n
          · have h_le_115 : i ≤ n := Nat.le_of_succ_le combine_arithmetic_bounds
            simp only [dif_pos combine_arithmetic_bounds, dif_pos h_le_115]
            exact hsq i combine_arithmetic_bounds
          · have h_loc_18938 : i = n := by omega
            have h_le_8743 : i ≤ n := le_of_eq h_loc_18938
            subst h_loc_18938
            simp only [dif_neg combine_arithmetic_bounds, dif_pos h_le_8743, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
              Category.id_comp, Category.comp_id]
            exact hg
  obtain ⟨e, hσ, h0, hsq⟩ := key B.length le_rfl
  refine ⟨h_le_2234, e, h0, ?_, ?_⟩
  · intro i hi
    exact hsq i hi
  · intro i hi
    exact blowup_embedding_stage_iso d d' i hi (by omega) (e i hi.le)
      (hσ i hi.le hi.le (by omega))

end BlowupSequenceEmbedding

theorem blowup_sequences_compatible.blowup_sequence_compatible_of_restriction {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {series_evaluation_algebra : BlowupSequence_1 S} {B B' : BlowupSequence_1 X}
    (h : blowup_sequences_compatible j series_evaluation_algebra B) (h' : blowup_sequences_compatible j series_evaluation_algebra B') :
    B.isomorphic_blowup_sequences B' := by
  obtain ⟨d⟩ := BlowupSequenceEmbedding.nonempty_blowup_comparison j h
  obtain ⟨d'⟩ := BlowupSequenceEmbedding.nonempty_blowup_comparison j h'
  exact d.option_equiv_marked_label d'

end SchemeGeometry_7
