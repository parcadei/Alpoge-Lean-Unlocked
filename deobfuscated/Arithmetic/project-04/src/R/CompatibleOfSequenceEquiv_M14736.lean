import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.IdealSheafPullbackEqComap_M66304
import R.IdealMapEqKernel_M80447
import R.FiniteBlowupSequenceOfRelation_M38357
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace blowup_sequences_compatible

private theorem ker_comp_eq_ker_subscheme_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Scheme.Hom.ker (f ≫ g) = Scheme.Hom.ker ((Scheme.Hom.ker f).subschemeι ≫ g) :=
  (kernel_comp_eq_ideal_image f g).trans (ideal_sheaf_image_eq_kernel g f.ker)

theorem comp {Y H X : Scheme.{u}} (σ : Y ⟶ H) [IsClosedImmersion σ]
    (ρ : H ⟶ X) [IsClosedImmersion ρ]
    {s : BlowupSequence_1 Y} {t : BlowupSequence_1 H} {u : BlowupSequence_1 X}
    (h_loc_18819 : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.extend_by_product i))
    (h_le_634 : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsNoetherian (u.extend_by_product i))
    (hst : blowup_sequences_compatible σ s t) (htu : blowup_sequences_compatible ρ t u) :
    blowup_sequences_compatible (σ ≫ ρ) s u := by
  obtain ⟨level_ne_one, a, h_arg_11544, ha0, hasq, hac, hak⟩ := hst
  obtain ⟨exc_100, b, h_arg_12105, analytic_polynomial_condition_of_special_linear, h_loc_16469, hbc, h_loc_1268⟩ := htu
  refine ⟨level_ne_one.trans exc_100, fun i hi => a i hi ≫ b i (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have exists_strip_exp_power : i ≤ t.length := by omega
    have := h_arg_11544 i hi
    have := h_arg_12105 i exists_strip_exp_power
    show IsClosedImmersion (a i hi ≫ b i exists_strip_exp_power)
    infer_instance
  · show (a 0 (Nat.zero_le _) ≫ b 0 (Nat.zero_le _)) ≫ u.isoZero.hom
      = s.isoZero.hom ≫ (σ ≫ ρ)
    rw [Category.assoc, analytic_polynomial_condition_of_special_linear, ← Category.assoc, ha0, Category.assoc]
  · intro i hi
    have exists_strip_exp_power : i < t.length := by omega
    show (a (i + 1) hi ≫ b (i + 1) exists_strip_exp_power) ≫ u.transition_map i
      = s.transition_map i ≫ (a i hi.le ≫ b i exists_strip_exp_power.le)
    rw [Category.assoc, h_loc_16469 i exists_strip_exp_power, ← Category.assoc, hasq i hi, Category.assoc]
  · intro i hi
    have exists_strip_exp_power : i < t.length := by omega
    have := h_arg_11544 i hi.le
    have := h_arg_12105 i exists_strip_exp_power.le
    show u.center i = ideal_sheaf_image_1 (a i hi.le ≫ b i exists_strip_exp_power.le) (s.center i)
    rw [hbc i exists_strip_exp_power, hac i hi, ideal_image_comp_1]
  · intro i hi
    have exists_strip_exp_power : i < t.length := by omega
    have hiu : i < u.length := by omega
    have := h_arg_12105 i exists_strip_exp_power.le
    have := h_arg_12105 (i + 1) exists_strip_exp_power
    have := h_arg_11544 i hi.le
    have := h_arg_11544 (i + 1) hi
    have := h_loc_18819 (i + 1) exists_strip_exp_power
    have := h_le_634 (i + 1) hiu
    have exists_det_difference_representation : Scheme.Hom.ker (b (i + 1) exists_strip_exp_power)
        = transform_ideal_sheaf (u.transition_map i)
            (Scheme.Hom.ker ((t.center i).subschemeι ≫ b i exists_strip_exp_power.le))
            (Scheme.Hom.ker (b i exists_strip_exp_power.le)) := by
      rw [h_loc_1268 i exists_strip_exp_power, hbc i exists_strip_exp_power, ideal_sheaf_image_eq_kernel]
    have key := closed_immersion_square_ker (b i exists_strip_exp_power.le) (t.center i)
      (Scheme.Hom.ker (a i hi.le)) (t.transition_map i) (u.transition_map i) (b (i + 1) exists_strip_exp_power)
      (h_loc_16469 i exists_strip_exp_power) exists_det_difference_representation
    have hL : Scheme.Hom.ker (a (i + 1) hi ≫ b (i + 1) exists_strip_exp_power)
        = Scheme.Hom.ker ((transform_ideal_sheaf (t.transition_map i) (t.center i)
            (Scheme.Hom.ker (a i hi.le))).subschemeι ≫ b (i + 1) exists_strip_exp_power) := by
      rw [ker_comp_eq_ker_subscheme_comp, hak i hi]
    have hD : Scheme.Hom.ker (a i hi.le ≫ b i exists_strip_exp_power.le)
        = Scheme.Hom.ker ((Scheme.Hom.ker (a i hi.le)).subschemeι ≫ b i exists_strip_exp_power.le) :=
      ker_comp_eq_ker_subscheme_comp _ _
    have hC : u.center i = Scheme.Hom.ker ((t.center i).subschemeι ≫ b i exists_strip_exp_power.le) := by
      rw [hbc i exists_strip_exp_power, ideal_sheaf_image_eq_kernel]
    show Scheme.Hom.ker (a (i + 1) hi ≫ b (i + 1) exists_strip_exp_power)
      = transform_ideal_sheaf (u.transition_map i) (u.center i)
          (Scheme.Hom.ker (a i hi.le ≫ b i exists_strip_exp_power.le))
    rw [hL, key, hC, hD]

theorem compatible_of_sequence_equiv {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {s s' : BlowupSequence_1 S} {t : BlowupSequence_1 X}
    (hs : s.isomorphic_blowup_sequences s') (h : blowup_sequences_compatible j s t) :
    blowup_sequences_compatible j s' t := by
  obtain ⟨hlen, e, h0, h_arg_11048, hce⟩ := hs
  have hpb : scheme_data_compatible (𝟙 S) s' s := by
    refine ⟨hlen.symm, fun i hi => (e i (by omega)).inv, ?_, ?_, ?_⟩
    · show (e 0 (Nat.zero_le _)).inv ≫ s.isoZero.hom = s'.isoZero.hom ≫ 𝟙 S
      rw [Category.comp_id, ← h0, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    · intro i hi
      have hi' : i < s.length := by omega
      have hsq : (e (i + 1) hi').inv ≫ s.transition_map i
          = s'.transition_map i ≫ (e i hi'.le).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, h_arg_11048 i hi', Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      show IsPullback ((e (i + 1) hi').inv) (s'.transition_map i) (s.transition_map i)
        ((e i hi'.le).inv)
      exact IsPullback.of_horiz_isIso ⟨hsq⟩
    · intro i hi
      have hi' : i < s.length := by omega
      have h1 : ideal_sheaf_image_1 (e i hi'.le).hom ((s'.center i).comap (e i hi'.le).hom)
          = ideal_sheaf_image_1 (e i hi'.le).hom (s.center i) := by rw [hce i hi']
      rw [image_comap_iso] at h1
      have h2 : inv (e i hi'.le).hom = (e i hi'.le).inv :=
        IsIso.inv_eq_of_hom_inv_id (Iso.hom_inv_id (e i hi'.le))
      show s'.center i = (s.center i).comap ((e i hi'.le).inv)
      rw [h1, ideal_image_iso_eq_comap_inv, h2]
  exact blowup_sequences_compatible.blowup_compatible_of_iso (𝟙 S) j j (Category.id_comp j).symm hpb h

theorem blowup_compatible_congr {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {s s' : BlowupSequence_1 S} {t t' : BlowupSequence_1 X}
    (hs : s.isomorphic_blowup_sequences s') (ht : t.isomorphic_blowup_sequences t') (h : blowup_sequences_compatible j s t) :
    blowup_sequences_compatible j s' t' :=
  blowup_sequences_compatible.finite_blowup_sequence_of_relation j (compatible_of_sequence_equiv j hs h) ht

end blowup_sequences_compatible

end SchemeGeometry_7
