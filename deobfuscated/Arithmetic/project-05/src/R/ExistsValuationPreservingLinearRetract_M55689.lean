import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.SchemeHypothesis_M88821
import R.FlatBaseChangeCompatible_M04576
import R.BlowupBaseChange_M23305
import R.TenVariableDegreeInduction_M28136
import R.PlaneInterpolationBound_M40628
import R.ExistsAffineOpenNeighborhood_M21671
import R.OpenFamilyPullbackCommutes_M34858
import R.FiniteBlowupSequenceOfRelation_M95276
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemeGeometry_7

private theorem exists_valuation_preserving_linear_retraction {Y W V : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (r : V ⟶ pullback g g) [AlgebraicGeometry.Flat r]
    [AlgebraicGeometry.Surjective r] (t : BlowupSequence_1 W) (u : BlowupSequence_1 V)
    (h1 : scheme_data_compatible (r ≫ pullback.fst g g) u t)
    (h2 : scheme_data_compatible (r ≫ pullback.snd g g) u t) :
    ∃ B : BlowupSequence_1 Y, scheme_data_compatible g t B := by
  have hA : scheme_data_compatible (pullback.fst g g) (t.flat_pullback (pullback.fst g g)) t :=
    flat_base_change_compatible t (pullback.fst g g)
  have hC : scheme_data_compatible (pullback.snd g g) (t.flat_pullback (pullback.snd g g)) t :=
    flat_base_change_compatible t (pullback.snd g g)
  have h_le_3989 : scheme_data_compatible r ((t.flat_pullback (pullback.fst g g)).flat_pullback r)
      (t.flat_pullback (pullback.fst g g)) :=
    flat_base_change_compatible (t.flat_pullback (pullback.fst g g)) r
  have h_loc_1261 : scheme_data_compatible r ((t.flat_pullback (pullback.snd g g)).flat_pullback r)
      (t.flat_pullback (pullback.snd g g)) :=
    flat_base_change_compatible (t.flat_pullback (pullback.snd g g)) r
  have e1 : u.isomorphic_blowup_sequences ((t.flat_pullback (pullback.fst g g)).flat_pullback r) :=
    h1.plane_interpolation_bound (h_le_3989.comp hA)
  have e2 : u.isomorphic_blowup_sequences ((t.flat_pullback (pullback.snd g g)).flat_pullback r) :=
    h2.plane_interpolation_bound (h_loc_1261.comp hC)
  exact exists_blowup_sequence_descent g t
    (scheme_data_compatible.ten_variable_degree_induction h_le_3989 h_loc_1261 (e1.symm.trans e2))

private theorem scheme_data_compatible_comp {X X' V : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (α : V ⟶ X') [AlgebraicGeometry.Flat α]
    [AlgebraicGeometry.Surjective α] (s : BlowupSequence_1 X') (B : BlowupSequence_1 X) (u : BlowupSequence_1 V)
    (h1 : scheme_data_compatible α u s) (h2 : scheme_data_compatible (α ≫ φ) u B) :
    scheme_data_compatible φ s B := by
  have hbc : scheme_data_compatible φ (B.flat_pullback φ) B := flat_base_change_compatible B φ
  have h_loc_6115 : scheme_data_compatible α ((B.flat_pullback φ).flat_pullback α) (B.flat_pullback φ) :=
    flat_base_change_compatible (B.flat_pullback φ) α
  have e : u.isomorphic_blowup_sequences ((B.flat_pullback φ).flat_pullback α) := h2.plane_interpolation_bound (h_loc_6115.comp hbc)
  exact hbc.scheme_data_compatible_of_equivalent (scheme_data_compatible.ten_variable_degree_induction h1 h_loc_6115 e).symm

theorem resolution_of_reduced_finite_type (R : affine_blowup_sequence_family.{u})
    (hR : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.IsAffine Y] (i : ℕ),
      i < (R k Y p).length → (R k Y p).center i ≠ ⊤) :
    scheme_resolution_condition_11 R := by
  intro hcover k hk matrix_comparison_of_local_data Y p h_arg_2425 h_arg_2412 hpred
  have : AlgebraicGeometry.IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace ↥(Spec (CommRingCat.of k)) := inferInstance
  have : CompactSpace ↥Y := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨ι, hι, U, h_loc_14748, h_loc_7411⟩ := exists_finite_affine_open_cover Y
  have : AlgebraicGeometry.IsAffine (open_family_scheme Y U) := affine_open_family Y U h_loc_14748
  have : CompactSpace ↥(open_family_scheme Y U) := inferInstance
  have : AlgebraicGeometry.Surjective (open_family_morphism Y U) :=
    surjective_open_family_morphism Y U h_loc_7411
  obtain ⟨V, sV, r, h_loc_11180, h_arg_8969, h_arg_8160, h_loc_15434, h_loc_15107, h_arg_11428, hrq⟩ :=
    affine_open_family_pullback Y p U h_loc_14748 (open_family_scheme Y U)
      (open_family_morphism Y U ≫ p) (open_family_morphism Y U) rfl
  have : AlgebraicGeometry.Etale
      (r ≫ pullback.fst (open_family_morphism Y U) (open_family_morphism Y U)) :=
    etale_comp_pullback_fst Y U (open_family_scheme Y U) (open_family_morphism Y U) V r
  have : AlgebraicGeometry.Etale
      (r ≫ pullback.snd (open_family_morphism Y U) (open_family_morphism Y U)) :=
    etale_comp_pullback_snd Y U (open_family_scheme Y U) (open_family_morphism Y U) V r
  have : AlgebraicGeometry.Surjective
      (r ≫ pullback.fst (open_family_morphism Y U) (open_family_morphism Y U)) :=
    surjective_comp_pullback_fst Y U h_loc_7411 (open_family_scheme Y U)
      (open_family_morphism Y U) V r
  have : AlgebraicGeometry.Surjective
      (r ≫ pullback.snd (open_family_morphism Y U) (open_family_morphism Y U)) :=
    surjective_comp_pullback_snd Y U (open_family_scheme Y U)
      (open_family_morphism Y U) V r
  have tangent_size_one_of_height_axioms : (r ≫ pullback.fst (open_family_morphism Y U) (open_family_morphism Y U)) ≫
      (open_family_morphism Y U ≫ p) = sV := by
    rw [Category.assoc]
    exact hrq
  have rat_norm_inv_two_le_one : (r ≫ pullback.snd (open_family_morphism Y U) (open_family_morphism Y U)) ≫
      (open_family_morphism Y U ≫ p) = sV := by
    have h := open_family_pullback_commutes Y U (open_family_scheme Y U)
      (open_family_morphism Y U) V r
    have h3 := congrArg (fun m => m ≫ p) h
    simp only [Category.assoc] at h3
    rw [Category.assoc, ← h3]
    exact hrq
  have mem_base_of_mem_dvr_localizations := hcover k (open_family_scheme Y U) V (open_family_morphism Y U ≫ p) sV
    (r ≫ pullback.fst (open_family_morphism Y U) (open_family_morphism Y U)) tangent_size_one_of_height_axioms
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have height_pair_one := hcover k (open_family_scheme Y U) V (open_family_morphism Y U ≫ p) sV
    (r ≫ pullback.snd (open_family_morphism Y U) (open_family_morphism Y U)) rat_norm_inv_two_le_one
    (fun y => AlgebraicGeometry.Surjective.surj y)
  obtain ⟨B, hB⟩ := exists_valuation_preserving_linear_retraction (open_family_morphism Y U) r
    (R k (open_family_scheme Y U) (open_family_morphism Y U ≫ p)) (R k V sV) mem_base_of_mem_dvr_localizations height_pair_one
  refine ⟨B, hB.center_ne_top_of_compatible
    (fun i hi => hR k (open_family_scheme Y U) (open_family_morphism Y U ≫ p) i hi), ?_⟩
  intro W' q' h_arg_11397 h_arg_8377 h_arg_613 h_loc_16376 φ h_arg_14035 h_mem_332 h_arg_14661
  have : AlgebraicGeometry.Surjective φ := ⟨h_arg_14661⟩
  obtain ⟨V', h_arg_8617, r', h_loc_8681, h_arg_666, h_arg_11740, h_arg_13622, h_arg_1856, h_arg_8302, h_arg_2251⟩ :=
    affine_open_family_pullback Y p U h_loc_14748 W' q' φ h_mem_332
  have : AlgebraicGeometry.Etale (r' ≫ pullback.fst φ (open_family_morphism Y U)) :=
    etale_comp_pullback_fst Y U W' φ V' r'
  have : AlgebraicGeometry.Etale (r' ≫ pullback.snd φ (open_family_morphism Y U)) :=
    etale_comp_pullback_snd Y U W' φ V' r'
  have : AlgebraicGeometry.Surjective (r' ≫ pullback.fst φ (open_family_morphism Y U)) :=
    surjective_comp_pullback_fst Y U h_loc_7411 W' φ V' r'
  have : AlgebraicGeometry.Surjective (r' ≫ pullback.snd φ (open_family_morphism Y U)) :=
    surjective_comp_pullback_snd Y U W' φ V' r'
  have hα : (r' ≫ pullback.fst φ (open_family_morphism Y U)) ≫ q' = h_arg_8617 := by
    rw [Category.assoc]
    exact h_arg_2251
  have hβ : (r' ≫ pullback.snd φ (open_family_morphism Y U)) ≫ (open_family_morphism Y U ≫ p) = h_arg_8617 := by
    have h := open_family_pullback_commutes Y U W' φ V' r'
    have h3 := congrArg (fun m => m ≫ p) h
    simp only [Category.assoc] at h3
    rw [Category.assoc, ← h3, h_mem_332]
    exact h_arg_2251
  have hu1 := hcover k W' V' q' h_arg_8617 (r' ≫ pullback.fst φ (open_family_morphism Y U)) hα
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have hu2 := hcover k (open_family_scheme Y U) V' (open_family_morphism Y U ≫ p) h_arg_8617
    (r' ≫ pullback.snd φ (open_family_morphism Y U)) hβ
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have h_loc_22962 : (r' ≫ pullback.fst φ (open_family_morphism Y U)) ≫ φ
      = (r' ≫ pullback.snd φ (open_family_morphism Y U)) ≫ open_family_morphism Y U := by
    simp only [Category.assoc]
    exact open_family_pullback_commutes Y U W' φ V' r'
  have hfin : scheme_data_compatible ((r' ≫ pullback.fst φ (open_family_morphism Y U)) ≫ φ)
      (R k V' h_arg_8617) B := by
    rw [h_loc_22962]
    exact hu2.comp hB
  exact scheme_data_compatible_comp φ (r' ≫ pullback.fst φ (open_family_morphism Y U))
    (R k W' q') B (R k V' h_arg_8617) hu1 hfin

end SchemeGeometry_7

end
