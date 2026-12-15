import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.IdealSheafPullbackEqComap_M66304
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem comap_eq_ker_comp_inv {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (I : B.IdealSheafData) :
    I.comap f = (I.subschemeι ≫ inv f).ker := by
  have : IsIso (Limits.pullback.snd f I.subschemeι) :=
    (IsPullback.of_hasPullback f I.subschemeι).flip.isIso_fst_of_isIso
  have hw : Limits.pullback.fst f I.subschemeι
      = Limits.pullback.snd f I.subschemeι ≫ I.subschemeι ≫ inv f := by
    rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  unfold AlgebraicGeometry.Scheme.IdealSheafData.comap
  rw [hw, AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]

theorem ideal_image_iso_eq_comap_inv {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (J : A.IdealSheafData) :
    ideal_sheaf_image_1 f J = J.comap (inv f) := by
  rw [ideal_sheaf_image_eq_kernel, comap_eq_ker_comp_inv (inv f) J, IsIso.inv_inv]

theorem image_comap_iso {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (I : B.IdealSheafData) :
    ideal_sheaf_image_1 f (I.comap f) = I := by
  rw [ideal_image_iso_eq_comap_inv, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    IsIso.inv_hom_id, AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

theorem comap_image_closed_immersion {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (J : A.IdealSheafData) :
    (ideal_sheaf_image_1 f J).comap f = J := by
  rw [ideal_image_iso_eq_comap_inv, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    IsIso.hom_inv_id, AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

theorem kernel_comp_eq_ideal_image {W A B : Scheme.{u}} (g : W ⟶ A) (w : A ⟶ B) :
    (g ≫ w).ker = ideal_sheaf_image_1 w g.ker := by
  rw [ideal_sheaf_image_eq_kernel, AlgebraicGeometry.Scheme.Hom.ker_comp,
    AlgebraicGeometry.Scheme.Hom.ker_comp, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι]

private theorem exists_subscheme_iso_comap {A B : Scheme.{u}} (w : A ⟶ B) [IsIso w]
    (I : B.IdealSheafData) :
    ∃ θ : (I.comap w).subscheme ≅ I.subscheme,
      θ.hom ≫ I.subschemeι = (I.comap w).subschemeι ≫ w := by
  have e1 : ((I.comap w).subschemeι ≫ w).ker = I := by
    rw [kernel_comp_eq_ideal_image, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι,
      image_comap_iso]
  have e2 : (I.subschemeι ≫ inv w).ker = I.comap w := by
    rw [kernel_comp_eq_ideal_image, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι,
      ideal_image_iso_eq_comap_inv, IsIso.inv_inv]
  have h1 : I.subschemeι.ker ≤ ((I.comap w).subschemeι ≫ w).ker :=
    le_of_eq (by rw [e1, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι])
  have h2 : (I.comap w).subschemeι.ker ≤ (I.subschemeι ≫ inv w).ker :=
    le_of_eq (by rw [e2, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι])
  refine ⟨⟨IsClosedImmersion.lift I.subschemeι ((I.comap w).subschemeι ≫ w) h1,
    IsClosedImmersion.lift (I.comap w).subschemeι (I.subschemeι ≫ inv w) h2, ?_, ?_⟩, ?_⟩
  · rw [← cancel_mono (I.comap w).subschemeι, Category.assoc, IsClosedImmersion.lift_fac,
      ← Category.assoc, IsClosedImmersion.lift_fac, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · rw [← cancel_mono I.subschemeι, Category.assoc, IsClosedImmersion.lift_fac,
      ← Category.assoc, IsClosedImmersion.lift_fac, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, Category.id_comp]
  · exact IsClosedImmersion.lift_fac ..

theorem ideal_image_comp_comap {A B C : Scheme.{u}} (w : A ⟶ B) [IsIso w] (g : B ⟶ C)
    (I : B.IdealSheafData) :
    ideal_sheaf_image_1 (w ≫ g) (I.comap w) = ideal_sheaf_image_1 g I := by
  obtain ⟨θ, hθ⟩ := exists_subscheme_iso_comap w I
  rw [ideal_sheaf_image_eq_kernel (w ≫ g) (I.comap w), ideal_sheaf_image_eq_kernel g I, ← Category.assoc, ← hθ,
    Category.assoc, AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]

private theorem support_compl_comap {A B : Scheme.{u}} (v : A ⟶ B) (I : B.IdealSheafData) :
    (I.comap v).support.compl = (TopologicalSpace.Opens.map v.base).obj I.support.compl := by
  ext x
  simp [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]

private theorem opens_map_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (U : C.Opens) :
    (TopologicalSpace.Opens.map (f ≫ g).base).obj U
      = (TopologicalSpace.Opens.map f.base).obj ((TopologicalSpace.Opens.map g.base).obj U) := by
  ext x
  simp

private theorem opens_map_id {B : Scheme.{u}} (W : B.Opens) :
    (TopologicalSpace.Opens.map (𝟙 B : B ⟶ B).base).obj W = W := by
  ext x
  exact Iff.rfl

private theorem exists_iso_of_preimage_eq {A B : Scheme.{u}} (θ : A ≅ B) (V' : A.Opens) (V : B.Opens)
    (h_loc_6616 : V' = (TopologicalSpace.Opens.map θ.hom.base).obj V) :
    ∃ c : (↑V' : Scheme.{u}) ≅ (↑V : Scheme.{u}), c.hom ≫ V.ι = V'.ι ≫ θ.hom := by
  have hcomp : (TopologicalSpace.Opens.map θ.inv.base).obj V'
      = (TopologicalSpace.Opens.map (θ.inv ≫ θ.hom).base).obj V := by
    rw [h_loc_6616, opens_map_comp]
  have hle : V ≤ (TopologicalSpace.Opens.map θ.inv.base).obj V' :=
    le_of_eq (by rw [hcomp, Iso.inv_hom_id, opens_map_id])
  refine ⟨⟨Scheme.Hom.resLE θ.hom V V' (le_of_eq h_loc_6616),
    Scheme.Hom.resLE θ.inv V' V hle, ?_, ?_⟩, ?_⟩
  · rw [← cancel_mono V'.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono V.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  · exact Scheme.Hom.resLE_comp_ι ..

private theorem kernel_eq_of_source_iso {P Q T : Scheme.{u}} (c : Q ≅ P) (h₁ : P ⟶ T) (h₂ : Q ⟶ T)
    (hc : c.hom ≫ h₁ = h₂) : h₁.ker = h₂.ker := by
  rw [← hc, AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]

theorem transform_ideal_image {X X₁ Y Y₁ : Scheme.{u}}
    (φ : X₁ ⟶ X) (ψ : Y₁ ⟶ Y) (u : X ⟶ Y) (u₁ : X₁ ⟶ Y₁) [IsIso u] [IsIso u₁]
    (hsq : u₁ ≫ ψ = φ ≫ u) (Z D : X.IdealSheafData) :
    ideal_sheaf_image_1 u₁ (transform_ideal_sheaf φ Z D)
      = transform_ideal_sheaf ψ (ideal_sheaf_image_1 u Z) (ideal_sheaf_image_1 u D) := by
  have hψ : ψ = inv u₁ ≫ φ ≫ u := by
    rw [← hsq, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have hmaps : ψ ≫ inv u = inv u₁ ≫ φ := by
    rw [hψ, Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have commute_adjoin_of_commute_pow : ∀ I : X.IdealSheafData,
      (ideal_sheaf_image_1 u I).comap ψ = (I.comap φ).comap (inv u₁) := by
    intro I
    rw [ideal_image_iso_eq_comap_inv,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hmaps]
  obtain ⟨θ, hθ⟩ := exists_subscheme_iso_comap (inv u₁) (D.comap φ)
  have h_loc_6616 : (TopologicalSpace.Opens.map ((D.comap φ).comap (inv u₁)).subschemeι.base).obj
        ((Z.comap φ).comap (inv u₁)).support.compl
      = (TopologicalSpace.Opens.map θ.hom.base).obj
        ((TopologicalSpace.Opens.map (D.comap φ).subschemeι.base).obj
          (Z.comap φ).support.compl) := by
    rw [support_compl_comap, ← opens_map_comp, ← opens_map_comp, hθ]
  obtain ⟨c, hc⟩ := exists_iso_of_preimage_eq θ _ _ h_loc_6616
  rw [transform_eq_kernel, transform_eq_kernel, transform_inclusion_eq_comp,
    transform_inclusion_eq_comp, transform_open_eq_preimage, transform_open_eq_preimage,
    commute_adjoin_of_commute_pow Z, commute_adjoin_of_commute_pow D, ← kernel_comp_eq_ideal_image]
  refine kernel_eq_of_source_iso c _ _ ?_
  simp only [Category.assoc]
  rw [← Category.assoc c.hom, hc, Category.assoc, reassoc_of% hθ]
  simp

namespace blowup_sequences_compatible

theorem finite_blowup_sequence_of_relation {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {series_evaluation_algebra : BlowupSequence_1 S} {B B' : BlowupSequence_1 X}
    (h : blowup_sequences_compatible j series_evaluation_algebra B) (he : B.isomorphic_blowup_sequences B') :
    blowup_sequences_compatible j series_evaluation_algebra B' := by
  obtain ⟨hlen, σ, hci, h0, exists_square_parameter_configuration, h_loc_24000, exists_det_difference_representation⟩ := h
  obtain ⟨h_loc_9391, e, he0, h_arg_1716, h_arg_4692⟩ := he
  have h_loc_18370 : ∀ (i : ℕ) (hp : i + 1 ≤ B.length) (hq : i ≤ B.length),
      (e (i + 1) hp).hom ≫ B'.transition_map i = B.transition_map i ≫ (e i hq).hom :=
    fun i hp _ => h_arg_1716 i hp
  have h_loc_11063 : ∀ (i : ℕ) (hp : i < B.length) (hq : i ≤ B.length),
      (B'.center i).comap (e i hq).hom = B.center i := fun i hp _ => h_arg_4692 i hp
  refine ⟨by omega, fun i hi => σ i hi ≫ (e i (by omega)).hom, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := hci i hi
    infer_instance
  · have hgoal : (σ 0 (Nat.zero_le _) ≫ (e 0 (Nat.zero_le _)).hom) ≫ B'.isoZero.hom
        = series_evaluation_algebra.isoZero.hom ≫ j := by
      rw [Category.assoc, he0, h0]
    exact hgoal
  · intro i hi
    have h_le_2527 : i < B.length := by omega
    have hgoal : (σ (i + 1) hi ≫ (e (i + 1) h_le_2527).hom) ≫ B'.transition_map i
        = series_evaluation_algebra.transition_map i ≫ (σ i hi.le ≫ (e i h_le_2527.le).hom) := by
      rw [Category.assoc, h_loc_18370 i h_le_2527 h_le_2527.le, ← Category.assoc, exists_square_parameter_configuration i hi, Category.assoc]
    exact hgoal
  · intro i hi
    have h_le_2527 : i < B.length := by omega
    have hgoal : ideal_sheaf_image_1 (σ i hi.le ≫ (e i h_le_2527.le).hom) (series_evaluation_algebra.center i) = B'.center i := by
      rw [ideal_image_comp_1, ← h_loc_24000 i hi, ← h_loc_11063 i h_le_2527 h_le_2527.le,
        image_comap_iso]
    exact hgoal.symm
  · intro i hi
    have h_le_2527 : i < B.length := by omega
    have center_eq_comap_1 : ideal_sheaf_image_1 (e i h_le_2527.le).hom (B.center i) = B'.center i := by
      rw [← h_loc_11063 i h_le_2527 h_le_2527.le, image_comap_iso]
    have hgoal : (σ (i + 1) hi ≫ (e (i + 1) h_le_2527).hom).ker
        = transform_ideal_sheaf (B'.transition_map i) (B'.center i)
            ((σ i hi.le ≫ (e i h_le_2527.le).hom).ker) := by
      rw [kernel_comp_eq_ideal_image, exists_det_difference_representation i hi,
        transform_ideal_image (B.transition_map i) (B'.transition_map i)
          (e i h_le_2527.le).hom (e (i + 1) h_le_2527).hom (h_loc_18370 i h_le_2527 h_le_2527.le) (B.center i)
          ((σ i hi.le).ker),
        center_eq_comap_1, kernel_comp_eq_ideal_image]
    exact hgoal

theorem blowup_compatible_of_iso {S' S X : Scheme.{u}} (e : S' ⟶ S) [IsIso e]
    (j : S ⟶ X) [IsClosedImmersion j] (j' : S' ⟶ X) [IsClosedImmersion j']
    (hj : j' = e ≫ j)
    {h_arg_10966 : BlowupSequence_1 S'} {series_evaluation_algebra : BlowupSequence_1 S} {B : BlowupSequence_1 X}
    (hpb : scheme_data_compatible e h_arg_10966 series_evaluation_algebra) (h : blowup_sequences_compatible j series_evaluation_algebra B) :
    blowup_sequences_compatible j' h_arg_10966 B := by
  obtain ⟨h_loc_9391, τ, h_le_4907, h_arg_1735, h_arg_1519⟩ := hpb
  obtain ⟨hlen, σ, hci, h0, exists_square_parameter_configuration, h_loc_24000, exists_det_difference_representation⟩ := h
  have h_le_4732 : ∀ hp : (0 : ℕ) ≤ h_arg_10966.length,
      τ 0 hp ≫ series_evaluation_algebra.isoZero.hom = h_arg_10966.isoZero.hom ≫ e := fun _ => h_le_4907
  have hiso : ∀ (i : ℕ) (hi : i ≤ h_arg_10966.length), IsIso (τ i hi) := by
    intro i
    induction i with
    | zero =>
        intro hi
        have h_loc_20426 : τ 0 hi = h_arg_10966.isoZero.hom ≫ e ≫ series_evaluation_algebra.isoZero.inv := by
          rw [← Category.assoc, ← h_le_4732 hi]
          simp
        rw [h_loc_20426]
        infer_instance
    | succ n ih =>
        intro hi
        have hn : n < h_arg_10966.length := by omega
        have := ih (by omega)
        exact (h_arg_1735 n hn).isIso_fst_of_isIso
  refine ⟨by omega, fun i hi => τ i hi ≫ σ i (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := hiso i hi
    have := hci i (by omega)
    infer_instance
  · have hgoal : (τ 0 (Nat.zero_le _) ≫ σ 0 (Nat.zero_le _)) ≫ B.isoZero.hom
        = h_arg_10966.isoZero.hom ≫ j' := by
      rw [hj, Category.assoc, h0, ← Category.assoc, h_le_4907, Category.assoc]
    exact hgoal
  · intro i hi
    have hiS : i < series_evaluation_algebra.length := by omega
    have hgoal : (τ (i + 1) hi ≫ σ (i + 1) hiS) ≫ B.transition_map i
        = h_arg_10966.transition_map i ≫ (τ i hi.le ≫ σ i hiS.le) := by
      rw [Category.assoc, exists_square_parameter_configuration i hiS, ← Category.assoc, (h_arg_1735 i hi).w, Category.assoc]
    exact hgoal
  · intro i hi
    have hiS : i < series_evaluation_algebra.length := by omega
    have := hiso i hi.le
    have hgoal : ideal_sheaf_image_1 (τ i hi.le ≫ σ i hiS.le) (h_arg_10966.center i) = B.center i := by
      rw [h_arg_1519 i hi, h_loc_24000 i hiS]
      exact ideal_image_comp_comap (τ i hi.le) (σ i hiS.le) (series_evaluation_algebra.center i)
    exact hgoal.symm
  · intro i hi
    have hiS : i < series_evaluation_algebra.length := by omega
    have := hiso (i + 1) hi
    have := hiso i hi.le
    have hgoal : (τ (i + 1) hi ≫ σ (i + 1) hiS).ker
        = transform_ideal_sheaf (B.transition_map i) (B.center i) ((τ i hi.le ≫ σ i hiS.le).ker) := by
      rw [AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso,
        AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]
      exact exists_det_difference_representation i hiS
    exact hgoal

theorem compatible_of_length_zero {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (series_evaluation_algebra : BlowupSequence_1 S) (B : BlowupSequence_1 X)
    (hS : series_evaluation_algebra.length = 0) (hX : B.length = 0) :
    blowup_sequences_compatible j series_evaluation_algebra B := by
  have key : ∀ i : ℕ, i ≤ series_evaluation_algebra.length → i = 0 := fun i hi => by omega
  refine ⟨by omega, fun i hi =>
      eqToHom (congrArg series_evaluation_algebra.extend_by_product (key i hi)) ≫ series_evaluation_algebra.isoZero.hom ≫ j ≫ B.isoZero.inv ≫
        eqToHom (congrArg B.extend_by_product (key i hi).symm), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    infer_instance
  · simp
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)

theorem blowup_compatibility_transport {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {series_evaluation_algebra : BlowupSequence_1 S} {B B' : BlowupSequence_1 X}
    (he : B.isomorphic_blowup_sequences B') (h : blowup_sequences_compatible j series_evaluation_algebra B) :
    blowup_sequences_compatible j series_evaluation_algebra B' :=
  finite_blowup_sequence_of_relation j h he

end blowup_sequences_compatible

end SchemeGeometry_7
