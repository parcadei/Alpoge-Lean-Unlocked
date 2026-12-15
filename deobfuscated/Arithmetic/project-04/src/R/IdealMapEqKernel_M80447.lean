import Mathlib
import R.LiftUnique_M92452
import R.SchemeResolutionProperty_M25534
import R.QuasiCompactIdealInclusion_M43716
import R.ComapOpenRestriction_M78301
import R.IdealSheafPullbackEqComap_M66304
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem comap_eq_ker_of_mono {U V : Scheme.{u}} (j : U ⟶ V) [Mono j]
    (I : V.IdealSheafData) (lam : I.subscheme ⟶ U) (homogeneous_pred : lam ≫ j = I.subschemeι) :
    I.comap j = Scheme.Hom.ker lam := by
  have hc : I.comap j = Scheme.Hom.ker (Limits.pullback.fst j I.subschemeι) := rfl
  have hcomm : lam ≫ j = 𝟙 I.subscheme ≫ I.subschemeι := by rw [homogeneous_pred, Category.id_comp]
  obtain ⟨e, h_loc_21956, h_arg_8929⟩ : ∃ e : I.subscheme ⟶ Limits.pullback j I.subschemeι,
      e ≫ Limits.pullback.fst j I.subschemeι = lam ∧
        e ≫ Limits.pullback.snd j I.subschemeι = 𝟙 I.subscheme :=
    ⟨Limits.pullback.lift lam (𝟙 I.subscheme) hcomm, Limits.pullback.lift_fst _ _ _,
      Limits.pullback.lift_snd _ _ _⟩
  have h_loc_8100 : Limits.pullback.snd j I.subschemeι ≫ lam
      = Limits.pullback.fst j I.subschemeι := by
    rw [← cancel_mono j, Category.assoc, homogeneous_pred, ← Limits.pullback.condition]
  have : IsIso e := by
    refine ⟨Limits.pullback.snd j I.subschemeι, h_arg_8929, ?_⟩
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [Category.assoc, h_loc_21956, h_loc_8100, Category.id_comp]
    · rw [Category.assoc, h_arg_8929, Category.comp_id, Category.id_comp]
  rw [hc]
  exact (kernel_eq_of_iso lam (Limits.pullback.fst j I.subschemeι) e h_loc_21956).symm

theorem ideal_map_eq_kernel {U V : Scheme.{u}} (j : U ⟶ V) (K : U.IdealSheafData) :
    K.map j = Scheme.Hom.ker (K.subschemeι ≫ j) := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι]

theorem ker_subscheme_comp_of_comap {U V : Scheme.{u}} (j : U ⟶ V) [IsClosedImmersion j]
    (L : V.IdealSheafData) (hL : Scheme.Hom.ker j ≤ L) (K : U.IdealSheafData)
    (hK : K = L.comap j) :
    Scheme.Hom.ker (K.subschemeι ≫ j) = L := by
  have hle : Scheme.Hom.ker j ≤ Scheme.Hom.ker L.subschemeι := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact hL
  have hfac : IsClosedImmersion.lift j L.subschemeι hle ≫ j = L.subschemeι := by
    rw [IsClosedImmersion.lift_fac]
  have hcomap : L.comap j = Scheme.Hom.ker (IsClosedImmersion.lift j L.subschemeι hle) :=
    comap_eq_ker_of_mono j L (IsClosedImmersion.lift j L.subschemeι hle) hfac
  rw [hK, hcomap, Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    ← Scheme.Hom.ker_comp, hfac, Scheme.IdealSheafData.ker_subschemeι]

theorem map_comap_of_kernel_le {U V : Scheme.{u}} (j : U ⟶ V) [IsClosedImmersion j]
    (L : V.IdealSheafData) (hL : Scheme.Hom.ker j ≤ L) :
    (L.comap j).map j = L := by
  rw [ideal_map_eq_kernel j (L.comap j),
    ker_subscheme_comp_of_comap j L hL (L.comap j) rfl]

theorem map_eq_of_eq_comap_of_kernel_le {U V : Scheme.{u}} (j : U ⟶ V) [IsClosedImmersion j]
    (L : V.IdealSheafData) (hL : Scheme.Hom.ker j ≤ L) (K : U.IdealSheafData)
    (hK : K = L.comap j) : K.map j = L := by
  rw [ideal_map_eq_kernel j K, ker_subscheme_comp_of_comap j L hL K hK]

theorem transform_eq_restricted_kernel {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    transform_ideal_sheaf π Z D =
      Scheme.Hom.ker
        (((D.comap π).comap (Scheme.Opens.ι (ideal_preimage_open π Z))).subschemeι ≫
          Scheme.Opens.ι (ideal_preimage_open π Z)) := by
  rw [transform_eq_kernel, transform_inclusion_eq_comp, transform_open_eq_preimage,
    ← ideal_preimage_open_eq_compl]
  exact ker_restrict_subscheme (D.comap π) (ideal_preimage_open π Z)

theorem ideal_preimage_open_square {A A' A₁ h_arg_12383 : Scheme.{u}} (j : A ⟶ A') [IsClosedImmersion j]
    (Z : A.IdealSheafData) (π : A₁ ⟶ A) (π' : h_arg_12383 ⟶ A') (j₁ : A₁ ⟶ h_arg_12383)
    (hsq : j₁ ≫ π' = π ≫ j) :
    (Opens.map j₁.base).obj (ideal_preimage_open π' (Scheme.Hom.ker (Z.subschemeι ≫ j))) =
      ideal_preimage_open π Z := by
  have key : ((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π').comap j₁ = Z.comap π := by
    rw [← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp,
      ← ideal_map_eq_kernel, map_comap_closed_immersion]
  have h2 : ((Z.comap π).support : Set A₁)
      = ⇑j₁.base ⁻¹'
        ((((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π').support : Set h_arg_12383)) := by
    rw [← key, Scheme.IdealSheafData.support_comap
      ((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π') j₁]
    rfl
  apply TopologicalSpace.Opens.ext
  have h1 : (((Opens.map j₁.base).obj
        (ideal_preimage_open π' (Scheme.Hom.ker (Z.subschemeι ≫ j)))) : Set A₁)
      = ⇑j₁.base ⁻¹' (((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π').support : Set h_arg_12383)ᶜ := rfl
  rw [h1, ideal_preimage_open_carrier, h2, Set.preimage_compl]

private theorem closed_immersion_square_restrict {A A' A₁ h_arg_12383 : Scheme.{u}} (j : A ⟶ A')
    [IsClosedImmersion j]
    (D : A.IdealSheafData) (π : A₁ ⟶ A) (π' : h_arg_12383 ⟶ A') (j₁ : A₁ ⟶ h_arg_12383) [IsClosedImmersion j₁]
    (hsq : j₁ ≫ π' = π ≫ j) (V' : h_arg_12383.Opens) [IsClosedImmersion (j₁ ∣_ V')]
    (h_loc_21734 : Scheme.Hom.ker (j₁ ∣_ V') ≤
      ((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι) :
    (Scheme.Hom.ker (((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ⁻¹ᵁ V').ι)).map j₁
      = Scheme.Hom.ker
          ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).subschemeι ≫ V'.ι) := by
  have hm : (j₁ ∣_ V') ≫ V'.ι ≫ π' = (j₁ ⁻¹ᵁ V').ι ≫ π ≫ j := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hsq]
  have h_loc_21946 :
      ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).comap (j₁ ∣_ V'))
        = (D.comap π).comap (j₁ ⁻¹ᵁ V').ι := by
    calc ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).comap (j₁ ∣_ V'))
        = (Scheme.Hom.ker (D.subschemeι ≫ j)).comap ((j₁ ∣_ V') ≫ V'.ι ≫ π') := by
          rw [Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j))
              (j₁ ∣_ V') (V'.ι ≫ π'),
            Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j)) V'.ι π']
      _ = (Scheme.Hom.ker (D.subschemeι ≫ j)).comap ((j₁ ⁻¹ᵁ V').ι ≫ π ≫ j) := by rw [hm]
      _ = (D.comap π).comap (j₁ ⁻¹ᵁ V').ι := by
          rw [Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j))
              (j₁ ⁻¹ᵁ V').ι (π ≫ j),
            Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j)) π j,
            ← ideal_map_eq_kernel j D, map_comap_closed_immersion j D]
  have h_loc_13633 : ((((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ⁻¹ᵁ V').ι) ≫ j₁)
      = ((((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ∣_ V')) ≫ V'.ι) := by
    simp only [Category.assoc, morphismRestrict_ι]
  rw [← Scheme.Hom.ker_comp, h_loc_13633,
    Scheme.Hom.ker_comp (((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ∣_ V')) V'.ι,
    ker_subscheme_comp_of_comap (j₁ ∣_ V')
      (((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι) h_loc_21734
      ((D.comap π).comap (j₁ ⁻¹ᵁ V').ι) h_loc_21946.symm,
    Scheme.Hom.ker_comp
      ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).subschemeι) V'.ι,
    Scheme.IdealSheafData.ker_subschemeι]

theorem closed_immersion_square_ker {A A' A₁ h_arg_12383 : Scheme.{u}} (j : A ⟶ A')
    [IsClosedImmersion j] (Z D : A.IdealSheafData) (π : A₁ ⟶ A) (π' : h_arg_12383 ⟶ A') (j₁ : A₁ ⟶ h_arg_12383)
    [IsClosedImmersion j₁] [IsNoetherian A₁] [IsNoetherian h_arg_12383]
    (hsq : j₁ ≫ π' = π ≫ j)
    (exists_det_difference_representation : Scheme.Hom.ker j₁ =
      transform_ideal_sheaf π' (Scheme.Hom.ker (Z.subschemeι ≫ j)) (Scheme.Hom.ker j)) :
    Scheme.Hom.ker ((transform_ideal_sheaf π Z D).subschemeι ≫ j₁) =
      transform_ideal_sheaf π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
        (Scheme.Hom.ker (D.subschemeι ≫ j)) := by
  have : IsClosedImmersion
      (j₁ ∣_ ideal_preimage_open π' (Scheme.Hom.ker (Z.subschemeι ≫ j))) := inferInstance
  have h_le_3096 : Scheme.Hom.ker j ≤ Scheme.Hom.ker (D.subschemeι ≫ j) := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
      ← Scheme.IdealSheafData.map_bot j]
    exact Scheme.IdealSheafData.map_mono j bot_le
  have h_loc_9715 : j₁ ⁻¹ᵁ ideal_preimage_open π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
      = ideal_preimage_open π Z := ideal_preimage_open_square j Z π π' j₁ hsq
  have h_loc_21734 : Scheme.Hom.ker (j₁ ∣_ ideal_preimage_open π' (Scheme.Hom.ker (Z.subschemeι ≫ j)))
      ≤ ((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap
          (ideal_preimage_open π' (Scheme.Hom.ker (Z.subschemeι ≫ j))).ι := by
    rw [← kernel_comap_open_immersion j₁
        (ideal_preimage_open π' (Scheme.Hom.ker (Z.subschemeι ≫ j))), exists_det_difference_representation,
      comap_open_restriction π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
        (Scheme.Hom.ker j)]
    exact Scheme.IdealSheafData.comap_mono
      (ideal_preimage_open π' (Scheme.Hom.ker (Z.subschemeι ≫ j))).ι
      (Scheme.IdealSheafData.comap_mono π' h_le_3096)
  have h_loc_24139 : Scheme.Hom.ker ((transform_ideal_sheaf π Z D).subschemeι ≫ j₁)
      = (transform_ideal_sheaf π Z D).map j₁ := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι]
  rw [h_loc_24139, transform_eq_restricted_kernel π Z D, ← h_loc_9715,
    closed_immersion_square_restrict j D π π' j₁ hsq
      (ideal_preimage_open π' (Scheme.Hom.ker (Z.subschemeι ≫ j))) h_loc_21734]
  exact (transform_eq_restricted_kernel π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
    (Scheme.Hom.ker (D.subschemeι ≫ j))).symm

theorem closed_immersion_square_ideal_image {A A' A₁ h_arg_12383 : Scheme.{u}} (j : A ⟶ A')
    [IsClosedImmersion j] (Z D : A.IdealSheafData) (π : A₁ ⟶ A) (π' : h_arg_12383 ⟶ A') (j₁ : A₁ ⟶ h_arg_12383)
    [IsClosedImmersion j₁] [IsNoetherian A₁] [IsNoetherian h_arg_12383]
    (hsq : j₁ ≫ π' = π ≫ j)
    (exists_det_difference_representation : Scheme.Hom.ker j₁ = transform_ideal_sheaf π' (Z.map j) (Scheme.Hom.ker j)) :
    (transform_ideal_sheaf π Z D).map j₁ = transform_ideal_sheaf π' (Z.map j) (D.map j) := by
  have int_109 : Z.map j = Scheme.Hom.ker (Z.subschemeι ≫ j) := ideal_map_eq_kernel j Z
  have hD : D.map j = Scheme.Hom.ker (D.subschemeι ≫ j) := ideal_map_eq_kernel j D
  have hT : (transform_ideal_sheaf π Z D).map j₁
      = Scheme.Hom.ker ((transform_ideal_sheaf π Z D).subschemeι ≫ j₁) :=
    ideal_map_eq_kernel j₁ (transform_ideal_sheaf π Z D)
  rw [hT, hD, int_109]
  exact closed_immersion_square_ker j Z D π π' j₁ hsq (by rw [exists_det_difference_representation, int_109])

end SchemeGeometry_7
