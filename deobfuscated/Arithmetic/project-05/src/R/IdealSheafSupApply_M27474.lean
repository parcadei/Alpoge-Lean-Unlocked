import Mathlib
import R.ExistsCommonNumberField_M94334
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.SmoothCompOfCenterCondition_M40120
import R.LaurentCoefficientBound_M09965
import R.EtaleCoordinateChart_M97060
import R.IdealEqTopOfRestrictEqTop_M18268
import R.ExistsAffineOpenSubset_M61815
import R.IdealLeOfAffineRestriction_M12094
import R.OpenLePreimageTop_M26590
import R.LeIdealTransform_M25312
import R.IterateIdealSheafAffine_M74765
import R.StableUnderBaseChangedEndomorphism_M91027
import R.OrderLocusSubsetOfPowLe_M14553
import R.StableUnderBaseChangedEndomorphism_M27649

universe u v

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7

private noncomputable def ideal_sheaf_sup {Y : Scheme.{u}} {ι : Sort v} (J : ι → Y.IdealSheafData) :
    Y.IdealSheafData where
  ideal U := ⨆ i, (J i).ideal U
  map_ideal_basicOpen := by
    intro U f
    simp only [Ideal.map_iSup]
    exact iSup_congr fun i => (J i).map_ideal_basicOpen U f

private theorem ideal_sheaf_sup_apply {Y : Scheme.{u}} {ι : Sort v} (J : ι → Y.IdealSheafData)
    (U : Y.affineOpens) : (ideal_sheaf_sup J).ideal U = ⨆ i, (J i).ideal U := rfl

private theorem ideal_isup_sections_le {Y : Scheme.{u}} {ι : Sort v} (J : ι → Y.IdealSheafData)
    (U : Y.affineOpens) : (⨆ i, J i).ideal U ≤ ⨆ i, (J i).ideal U := by
  have h : (⨆ i, J i) ≤ ideal_sheaf_sup J := by
    refine iSup_le fun i => Scheme.IdealSheafData.le_def.mpr fun V => ?_
    rw [ideal_sheaf_sup_apply J V]
    exact le_iSup (fun i' => (J i').ideal V) i
  have h2 := Scheme.IdealSheafData.le_def.mp h U
  rwa [ideal_sheaf_sup_apply J U] at h2

private theorem ideal_mul_mono_left {Y : Scheme.{u}} (F : Y.IdealSheafData)
    {A B : Y.IdealSheafData} (h : A ≤ B) : F * A ≤ F * B := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  have e1 : (F * A).ideal U = F.ideal U * A.ideal U := rfl
  have e2 : (F * B).ideal U = F.ideal U * B.ideal U := rfl
  rw [e1, e2]
  exact Ideal.mul_mono le_rfl (Scheme.IdealSheafData.le_def.mp h U)

theorem ideal_operation_isup (k : Type u) [CommRing k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (P : Y.IdealSheafData)
    {ι : Sort v} (J : ι → Y.IdealSheafData) :
    relative_ideal_transform k p P (⨆ i, J i) ≤ ⨆ i, relative_ideal_transform k p P (J i) := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  refine le_trans (@ideal_transform_monotone k _ _ _ (sections_algebra k p U.1) (P.ideal U) _ _
    (ideal_isup_sections_le J U)) ?_
  refine le_trans (@ideal_transform_sup_le k _ _ _ (sections_algebra k p U.1) ι (P.ideal U)
    (fun i => (J i).ideal U)) ?_
  exact iSup_le fun i =>
    Scheme.IdealSheafData.le_def.mp (le_iSup (fun i' => relative_ideal_transform k p P (J i')) i) U

theorem iterate_ideal_sheaf_sup (k : Type u) [CommRing k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (P : Y.IdealSheafData) (r : ℕ)
    {ι : Sort v} (J : ι → Y.IdealSheafData) :
    iterate_ideal_sheaf k p P r (⨆ i, J i) ≤ ⨆ i, iterate_ideal_sheaf k p P r (J i) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      have h1 : iterate_ideal_sheaf k p P (r + 1) (⨆ i, J i)
          ≤ ⨆ i, relative_ideal_transform k p P (iterate_ideal_sheaf k p P r (J i)) := by
        rw [iterate_ideal_sheaf_succ]
        exact le_trans (monotone_ideal_sheaf_transform k p P ih)
          (ideal_operation_isup k p P
            (fun i => iterate_ideal_sheaf k p P r (J i)))
      refine h1.trans (iSup_le fun i => le_iSup_of_le i ?_)
      exact le_of_eq (iterate_ideal_sheaf_succ k p P r (J i)).symm

theorem iterate_ideal_sheaf_isup (k : Type u) [CommRing k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (P : Y.IdealSheafData) (r n : ℕ)
    (J : ℕ → Y.IdealSheafData) :
    iterate_ideal_sheaf k p P r (⨆ l, ⨆ _ : l ≤ n, J l) ≤
      ⨆ l, ⨆ _ : l ≤ n, iterate_ideal_sheaf k p P r (J l) := by
  refine le_trans (iterate_ideal_sheaf_sup k p P r
    (fun l => ⨆ _ : l ≤ n, J l)) ?_
  refine iSup_le fun l => ?_
  refine le_trans (iterate_ideal_sheaf_sup k p P r (fun _ : l ≤ n => J l)) ?_
  exact iSup_le fun h => le_iSup_of_le l (le_iSup_of_le h le_rfl)

theorem transform_boundary_pullback
    (k : Type u) [Field k] [CharZero k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (ideal_subscheme_inclusion π Z H)]
    (h_loc_23664 : boundary_resolution_condition p Z (H :: E)) (h_mem_1333 : H ≤ Z) (hπ : ideal_morphism_condition π Z)
    (m : ℕ) (K : ℕ → X.IdealSheafData) (hK : ∀ l ≤ m, K l ≤ Z ^ (m - l))
    (hest : ∀ n < m,
      iterate_ideal_sheaf_1 k p n (K 0) ≤
        ⨆ l, ⨆ _ : l ≤ n, iterate_ideal_sheaf k p H (n - l) (K l))
    (K' : ℕ → X₁.IdealSheafData)
    (hK' : ∀ l ≤ m, pullback_ideal_sheaf π Z ^ (m - l) * K' l = (K l).comap π)
    (n : ℕ) (hn : n < m) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_center_condition h_loc_23664 hπ
    iterate_ideal_sheaf_1 k (π ≫ p) n (K' 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        iterate_ideal_sheaf k (π ≫ p) (transform_ideal_sheaf π Z H) (n - l) (K' l) := by
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_center_condition h_loc_23664 hπ
  show iterate_ideal_sheaf_1 k (π ≫ p) n (K' 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        iterate_ideal_sheaf k (π ≫ p) (transform_ideal_sheaf π Z H) (n - l) (K' l)
  have h_loc_21380 : ideal_sheaf_condition_3 (pullback_ideal_sheaf π Z) := hπ.1
  have hK0 : K 0 ≤ Z ^ m := by simpa using hK 0 (Nat.zero_le m)
  have hA : ∀ l : ℕ, iterate_ideal_sheaf_1 k p l (K 0) ≤ Z ^ (m - l) := fun l =>
    boundary_transform_of_le_pow k p Z (K 0) (H :: E) h_loc_23664 m hK0 l
  obtain ⟨L, h_arg_7655⟩ : ∃ L : ℕ → X₁.IdealSheafData, ∀ l : ℕ,
      pullback_ideal_sheaf π Z ^ (m - l) * L l = (iterate_ideal_sheaf_1 k p l (K 0)).comap π :=
    ⟨fun l => controlled_transform π Z (iterate_ideal_sheaf_1 k p l (K 0)) (m - l) hπ (hA l),
      fun l => exceptional_pow_mul_controlled_transform π Z (iterate_ideal_sheaf_1 k p l (K 0)) (m - l) hπ (hA l)⟩
  have h_lt_325 : L 0 = K' 0 := by
    refine ideal_sheaf_condition_3.laurent_coefficient_bound (h_loc_21380.pow (m - 0)) ?_
    rw [h_arg_7655 0, hK' 0 (Nat.zero_le m), iterate_absolute_ideal_sheaf_zero]
  have exists_square_parameter_configuration : ∀ l, l ≤ n → L l ≤
      ⨆ j, ⨆ _ : j ≤ l,
        iterate_ideal_sheaf k (π ≫ p) (transform_ideal_sheaf π Z H) (l - j) (K' j) := by
    intro l hl
    have hlm : l < m := lt_of_le_of_lt hl hn
    have key : ∀ j, j ≤ l → (iterate_ideal_sheaf k p H (l - j) (K j)).comap π ≤
        pullback_ideal_sheaf π Z ^ (m - l) *
          iterate_ideal_sheaf k (π ≫ p) (transform_ideal_sheaf π Z H) (l - j) (K' j) := by
      intro j hj
      have hjm : j ≤ m := by omega
      have ha : l - j ≤ m - j := by omega
      have h3 := transform_boundary_subscheme k p π Z H E h_loc_23664 h_mem_1333 hπ
        (K j) (m - j) (hK j hjm) (l - j) ha
      have h4 : K' j = controlled_transform π Z (K j) (m - j) hπ (hK j hjm) :=
        eq_controlled_transform π Z (K j) (m - j) hπ (hK j hjm) (K' j) (hK' j hjm)
      have h_loc_9726 : m - j - (l - j) = m - l := by omega
      rw [h4, ← h_loc_9726]
      exact h3
    refine ideal_sheaf_condition_3.ideal_mul_le_mul_cancel_left (h_loc_21380.pow (m - l)) ?_
    rw [h_arg_7655 l]
    refine le_trans (Scheme.IdealSheafData.comap_mono π (hest l hlm)) ?_
    refine le_trans (le_of_eq (comap_bounded_sup π l
      (fun j => iterate_ideal_sheaf k p H (l - j) (K j)))) ?_
    refine iSup_le fun j => iSup_le fun hj => ?_
    exact le_trans (key j hj) (ideal_mul_mono_left _
      (le_iSup_of_le j (le_iSup_of_le hj le_rfl)))
  have h_loc_3471 := boundary_transform_preserves_condition
    k p π Z H E h_loc_23664 h_mem_1333 hπ (K 0) m L (fun l _ => h_arg_7655 l) n hn.le
  rw [h_lt_325] at h_loc_3471
  refine le_trans h_loc_3471 (iSup_le fun l => iSup_le fun hl => ?_)
  refine le_trans (monotone_iterate_ideal_sheaf k (π ≫ p) (transform_ideal_sheaf π Z H) (n - l)
    (exists_square_parameter_configuration l hl)) ?_
  refine le_trans (iterate_ideal_sheaf_isup k (π ≫ p) (transform_ideal_sheaf π Z H)
    (n - l) l
    (fun j => iterate_ideal_sheaf k (π ≫ p) (transform_ideal_sheaf π Z H) (l - j) (K' j))) ?_
  refine iSup_le fun j => iSup_le fun hj => ?_
  rw [← iterate_ideal_sheaf_add_1]
  have h_loc_8120 : n - l + (l - j) = n - j := by omega
  rw [h_loc_8120]
  exact le_iSup_of_le j (le_iSup_of_le (le_trans hj hl) le_rfl)

end SchemeGeometry_7
