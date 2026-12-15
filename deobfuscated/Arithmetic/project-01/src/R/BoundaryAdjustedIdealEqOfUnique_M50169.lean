import Mathlib
import R.CompBaseApply_M09175
import R.SchemeResolutionProperty_M25534
import R.CoordinateHyperplaneIdeal_M00076
import R.LaurentCoefficientBound_M09965
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.DifferentialBasisOfUnitDet_M20108
import R.MemSupportComapOfMemSupport_M17658
import R.MatrixMeasureMulLe_M80962
import R.StableUnderBaseChangedEndomorphism_M91027
import R.SmoothCenterHypotheses_M37205
import R.BoundaryIdealFactorization_M28420
import R.IntegralLieBracketBasis_M20838
import R.MonomialIdealFactorization_M04777
import R.SmoothPushforward_M01475
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

variable {X : Scheme.{u}}

private theorem mem_closure_image_iff_prod_pow {α : Type*} {N : Type*} [CommMonoid N]
    (E : List α) (f : α → N) (y : N) :
    y ∈ Submonoid.closure (f '' {D | D ∈ E}) ↔
      ∃ a : Fin E.length → ℕ, y = ∏ i, f (E.get i) ^ a i := by
  constructor
  · intro hy
    induction hy using Submonoid.closure_induction with
    | mem z hz =>
        obtain ⟨D, hD, rfl⟩ := hz
        have hD' : D ∈ E := hD
        obtain ⟨i, hi⟩ := List.get_of_mem hD'
        refine ⟨fun j => if j = i then 1 else 0, ?_⟩
        have h1 : (∏ j, f (E.get j) ^ (if j = i then 1 else 0))
            = f (E.get i) ^ (if i = i then 1 else 0) :=
          Finset.prod_eq_single i (fun j _ hj => by simp [hj])
            (fun h => absurd (Finset.mem_univ i) h)
        rw [h1, hi]
        simp
    | one => exact ⟨fun _ => 0, by simp⟩
    | mul z w hz hw ihz h_arg_11415 =>
        obtain ⟨a, rfl⟩ := ihz
        obtain ⟨b, rfl⟩ := h_arg_11415
        refine ⟨a + b, ?_⟩
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]
  · rintro ⟨a, rfl⟩
    apply Submonoid.prod_mem
    intro i _
    exact pow_mem (Submonoid.subset_closure (Set.mem_image_of_mem f (by simp))) _

theorem boundary_ideal_iff_locally_generated (E : List X.IdealSheafData)
    (M : X.IdealSheafData) :
    boundary_ideal_condition_1 E M ↔ ∀ x : ↥X, ∃ U : X.Opens, x ∈ U ∧
      M.comap U.ι ∈
        Submonoid.closure ((fun D : X.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}) := by
  unfold boundary_ideal_condition_1
  refine forall_congr' fun x => exists_congr fun U => and_congr_right fun _ => ?_
  exact (mem_closure_image_iff_prod_pow E (fun D : X.IdealSheafData => D.comap U.ι)
    (M.comap U.ι)).symm

theorem boundary_ideal_condition_mono {E E' : List X.IdealSheafData}
    (h : ∀ D ∈ E, D ≠ ⊤ → D ∈ E') {M : X.IdealSheafData} (hM : boundary_ideal_condition_1 E M) :
    boundary_ideal_condition_1 E' M := by
  rw [boundary_ideal_iff_locally_generated] at hM ⊢
  intro x
  obtain ⟨U, hxU, hMU⟩ := hM x
  refine ⟨U, hxU, Submonoid.mem_closure.mp hMU _ ?_⟩
  rintro y ⟨D, hD, rfl⟩
  by_cases h_loc_309 : D = ⊤
  · have h1 : D.comap U.ι = 1 := by
      rw [h_loc_309]
      simp
    show D.comap U.ι ∈ _
    rw [h1]
    exact Submonoid.one_mem _
  · exact Submonoid.subset_closure ⟨D, h D hD h_loc_309, rfl⟩

theorem boundary_condition_of_relation {E E' : List X.IdealSheafData}
    (h : {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤})
    {M : X.IdealSheafData} (hM : boundary_ideal_condition_1 E M) :
    boundary_ideal_condition_1 E' M := by
  refine boundary_ideal_condition_mono (fun D hD h_loc_309 => ?_) hM
  have hmem : D ∈ {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} := ⟨hD, h_loc_309⟩
  rw [h] at hmem
  obtain ⟨h_mem_2471, -⟩ := hmem
  exact h_mem_2471

theorem monomial_factorization_change_boundary {E E' : List X.IdealSheafData}
    (h : {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤})
    {I M N : X.IdealSheafData} (hs : MonomialIdealFactorization E I M N) :
    MonomialIdealFactorization E' I M N := by
  refine ⟨hs.eq_mul, ?_, boundary_condition_of_relation h hs.monomial, ?_⟩
  · intro x hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 (hs.support_subset_union hx)
    have h_loc_309 : D ≠ ⊤ := by
      intro h_loc_9617
      have hempty : (↑D.support : Set ↥X) = ∅ :=
        (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty D).1 h_loc_9617
      rw [hempty] at hxD
      simp at hxD
    have hmem : D ∈ {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} := ⟨hD, h_loc_309⟩
    rw [h] at hmem
    obtain ⟨h_mem_2471, -⟩ := hmem
    exact Set.mem_iUnion₂.2 ⟨D, h_mem_2471, hxD⟩
  · intro D hD C hC hCD h_le_3171
    by_cases h_loc_309 : D = ⊤
    · exfalso
      have hempty : (↑D.support : Set ↥X) = ∅ :=
        (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty D).1 h_loc_309
      obtain ⟨y, hy⟩ := hC.nonempty
      have hy' := hCD hy
      rw [hempty] at hy'
      simp at hy'
    · have hmem : D ∈ {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤} := ⟨hD, h_loc_309⟩
      rw [← h] at hmem
      obtain ⟨h_mem_2471, -⟩ := hmem
      exact hs.polynomial_reduction_4 D h_mem_2471 C hC hCD h_le_3171

private theorem mem_transformed_ideals_iff (E : List X.IdealSheafData)
    (D : X.IdealSheafData) :
    D ∈ SchemeOverField.transform_ideal_sheaves E ↔ D ∈ E ∧ D ≠ ⊤ := by
  classical
  simp [SchemeOverField.transform_ideal_sheaves, List.mem_filter]

theorem SchemeOverField.boundary_list_relation.boundary_nontrivial_set_eq {E E' : List X.IdealSheafData}
    (h : SchemeOverField.boundary_list_relation E E') :
    {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤} := by
  have hE : SchemeOverField.transform_ideal_sheaves E = SchemeOverField.transform_ideal_sheaves E' :=
    (SchemeOverField.boundary_relation_iff_transform_eq E E').1 h
  ext D
  constructor
  · intro hD
    have hD' := (mem_transformed_ideals_iff E D).2 hD
    rw [hE] at hD'
    exact (mem_transformed_ideals_iff E' D).1 hD'
  · intro hD
    have hD' := (mem_transformed_ideals_iff E' D).2 hD
    rw [← hE] at hD'
    exact (mem_transformed_ideals_iff E D).1 hD'

theorem boundary_ideal_condition_congr {E E' : List X.IdealSheafData}
    (h : SchemeOverField.boundary_list_relation E E') (M : X.IdealSheafData) :
    boundary_ideal_condition_1 E M ↔ boundary_ideal_condition_1 E' M :=
  ⟨fun hM => boundary_condition_of_relation h.boundary_nontrivial_set_eq hM,
    fun hM => boundary_condition_of_relation h.symm.boundary_nontrivial_set_eq hM⟩

theorem monomial_factorization_boundary_iff {E E' : List X.IdealSheafData}
    (h : SchemeOverField.boundary_list_relation E E') (I M N : X.IdealSheafData) :
    MonomialIdealFactorization E I M N ↔ MonomialIdealFactorization E' I M N :=
  ⟨fun hs => monomial_factorization_change_boundary h.boundary_nontrivial_set_eq hs,
    fun hs => monomial_factorization_change_boundary h.symm.boundary_nontrivial_set_eq hs⟩

private theorem support_top_2 {X : Scheme.{u}} :
    ((⊤ : X.IdealSheafData).support : Set ↥X) = ∅ :=
  (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty
    (⊤ : X.IdealSheafData)).1 rfl

theorem monomial_factorization_empty (I : X.IdealSheafData) :
    MonomialIdealFactorization ([] : List X.IdealSheafData) I ⊤ I := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Scheme.IdealSheafData.one_eq_top, one_mul]
  · rw [support_top_2]
    exact Set.empty_subset _
  · intro x
    refine ⟨⊤, by simp, fun _ => 0, ?_⟩
    rw [Scheme.IdealSheafData.comap_top, ← Scheme.IdealSheafData.one_eq_top]
    exact (Fin.prod_univ_zero _).symm
  · intro D hD
    exact absurd hD (by simp)

namespace MonomialIdealFactorization

variable {E : List X.IdealSheafData} {I M N : X.IdealSheafData}

theorem ideal_le_residual_factor (h : MonomialIdealFactorization E I M N) : I ≤ N := by
  rw [h.eq_mul, Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le_right

theorem monomial_factorization_le_monomial (h : MonomialIdealFactorization E I M N) : I ≤ M := by
  rw [h.eq_mul, Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le_left

theorem support_factor_subset (h : MonomialIdealFactorization E I M N) :
    (↑N.support : Set ↥X) ⊆ (↑I.support : Set ↥X) := by
  intro x hx
  have h_loc_6434 : x ∈ N.support := hx
  have hIN : I ≤ N := h.ideal_le_residual_factor
  have h1 : ideal_sheaf_stalk N x ≠ ⊤ := (mem_support_iff_stalk_ne_top N x).1 h_loc_6434
  have h2 : ideal_sheaf_stalk I x ≠ ⊤ := by
    intro hI
    apply h1
    have hle := ideal_sheaf_stalk_mono hIN x
    rw [hI] at hle
    exact top_le_iff.1 hle
  exact (mem_support_iff_stalk_ne_top I x).2 h2

theorem monomial_support_subset (h : MonomialIdealFactorization E I M N) :
    (↑M.support : Set ↥X) ⊆ (↑I.support : Set ↥X) := by
  intro x hx
  have h_loc_19113 : x ∈ M.support := hx
  have hIM : I ≤ M := h.monomial_factorization_le_monomial
  have h1 : ideal_sheaf_stalk M x ≠ ⊤ := (mem_support_iff_stalk_ne_top M x).1 h_loc_19113
  have h2 : ideal_sheaf_stalk I x ≠ ⊤ := by
    intro hI
    apply h1
    have hle := ideal_sheaf_stalk_mono hIM x
    rw [hI] at hle
    exact top_le_iff.1 hle
  exact (mem_support_iff_stalk_ne_top I x).2 h2

theorem residual_factor_admissible (h : MonomialIdealFactorization E I M N)
    (hI : is_admissible_center I) : is_admissible_center N := by
  rw [admissible_center_iff] at hI ⊢
  intro T hT h_le_5949
  exact hI T hT (h_le_5949.trans h.support_factor_subset)

theorem admissible_monomial_factor (h : MonomialIdealFactorization E I M N)
    (hI : is_admissible_center I) : is_admissible_center M := by
  rw [admissible_center_iff] at hI ⊢
  intro T hT hsub
  refine hI T hT (fun x hx => ?_)
  have h_loc_19113 : x ∈ M.support := hsub hx
  have hIM : I ≤ M := h.monomial_factorization_le_monomial
  have h1 : ideal_sheaf_stalk M x ≠ ⊤ := (mem_support_iff_stalk_ne_top M x).1 h_loc_19113
  have h2 : ideal_sheaf_stalk I x ≠ ⊤ := by
    intro h_loc_24784
    apply h1
    have hle := ideal_sheaf_stalk_mono hIM x
    rw [h_loc_24784] at hle
    exact top_le_iff.1 hle
  exact (mem_support_iff_stalk_ne_top I x).2 h2

theorem residual_order_locus_subset (h : MonomialIdealFactorization E I M N) (c : ℕ) :
    order_at_least_locus N c ⊆ order_at_least_locus I c :=
  order_locus_antitone_1 h.ideal_le_residual_factor c

theorem monomial_order_locus_subset (h : MonomialIdealFactorization E I M N) (c : ℕ) :
    order_at_least_locus M c ⊆ order_at_least_locus I c :=
  order_locus_antitone_1 h.monomial_factorization_le_monomial c

theorem order_of_monomial_factorization {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    {E : List Y.IdealSheafData} {I M N : Y.IdealSheafData}
    (h : MonomialIdealFactorization E I M N) (x : ↥Y) :
    ideal_order_at I x = ideal_order_at M x + ideal_order_at N x := by
  rw [h.eq_mul]
  exact ideal_order_mul k p M N x

private theorem comap_finset_product {Z W : Scheme.{u}} (f : W ⟶ Z) {κ : Type*}
    (s : Finset κ) (J : κ → Z.IdealSheafData) :
    (∏ i ∈ s, J i).comap f = ∏ i ∈ s, (J i).comap f := by
  induction s using Finset.cons_induction
  · rw [Finset.prod_empty, Finset.prod_empty, Scheme.IdealSheafData.one_eq_top,
      Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.one_eq_top]
  · rename_i b t hb ih
    rw [Finset.prod_cons, Finset.prod_cons, Scheme.IdealSheafData.ideal_sheaf_comap_mul, ih]

theorem exists_local_boundary_product (h : MonomialIdealFactorization E I M N) {x : ↥X}
    (hx : ideal_order_at N x = 0) :
    ∃ (U : X.Opens) (e : Fin E.length → ℕ), x ∈ U ∧
      I.comap U.ι = ∏ i : Fin E.length, ((E.get i).comap U.ι) ^ e i := by
  have h_monic_17 : ∀ y : ↥X, ∃ V : X.Opens, y ∈ V ∧ ∃ c : Fin E.length → ℕ,
      M.comap V.ι = ∏ i : Fin E.length, ((E.get i).comap V.ι) ^ c i := h.monomial
  obtain ⟨U, hxU, a, haM⟩ := h_monic_17 x
  have h_loc_6434 : x ∉ N.support := (ideal_order_zero_iff_not_mem_support N x).1 hx
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : X.Opens, (U₀ : Set ↥X) = ((N.support : Set ↥X))ᶜ :=
    ⟨⟨((N.support : Set ↥X))ᶜ, N.support.2.isOpen_compl⟩, rfl⟩
  have hx0 : x ∈ (U₀ : Set ↥X) := by
    rw [hU₀]
    exact h_loc_6434
  have hxV : x ∈ U ⊓ U₀ := by
    have hmem : x ∈ ((U ⊓ U₀ : X.Opens) : Set ↥X) := by
      rw [TopologicalSpace.Opens.coe_inf]
      exact ⟨hxU, hx0⟩
    exact hmem
  have hle : U ⊓ U₀ ≤ U := inf_le_left
  have hcomp : X.homOfLE hle ≫ U.ι = (U ⊓ U₀).ι := by simp
  have restr : ∀ J : X.IdealSheafData,
      (J.comap U.ι).comap (X.homOfLE hle) = J.comap (U ⊓ U₀).ι := by
    intro J
    rw [← hcomp, Scheme.IdealSheafData.comap_comp]
  have h_loc_9300 : N.comap (U ⊓ U₀).ι = ⊤ := by
    refine comap_eq_top_of_avoids_support_1 _ N ?_
    intro y hy
    have hy1 : ((U ⊓ U₀).ι y) ∈ ((U ⊓ U₀ : X.Opens) : Set ↥X) := y.2
    rw [TopologicalSpace.Opens.coe_inf, hU₀] at hy1
    exact hy1.2 hy
  have hM : M.comap (U ⊓ U₀).ι
      = ∏ i : Fin E.length, ((E.get i).comap (U ⊓ U₀).ι) ^ a i := by
    rw [← restr M, haM, comap_finset_product]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Scheme.IdealSheafData.comap_pow, restr]
  refine ⟨U ⊓ U₀, a, hxV, ?_⟩
  rw [h.eq_mul, Scheme.IdealSheafData.ideal_sheaf_comap_mul, h_loc_9300,
    ← Scheme.IdealSheafData.one_eq_top, mul_one, hM]

end MonomialIdealFactorization

namespace SmoothCenterHypotheses_1

theorem monomial_factorization_of_normalized (hG : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing) :
    MonomialIdealFactorization T.boundary T.ideal (transform_ideal_sheaf_1 T.boundary T.ideal)
      (boundary_adjusted_ideal T.boundary T.ideal) := by
  obtain ⟨M, N, h⟩ := hG.normalized_gap_factorization T hT
  exact boundary_ideal_factorization_1 T.boundary T.ideal ⟨(M, N), h⟩

theorem monomial_part_eq_of_factorization (hG : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    (M N : T.scheme.IdealSheafData) (h : MonomialIdealFactorization T.boundary T.ideal M N) :
    transform_ideal_sheaf_1 T.boundary T.ideal = M :=
  (hG.normalized_gap_basis_compatibility T hT _ _ M N (hG.monomial_factorization_of_normalized T hT) h).1

theorem boundary_adjusted_ideal_eq_of_unique (hG : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    (M N : T.scheme.IdealSheafData) (h : MonomialIdealFactorization T.boundary T.ideal M N) :
    boundary_adjusted_ideal T.boundary T.ideal = N :=
  (hG.normalized_gap_basis_compatibility T hT _ _ M N (hG.monomial_factorization_of_normalized T hT) h).2

theorem ideal_eq_monomial_mul_residual (hG : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u})
    (hT : T.theta_value_entry_nonvanishing) :
    T.ideal = transform_ideal_sheaf_1 T.boundary T.ideal * boundary_adjusted_ideal T.boundary T.ideal :=
  (hG.monomial_factorization_of_normalized T hT).eq_mul

theorem adjusted_ideal_nil (hG : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u})
    (hT : T.theta_value_entry_nonvanishing) (hE : T.boundary = []) :
    boundary_adjusted_ideal T.boundary T.ideal = T.ideal := by
  have h : MonomialIdealFactorization T.boundary T.ideal ⊤ T.ideal := by
    rw [hE]
    exact monomial_factorization_empty T.ideal
  exact boundary_adjusted_ideal_eq_of_unique hG T hT ⊤ T.ideal h

theorem monomial_factor_eq_top_of_boundary_nil (hG : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u})
    (hT : T.theta_value_entry_nonvanishing) (hE : T.boundary = []) :
    transform_ideal_sheaf_1 T.boundary T.ideal = ⊤ := by
  have h : MonomialIdealFactorization T.boundary T.ideal ⊤ T.ideal := by
    rw [hE]
    exact monomial_factorization_empty T.ideal
  exact hG.monomial_part_eq_of_factorization T hT ⊤ T.ideal h

theorem boundary_adjusted_ideal_congr (hG : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    (E' : List T.scheme.IdealSheafData) (hE : SchemeOverField.boundary_list_relation T.boundary E')
    (hT' : (T.with_boundary E').theta_value_entry_nonvanishing) :
    boundary_adjusted_ideal E' T.ideal = boundary_adjusted_ideal T.boundary T.ideal := by
  have h0 : MonomialIdealFactorization E' T.ideal (transform_ideal_sheaf_1 E' T.ideal)
      (boundary_adjusted_ideal E' T.ideal) :=
    hG.monomial_factorization_of_normalized (T.with_boundary E') hT'
  have h1 : MonomialIdealFactorization T.boundary T.ideal (transform_ideal_sheaf_1 E' T.ideal)
      (boundary_adjusted_ideal E' T.ideal) :=
    (monomial_factorization_boundary_iff hE T.ideal (transform_ideal_sheaf_1 E' T.ideal)
      (boundary_adjusted_ideal E' T.ideal)).mpr h0
  exact (boundary_adjusted_ideal_eq_of_unique hG T hT _ _ h1).symm

theorem transform_ideal_sheaf_congr (hG : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    (E' : List T.scheme.IdealSheafData) (hE : SchemeOverField.boundary_list_relation T.boundary E')
    (hT' : (T.with_boundary E').theta_value_entry_nonvanishing) :
    transform_ideal_sheaf_1 E' T.ideal = transform_ideal_sheaf_1 T.boundary T.ideal := by
  have h := hG.monomial_factorization_of_normalized T hT
  have h' : MonomialIdealFactorization E' T.ideal (transform_ideal_sheaf_1 T.boundary T.ideal)
      (boundary_adjusted_ideal T.boundary T.ideal) :=
    (monomial_factorization_boundary_iff hE T.ideal (transform_ideal_sheaf_1 T.boundary T.ideal)
      (boundary_adjusted_ideal T.boundary T.ideal)).1 h
  exact hG.monomial_part_eq_of_factorization (T.with_boundary E') hT'
    (transform_ideal_sheaf_1 T.boundary T.ideal) (boundary_adjusted_ideal T.boundary T.ideal) h'

theorem smooth_pullback_normalized_comparison (hG : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structure_morphism_to_spec = q)
    (hT' : (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing) :
    boundary_adjusted_ideal (T.pullback_scheme_data Y q h).boundary (T.pullback_scheme_data Y q h).ideal =
      (boundary_adjusted_ideal T.boundary T.ideal).comap h := by
  have hsplit : MonomialIdealFactorization T.boundary T.ideal (transform_ideal_sheaf_1 T.boundary T.ideal)
      (boundary_adjusted_ideal T.boundary T.ideal) := hG.monomial_factorization_of_normalized T hT
  have positive_matrix_family_data : MonomialIdealFactorization (T.pullback_scheme_data Y q h).boundary (T.pullback_scheme_data Y q h).ideal
      ((transform_ideal_sheaf_1 T.boundary T.ideal).comap h)
      ((boundary_adjusted_ideal T.boundary T.ideal).comap h) :=
    hG.monomial_factorization_pullback T hT Y q h hq hT' (transform_ideal_sheaf_1 T.boundary T.ideal)
      (boundary_adjusted_ideal T.boundary T.ideal) hsplit
  exact boundary_adjusted_ideal_eq_of_unique hG (T.pullback_scheme_data Y q h) hT'
    ((transform_ideal_sheaf_1 T.boundary T.ideal).comap h)
    ((boundary_adjusted_ideal T.boundary T.ideal).comap h) positive_matrix_family_data

theorem smooth_pullback_gap_basis (hG : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structure_morphism_to_spec = q)
    (hT' : (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing) :
    transform_ideal_sheaf_1 (T.pullback_scheme_data Y q h).boundary (T.pullback_scheme_data Y q h).ideal =
      (transform_ideal_sheaf_1 T.boundary T.ideal).comap h := by
  have h0 : MonomialIdealFactorization T.boundary T.ideal (transform_ideal_sheaf_1 T.boundary T.ideal)
      (boundary_adjusted_ideal T.boundary T.ideal) :=
    hG.monomial_factorization_of_normalized T hT
  have h1 : MonomialIdealFactorization (T.pullback_scheme_data Y q h).boundary (T.pullback_scheme_data Y q h).ideal
      ((transform_ideal_sheaf_1 T.boundary T.ideal).comap h)
      ((boundary_adjusted_ideal T.boundary T.ideal).comap h) :=
    hG.monomial_factorization_pullback T hT Y q h hq hT'
      (transform_ideal_sheaf_1 T.boundary T.ideal) (boundary_adjusted_ideal T.boundary T.ideal) h0
  exact hG.monomial_part_eq_of_factorization (T.pullback_scheme_data Y q h) hT'
    ((transform_ideal_sheaf_1 T.boundary T.ideal).comap h)
    ((boundary_adjusted_ideal T.boundary T.ideal).comap h) h1

theorem smooth_pullback_boundary_data (hG : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u})
    (hT : T.theta_value_entry_nonvanishing) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structure_morphism_to_spec = q)
    (hT' : (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing) (E' : List Y.IdealSheafData)
    (hE : SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E')
    (hT'' : ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing) :
    boundary_adjusted_ideal E' (T.ideal.comap h) = (boundary_adjusted_ideal T.boundary T.ideal).comap h := by
  have h0 : MonomialIdealFactorization T.boundary T.ideal (transform_ideal_sheaf_1 T.boundary T.ideal)
      (boundary_adjusted_ideal T.boundary T.ideal) :=
    hG.monomial_factorization_of_normalized T hT
  have h1 : MonomialIdealFactorization (T.pullback_scheme_data Y q h).boundary (T.pullback_scheme_data Y q h).ideal
      ((transform_ideal_sheaf_1 T.boundary T.ideal).comap h)
      ((boundary_adjusted_ideal T.boundary T.ideal).comap h) :=
    hG.monomial_factorization_pullback T hT Y q h hq hT'
      (transform_ideal_sheaf_1 T.boundary T.ideal) (boundary_adjusted_ideal T.boundary T.ideal) h0
  have h2 : boundary_adjusted_ideal (T.pullback_scheme_data Y q h).boundary (T.pullback_scheme_data Y q h).ideal
      = (boundary_adjusted_ideal T.boundary T.ideal).comap h :=
    boundary_adjusted_ideal_eq_of_unique hG (T.pullback_scheme_data Y q h) hT'
      ((transform_ideal_sheaf_1 T.boundary T.ideal).comap h)
      ((boundary_adjusted_ideal T.boundary T.ideal).comap h) h1
  have h3 : boundary_adjusted_ideal E' (T.ideal.comap h)
      = boundary_adjusted_ideal (T.pullback_scheme_data Y q h).boundary (T.pullback_scheme_data Y q h).ideal :=
    boundary_adjusted_ideal_congr hG (T.pullback_scheme_data Y q h) hT' E' hE hT''
  exact h3.trans h2

theorem smooth_pullback_boundary_comparison (hG : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u})
    (hT : T.theta_value_entry_nonvanishing) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structure_morphism_to_spec = q)
    (hT' : (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing) (E' : List Y.IdealSheafData)
    (hE : SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E')
    (hT'' : ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing) :
    transform_ideal_sheaf_1 E' (T.ideal.comap h) = (transform_ideal_sheaf_1 T.boundary T.ideal).comap h := by
  have h1 := hG.transform_ideal_sheaf_congr (T.pullback_scheme_data Y q h) hT' E' hE hT''
  have h2 := hG.smooth_pullback_gap_basis T hT Y q h hq hT'
  exact h1.trans h2

theorem base_change_adjusted_ideal (hG : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing) :
    boundary_adjusted_ideal (T.stable_under_base_changed_endomorphism L f).boundary (T.stable_under_base_changed_endomorphism L f).ideal =
      (boundary_adjusted_ideal T.boundary T.ideal).comap
        (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) := by
  have hsplit : MonomialIdealFactorization T.boundary T.ideal (transform_ideal_sheaf_1 T.boundary T.ideal)
      (boundary_adjusted_ideal T.boundary T.ideal) := hG.monomial_factorization_of_normalized T hT
  have hbc := hG.normalized_gap_boundary T hT L f hT' (transform_ideal_sheaf_1 T.boundary T.ideal)
    (boundary_adjusted_ideal T.boundary T.ideal) hsplit
  exact boundary_adjusted_ideal_eq_of_unique hG (T.stable_under_base_changed_endomorphism L f) hT' _ _ hbc

theorem base_change_transformed_ideal (hG : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing) :
    transform_ideal_sheaf_1 (T.stable_under_base_changed_endomorphism L f).boundary (T.stable_under_base_changed_endomorphism L f).ideal =
      (transform_ideal_sheaf_1 T.boundary T.ideal).comap
        (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) := by
  have h0 : MonomialIdealFactorization T.boundary T.ideal (transform_ideal_sheaf_1 T.boundary T.ideal)
      (boundary_adjusted_ideal T.boundary T.ideal) :=
    hG.monomial_factorization_of_normalized T hT
  have h1 : MonomialIdealFactorization (T.stable_under_base_changed_endomorphism L f).boundary (T.stable_under_base_changed_endomorphism L f).ideal
      ((transform_ideal_sheaf_1 T.boundary T.ideal).comap
        (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)))
      ((boundary_adjusted_ideal T.boundary T.ideal).comap
        (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))) :=
    hG.normalized_gap_boundary T hT L f hT' (transform_ideal_sheaf_1 T.boundary T.ideal)
      (boundary_adjusted_ideal T.boundary T.ideal) h0
  exact hG.monomial_part_eq_of_factorization (T.stable_under_base_changed_endomorphism L f) hT'
    ((transform_ideal_sheaf_1 T.boundary T.ideal).comap
      (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)))
    ((boundary_adjusted_ideal T.boundary T.ideal).comap
      (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))) h1

theorem base_change_monomial_comparison (hG : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u})
    (hT : T.theta_value_entry_nonvanishing) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing)
    (E' : List (T.stable_under_base_changed_endomorphism L f).scheme.IdealSheafData)
    (hE : SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism L f).boundary E')
    (hT'' : ((T.stable_under_base_changed_endomorphism L f).with_boundary E').theta_value_entry_nonvanishing) :
    boundary_adjusted_ideal E'
        (T.ideal.comap (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))) =
      (boundary_adjusted_ideal T.boundary T.ideal).comap
        (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) := by
  have h1 := hG.boundary_adjusted_ideal_congr (T.stable_under_base_changed_endomorphism L f) hT' E' hE hT''
  have h2 := hG.base_change_adjusted_ideal T hT L f hT'
  exact h1.trans h2

theorem base_change_residual_comparison (hG : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u})
    (hT : T.theta_value_entry_nonvanishing) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing)
    (E' : List (T.stable_under_base_changed_endomorphism L f).scheme.IdealSheafData)
    (hE : SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism L f).boundary E')
    (hT'' : ((T.stable_under_base_changed_endomorphism L f).with_boundary E').theta_value_entry_nonvanishing) :
    transform_ideal_sheaf_1 E'
        (T.ideal.comap (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))) =
      (transform_ideal_sheaf_1 T.boundary T.ideal).comap
        (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) := by
  have h1 := hG.transform_ideal_sheaf_congr (T.stable_under_base_changed_endomorphism L f) hT' E' hE hT''
  have h2 := hG.base_change_transformed_ideal T hT L f hT'
  exact h1.trans h2

end SmoothCenterHypotheses_1

end SchemeGeometry_7

end
