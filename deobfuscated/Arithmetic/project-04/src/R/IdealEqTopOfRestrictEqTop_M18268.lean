import Mathlib
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.PullbackChart_M53536
import R.CompAppTopApply_M28711
import R.SmoothCompOfCenterCondition_M40120
import R.PullbackChartCoordinateDivisor_M58397
import R.BlowupChartCoordinateApply_M68617
import R.ExistsLocalSectionRefinement_M69369
import R.NotMemSupportOfRestrictEqTop_M78761
import R.TransformBoundaryLength_M82921
import R.RestrictCoordinateIdeal_M86799
import R.ExistsGeometricBoundOfGenerators_M86160
import R.ExistsGeometricBoundOfGenerators_M88175
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.ExistsAffineOpenSubset_M61815
import R.CoordinateIdealSupLe_M25595
import R.IterateIdealSucc_M70167
import R.OpenLePreimageTop_M26590
import R.LeIdealTransform_M25312
import R.IterateIdealSheafAffine_M74765
import R.SmoothPullbackDifferentialIdeal_M29073
import R.MemSupportComapOfMemSupport_M17658
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7

private theorem top_ideal_affine_1 {Y : Scheme.{u}} (U : Y.affineOpens) :
    (⊤ : Y.IdealSheafData).ideal U = ⊤ := by
  simp [Scheme.IdealSheafData.ideal_top]

private theorem pow_ideal_affine {Y : Scheme.{u}} (A : Y.IdealSheafData)
    (U : Y.affineOpens) : ∀ j : ℕ, (A ^ j).ideal U = A.ideal U ^ j :=
  fun j => congrFun (Scheme.IdealSheafData.ideal_pow A j) U

private theorem restrict_ideal_top {Y : Scheme.{u}} (U : Y.Opens) :
    restrict_ideal_sheaf (⊤ : Y.IdealSheafData) U = ⊤ := by
  simp [restrict_ideal_sheaf_eq_comap_1]

private theorem ideal_eq_top_of_restrict_eq_top {Y : Scheme.{u}} (D : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (h : restrict_ideal_sheaf D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have h2 : restrict_ideal_sheaf D V = restrict_ideal_sheaf (⊤ : Y.IdealSheafData) V := by
    rw [restrict_ideal_top]
    exact h
  rw [affine_ideal_eq_of_restrict_eq D ⊤ ⟨V, hV⟩ h2, top_ideal_affine_1]

theorem boundary_transform_smooth_condition
    (k : Type u) [Field k] [CharZero k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_loc_23664 : boundary_resolution_condition p Z (H :: E)) (h_mem_1333 : H ≤ Z) (hπ : ideal_morphism_condition π Z)
    [QuasiCompact (ideal_subscheme_inclusion π Z H)]
    (A : X.IdealSheafData) (m : ℕ) (L : ℕ → X₁.IdealSheafData)
    (hL : ∀ l ≤ m,
      pullback_ideal_sheaf π Z ^ (m - l) * L l = (iterate_ideal_sheaf_1 k p l A).comap π)
    (n : ℕ) (hn : n ≤ m) (x₁ : ↥X₁) (hx₁ : π.base x₁ ∈ Z.support) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_center_condition h_loc_23664 hπ
    ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      (iterate_ideal_sheaf_1 k (π ≫ p) n (L 0)).ideal V ≤
        (⨆ l, ⨆ _ : l ≤ n,
            iterate_ideal_sheaf k (π ≫ p) (transform_ideal_sheaf π Z H) (n - l) (L l)).ideal V := by
  let hsmooth : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_center_condition h_loc_23664 hπ
  show ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      (iterate_ideal_sheaf_1 k (π ≫ p) n (L 0)).ideal V ≤
        (⨆ l, ⨆ _ : l ≤ n,
            iterate_ideal_sheaf k (π ≫ p) (transform_ideal_sheaf π Z H) (n - l) (L l)).ideal V
  obtain ⟨U, hxU, mm, c, S, aH, a, hZU, h_loc_22136, h_arg_4074, -, -, -, -⟩ :=
    h_loc_23664.exists_boundary_cons_chart hx₁
  obtain ⟨U', h_arg_5021, h_loc_4638, h_loc_21010, h_loc_16656, -⟩ := exists_affine_etale_chart_1 p (π.base x₁) U hxU
  obtain ⟨h_loc_11205, h_arg_14758, h_loc_6478⟩ : ∃ h_loc_11205 : EtaleCoordinateChart p U' mm, restrict_ideal_sheaf Z U' = h_loc_11205.coordinate_stratum_ideal_1 S ∧
      (restrict_ideal_sheaf H U' = ⊤ ∨ ∃ t : Fin mm, restrict_ideal_sheaf H U' = h_loc_11205.coordinate_stratum_ideal_1 {t}) := by
    refine ⟨c.exists_algebraically_closed_lift h_loc_21010, restrict_coordinate_ideal h_loc_21010 c Z S hZU, ?_⟩
    cases h_mem_2390 : aH with
    | none => exact Or.inl (SchemeGeometry_7.restrict_eq_top_of_le H h_loc_21010 (h_loc_22136 h_mem_2390))
    | some t =>
        exact Or.inr ⟨t, restrict_coordinate_ideal h_loc_21010 c H {t} (h_arg_4074 t h_mem_2390)⟩
  have h_mem_861 : x₁ ∈ π ⁻¹ᵁ U' := h_loc_4638
  obtain ⟨s, hs, h_arg_8872⟩ := ideal_morphism_restrict π h_loc_11205 S hπ h_arg_14758 x₁ h_mem_861
  obtain ⟨B, h_loc_22940, h_mem_1264⟩ : ∃ B : PullbackChart π h_loc_11205 S s, IsAffineOpen B.domain ∧ x₁ ∈ B.domain := by
    obtain ⟨V, h_loc_13353, h_loc_11180, hxV⟩ :=
      (blowup_chart_data π h_loc_11205 S hπ h_arg_14758 s hs).exists_affine_chart_neighborhood x₁ h_arg_8872
    refine ⟨(blowup_chart_data π h_loc_11205 S hπ h_arg_14758 s hs).exi_100 V h_loc_13353, ?_, ?_⟩
    · rw [PullbackChart.refined_chart_domain]
      exact h_loc_11180
    · rw [PullbackChart.refined_chart_domain]
      exact hxV
  have h_mem_2233 : (transform_ideal_sheaf π Z H).ideal ⟨B.domain, h_loc_22940⟩ = ⊤ ∨
      ∃ t : Fin mm, (transform_ideal_sheaf π Z H).ideal ⟨B.domain, h_loc_22940⟩
          = Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators t} ∧ t ≠ s ∧ t ∈ S := by
    rcases h_loc_6478 with h_arg_175 | ⟨t, h_loc_19150⟩
    · exact Or.inl (ideal_eq_top_of_restrict_eq_top _ h_loc_22940
        (B.transform_restrict_eq_top Z H h_arg_175))
    · by_cases polynomial_criterion_of_level_bounds : t = s
      · subst polynomial_criterion_of_level_bounds
        exact Or.inl (ideal_eq_top_of_restrict_eq_top _ h_loc_22940
          (B.transform_pivot_ideal_eq_top Z H hs h_arg_14758 h_loc_19150))
      · have htS : t ∈ S :=
          coordinate_center_containment h_loc_16656 h_loc_11205 Z H S t h_mem_1333 h_loc_19150 h_arg_14758
            (π.base x₁) h_loc_4638 hx₁
        refine Or.inr ⟨t, ?_, polynomial_criterion_of_level_bounds, htS⟩
        rw [B.exists_chart_for_parameter_fiber.ideal_eq_span_coordinates h_loc_22940 _ {t}
          (B.pullback_chart_coordinate_divisor Z H hs h_arg_14758 t htS polynomial_criterion_of_level_bounds h_loc_19150)]
        simp
  rcases h_mem_2233 with hP | ⟨t, hP, polynomial_criterion_of_level_bounds, htS⟩
  · refine ⟨⟨B.domain, h_loc_22940⟩, h_mem_1264, ?_⟩
    refine le_trans ?_ (Scheme.IdealSheafData.le_def.mp (le_iSup₂ (f := fun l (_ : l ≤ n) =>
      iterate_ideal_sheaf k (π ≫ p) (transform_ideal_sheaf π Z H) (n - l) (L l)) 0
      (Nat.zero_le n)) _)
    rw [iterate_ideal_sheaf_apply, iterate_ideal_sheaf_affine, hP,
      iterate_transform_top, Nat.sub_zero]
  · refine ⟨⟨B.domain, h_loc_22940⟩, h_mem_1264, ?_⟩
    let h_loc_1205 : Algebra k Γ(X, U') := sections_algebra k p U'
    let h_loc_17943 : Algebra k Γ(X₁, B.domain) := sections_algebra k (π ≫ p) B.domain
    let h_loc_11780 : Algebra (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') := h_loc_11205.algebra
    let h_loc_21555 : Algebra (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.exists_chart_for_parameter_fiber.algebra
    have h_loc_8618 : IsScalarTower k (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') :=
      h_loc_11205.etale_chart_is_scalar_tower
    have h_loc_20944 : IsScalarTower k (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.exists_chart_for_parameter_fiber.etale_chart_is_scalar_tower
    have h_loc_15402 : Algebra.FormallyEtale (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') :=
      h_loc_11205.formally_etale_of_affine_chart h_loc_16656
    have h_loc_2503 :
        Algebra.FormallyEtale (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.exists_chart_for_parameter_fiber.formally_etale_of_affine_chart h_loc_22940
    let h_loc_12804 : DecidableEq (ULift.{u, 0} (Fin mm)) := Classical.decEq _
    have h_loc_22727 : ∀ j : Fin mm,
        PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u, 0} (Fin mm)) Γ(X, U') ⟨j⟩ = h_loc_11205.exists_geometric_bound_of_generators j :=
      fun j => h_loc_11205.etale_coordinate_ulift j
    have h_loc_25052 : ∀ j : Fin mm,
        PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨j⟩ = B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators j :=
      fun j => B.exists_chart_for_parameter_fiber.etale_coordinate_ulift j
    have h_loc_22652 : B.domain ≤ π ⁻¹ᵁ U' := B.domain_le_preimage
    let φ : Γ(X, U') →ₐ[k] Γ(X₁, B.domain) :=
      { ((π.appLE U' B.domain h_loc_22652).hom) with
        commutes' := fun x => map_base_section k p π U' B.domain h_loc_22652 x }
    obtain ⟨T, h_mem_2350⟩ : ∃ T : Finset (ULift.{u, 0} (Fin mm)),
        ∀ i : ULift.{u, 0} (Fin mm), i ∈ T ↔ i.down ∈ S := by
      refine ⟨S.map ⟨ULift.up, fun x y hxy => by simpa using hxy⟩, fun i => ?_⟩
      constructor
      · intro hi
        obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 hi
        rw [← hji]
        exact hj
      · intro hi
        exact Finset.mem_map.2 ⟨i.down, hi, rfl⟩
    have h_loc_23778 : (⟨s⟩ : ULift.{u, 0} (Fin mm)) ∈ T := (h_mem_2350 ⟨s⟩).2 hs
    have h_loc_16353 : (⟨t⟩ : ULift.{u, 0} (Fin mm)) ∈ T := (h_mem_2350 ⟨t⟩).2 htS
    have h_loc_3445 : (⟨t⟩ : ULift.{u, 0} (Fin mm)) ≠ ⟨s⟩ := fun hh => polynomial_criterion_of_level_bounds (congrArg ULift.down hh)
    have combine_arithmetic_bounds : ∀ i ∈ T, i ≠ (⟨s⟩ : ULift.{u, 0} (Fin mm)) →
        φ (PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u, 0} (Fin mm)) Γ(X, U') i) =
          PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) i *
            PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨s⟩ := by
      rintro ⟨i⟩ h_mem_2404 h_arg_30
      rw [h_loc_22727, h_loc_25052, h_loc_25052]
      exact B.blowup_coordinate_mul_pivot i ((h_mem_2350 ⟨i⟩).1 h_mem_2404) (fun hh => h_arg_30 (congrArg ULift.up hh))
    have aev_102 : φ (PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u, 0} (Fin mm)) Γ(X, U')
          (⟨s⟩ : ULift.{u, 0} (Fin mm))) =
        PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨s⟩ := by
      rw [h_loc_22727, h_loc_25052]
      exact B.chart_iso_preserves_generators
    have hout : ∀ i ∉ T,
        φ (PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u, 0} (Fin mm)) Γ(X, U') i) =
          PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) i := by
      rintro ⟨i⟩ h_mem_2404
      rw [h_loc_22727, h_loc_25052]
      exact B.blowup_coordinate_pullback i (fun hh => h_mem_2404 ((h_mem_2350 ⟨i⟩).2 hh))
    have hnzd : PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
        (⟨s⟩ : ULift.{u, 0} (Fin mm)) ∈ nonZeroDivisors Γ(X₁, B.domain) := by
      rw [h_loc_25052]
      exact coordinate_mem_non_zero_divisors h_loc_22940 B.exists_chart_for_parameter_fiber s
    have hE : (pullback_ideal_sheaf π Z).ideal ⟨B.domain, h_loc_22940⟩
        = Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s} := by
      rw [B.exists_chart_for_parameter_fiber.ideal_eq_span_coordinates h_loc_22940 _ {s} (B.restrict_pullback_eq_stratum_ideal Z hs h_arg_14758)]
      simp
    have hL' : ∀ i ≤ m,
        Ideal.span {PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
            (⟨s⟩ : ULift.{u, 0} (Fin mm)) ^ (m - i)} * (L i).ideal ⟨B.domain, h_loc_22940⟩ =
          Ideal.map φ (iterate_ideal_operation k i (A.ideal ⟨U', h_loc_16656⟩)) := by
      intro i hi
      have hmul : (pullback_ideal_sheaf π Z ^ (m - i) * L i).ideal ⟨B.domain, h_loc_22940⟩ =
          (pullback_ideal_sheaf π Z ^ (m - i)).ideal ⟨B.domain, h_loc_22940⟩ *
            (L i).ideal ⟨B.domain, h_loc_22940⟩ := by
        simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
      rw [h_loc_25052, ← Ideal.span_singleton_pow, ← hE, ← pow_ideal_affine, ← hmul,
        hL i hi,
        Scheme.IdealSheafData.comap_ideal_affine _ π ⟨U', h_loc_16656⟩ ⟨B.domain, h_loc_22940⟩ h_loc_22652,
        iterate_ideal_sheaf_apply]
      rfl
    have key : iterate_ideal_operation k n ((L 0).ideal ⟨B.domain, h_loc_22940⟩) ≤
        ⨆ i, ⨆ _ : i ≤ n, iterate_ideal_transform k
          (Ideal.span {PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
            (⟨t⟩ : ULift.{u, 0} (Fin mm))}) (n - i) ((L i).ideal ⟨B.domain, h_loc_22940⟩) :=
      PolynomialGeometry.coordinate_map_outside_set
        k (ULift.{u, 0} (Fin mm)) Γ(X, U') Γ(X₁, B.domain) φ T ⟨s⟩ ⟨t⟩
        h_loc_23778 combine_arithmetic_bounds aev_102 hout hnzd h_loc_16353 h_loc_3445 (A.ideal ⟨U', h_loc_16656⟩)
        (fun i => (L i).ideal ⟨B.domain, h_loc_22940⟩) m hL' n hn
    rw [h_loc_25052] at key
    rw [iterate_ideal_sheaf_apply]
    refine le_trans key ?_
    refine iSup_le fun i => ?_
    refine iSup_le fun hi => ?_
    have twisted_real_part_cosine_bound : iterate_ideal_transform k (Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators t}) (n - i)
          ((L i).ideal ⟨B.domain, h_loc_22940⟩) =
        (iterate_ideal_sheaf k (π ≫ p) (transform_ideal_sheaf π Z H) (n - i) (L i)).ideal
          ⟨B.domain, h_loc_22940⟩ := by
      rw [iterate_ideal_sheaf_affine, hP]
    rw [twisted_real_part_cosine_bound]
    exact Scheme.IdealSheafData.le_def.mp (le_iSup₂ (f := fun l (_ : l ≤ n) =>
      iterate_ideal_sheaf k (π ≫ p) (transform_ideal_sheaf π Z H) (n - l) (L l)) i hi) _

theorem boundary_transform_preserves_condition
    (k : Type u) [Field k] [CharZero k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_loc_23664 : boundary_resolution_condition p Z (H :: E)) (h_mem_1333 : H ≤ Z) (hπ : ideal_morphism_condition π Z)
    [QuasiCompact (ideal_subscheme_inclusion π Z H)]
    (A : X.IdealSheafData) (m : ℕ) (L : ℕ → X₁.IdealSheafData)
    (hL : ∀ l ≤ m,
      pullback_ideal_sheaf π Z ^ (m - l) * L l = (iterate_ideal_sheaf_1 k p l A).comap π)
    (n : ℕ) (hn : n ≤ m) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_center_condition h_loc_23664 hπ
    iterate_ideal_sheaf_1 k (π ≫ p) n (L 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        iterate_ideal_sheaf k (π ≫ p) (transform_ideal_sheaf π Z H) (n - l) (L l) := by
  let hsmooth : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_center_condition h_loc_23664 hπ
  show iterate_ideal_sheaf_1 k (π ≫ p) n (L 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        iterate_ideal_sheaf k (π ≫ p) (transform_ideal_sheaf π Z H) (n - l) (L l)
  have main : ∀ y : ↥X₁, ∃ V : X₁.affineOpens, y ∈ V.1 ∧
      (iterate_ideal_sheaf_1 k (π ≫ p) n (L 0)).ideal V ≤
        (⨆ l, ⨆ _ : l ≤ n,
            iterate_ideal_sheaf k (π ≫ p) (transform_ideal_sheaf π Z H) (n - l) (L l)).ideal V := by
    intro y
    by_cases hy : π.base y ∈ Z.support
    · exact boundary_transform_smooth_condition
        k p π Z H E h_loc_23664 h_mem_1333 hπ A m L hL n hn y hy
    · have h_loc_1835 : y ∈ π ⁻¹ᵁ (Z.support.compl) := hy
      have : IsIso (π ∣_ (Z.support.compl)) :=
        is_iso_off_center hπ (Z.support.compl) (fun x hx => hx)
      obtain ⟨V, hyV, hVW, heq⟩ :=
        smooth_restriction_of_iso_1 k p π (Z.support.compl) y h_loc_1835 n A
      refine ⟨V, hyV, ?_⟩
      have h_le_6567 : (pullback_ideal_sheaf π Z).ideal V = ⊤ :=
        ideal_eq_top_of_restrict_eq_top _ V.2
          (restrict_exceptional_off_center π Z (V : X₁.Opens) hVW)
      have h_loc_21044 : ∀ l, l ≤ m →
          (L l).ideal V = ((iterate_ideal_sheaf_1 k p l A).comap π).ideal V := by
        intro l hl
        have hx : (pullback_ideal_sheaf π Z ^ (m - l) * L l).ideal V
            = ((iterate_ideal_sheaf_1 k p l A).comap π).ideal V := by rw [hL l hl]
        have hmul : (pullback_ideal_sheaf π Z ^ (m - l) * L l).ideal V
            = (pullback_ideal_sheaf π Z ^ (m - l)).ideal V * (L l).ideal V := by
          simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
        rw [hmul, pow_ideal_affine, h_le_6567, Ideal.top_pow, Ideal.top_mul] at hx
        exact hx
      have h0 : (L 0).ideal V = (A.comap π).ideal V := by
        have h_loc_19828 := h_loc_21044 0 (Nat.zero_le m)
        rwa [iterate_absolute_ideal_sheaf_zero] at h_loc_19828
      have exists_square_parameter_configuration : (iterate_ideal_sheaf_1 k (π ≫ p) n (L 0)).ideal V = (L n).ideal V := by
        rw [iterate_ideal_sheaf_apply, h0,
          ← iterate_ideal_sheaf_apply k (π ≫ p) n (A.comap π) V, ← heq, ← h_loc_21044 n hn]
      rw [exists_square_parameter_configuration]
      have hmono := Scheme.IdealSheafData.le_def.mp (le_iSup₂ (f := fun l (_ : l ≤ n) =>
        iterate_ideal_sheaf k (π ≫ p) (transform_ideal_sheaf π Z H) (n - l) (L l)) n
        (le_refl n)) V
      rwa [Nat.sub_self, iterate_ideal_sheaf_zero] at hmono
  exact ideal_le_of_affine_locally_le main

end SchemeGeometry_7
