import Mathlib
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.PullbackChart_M53536
import R.CompAppTopApply_M28711
import R.CompAppTopApply_M30696
import R.SmoothCompOfCenterCondition_M40120
import R.PullbackChartCoordinateDivisor_M58397
import R.LaurentCoefficientBound_M09965
import R.BlowupChartCoordinateApply_M68617
import R.ExistsLocalSectionRefinement_M69369
import R.NotMemSupportOfRestrictEqTop_M78761
import R.TransformBoundaryLength_M82921
import R.RestrictCoordinateIdeal_M86799
import R.ExistsGeometricBoundOfGenerators_M86160
import R.ExistsGeometricBoundOfGenerators_M88175
import R.EtaleCoordinateChart_M97060
import R.ExistsAffineOpenSubset_M61815
import R.FiniteDerivationApply_M83289
import R.OpenLePreimageTop_M26590
import R.ComapIdealOnImage_M07719
import R.LeIdealTransform_M25312
import R.IterateIdealSheafAffine_M74765
import R.SmoothPullbackDifferentialIdeal_M29073
import R.MemSupportComapOfMemSupport_M17658
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7

private theorem ideal_mul_on_affine {Y : Scheme.{u}} (A B : Y.IdealSheafData) (V : Y.affineOpens) :
    (A * B).ideal V = A.ideal V * B.ideal V := rfl

private theorem ideal_pow_apply {Y : Scheme.{u}} (A : Y.IdealSheafData) (n : ℕ)
    (V : Y.affineOpens) : (A ^ n).ideal V = A.ideal V ^ n :=
  congrFun (Scheme.IdealSheafData.ideal_pow A n) V

private theorem top_ideal_affine {Y : Scheme.{u}} (V : Y.affineOpens) :
    (⊤ : Y.IdealSheafData).ideal V = ⊤ := by simp

private theorem restrict_ideal_top {Y : Scheme.{u}} (V : Y.Opens) :
    restrict_ideal_sheaf (⊤ : Y.IdealSheafData) V = ⊤ := Scheme.IdealSheafData.comap_top _

private theorem ideal_le_of_affine_restriction {Y : Scheme.{u}} {A B : Y.IdealSheafData} (h : A ≤ B)
    (V : Y.affineOpens) : A.ideal V ≤ B.ideal V := h V

private theorem ideal_map_congr {R S : Type u} [CommRing R] [CommRing S] {F G : Type u}
    [FunLike F R S] [RingHomClass F R S] [FunLike G R S] [RingHomClass G R S]
    (f : F) (g : G) (h : ∀ x, f x = g x) (I : Ideal R) :
    Ideal.map f I = Ideal.map g I := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, h x]
    exact Ideal.mem_map_of_mem _ hx
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, ← h x]
    exact Ideal.mem_map_of_mem _ hx

private theorem ideal_iteration_morphism_congr (k : Type u) [CommRing k]
    [IsNoetherianRing k] {Y : Scheme.{u}} {q q' : Y ⟶ Spec (CommRingCat.of k)}
    [LocallyOfFiniteType q] [LocallyOfFiniteType q'] (h : q = q') (P : Y.IdealSheafData) (r : ℕ)
    (I : Y.IdealSheafData) :
    iterate_ideal_sheaf k q P r I = iterate_ideal_sheaf k q' P r I := by
  subst h
  rfl

theorem smooth_restriction_of_iso (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [AlgebraicGeometry.Smooth (π ≫ p)] (W : X.Opens)
    [IsIso (AlgebraicGeometry.morphismRestrict π W)] (x₁ : ↥X₁) (hx₁ : x₁ ∈ π ⁻¹ᵁ W)
    (a : ℕ) (P K : X.IdealSheafData) :
    ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧ V.1 ≤ π ⁻¹ᵁ W ∧
      ((iterate_ideal_sheaf k p P a K).comap π).ideal V =
        (iterate_ideal_sheaf k (π ≫ p) (P.comap π) a (K.comap π)).ideal V := by
  obtain ⟨⟨V, h_loc_11180⟩, hxV, hVU⟩ :
      ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧ V.1 ≤ π ⁻¹ᵁ W := by
    apply AlgebraicGeometry.Scheme.exists_affine_open_subset
    exact hx₁
  refine ⟨⟨V, h_loc_11180⟩, hxV, hVU, ?_⟩
  have : IsOpenImmersion (π ∣_ W) := inferInstance
  have : LocallyOfFiniteType (W.ι ≫ p) := inferInstance
  have : LocallyOfFiniteType ((π ∣_ W) ≫ (W.ι ≫ p)) := inferInstance
  have : LocallyOfFiniteType ((π ⁻¹ᵁ W).ι ≫ (π ≫ p)) := inferInstance
  have hq : (π ∣_ W) ≫ (W.ι ≫ p) = (π ⁻¹ᵁ W).ι ≫ (π ≫ p) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
  have hP : (P.comap W.ι).comap (π ∣_ W) = (P.comap π).comap (π ⁻¹ᵁ W).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  have hKc : (K.comap W.ι).comap (π ∣_ W) = (K.comap π).comap (π ⁻¹ᵁ W).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  have e1 : ((iterate_ideal_sheaf k p P a K).comap π).comap (π ⁻¹ᵁ W).ι
      = ((iterate_ideal_sheaf k p P a K).comap W.ι).comap (π ∣_ W) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  have e2 : ((iterate_ideal_sheaf k p P a K).comap W.ι).comap (π ∣_ W)
      = (iterate_ideal_sheaf k (W.ι ≫ p) (P.comap W.ι) a (K.comap W.ι)).comap (π ∣_ W) := by
    rw [iterate_ideal_comap k p W.ι P K a]
  have spe_100 : (iterate_ideal_sheaf k (W.ι ≫ p) (P.comap W.ι) a (K.comap W.ι)).comap (π ∣_ W)
      = iterate_ideal_sheaf k ((π ∣_ W) ≫ (W.ι ≫ p)) ((P.comap W.ι).comap (π ∣_ W)) a
          ((K.comap W.ι).comap (π ∣_ W)) :=
    iterate_ideal_comap k (W.ι ≫ p) (π ∣_ W) (P.comap W.ι)
      (K.comap W.ι) a
  have finite_prime_condition_of_max_valuation_diff : iterate_ideal_sheaf k ((π ∣_ W) ≫ (W.ι ≫ p)) ((P.comap W.ι).comap (π ∣_ W)) a
        ((K.comap W.ι).comap (π ∣_ W))
      = iterate_ideal_sheaf k ((π ⁻¹ᵁ W).ι ≫ (π ≫ p)) ((P.comap π).comap (π ⁻¹ᵁ W).ι) a
          ((K.comap π).comap (π ⁻¹ᵁ W).ι) := by
    rw [hP, hKc]
    exact ideal_iteration_morphism_congr k hq _ _ _
  have integral_polynomial_hypothesis_of_aux_conditions : (iterate_ideal_sheaf k (π ≫ p) (P.comap π) a (K.comap π)).comap (π ⁻¹ᵁ W).ι
      = iterate_ideal_sheaf k ((π ⁻¹ᵁ W).ι ≫ (π ≫ p)) ((P.comap π).comap (π ⁻¹ᵁ W).ι) a
          ((K.comap π).comap (π ⁻¹ᵁ W).ι) :=
    iterate_ideal_comap k (π ≫ p) (π ⁻¹ᵁ W).ι (P.comap π) (K.comap π) a
  have h_loc_3471 : restrict_ideal_sheaf ((iterate_ideal_sheaf k p P a K).comap π) (π ⁻¹ᵁ W)
      = restrict_ideal_sheaf (iterate_ideal_sheaf k (π ≫ p) (P.comap π) a (K.comap π)) (π ⁻¹ᵁ W) :=
    e1.trans (e2.trans (spe_100.trans (finite_prime_condition_of_max_valuation_diff.trans integral_polynomial_hypothesis_of_aux_conditions.symm)))
  exact affine_ideal_eq_of_restrict_eq _ _ ⟨V, h_loc_11180⟩ (SchemeGeometry_7.restrict_eq_of_le_1 hVU h_loc_3471)

theorem boundary_transform_local_condition (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (ideal_subscheme_inclusion π Z H)]
    (h_loc_23664 : boundary_resolution_condition p Z (H :: E)) (h_mem_1333 : H ≤ Z) (hπ : ideal_morphism_condition π Z)
    (K : X.IdealSheafData) (c : ℕ) (hK : K ≤ Z ^ c) (a : ℕ) (ha : a ≤ c)
    (x₁ : ↥X₁) (hx₁ : π.base x₁ ∈ Z.support) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_center_condition h_loc_23664 hπ
    ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      ((iterate_ideal_sheaf k p H a K).comap π).ideal V ≤
        (pullback_ideal_sheaf π Z ^ (c - a) *
            iterate_ideal_sheaf k (π ≫ p) (transform_ideal_sheaf π Z H) a
              (controlled_transform π Z K c hπ hK)).ideal V := by
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_center_condition h_loc_23664 hπ
  obtain ⟨threshold_subspace_1, h_mem_1962, m, c0, S, aH, adjoint_intertwining_eq, h_diff, h_arg_2950, h_arg_10767, -, -, -, -⟩ :=
    h_loc_23664.exists_boundary_cons_chart hx₁
  obtain ⟨⟨U, h_loc_14748⟩, hxU, h_arg_13299⟩ :
      ∃ V : X.affineOpens, π.base x₁ ∈ V.1 ∧ V.1 ≤ threshold_subspace_1 := by
    apply AlgebraicGeometry.Scheme.exists_affine_open_subset
    exact h_mem_1962
  let c1 : EtaleCoordinateChart p U m := c0.exists_algebraically_closed_lift h_arg_13299
  have map_zeta_ratio : restrict_ideal_sheaf Z U = c1.coordinate_stratum_ideal_1 S :=
    restrict_coordinate_ideal h_arg_13299 c0 Z S h_diff
  have h_mem_1996 : x₁ ∈ π ⁻¹ᵁ U := hxU
  obtain ⟨s, hsS, h_arg_13117⟩ := ideal_morphism_restrict π c1 S hπ map_zeta_ratio x₁ h_mem_1996
  let constantZero_1 : PullbackChart π c1 S s := blowup_chart_data π c1 S hπ map_zeta_ratio s hsS
  have h_mem_2231 : x₁ ∈ constantZero_1.domain := h_arg_13117
  obtain ⟨vanish_of_mul_vec_eq_zero, h_arg_8065, h_arg_7612, h_arg_9106⟩ := constantZero_1.exists_affine_chart_neighborhood x₁ h_mem_2231
  let B : PullbackChart π c1 S s := constantZero_1.exi_100 vanish_of_mul_vec_eq_zero h_arg_8065
  have hdom : B.domain = vanish_of_mul_vec_eq_zero := PullbackChart.refined_chart_domain constantZero_1 vanish_of_mul_vec_eq_zero h_arg_8065
  have h_loc_22940 : IsAffineOpen B.domain := by rw [hdom]; exact h_arg_7612
  have h_mem_1264 : x₁ ∈ B.domain := by rw [hdom]; exact h_arg_9106
  have h_loc_14366 : restrict_ideal_sheaf (pullback_ideal_sheaf π Z) B.domain = B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {s} :=
    B.restrict_pullback_eq_stratum_ideal Z hsS map_zeta_ratio
  have h_loc_13067 : (pullback_ideal_sheaf π Z).ideal ⟨B.domain, h_loc_22940⟩
      = Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s} := by
    have h := EtaleCoordinateChart.ideal_eq_span_coordinates B.exists_chart_for_parameter_fiber h_loc_22940 (pullback_ideal_sheaf π Z) {s} h_loc_14366
    simpa using h
  refine ⟨⟨B.domain, h_loc_22940⟩, h_mem_1264, ?_⟩
  have le_exp_mul_prod : restrict_ideal_sheaf (transform_ideal_sheaf π Z H) B.domain = ⊤ →
      ((iterate_ideal_sheaf k p H a K).comap π).ideal ⟨B.domain, h_loc_22940⟩ ≤
        (pullback_ideal_sheaf π Z ^ (c - a) *
            iterate_ideal_sheaf k (π ≫ p) (transform_ideal_sheaf π Z H) a
              (controlled_transform π Z K c hπ hK)).ideal ⟨B.domain, h_loc_22940⟩ := by
    intro hST
    have h_loc_7451 : restrict_ideal_sheaf (transform_ideal_sheaf π Z H) B.domain
        = restrict_ideal_sheaf (⊤ : X₁.IdealSheafData) B.domain := by
      rw [hST, restrict_ideal_top]
    have h_loc_5942 : (transform_ideal_sheaf π Z H).ideal ⟨B.domain, h_loc_22940⟩ = ⊤ :=
      (affine_ideal_eq_of_restrict_eq _ _ ⟨B.domain, h_loc_22940⟩ h_loc_7451).trans (top_ideal_affine _)
    have h1 : (iterate_ideal_sheaf k p H a K).ideal ⟨U, h_loc_14748⟩ ≤
        (iterate_ideal_sheaf_1 k p a K).ideal ⟨U, h_loc_14748⟩ :=
      ideal_le_of_affine_restriction (relative_iterate_le_absolute_iterate k p H a K) _
    have h2 : ((iterate_ideal_sheaf k p H a K).comap π).ideal ⟨B.domain, h_loc_22940⟩ ≤
        ((iterate_ideal_sheaf_1 k p a K).comap π).ideal ⟨B.domain, h_loc_22940⟩ := by
      rw [Scheme.IdealSheafData.comap_ideal_affine (iterate_ideal_sheaf k p H a K) π
          ⟨U, h_loc_14748⟩ ⟨B.domain, h_loc_22940⟩ B.domain_le_preimage,
        Scheme.IdealSheafData.comap_ideal_affine (iterate_ideal_sheaf_1 k p a K) π
          ⟨U, h_loc_14748⟩ ⟨B.domain, h_loc_22940⟩ B.domain_le_preimage]
      exact Ideal.map_mono h1
    have h3 := smooth_blowup_boundary k p π Z (H :: E) h_loc_23664 hπ
      K c hK a ha
    refine le_trans h2 (le_trans (ideal_le_of_affine_restriction h3 ⟨B.domain, h_loc_22940⟩) (le_of_eq ?_))
    rw [ideal_mul_on_affine, ideal_mul_on_affine, iterate_ideal_sheaf_affine, iterate_ideal_sheaf_apply,
      h_loc_5942, iterate_transform_top]
  cases h_mem_2390 : aH with
  | none =>
      have h_le_936 : restrict_ideal_sheaf H U = ⊤ := restrict_eq_top_of_le H h_arg_13299 (h_arg_2950 h_mem_2390)
      exact le_exp_mul_prod (B.transform_restrict_eq_top Z H h_le_936)
  | some t =>
      have h_le_936 : restrict_ideal_sheaf H U = c1.coordinate_stratum_ideal_1 {t} :=
        restrict_coordinate_ideal h_arg_13299 c0 H {t} (h_arg_10767 t h_mem_2390)
      by_cases polynomial_criterion_of_level_bounds : t = s
      · subst polynomial_criterion_of_level_bounds
        exact le_exp_mul_prod (B.transform_pivot_ideal_eq_top Z H hsS map_zeta_ratio h_le_936)
      · have htS : t ∈ S :=
          coordinate_center_containment h_loc_14748 c1 Z H S t h_mem_1333 h_le_936 map_zeta_ratio (π.base x₁) hxU hx₁
        have h_loc_22372 : restrict_ideal_sheaf (transform_ideal_sheaf π Z H) B.domain = B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {t} :=
          B.pullback_chart_coordinate_divisor Z H hsS map_zeta_ratio t htS polynomial_criterion_of_level_bounds h_le_936
        have h_loc_6394 : H.ideal ⟨U, h_loc_14748⟩ = Ideal.span {c1.exists_geometric_bound_of_generators t} := by
          have h := EtaleCoordinateChart.ideal_eq_span_coordinates c1 h_loc_14748 H {t} h_le_936
          simpa using h
        have h_loc_9073 : (transform_ideal_sheaf π Z H).ideal ⟨B.domain, h_loc_22940⟩
            = Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators t} := by
          have h := EtaleCoordinateChart.ideal_eq_span_coordinates B.exists_chart_for_parameter_fiber h_loc_22940 (transform_ideal_sheaf π Z H) {t} h_loc_22372
          simpa using h
        let derivation_relation_of_algebraicity : Algebra k Γ(X, U) := sections_algebra k p U
        let entry_polynomial_condition : Algebra k Γ(X₁, B.domain) := sections_algebra k (π ≫ p) B.domain
        have hcomm : ∀ r : k,
            (π.appLE U B.domain B.domain_le_preimage).hom (base_to_sections_map_1 k p U r)
              = base_to_sections_map_1 k (π ≫ p) B.domain r :=
          map_base_section k p π U B.domain B.domain_le_preimage
        let φ : Γ(X, U) →ₐ[k] Γ(X₁, B.domain) :=
          { toRingHom := (π.appLE U B.domain B.domain_le_preimage).hom
            commutes' := hcomm }
        have hφ : ∀ x, φ x = (π.appLE U B.domain B.domain_le_preimage).hom x := fun _ => rfl
        have h_loc_3451 : ∀ I : Ideal Γ(X, U),
            Ideal.map φ I = Ideal.map (π.appLE U B.domain B.domain_le_preimage).hom I :=
          fun I => ideal_map_congr φ (π.appLE U B.domain B.domain_le_preimage).hom hφ I
        have h_loc_22727 : ∀ i : ULift.{u} (Fin m),
            @PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i
              = c1.exists_geometric_bound_of_generators i.down :=
          fun i => EtaleCoordinateChart.etale_coordinate_ulift c1 i.down
        have h_loc_23505 : ∀ i : ULift.{u} (Fin m),
            @PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _ B.exists_chart_for_parameter_fiber.algebra i
              = B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators i.down :=
          fun i => EtaleCoordinateChart.etale_coordinate_ulift B.exists_chart_for_parameter_fiber i.down
        have h_loc_11347 : @PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra
            (ULift.up t) = c1.exists_geometric_bound_of_generators t := EtaleCoordinateChart.etale_coordinate_ulift c1 t
        have h_loc_5519 : @PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.exists_chart_for_parameter_fiber.algebra (ULift.up t) = B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators t :=
          EtaleCoordinateChart.etale_coordinate_ulift B.exists_chart_for_parameter_fiber t
        have h_loc_9843 : @PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.exists_chart_for_parameter_fiber.algebra (ULift.up s) = B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s :=
          EtaleCoordinateChart.etale_coordinate_ulift B.exists_chart_for_parameter_fiber s
        have combine_arithmetic_bounds : ∀ i ∈ lifted_coordinate_subset m S, i ≠ (ULift.up s : ULift.{u} (Fin m)) →
            φ (@PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i) =
              (@PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                  B.exists_chart_for_parameter_fiber.algebra i) *
                (@PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                  B.exists_chart_for_parameter_fiber.algebra (ULift.up s)) := by
          intro i hi eva_108
          rw [h_loc_22727 i, h_loc_23505 i, h_loc_23505 (ULift.up s), hφ]
          exact B.blowup_coordinate_mul_pivot i.down (down_mem_of_mem_lift hi)
            (fun h => eva_108 (congrArg ULift.up h))
        have homogeneous_component_eq_self_1 : φ (@PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra
              (ULift.up s))
            = @PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _ B.exists_chart_for_parameter_fiber.algebra
              (ULift.up s) := by
          rw [h_loc_22727 (ULift.up s), h_loc_23505 (ULift.up s), hφ]
          exact B.chart_iso_preserves_generators
        have hout : ∀ i ∉ lifted_coordinate_subset m S,
            φ (@PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i) =
              @PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                B.exists_chart_for_parameter_fiber.algebra i := by
          intro i hi
          rw [h_loc_22727 i, h_loc_23505 i, hφ]
          exact B.blowup_coordinate_pullback i.down (fun h => hi (up_mem_lifted_finset h))
        have hnzd : (@PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.exists_chart_for_parameter_fiber.algebra (ULift.up s)) ∈ nonZeroDivisors Γ(X₁, B.domain) := by
          rw [h_loc_9843]
          exact coordinate_mem_non_zero_divisors h_loc_22940 B.exists_chart_for_parameter_fiber s
        have blo_104 : Ideal.map φ (K.ideal ⟨U, h_loc_14748⟩) ≤
            Ideal.span {(@PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                B.exists_chart_for_parameter_fiber.algebra (ULift.up s)) ^ c} *
              (controlled_transform π Z K c hπ hK).ideal ⟨B.domain, h_loc_22940⟩ := by
          rw [h_loc_9843, h_loc_3451]
          refine le_of_eq ?_
          rw [← Ideal.span_singleton_pow, ← h_loc_13067, ← ideal_pow_apply, ← ideal_mul_on_affine,
            exceptional_pow_mul_controlled_transform π Z K c hπ hK]
          exact (Scheme.IdealSheafData.comap_ideal_affine K π ⟨U, h_loc_14748⟩
            ⟨B.domain, h_loc_22940⟩ B.domain_le_preimage).symm
        have key := @PolynomialGeometry.coordinate_map_on_distinguished_indices k _ (ULift.{u} (Fin m))
          (Classical.decEq (ULift.{u} (Fin m)))
          Γ(X, U) _ (sections_algebra k p U) c1.algebra c1.etale_chart_is_scalar_tower
          (c1.formally_etale_of_affine_chart h_loc_14748)
          Γ(X₁, B.domain) _ (sections_algebra k (π ≫ p) B.domain) B.exists_chart_for_parameter_fiber.algebra
          B.exists_chart_for_parameter_fiber.etale_chart_is_scalar_tower (B.exists_chart_for_parameter_fiber.formally_etale_of_affine_chart h_loc_22940)
          φ (lifted_coordinate_subset m S) (ULift.up s) _
          combine_arithmetic_bounds homogeneous_component_eq_self_1 hout (up_mem_lifted_finset hsS) hnzd (ULift.up t) (up_mem_lifted_finset htS)
          (fun h => polynomial_criterion_of_level_bounds (congrArg ULift.down h))
          (K.ideal ⟨U, h_loc_14748⟩) ((controlled_transform π Z K c hπ hK).ideal ⟨B.domain, h_loc_22940⟩)
          c blo_104 a ha
        rw [h_loc_11347, h_loc_9843, h_loc_5519, h_loc_3451] at key
        rw [Scheme.IdealSheafData.comap_ideal_affine (iterate_ideal_sheaf k p H a K) π
            ⟨U, h_loc_14748⟩ ⟨B.domain, h_loc_22940⟩ B.domain_le_preimage,
          iterate_ideal_sheaf_affine, h_loc_6394, ideal_mul_on_affine, ideal_pow_apply, h_loc_13067,
          iterate_ideal_sheaf_affine, h_loc_9073, Ideal.span_singleton_pow]
        exact key

theorem transform_boundary_subscheme (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (ideal_subscheme_inclusion π Z H)]
    (h_loc_23664 : boundary_resolution_condition p Z (H :: E)) (h_mem_1333 : H ≤ Z) (hπ : ideal_morphism_condition π Z)
    (K : X.IdealSheafData) (c : ℕ) (hK : K ≤ Z ^ c) (a : ℕ) (ha : a ≤ c) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_center_condition h_loc_23664 hπ
    (iterate_ideal_sheaf k p H a K).comap π ≤
      pullback_ideal_sheaf π Z ^ (c - a) *
        iterate_ideal_sheaf k (π ≫ p) (transform_ideal_sheaf π Z H) a
          (controlled_transform π Z K c hπ hK) := by
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_center_condition h_loc_23664 hπ
  refine ideal_le_of_affine_locally_le ?_
  intro y
  by_cases hy : π.base y ∈ Z.support
  · exact boundary_transform_local_condition k p π Z H E h_loc_23664 h_mem_1333 hπ K c hK a ha
      y hy
  · have : IsIso (π ∣_ Z.support.compl) :=
      is_iso_off_center hπ Z.support.compl (fun x hx => hx)
    have h_loc_1835 : y ∈ π ⁻¹ᵁ Z.support.compl := hy
    obtain ⟨V, hyV, hVW, heq⟩ :=
      smooth_restriction_of_iso k p π Z.support.compl y h_loc_1835 a H K
    have h_loc_14686 : restrict_ideal_sheaf (pullback_ideal_sheaf π Z) V.1
        = restrict_ideal_sheaf (⊤ : X₁.IdealSheafData) V.1 := by
      rw [restrict_exceptional_off_center π Z V.1 hVW, restrict_ideal_top]
    have h_le_6567 : (pullback_ideal_sheaf π Z).ideal V = ⊤ :=
      (affine_ideal_eq_of_restrict_eq _ _ V h_loc_14686).trans (top_ideal_affine _)
    have h_loc_8624 : (transform_ideal_sheaf π Z H).ideal V = (H.comap π).ideal V :=
      affine_ideal_eq_of_restrict_eq _ _ V
        (restrict_transform_off_center_1 π Z H V.1 hVW)
    have h_loc_5577 : (controlled_transform π Z K c hπ hK).ideal V = (K.comap π).ideal V := by
      have h := congrArg (fun A : X₁.IdealSheafData => A.ideal V)
        (exceptional_pow_mul_controlled_transform π Z K c hπ hK)
      simp only [ideal_mul_on_affine, ideal_pow_apply, h_le_6567] at h
      rw [← Ideal.one_eq_top, one_pow, one_mul] at h
      exact h
    have h_le_4222 : (pullback_ideal_sheaf π Z ^ (c - a) *
          iterate_ideal_sheaf k (π ≫ p) (transform_ideal_sheaf π Z H) a
            (controlled_transform π Z K c hπ hK)).ideal V
        = (iterate_ideal_sheaf k (π ≫ p) (H.comap π) a (K.comap π)).ideal V := by
      rw [ideal_mul_on_affine, ideal_pow_apply, h_le_6567, ← Ideal.one_eq_top, one_pow, one_mul,
        iterate_ideal_sheaf_affine, iterate_ideal_sheaf_affine, h_loc_8624, h_loc_5577]
    exact ⟨V, hyV, le_of_eq (heq.trans h_le_4222.symm)⟩

theorem smooth_boundary_transform (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (ideal_subscheme_inclusion π Z H)]
    (h_loc_23664 : boundary_resolution_condition p Z (H :: E)) (h_mem_1333 : H ≤ Z) (hπ : ideal_morphism_condition π Z)
    (K : X.IdealSheafData) (c : ℕ) (hK : K ≤ Z ^ c) (a : ℕ) (ha : a ≤ c)
    (h_mem_505 : iterate_ideal_sheaf k p H a K ≤ Z ^ (c - a)) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_center_condition h_loc_23664 hπ
    controlled_transform π Z (iterate_ideal_sheaf k p H a K) (c - a) hπ h_mem_505 ≤
      iterate_ideal_sheaf k (π ≫ p) (transform_ideal_sheaf π Z H) a
        (controlled_transform π Z K c hπ hK) := by
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_center_condition h_loc_23664 hπ
  have h_loc_9028 : ideal_sheaf_condition_3 (pullback_ideal_sheaf π Z) := hπ.1
  refine (h_loc_9028.pow (c - a)).ideal_mul_le_mul_cancel_left ?_
  rw [exceptional_pow_mul_controlled_transform π Z (iterate_ideal_sheaf k p H a K) (c - a) hπ h_mem_505]
  exact transform_boundary_subscheme k p π Z H E h_loc_23664 h_mem_1333 hπ K c hK
    a ha

end SchemeGeometry_7
