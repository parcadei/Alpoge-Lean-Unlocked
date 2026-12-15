import Mathlib
import R.LiftUnique_M92452
import R.CompBaseApply_M09175
import R.TransformEqComapConstruction_M47406
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.PullbackChart_M53536
import R.CompAppTopApply_M28711
import R.SmoothCompOfCenterCondition_M40120
import R.PullbackChartCoordinateDivisor_M58397
import R.LaurentCoefficientBound_M09965
import R.BlowupChartCoordinateApply_M68617
import R.RestrictCoordinateIdeal_M86799
import R.ExistsGeometricBoundOfGenerators_M86160
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.MemBasicOpenIffNotMemPrime_M04562
import R.IdealSpanRestrict_M32175
import R.CoordinateIdealSpanRestriction_M33473
import R.ExistsAffineOpenSubset_M61815
import R.IdealBoundaryOfSmoothCenter_M97966
import R.BlowupBoundaryTransform_M78106
import R.OpenLePreimageTop_M26590
import R.NotMemSupportOfRestrictTop_M90830
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.MemSupportComapOfMemSupport_M17658
import R.OrderLocusSubsetSupport_M99909
import R.MatrixMeasureMulLe_M80962
import R.ChartCoordinateConditionIff_M88869
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry_7

section atlas_exponent_condition

variable (k : Type u) [Field k] {P₁ : Scheme.{u}} (q : P₁ ⟶ Spec (CommRingCat.of k))
  [LocallyOfFiniteType q]

def marked_ideal_condition_at_1 (A₁ : P₁.IdealSheafData) (m : ℕ) (H₁ : P₁.IdealSheafData) (x : P₁) : Prop :=
  ∃ U : P₁.Opens, IsAffineOpen U ∧ x ∈ U ∧
    ((Disjoint (order_at_least_locus A₁ m) (U : Set ↥P₁) ∧ restrict_ideal_sheaf H₁ U = ⊤) ∨
      (∃ (n : ℕ) (c : EtaleCoordinateChart q U n) (j : Fin n),
        restrict_ideal_sheaf H₁ U = c.coordinate_stratum_ideal_1 {j} ∧ etale_coordinate_condition k q A₁ m c j))

theorem ideal_sheaf_order_iff_forall (A₁ : P₁.IdealSheafData) (m : ℕ)
    (H₁ : P₁.IdealSheafData) :
    ideal_sheaf_order_condition_1 k q A₁ m H₁ ↔ ∀ x : P₁, marked_ideal_condition_at_1 k q A₁ m H₁ x :=
  Iff.rfl

end atlas_exponent_condition

section Transport

private theorem ideal_sheaf_ext_affine {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (h : ∀ V : Y.affineOpens, A.ideal V = B.ideal V) : A = B :=
  Scheme.IdealSheafData.ext (funext h)

private theorem ideal_mul_le_right_2 {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I * J ≤ J := by
  rw [ideal_sheaf_le_iff_stalk_le]
  intro x
  rw [ideal_sheaf_stalk_mul]
  exact Ideal.mul_le.2 fun r _ s hs => Ideal.mul_mem_left _ _ hs

private theorem ideal_sheaf_mul_le_left {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I * J ≤ I := by
  rw [ideal_sheaf_le_iff_stalk_le]
  intro x
  rw [ideal_sheaf_stalk_mul]
  exact Ideal.mul_le.2 fun r hr s _ => Ideal.mul_mem_right _ _ hr

private theorem restrict_le_of_open_le {X : Scheme.{u}} {I J : X.IdealSheafData}
    {U V : X.Opens} (hVU : V ≤ U) (h : restrict_ideal_sheaf I U ≤ restrict_ideal_sheaf J U) :
    restrict_ideal_sheaf I V ≤ restrict_ideal_sheaf J V := by
  have hI : ∀ K : X.IdealSheafData,
      restrict_ideal_sheaf K V = (restrict_ideal_sheaf K U).comap (X.homOfLE hVU) := by
    intro K
    rw [restrict_ideal_sheaf_eq_comap_1, restrict_ideal_sheaf_eq_comap_1, ← Scheme.IdealSheafData.comap_comp,
      Scheme.homOfLE_ι]
  rw [hI I, hI J]
  exact Scheme.IdealSheafData.comap_mono _ h

private theorem bounded_subalgebra_of_top {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    (hqc : QuasiCompact (ideal_locus_morphism F T)) (hF : F = ⊤) :
    bounded_star_subalgebra F T = T := by
  have := hqc
  refine ideal_sheaf_ext_affine (fun V => ?_)
  refine bounded_subalgebra_ideal_of_unit F T V 1 ?_ isUnit_one
  rw [hF]
  simp

private theorem restrict_transform_eq_comap {P P₁ : Scheme.{u}} (π : P₁ ⟶ P)
    (Z H : P.IdealSheafData) [QuasiCompact (ideal_subscheme_inclusion π Z H)] (V : P.Opens)
    (h_loc_11800 : Z.comap ((π ⁻¹ᵁ V).ι ≫ π) = ⊤) :
    restrict_ideal_sheaf (transform_ideal_sheaf π Z H) (π ⁻¹ᵁ V) = restrict_ideal_sheaf (H.comap π) (π ⁻¹ᵁ V) := by
  have hqc : QuasiCompact (ideal_locus_morphism (Z.comap ((π ⁻¹ᵁ V).ι ≫ π))
      (H.comap ((π ⁻¹ᵁ V).ι ≫ π))) := by
    rw [← ideal_subscheme_inclusion_eq]
    exact quasi_compact_subscheme_inclusion_restrict π Z H (π ⁻¹ᵁ V)
  have h_exists_135 : transform_ideal_sheaf ((π ⁻¹ᵁ V).ι ≫ π) Z H = H.comap ((π ⁻¹ᵁ V).ι ≫ π) := by
    rw [transform_eq_comap_construction]
    exact bounded_subalgebra_of_top _ _ hqc h_loc_11800
  rw [restrict_transform_ideal_sheaf π Z H (π ⁻¹ᵁ V), h_exists_135, restrict_ideal_sheaf_eq_comap_1,
    Scheme.IdealSheafData.comap_comp]

private noncomputable def etale_chart_of_restrict_iso {P P₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : P ⟶ Spec (CommRingCat.of k)} (π : P₁ ⟶ P) {V : P.Opens} {n : ℕ}
    (c : EtaleCoordinateChart p V n) [IsIso (π ∣_ V)] : EtaleCoordinateChart (π ≫ p) (π ⁻¹ᵁ V) n where
  map := (π ∣_ V) ≫ c.map
  scheme_relation := by
    rw [Category.assoc, c.scheme_relation, ← Category.assoc, morphismRestrict_ι, Category.assoc]
  scheme_compatibility_2 := by
    have := c.scheme_compatibility_2
    infer_instance

private theorem coordinate_stratum_ideal_comap {P P₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : P ⟶ Spec (CommRingCat.of k)} (π : P₁ ⟶ P) {V : P.Opens} {n : ℕ}
    (c : EtaleCoordinateChart p V n) [IsIso (π ∣_ V)] (T : Finset (Fin n)) :
    (etale_chart_of_restrict_iso π c).coordinate_stratum_ideal_1 T = (c.coordinate_stratum_ideal_1 T).comap (π ∣_ V) := by
  rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.coordinate_ideal_eq_comap]
  show (coordinate_ideal_sheaf k n T).comap ((π ∣_ V) ≫ c.map) = _
  rw [Scheme.IdealSheafData.comap_comp]

private theorem exists_local_order_chart {k : Type u} [Field k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    [AlgebraicGeometry.Smooth p] (A : X.IdealSheafData) (μ : ℕ) (H : X.IdealSheafData)
    (hH : ideal_sheaf_order_condition_1 k p A μ H) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n),
      restrict_ideal_sheaf H U = ⊤ ∨ ∃ j, restrict_ideal_sheaf H U = c.coordinate_stratum_ideal_1 {j} := by
  obtain ⟨U, hU, hxU, h_mem_2233⟩ := hH x
  rcases h_mem_2233 with ⟨-, htop⟩ | ⟨n, c, j, h_le_936, -⟩
  · obtain ⟨V, h_ne_212, hxV, hVU, h_loc_11180, ⟨is_adic_complete_span_singleton⟩⟩ := exists_affine_etale_chart_1 p x U hxU
    exact ⟨V, hxV, h_ne_212, is_adic_complete_span_singleton, Or.inl (restrict_eq_top_of_le H hVU htop)⟩
  · exact ⟨U, hxU, n, c, Or.inr ⟨j, h_le_936⟩⟩

private theorem singleton_boundary_of_order_condition {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] [AlgebraicGeometry.Smooth p]
    (A : X.IdealSheafData) (μ : ℕ) (H : X.IdealSheafData)
    (hH : ideal_sheaf_order_condition_1 k p A μ H) :
    ideal_sheaves_over_field p [H] := by
  rw [boundary_condition_iff]
  constructor
  · intro D hD
    simp only [List.mem_singleton] at hD
    subst hD
    exact field_condition_of_coordinate_stratum D
      (fun x => exists_local_order_chart p A μ D hH x)
  · intro x
    refine boundary_chart_criterion ?_
    obtain ⟨U, hxU, n, c, h_mem_2233⟩ := exists_local_order_chart p A μ H hH x
    rcases h_mem_2233 with htop | ⟨j, hj⟩
    · refine ⟨U, hxU, n, c, (fun _ => none), ?_, ?_, ?_⟩
      · intro i _ i' _ t h1 _
        simp at h1
      · intro i hi _
        have mul_vec_mem_kernel : i = 0 := Nat.lt_one_iff.mp hi
        subst mul_vec_mem_kernel
        simpa using htop
      · intro i _ t h
        simp at h
    · refine ⟨U, hxU, n, c, (fun i => match i with | 0 => some j | _ => none), ?_, ?_, ?_⟩
      · intro i hi i' hi' t _ _
        have e1 : i = 0 := Nat.lt_one_iff.mp hi
        have e2 : i' = 0 := Nat.lt_one_iff.mp hi'
        omega
      · intro i hi h
        have mul_vec_mem_kernel : i = 0 := Nat.lt_one_iff.mp hi
        subst mul_vec_mem_kernel
        exact absurd (show (some j : Option (Fin n)) = none from h) (by simp)
      · intro i hi t h
        have mul_vec_mem_kernel : i = 0 := Nat.lt_one_iff.mp hi
        subst mul_vec_mem_kernel
        have h_loc_6798 : j = t := Option.some.inj (show (some j : Option (Fin n)) = some t from h)
        subst h_loc_6798
        simpa using hj

theorem smooth_transition_ideal_order (k : Type u) [Field k] [CharZero k] {P P₁ : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (π : P₁ ⟶ P) [IsLocallyNoetherian P₁] [AlgebraicGeometry.Smooth (π ≫ p)]
    [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData) (E : List P.IdealSheafData)
    (int_109 : boundary_resolution_condition p Z E) (hπ : ideal_morphism_condition π Z) (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData)
    (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (trace_bound_of_entry_bounds : pullback_ideal_sheaf π Z ^ μ * A₁ = A.comap π) :
    (ideal_sheaf_transform k p A μ).comap π ≤
      pullback_ideal_sheaf π Z * ideal_sheaf_transform k (π ≫ p) A₁ μ := by
  have hA1 : controlled_transform π Z A μ hπ hA = A₁ :=
    (eq_controlled_transform π Z A μ hπ hA A₁ trace_bound_of_entry_bounds).symm
  have h : (iterate_ideal_sheaf_1 k p (μ - 1) A).comap π ≤
      pullback_ideal_sheaf π Z ^ (μ - (μ - 1)) *
        iterate_ideal_sheaf_1 k (π ≫ p) (μ - 1) (controlled_transform π Z A μ hπ hA) :=
    smooth_blowup_boundary k p π Z E int_109 hπ A μ hA (μ - 1)
      (Nat.sub_le μ 1)
  rw [hA1] at h
  have hμ1 : μ - (μ - 1) = 1 := by omega
  rw [hμ1, pow_one] at h
  rw [ideal_transform_eq_iterate, ideal_transform_eq_iterate]
  exact h

theorem smooth_boundary_transform_1 (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (int_109 : boundary_resolution_condition p Z E) (hπ : ideal_morphism_condition π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (trace_bound_of_entry_bounds : pullback_ideal_sheaf π Z ^ μ * A₁ = A.comap π) (y : P₁) (hy : y ∈ order_at_least_locus A₁ μ) :
    π.base y ∈ order_at_least_locus A μ := by
  by_contra hcon
  have hsucc : μ - 1 + 1 = μ := by omega
  have hz : ideal_order_at A (π.base y) ≤ ((μ - 1 : ℕ) : ℕ∞) := by
    rw [order_le_iff_not_mem_succ, hsucc]
    exact hcon
  have hA' : A ≤ Z ^ (μ - 1) := by
    refine le_trans hA ?_
    have ten_101 : Z ^ μ = Z ^ (μ - 1) * Z := by
      rw [← pow_succ]
      congr 1
      omega
    rw [ten_101]
    exact ideal_sheaf_mul_le_left _ _
  have h_loc_3274 : pullback_ideal_sheaf π Z * A₁ = controlled_transform π Z A (μ - 1) hπ hA' := by
    refine eq_controlled_transform π Z A (μ - 1) hπ hA' _ ?_
    calc pullback_ideal_sheaf π Z ^ (μ - 1) * (pullback_ideal_sheaf π Z * A₁)
        = pullback_ideal_sheaf π Z ^ (μ - 1 + 1) * A₁ := by rw [pow_succ, mul_assoc]
      _ = A.comap π := by rw [hsucc]; exact trace_bound_of_entry_bounds
  have h1 := blowup_boundary_transform k p π Z E int_109 hπ A (μ - 1) hA' (π.base y) hz y rfl
  rw [← h_loc_3274] at h1
  have hle : pullback_ideal_sheaf π Z * A₁ ≤ A₁ := ideal_mul_le_right_2 _ _
  have h2 : ideal_order_at A₁ y ≤ ((μ - 1 : ℕ) : ℕ∞) := le_trans (ideal_order_antitone_2 hle y) h1
  rw [order_le_iff_not_mem_succ, hsucc] at h2
  exact h2 hy

theorem boundary_resolution_order_compat (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (Z : P.IdealSheafData) (E : List P.IdealSheafData)
    (int_109 : boundary_resolution_condition p Z E) (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hsupp : (Z.support : Set ↥P) ⊆ order_at_least_locus A μ) (H : P.IdealSheafData)
    (hH : ideal_sheaf_order_condition_1 k p A μ H) :
    H ≤ Z := by
  have h1 : (Z.support : Set ↥P) ⊆ (H.support : Set ↥P) :=
    hsupp.trans (hH.order_locus_subset_support hμ)
  have h2 : (Z.support : Set ↥P) ⊆ order_at_least_locus H 1 := by
    intro x hx
    rw [order_one_locus_iff_support]
    exact h1 hx
  have h3 := ideal_boundary_of_smooth_center p Z H E int_109 1 h2
  rwa [pow_one] at h3

theorem boundary_transform_compatibility (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (int_109 : boundary_resolution_condition p Z E) (hπ : ideal_morphism_condition π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (trace_bound_of_entry_bounds : pullback_ideal_sheaf π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (ideal_subscheme_inclusion π Z H)] {U' : P.Opens} (hU' : IsAffineOpen U')
    {m : ℕ} (c : EtaleCoordinateChart p U' m) (S : Finset (Fin m)) (j₀ : Fin m) (degree_budget : j₀ ∈ S)
    (hZU : restrict_ideal_sheaf Z U' = c.coordinate_stratum_ideal_1 S)
    (h_le_936 : restrict_ideal_sheaf H U' = c.coordinate_stratum_ideal_1 {j₀})
    (h_loc_18213 : c.exists_geometric_bound_of_generators j₀ ∈ (ideal_sheaf_transform k p A μ).ideal ⟨U', hU'⟩)
    (x₁ : P₁) (hx₁ : x₁ ∈ π ⁻¹ᵁ U') :
    marked_ideal_condition_at_1 k (π ≫ p) A₁ μ (transform_ideal_sheaf π Z H) x₁ := by
  classical
  obtain ⟨s, hs, h_arg_11772⟩ := ideal_morphism_restrict π c S hπ hZU x₁ hx₁
  set B := blowup_chart_data π c S hπ hZU s hs with h_arg_4920
  obtain ⟨V, _, hxV, h_loc_10553, h_loc_11180, -⟩ :=
    exists_affine_etale_chart_1 (π ≫ p) x₁ B.domain h_arg_11772
  have hE : restrict_ideal_sheaf (pullback_ideal_sheaf π Z) B.domain = B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {s} :=
    B.restrict_pullback_eq_stratum_ideal Z hs hZU
  have h_loc_21380 : ideal_sheaf_condition_3 (B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {s}) := by
    refine ideal_condition_of_local_coordinate (p := B.domain.ι ≫ (π ≫ p)) _ (fun x => ?_)
    exact ⟨⊤, trivial, m, B.exists_chart_for_parameter_fiber.restricted_etale_chart ⊤,
      Or.inr ⟨s, B.exists_chart_for_parameter_fiber.restrict_coordinate_stratum ⊤ {s}⟩⟩
  have key : restrict_ideal_sheaf (H.comap π) B.domain ≤
      B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {s} * restrict_ideal_sheaf (ideal_sheaf_transform k (π ≫ p) A₁ μ) B.domain := by
    have h1 : restrict_ideal_sheaf (H.comap π) B.domain
        ≤ restrict_ideal_sheaf ((ideal_sheaf_transform k p A μ).comap π) B.domain := by
      rw [B.restrict_comap_ideal H, B.restrict_comap_ideal (ideal_sheaf_transform k p A μ)]
      refine Scheme.IdealSheafData.comap_mono _ ?_
      rw [h_le_936]
      exact (coordinate_ideal_le_iff_mem k p hU' c j₀
        (ideal_sheaf_transform k p A μ)).2 h_loc_18213
    have h2 : restrict_ideal_sheaf ((ideal_sheaf_transform k p A μ).comap π) B.domain ≤
        restrict_ideal_sheaf (pullback_ideal_sheaf π Z * ideal_sheaf_transform k (π ≫ p) A₁ μ) B.domain :=
      Scheme.IdealSheafData.comap_mono _
        (smooth_transition_ideal_order k p π Z E int_109 hπ A A₁ μ hμ hA trace_bound_of_entry_bounds)
    have hmul : restrict_ideal_sheaf (pullback_ideal_sheaf π Z * ideal_sheaf_transform k (π ≫ p) A₁ μ) B.domain =
        restrict_ideal_sheaf (pullback_ideal_sheaf π Z) B.domain *
          restrict_ideal_sheaf (ideal_sheaf_transform k (π ≫ p) A₁ μ) B.domain :=
      Scheme.IdealSheafData.ideal_sheaf_comap_mul _ _ _
    rw [hmul, hE] at h2
    exact h1.trans h2
  by_cases hj : j₀ = s
  · have h_loc_6478 : restrict_ideal_sheaf H U' = c.coordinate_stratum_ideal_1 {s} := by rw [h_le_936, hj]
    have hcomap : restrict_ideal_sheaf (H.comap π) B.domain = B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {s} :=
      B.comap_boundary_eq_coordinate H h_loc_6478
    have hST : restrict_ideal_sheaf (transform_ideal_sheaf π Z H) B.domain        = ⊤ :=
      B.transform_pivot_ideal_eq_top Z H hs hZU h_loc_6478
    have htop : restrict_ideal_sheaf (ideal_sheaf_transform k (π ≫ p) A₁ μ)       B.domain = ⊤ := by
      refine top_le_iff.1 (h_loc_21380.ideal_mul_le_mul_cancel_left ?_)
      rw [Scheme.IdealSheafData.mul_top]
      exact le_trans (le_of_eq hcomap.symm) key
    have hdisj : Disjoint (order_at_least_locus A₁ μ) ((V : Set ↥P₁)) := by
      rw [Set.disjoint_left]
      intro x hxc hxV
      have hx1 : x ∈ (ideal_sheaf_transform k (π ≫ p) A₁ μ).support  :=
        order_locus_subset_transform_support k (π ≫ p)                              A₁ hμ hxc
      exact not_mem_support_of_restrict_top _ B.domain                         htop x (h_loc_10553 hxV) hx1
    exact ⟨V, h_loc_11180, hxV, Or.inl ⟨hdisj, restrict_eq_top_of_le     _ h_loc_10553 hST⟩⟩
  · have hcomap : restrict_ideal_sheaf (H.comap π) B.domain =
        B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {j₀} * B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {s} :=
      B.boundary_transform_eq_coordinate_product H j₀ degree_budget hj h_le_936
    have hST : restrict_ideal_sheaf (transform_ideal_sheaf π Z H) B.domain = B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {j₀} :=
      B.pullback_chart_coordinate_divisor Z H hs hZU j₀ degree_budget hj h_le_936
    have parabolic_automorphism_and_mul_inv : B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {j₀} ≤
        restrict_ideal_sheaf (ideal_sheaf_transform k (π ≫ p) A₁ μ) B.domain := by
      refine h_loc_21380.ideal_mul_le_mul_cancel_left ?_
      rw [mul_comm (B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {s}) (B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {j₀})]
      exact le_trans (le_of_eq hcomap.symm) key
    have h_loc_8624 : restrict_ideal_sheaf (transform_ideal_sheaf π Z H) V =
        (B.exists_chart_for_parameter_fiber.exists_algebraically_closed_lift h_loc_10553).coordinate_stratum_ideal_1 {j₀} :=
      restrict_coordinate_ideal h_loc_10553 B.exists_chart_for_parameter_fiber (transform_ideal_sheaf π Z H) {j₀} hST
    refine ⟨V, h_loc_11180, hxV, Or.inr ⟨m, B.exists_chart_for_parameter_fiber.exists_algebraically_closed_lift h_loc_10553, j₀, h_loc_8624, ?_⟩⟩
    show (B.exists_chart_for_parameter_fiber.exists_algebraically_closed_lift h_loc_10553).coordinate_stratum_ideal_1 {j₀} ≤
      restrict_ideal_sheaf (ideal_sheaf_transform k (π ≫ p) A₁ μ) V
    have h4 : restrict_ideal_sheaf (transform_ideal_sheaf π Z H) B.domain ≤
        restrict_ideal_sheaf (ideal_sheaf_transform k (π ≫ p) A₁ μ) B.domain := by
      rw [hST]; exact parabolic_automorphism_and_mul_inv
    have h5 := restrict_le_of_open_le h_loc_10553 h4
    rw [← h_loc_8624]
    exact h5

theorem boundary_resolution_after_blowup (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (int_109 : boundary_resolution_condition p Z E) (hπ : ideal_morphism_condition π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hsupp : (Z.support : Set ↥P) ⊆ order_at_least_locus A μ) (hA : A ≤ Z ^ μ)
    (trace_bound_of_entry_bounds : pullback_ideal_sheaf π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (ideal_subscheme_inclusion π Z H)]
    (hH : ideal_sheaf_order_condition_1 k p A μ H) (x₁ : P₁) (hx₁ : π.base x₁ ∈ Z.support) :
    marked_ideal_condition_at_1 k (π ≫ p) A₁ μ (transform_ideal_sheaf π Z H) x₁ := by
  classical
  have h_analytic_18 : π.base x₁ ∈ order_at_least_locus A μ := hsupp hx₁
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) :=
    smooth_of_boundary_resolution Z E int_109
  have h_loc_23476 : boundary_resolution_condition p Z ([] : List P.IdealSheafData) := boundary_resolution_nil p Z
  have h_mem_1333 : H ≤ Z := boundary_resolution_order_compat k p Z E int_109 A μ hμ hsupp H hH
  have h_loc_23664 : ideal_sheaves_over_field p (H :: ([] : List P.IdealSheafData)) :=
    singleton_boundary_of_order_condition p A μ H hH
  obtain ⟨U, hU, h_loc_11508, m, c, scaled_pair_sum, S, m', c', eventually_eq_of_equal_invariants, extend_pair_index, hZU, h_le_936, outside_exceptional_primes, _, h_loc_4552, hj0⟩ :=
    boundary_chart_of_ideal_le p Z H [] h_loc_23664 h_loc_23476 h_mem_1333 (π.base x₁) hx₁
  have h_mem_1517 : ∀ i ∈ S, c.exists_geometric_bound_of_generators i ∈ (hU.primeIdealOf ⟨π.base x₁, h_loc_11508⟩).asIdeal := by
    intro i hi
    have h1 : Z.ideal ⟨U, hU⟩ = Ideal.span (c.exists_geometric_bound_of_generators '' (S : Set (Fin m))) :=
      c.ideal_eq_span_coordinates hU Z S hZU
    have h2 : c.exists_geometric_bound_of_generators i ∈ Z.ideal ⟨U, hU⟩ := by
      rw [h1]
      exact Ideal.subset_span ⟨i, hi, rfl⟩
    exact ideal_le_prime_of_mem_support Z hU h_loc_11508 hx₁ h2
  obtain ⟨a, hcoeff, j, h_mem_2158, haj, -⟩ :=
    chart_boundary_coordinate_assignment p hU h_loc_11508 c scaled_pair_sum S c' eventually_eq_of_equal_invariants extend_pair_index Z H [] hx₁ outside_exceptional_primes hZU h_le_936 h_loc_4552
      hj0 h_mem_1333
  obtain ⟨V, hV, hVU, hzV, is_adic_complete_span_singleton, h_loc_1941, hcj, h_loc_14599⟩ :=
    coordinate_subset_at_point p hU c h_loc_11508 S a j h_mem_2158 h_mem_1517 haj
  have h_loc_6571 : restrict_ideal_sheaf Z V = is_adic_complete_span_singleton.coordinate_stratum_ideal_1 S := by
    refine coordinate_ideal_span_restriction hV is_adic_complete_span_singleton Z S ?_
    have h1 : Z.ideal ⟨U, hU⟩ = Ideal.span (c.exists_geometric_bound_of_generators '' (S : Set (Fin m))) :=
      c.ideal_eq_span_coordinates hU Z S hZU
    have h2 := ideal_span_restrict Z hU hV hVU (c.exists_geometric_bound_of_generators '' (S : Set (Fin m))) h1
    rw [h2, Set.image_image]
    rw [← span_update_linear_combination
      (fun i => (P.presheaf.map (homOfLE hVU).op).hom (c.exists_geometric_bound_of_generators i)) S
      (fun i => (P.presheaf.map (homOfLE hVU).op).hom (a i)) j h_mem_2158 h_loc_14599]
    congr 1
    refine Set.image_congr ?_
    intro i hi
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self, hcj, map_sum]
      exact Finset.sum_congr rfl (fun t _ => (map_mul _ _ _).symm)
    · rw [Function.update_of_ne hij, h_loc_1941 i hij]
  have analytic_polynomial_condition_94 : restrict_ideal_sheaf H V = is_adic_complete_span_singleton.coordinate_stratum_ideal_1 {j} := by
    refine coordinate_ideal_span_restriction hV is_adic_complete_span_singleton H {j} ?_
    have h1 : H.ideal ⟨U, hU⟩ =
        Ideal.span (c'.exists_geometric_bound_of_generators '' ((({eventually_eq_of_equal_invariants} : Finset (Fin m')) : Set (Fin m')))) :=
      c'.ideal_eq_span_coordinates hU H {eventually_eq_of_equal_invariants} h_le_936
    have h2 := ideal_span_restrict H hU hV hVU _ h1
    have bounded_field_representation_one : (P.presheaf.map (homOfLE hVU).op).hom (c'.exists_geometric_bound_of_generators eventually_eq_of_equal_invariants) = is_adic_complete_span_singleton.exists_geometric_bound_of_generators j := by
      rw [hcoeff, hcj]
    rw [h2]
    simp only [Finset.coe_singleton, Set.image_singleton, bounded_field_representation_one]
  obtain ⟨W, hW, h_mem_2367, h_mem_2233⟩ := hH (π.base x₁)
  have h_le_5142 : restrict_ideal_sheaf H W ≤ restrict_ideal_sheaf (ideal_sheaf_transform k p A μ) W := by
    rcases h_mem_2233 with ⟨hdisj, -⟩ | ⟨h_loc_20871, bounded_projection_weight, valuation_eval_hom_1, h_le_4621, h_arg_13103⟩
    · exact absurd h_mem_2367 (Set.disjoint_left.mp hdisj h_analytic_18)
    · rw [h_le_4621]
      exact h_arg_13103
  obtain ⟨V', _, h_mem_189, h_arg_5117, h_loc_8681, -⟩ :=
    exists_affine_etale_chart_1 p (π.base x₁) (V ⊓ W) ⟨hzV, h_mem_2367⟩
  have h_le_4693 : V' ≤ V := fun y hy => (h_arg_5117 hy).1
  have h_le_2939 : V' ≤ W := fun y hy => (h_arg_5117 hy).2
  have h_loc_9187 : restrict_ideal_sheaf Z V' = (is_adic_complete_span_singleton.exists_algebraically_closed_lift h_le_4693).coordinate_stratum_ideal_1 S :=
    restrict_coordinate_ideal h_le_4693 is_adic_complete_span_singleton Z S h_loc_6571
  have h_loc_22016 : restrict_ideal_sheaf H V' = (is_adic_complete_span_singleton.exists_algebraically_closed_lift h_le_4693).coordinate_stratum_ideal_1 {j} :=
    restrict_coordinate_ideal h_le_4693 is_adic_complete_span_singleton H {j} analytic_polynomial_condition_94
  have h_mem_2371 : (is_adic_complete_span_singleton.exists_algebraically_closed_lift h_le_4693).exists_geometric_bound_of_generators j ∈ (ideal_sheaf_transform k p A μ).ideal ⟨V', h_loc_8681⟩ := by
    refine (coordinate_ideal_le_iff_mem k p h_loc_8681 (is_adic_complete_span_singleton.exists_algebraically_closed_lift h_le_4693) j
      (ideal_sheaf_transform k p A μ)).1 ?_
    rw [← h_loc_22016]
    exact restrict_le_of_open_le h_le_2939 h_le_5142
  exact boundary_transform_compatibility k p π Z E int_109 hπ A A₁ μ hμ hA trace_bound_of_entry_bounds H
    h_loc_8681 (is_adic_complete_span_singleton.exists_algebraically_closed_lift h_le_4693) S j h_mem_2158 h_loc_9187 h_loc_22016 h_mem_2371 x₁ h_mem_189

theorem smooth_transform_condition (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (int_109 : boundary_resolution_condition p Z E) (hπ : ideal_morphism_condition π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (trace_bound_of_entry_bounds : pullback_ideal_sheaf π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (ideal_subscheme_inclusion π Z H)]
    (hH : ideal_sheaf_order_condition_1 k p A μ H) (x₁ : P₁) (hx₁ : π.base x₁ ∉ Z.support) :
    marked_ideal_condition_at_1 k (π ≫ p) A₁ μ (transform_ideal_sheaf π Z H) x₁ := by
  classical
  obtain ⟨U, hU, hxU, h_mem_2233⟩ := hH (π.base x₁)
  have hxc : π.base x₁ ∈ Z.support.compl := hx₁
  obtain ⟨V, _, hxV, h_loc_13353, h_loc_11180, -⟩ :=
    exists_affine_etale_chart_1 p (π.base x₁) (U ⊓ Z.support.compl) ⟨hxU, hxc⟩
  have hVU : V ≤ U := fun y hy => (h_loc_13353 hy).1
  have h_mem_357 : x₁ ∈ π ⁻¹ᵁ V := hxV
  have h_loc_11674 : ∀ K : P.IdealSheafData,
      restrict_ideal_sheaf (K.comap π) (π ⁻¹ᵁ V) = (restrict_ideal_sheaf K V).comap (π ∣_ V) := by
    intro K
    rw [restrict_ideal_sheaf_eq_comap_1, restrict_ideal_sheaf_eq_comap_1, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]
  have h_loc_11800 : Z.comap ((π ⁻¹ᵁ V).ι ≫ π) = ⊤ := by
    rw [Scheme.IdealSheafData.comap_comp]
    refine comap_eq_top_of_avoids_support_1 _ (Z.comap π) (fun y => ?_)
    show (y.1 : ↥P₁) ∉ (Z.comap π).support
    have hy : π.base y.1 ∈ V := y.2
    rw [Scheme.IdealSheafData.support_comap]
    exact (h_loc_13353 hy).2
  have hST : restrict_ideal_sheaf (transform_ideal_sheaf π Z H) (π ⁻¹ᵁ V) =
      restrict_ideal_sheaf (H.comap π) (π ⁻¹ᵁ V) :=
    restrict_transform_eq_comap π Z H V h_loc_11800
  rcases h_mem_2233 with ⟨hdisj, h_loc_22136⟩ | ⟨n, c, j₀, h_le_936, parabolic_automorphism_and_mul_inv⟩
  · obtain ⟨V₁, _, h_arg_5071, h_arg_6859, h_loc_483, -⟩ :=
      exists_affine_etale_chart_1 (π ≫ p) x₁ (π ⁻¹ᵁ V) h_mem_357
    refine ⟨V₁, h_loc_483, h_arg_5071, Or.inl ⟨?_, ?_⟩⟩
    · rw [Set.disjoint_left]
      intro y hy hyV
      have h1 : π.base y ∈ order_at_least_locus A μ :=
        smooth_boundary_transform_1 k p π Z E int_109 hπ A A₁ μ hμ hA trace_bound_of_entry_bounds y hy
      have h2 : π.base y ∈ V := h_arg_6859 hyV
      exact (Set.disjoint_left.mp hdisj h1) (hVU h2)
    · have h3 : restrict_ideal_sheaf (H.comap π) (π ⁻¹ᵁ V) = ⊤ :=
        restrict_comap_eq_top π V H (restrict_eq_top_of_le H hVU h_loc_22136)
      have h4 : restrict_ideal_sheaf (transform_ideal_sheaf π Z H) (π ⁻¹ᵁ V) = ⊤ := by rw [hST, h3]
      exact restrict_eq_top_of_le _ h_arg_6859 h4
  · have analytic_polynomial_condition_94 : restrict_ideal_sheaf H V = (c.exists_algebraically_closed_lift hVU).coordinate_stratum_ideal_1 {j₀} :=
      restrict_coordinate_ideal hVU c H {j₀} h_le_936
    have h_loc_6571 : Z.comap V.ι = ⊤ := by
      refine comap_eq_top_of_avoids_support_1 V.ι Z (fun y => ?_)
      show (y.1 : ↥P) ∉ Z.support
      exact (h_loc_13353 y.2).2
    have h_loc_15783 : IsIso (π ∣_ V) := by
      have hb := hπ.exists_algebraically_closed_lift V
      rw [h_loc_6571] at hb
      exact hb.is_iso_of_top_ideal
    have h_loc_8624 : restrict_ideal_sheaf (transform_ideal_sheaf π Z H) (π ⁻¹ᵁ V) =
        (etale_chart_of_restrict_iso π (c.exists_algebraically_closed_lift hVU)).coordinate_stratum_ideal_1 {j₀} := by
      rw [hST, h_loc_11674 H, analytic_polynomial_condition_94, coordinate_stratum_ideal_comap]
    have h_le_5579 : (etale_chart_of_restrict_iso π (c.exists_algebraically_closed_lift hVU)).coordinate_stratum_ideal_1 {j₀} ≤
        restrict_ideal_sheaf (ideal_sheaf_transform k (π ≫ p) A₁ μ) (π ⁻¹ᵁ V) := by
      have h1 : restrict_ideal_sheaf H V ≤ restrict_ideal_sheaf (ideal_sheaf_transform k p A μ) V := by
        refine restrict_le_of_open_le hVU ?_
        rw [h_le_936]
        exact parabolic_automorphism_and_mul_inv
      have h2 : (etale_chart_of_restrict_iso π (c.exists_algebraically_closed_lift hVU)).coordinate_stratum_ideal_1 {j₀} ≤
          restrict_ideal_sheaf ((ideal_sheaf_transform k p A μ).comap π) (π ⁻¹ᵁ V) := by
        rw [coordinate_stratum_ideal_comap, h_loc_11674 (ideal_sheaf_transform k p A μ), ← analytic_polynomial_condition_94]
        exact Scheme.IdealSheafData.comap_mono _ h1
      refine h2.trans ?_
      refine Scheme.IdealSheafData.comap_mono _ ?_
      refine le_trans (smooth_transition_ideal_order k p π Z E int_109 hπ A A₁ μ hμ hA trace_bound_of_entry_bounds) ?_
      exact ideal_mul_le_right_2 _ _
    obtain ⟨V₁, _, h_arg_5071, h_arg_6859, h_loc_483, -⟩ :=
      exists_affine_etale_chart_1 (π ≫ p) x₁ (π ⁻¹ᵁ V) h_mem_357
    have h_loc_8131 : restrict_ideal_sheaf (transform_ideal_sheaf π Z H) V₁ =
        ((etale_chart_of_restrict_iso π (c.exists_algebraically_closed_lift hVU)).exists_algebraically_closed_lift h_arg_6859).coordinate_stratum_ideal_1 {j₀} :=
      restrict_coordinate_ideal h_arg_6859 (etale_chart_of_restrict_iso π (c.exists_algebraically_closed_lift hVU))
        (transform_ideal_sheaf π Z H) {j₀} h_loc_8624
    refine ⟨V₁, h_loc_483, h_arg_5071,
      Or.inr ⟨n, (etale_chart_of_restrict_iso π (c.exists_algebraically_closed_lift hVU)).exists_algebraically_closed_lift h_arg_6859, j₀, h_loc_8131, ?_⟩⟩
    show ((etale_chart_of_restrict_iso π (c.exists_algebraically_closed_lift hVU)).exists_algebraically_closed_lift h_arg_6859).coordinate_stratum_ideal_1 {j₀} ≤
      restrict_ideal_sheaf (ideal_sheaf_transform k (π ≫ p) A₁ μ) V₁
    have h4 : restrict_ideal_sheaf (transform_ideal_sheaf π Z H) (π ⁻¹ᵁ V) ≤
        restrict_ideal_sheaf (ideal_sheaf_transform k (π ≫ p) A₁ μ) (π ⁻¹ᵁ V) := by
      rw [h_loc_8624]
      exact h_le_5579
    have h5 := restrict_le_of_open_le h_arg_6859 h4
    rw [← h_loc_8131]
    exact h5

theorem finite_type_transform_compat (k : Type u) [Field k]
    [CharZero k] {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData) (E : List P.IdealSheafData)
    (int_109 : boundary_resolution_condition p Z E) (hπ : ideal_morphism_condition π Z) (A : P.IdealSheafData)
    (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hsupp : (Z.support : Set ↥P) ⊆ order_at_least_locus A μ)
    (trace_bound_of_entry_bounds : pullback_ideal_sheaf π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (ideal_subscheme_inclusion π Z H)]
    (hH : ideal_sheaf_order_condition_1 k p A μ H) :
    ideal_sheaf_order_condition_1 k (π ≫ p) A₁ μ (transform_ideal_sheaf π Z H) := by
  have : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_center_condition int_109 hπ
  have hA : A ≤ Z ^ μ := ideal_boundary_of_smooth_center p Z A E int_109 μ hsupp
  intro x₁
  by_cases hx : π.base x₁ ∈ Z.support
  · exact boundary_resolution_after_blowup k p π Z E int_109 hπ A A₁ μ hμ hsupp hA
      trace_bound_of_entry_bounds H hH x₁ hx
  · exact smooth_transform_condition k p π Z E int_109 hπ A A₁ μ hμ hA
      trace_bound_of_entry_bounds H hH x₁ hx

theorem finite_type_pullback_condition (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁] [LocallyOfFiniteType (π ≫ p)]
    (Z : P.IdealSheafData) (E : List P.IdealSheafData) (int_109 : boundary_resolution_condition p Z E)
    (hπ : ideal_morphism_condition π Z) (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (h_arg_9887 : ∀ x : P, ideal_order_at A x ≤ (μ : ℕ∞))
    (hsupp : (Z.support : Set ↥P) ⊆ order_at_least_locus A μ)
    (trace_bound_of_entry_bounds : pullback_ideal_sheaf π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData) :
    ideal_sheaf_order_condition_1 k p A μ H →
      ideal_sheaf_order_condition_1 k (π ≫ p) A₁ μ (transform_ideal_sheaf π Z H) := by
  intro hH
  exact finite_type_transform_compat k p π Z E int_109 hπ A A₁ μ hμ
    hsupp trace_bound_of_entry_bounds H hH

end Transport

end SchemeGeometry_7
