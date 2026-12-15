import Mathlib
import R.TransformEqComapConstruction_M47406
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.PullbackChart_M53536
import R.CompAppTopApply_M28711
import R.BlowupChartCoordinateApply_M68617
import R.RestrictCoordinateIdeal_M86799
import R.ExistsGeometricBoundOfGenerators_M86160
import R.EtaleCoordinateChart_M97060
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem restrict_chart_comp_structure {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (V : U.toScheme.Opens) :
    (V.ι ≫ c.map) ≫ structure_morphism k m = V.ι ≫ (U.ι ≫ p) := by
  rw [Category.assoc, c.scheme_relation]

private theorem etale_restrict_chart_1 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (V : U.toScheme.Opens) :
    AlgebraicGeometry.Etale (V.ι ≫ c.map) := by
  have : AlgebraicGeometry.Etale c.map := c.scheme_compatibility_2
  infer_instance

def EtaleCoordinateChart.restricted_etale_chart {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (V : U.toScheme.Opens) : EtaleCoordinateChart (U.ι ≫ p) V m where
  map := V.ι ≫ c.map
  scheme_relation := restrict_chart_comp_structure c V
  scheme_compatibility_2 := etale_restrict_chart_1 c V

@[simp]
theorem EtaleCoordinateChart.restrict_chart_map_1 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (V : U.toScheme.Opens) :
    (c.restricted_etale_chart V).map = V.ι ≫ c.map := rfl

theorem EtaleCoordinateChart.restrict_coordinate_stratum {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (V : U.toScheme.Opens) (T : Finset (Fin m)) :
    restrict_ideal_sheaf (c.coordinate_stratum_ideal_1 T) V = (c.restricted_etale_chart V).coordinate_stratum_ideal_1 T := by
  simp only [restrict_ideal_sheaf_eq_comap_1, EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.restrict_chart_map_1,
    Scheme.IdealSheafData.comap_comp]

theorem EtaleCoordinateChart.coordinate_stratum_ideal_sections_1 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    {V : U.toScheme.Opens} (hV : IsAffineOpen V) (T : Finset (Fin m)) :
    (c.coordinate_stratum_ideal_1 T).ideal ⟨V, hV⟩ = Ideal.span ((c.restricted_etale_chart V).exists_geometric_bound_of_generators '' ↑T) := by
  exact EtaleCoordinateChart.ideal_eq_span_coordinates (c.restricted_etale_chart V) hV (c.coordinate_stratum_ideal_1 T) T
    (c.restrict_coordinate_stratum V T)

theorem EtaleCoordinateChart.singleton_coordinate_ideal {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    {V : U.toScheme.Opens} (hV : IsAffineOpen V) (i : Fin m) :
    (c.coordinate_stratum_ideal_1 {i}).ideal ⟨V, hV⟩ = Ideal.span {(c.restricted_etale_chart V).exists_geometric_bound_of_generators i} := by
  rw [c.coordinate_stratum_ideal_sections_1 hV {i}, Finset.coe_singleton, Set.image_singleton]

theorem EtaleCoordinateChart.coordinate_product_locus_of_ne {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (j s : Fin m) (hjs : j ≠ s)
    [QuasiCompact (ideal_locus_morphism (c.coordinate_stratum_ideal_1 {s})
      (c.coordinate_stratum_ideal_1 {j} * c.coordinate_stratum_ideal_1 {s}))] :
    bounded_star_subalgebra (c.coordinate_stratum_ideal_1 {s}) (c.coordinate_stratum_ideal_1 {j} * c.coordinate_stratum_ideal_1 {s}) = c.coordinate_stratum_ideal_1 {j} := by
  have key : ∀ V : U.toScheme.affineOpens,
      (bounded_star_subalgebra (c.coordinate_stratum_ideal_1 {s}) (c.coordinate_stratum_ideal_1 {j} * c.coordinate_stratum_ideal_1 {s})).ideal V =
        (c.coordinate_stratum_ideal_1 {j}).ideal V := by
    intro V
    have ht : (c.coordinate_stratum_ideal_1 {s}).ideal V = Ideal.span {(c.restricted_etale_chart V.1).exists_geometric_bound_of_generators s} :=
      c.singleton_coordinate_ideal V.2 s
    have hu : (c.coordinate_stratum_ideal_1 {j}).ideal V = Ideal.span {(c.restricted_etale_chart V.1).exists_geometric_bound_of_generators j} :=
      c.singleton_coordinate_ideal V.2 j
    have h_loc_17646 : (c.coordinate_stratum_ideal_1 {j} * c.coordinate_stratum_ideal_1 {s}).ideal V =
        Ideal.span {(c.restricted_etale_chart V.1).exists_geometric_bound_of_generators s} * (c.coordinate_stratum_ideal_1 {j}).ideal V := by
      rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ht]
      exact mul_comm _ _
    have blo_104 : ∀ g : Γ(U.toScheme, V.1),
        (c.restricted_etale_chart V.1).exists_geometric_bound_of_generators s * g ∈ (c.coordinate_stratum_ideal_1 {j}).ideal V →
          g ∈ (c.coordinate_stratum_ideal_1 {j}).ideal V := by
      intro g hg
      rw [hu] at hg ⊢
      exact mem_coordinate_span V.2 (c.restricted_etale_chart V.1) hjs g hg
    exact transform_of_principal_factor _ _ V _ ht _ h_loc_17646 blo_104
  exact Scheme.IdealSheafData.ext (funext key)

theorem EtaleCoordinateChart.coordinate_stratum_locus_kernel {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) (s : Fin m)
    [QuasiCompact (ideal_locus_morphism (c.coordinate_stratum_ideal_1 {s}) (c.coordinate_stratum_ideal_1 {s}))] :
    bounded_star_subalgebra (c.coordinate_stratum_ideal_1 {s}) (c.coordinate_stratum_ideal_1 {s}) = ⊤ := by
  have key : ∀ V : U.toScheme.affineOpens,
      (bounded_star_subalgebra (c.coordinate_stratum_ideal_1 {s}) (c.coordinate_stratum_ideal_1 {s})).ideal V = ⊤ := by
    intro V
    have ht : (c.coordinate_stratum_ideal_1 {s}).ideal V = Ideal.span {(c.restricted_etale_chart V.1).exists_geometric_bound_of_generators s} :=
      c.singleton_coordinate_ideal V.2 s
    exact transform_eq_top_of_power_mem (c.coordinate_stratum_ideal_1 {s}) (c.coordinate_stratum_ideal_1 {s}) V
      ((c.restricted_etale_chart V.1).exists_geometric_bound_of_generators s) ht 1 (by simp [ht])
  ext V
  simp [key V, Scheme.IdealSheafData.ideal_top, Pi.top_apply]

private theorem coordinate_power_bound_of_ne {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (hU : IsAffineOpen U) (c : EtaleCoordinateChart p U m) {j s : Fin m} (hjs : j ≠ s) :
    ∀ (n : ℕ) (x : ↑(X.presheaf.obj (op U))),
      c.exists_geometric_bound_of_generators s ^ n * x ∈ Ideal.span {c.exists_geometric_bound_of_generators j} → x ∈ Ideal.span {c.exists_geometric_bound_of_generators j} := by
  intro n
  induction n with
  | zero =>
      intro x hx
      simpa using hx
  | succ n ih =>
      intro x hx
      refine mem_coordinate_span hU c hjs x (ih (c.exists_geometric_bound_of_generators s * x) ?_)
      have h : c.exists_geometric_bound_of_generators s ^ n * (c.exists_geometric_bound_of_generators s * x) = c.exists_geometric_bound_of_generators s ^ (n + 1) * x := by ring
      rw [h]
      exact hx

theorem EtaleCoordinateChart.transform_coordinate_divisor {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (j s : Fin m) (hjs : j ≠ s)
    [QuasiCompact (ideal_locus_morphism (c.coordinate_stratum_ideal_1 {s}) (c.coordinate_stratum_ideal_1 {j}))] :
    bounded_star_subalgebra (c.coordinate_stratum_ideal_1 {s}) (c.coordinate_stratum_ideal_1 {j}) = c.coordinate_stratum_ideal_1 {j} := by
  ext V f
  have hVs : (c.coordinate_stratum_ideal_1 {s}).ideal V = Ideal.span {(c.restricted_etale_chart V.1).exists_geometric_bound_of_generators s} :=
    c.singleton_coordinate_ideal V.2 s
  have h_loc_652 : (c.coordinate_stratum_ideal_1 {j}).ideal V = Ideal.span {(c.restricted_etale_chart V.1).exists_geometric_bound_of_generators j} :=
    c.singleton_coordinate_ideal V.2 j
  rw [mem_saturation_iff_exists_pow_mul (c.coordinate_stratum_ideal_1 {s}) (c.coordinate_stratum_ideal_1 {j}) V
      ((c.restricted_etale_chart V.1).exists_geometric_bound_of_generators s) hVs f, h_loc_652]
  constructor
  · rintro ⟨n, hn⟩
    exact coordinate_power_bound_of_ne V.2 (c.restricted_etale_chart V.1) hjs n f hn
  · intro hf
    exact ⟨0, by simpa using hf⟩

namespace PullbackChart

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : EtaleCoordinateChart p U m} {S : Finset (Fin m)} {s : Fin m}

theorem pullback_chart_coordinate_divisor (B : PullbackChart π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (ideal_subscheme_inclusion π Z D)]
    (hs : s ∈ S) (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S)
    (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s)
    (hD : restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {j}) :
    restrict_ideal_sheaf (transform_ideal_sheaf π Z D) B.domain = B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {j} := by
  have h_loc_15488 : QuasiCompact (ideal_locus_morphism (Z.comap π) (D.comap π)) :=
    inferInstanceAs (QuasiCompact (ideal_subscheme_inclusion π Z D))
  have hE : restrict_ideal_sheaf (Z.comap π) B.domain = B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {s} := by
    have h := B.restrict_pullback_eq_stratum_ideal Z hs int_109
    rwa [ideal_sheaf_pullback_eq_comap] at h
  have h_loc_1476 : restrict_ideal_sheaf (D.comap π) B.domain =
      B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {j} * B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {s} :=
    B.boundary_transform_eq_coordinate_product D j hj hjs hD
  have hq := quasi_compact_restricted_ideal_locus (Z.comap π) (D.comap π) B.domain
  rw [hE, h_loc_1476] at hq
  have := hq
  rw [transform_eq_comap_construction, restrict_residual_ideal (Z.comap π) (D.comap π) B.domain,
    hE, h_loc_1476]
  exact B.exists_chart_for_parameter_fiber.coordinate_product_locus_of_ne j s hjs

theorem transform_pivot_ideal_eq_top (B : PullbackChart π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (ideal_subscheme_inclusion π Z D)]
    (hs : s ∈ S) (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S)
    (hD : restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {s}) :
    restrict_ideal_sheaf (transform_ideal_sheaf π Z D) B.domain = ⊤ := by
  have h_loc_15488 : QuasiCompact (ideal_locus_morphism (Z.comap π) (D.comap π)) :=
    inferInstanceAs (QuasiCompact (ideal_subscheme_inclusion π Z D))
  have hE : restrict_ideal_sheaf (Z.comap π) B.domain = B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {s} := by
    have h := B.restrict_pullback_eq_stratum_ideal Z hs int_109
    rwa [ideal_sheaf_pullback_eq_comap] at h
  have h_loc_1476 : restrict_ideal_sheaf (D.comap π) B.domain = B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {s} :=
    B.comap_boundary_eq_coordinate D hD
  have hq := quasi_compact_restricted_ideal_locus (Z.comap π) (D.comap π) B.domain
  rw [hE, h_loc_1476] at hq
  have := hq
  rw [transform_eq_comap_construction, restrict_residual_ideal (Z.comap π) (D.comap π) B.domain,
    hE, h_loc_1476]
  exact B.exists_chart_for_parameter_fiber.coordinate_stratum_locus_kernel s

theorem coordinate_divisor_outside_center (B : PullbackChart π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (ideal_subscheme_inclusion π Z D)]
    (hs : s ∈ S) (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S)
    (j : Fin m) (hj : j ∉ S)
    (hD : restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {j}) :
    restrict_ideal_sheaf (transform_ideal_sheaf π Z D) B.domain = B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {j} := by
  have h_loc_15488 : QuasiCompact (ideal_locus_morphism (Z.comap π) (D.comap π)) :=
    inferInstanceAs (QuasiCompact (ideal_subscheme_inclusion π Z D))
  have hjs : j ≠ s := by
    rintro rfl
    exact hj hs
  have hE : restrict_ideal_sheaf (Z.comap π) B.domain = B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {s} := by
    have h := B.restrict_pullback_eq_stratum_ideal Z hs int_109
    rwa [ideal_sheaf_pullback_eq_comap] at h
  have h_loc_1476 : restrict_ideal_sheaf (D.comap π) B.domain = B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {j} :=
    B.restrict_comap_coordinate_divisor D j hj hD
  have hq := quasi_compact_restricted_ideal_locus (Z.comap π) (D.comap π) B.domain
  rw [hE, h_loc_1476] at hq
  have := hq
  rw [transform_eq_comap_construction, restrict_residual_ideal (Z.comap π) (D.comap π) B.domain,
    hE, h_loc_1476]
  exact B.exists_chart_for_parameter_fiber.transform_coordinate_divisor j s hjs

theorem transform_coordinate_ideal_on_chart (B : PullbackChart π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (ideal_subscheme_inclusion π Z D)]
    (hs : s ∈ S) (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S)
    (j : Fin m) (hD : restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {j}) :
    restrict_ideal_sheaf (transform_ideal_sheaf π Z D) B.domain =
      if j = s then ⊤ else B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {j} := by
  by_cases hj : j = s
  · rw [if_pos hj]
    have hD' : restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {s} := by rw [hD, hj]
    exact B.transform_pivot_ideal_eq_top Z D hs int_109 hD'
  · rw [if_neg hj]
    by_cases h_mem_2158 : j ∈ S
    · exact B.pullback_chart_coordinate_divisor Z D hs int_109 j h_mem_2158 hj hD
    · exact B.coordinate_divisor_outside_center Z D hs int_109 j h_mem_2158 hD

theorem transform_restrict_eq_top (B : PullbackChart π c S s)
    (Z D : X.IdealSheafData) (hD : restrict_ideal_sheaf D U = ⊤) :
    restrict_ideal_sheaf (transform_ideal_sheaf π Z D) B.domain = ⊤ := by
  have h1 : restrict_ideal_sheaf (D.comap π) B.domain = ⊤ := B.restrict_comap_top D hD
  have h2 : D.comap π ≤ transform_ideal_sheaf π Z D := comap_le_transform_1 π Z D
  have h3 : restrict_ideal_sheaf (D.comap π) B.domain ≤
      restrict_ideal_sheaf (transform_ideal_sheaf π Z D) B.domain := by
    rw [restrict_ideal_sheaf_eq_comap_1, restrict_ideal_sheaf_eq_comap_1]
    exact Scheme.IdealSheafData.comap_mono (Scheme.Opens.ι B.domain) h2
  rw [h1] at h3
  exact le_antisymm le_top h3

end PullbackChart

end SchemeGeometry_7

end
