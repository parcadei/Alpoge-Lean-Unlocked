import Mathlib
import R.ExistsAffineOpenSubset_M61815
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.MatrixMeasureMulLe_M80962
import R.OrderLocusSubsetOfPowLe_M14553

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7

private theorem exists_point_of_prime_ideal {X : Scheme.{u}} (V : X.affineOpens)
    (q : PrimeSpectrum Γ(X, V.1)) :
    ∃ (y : ↥X) (hy : y ∈ V.1), V.2.primeIdealOf ⟨y, hy⟩ = q := by
  have hV : IsAffineOpen V.1 := V.2
  have hyV : hV.fromSpec.base q ∈ V.1 := by
    have hmem : hV.fromSpec.base q ∈ Set.range (hV.fromSpec.base) := Set.mem_range_self q
    rw [hV.range_fromSpec] at hmem
    exact hmem
  refine ⟨_, hyV, ?_⟩
  exact hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf ⟨_, hyV⟩)

theorem ideal_eq_top_of_disjoint_support {X : Scheme.{u}} (Z : X.IdealSheafData)
    (V : X.affineOpens) (h : ∀ y : ↥X, y ∈ V.1 → y ∉ Z.support) :
    Z.ideal V = ⊤ := by
  by_contra eva_108
  obtain ⟨m, hm, h_mem_2078⟩ := Ideal.exists_le_maximal (Z.ideal V) eva_108
  have hmp : m.IsPrime := hm.isPrime
  obtain ⟨y, hyV, h_loc_13256⟩ := exists_point_of_prime_ideal V ⟨m, hmp⟩
  let _ : Algebra Γ(X, V.1) (X.presheaf.stalk y) :=
    (X.presheaf.germ V.1 y hyV).hom.toAlgebra
  have h_loc_24741 := V.2.isLocalization_stalk (⟨y, hyV⟩ : V.1)
  rw [h_loc_13256] at h_loc_24741
  have hloc : IsLocalization m.primeCompl (X.presheaf.stalk y) := h_loc_24741
  refine h _ hyV ?_
  rw [mem_support_iff_stalk_le_maximal_ideal, stalk_ideal_eq_map_germ Z y V hyV]
  refine le_trans (Ideal.map_mono h_mem_2078) ?_
  rw [Ideal.map_le_iff_le_comap]
  intro f hf
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact (IsLocalization.AtPrime.isUnit_to_map_iff _ m f).mp hu hf

private theorem exists_affine_unit_of_not_mem_support {X : Scheme.{u}}
    (I : X.IdealSheafData) (y : ↥X) (hy : y ∉ I.support) :
    ∃ V : X.affineOpens, y ∈ V.1 ∧ I.ideal V = ⊤ := by
  obtain ⟨U, hyU, -⟩ :=
    Scheme.exists_affine_open_subset (X := X) (x := y) (U := ⊤) trivial
  have hny := hy
  rw [AlgebraicGeometry.Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := U) hyU,
    AlgebraicGeometry.Scheme.mem_zeroLocus_iff] at hny
  push Not at hny
  obtain ⟨s, hs, uniform_points_of_torsion_orbit_sum⟩ := hny
  refine ⟨X.affineBasicOpen s, uniform_points_of_torsion_orbit_sum, ?_⟩
  let _ : Algebra Γ(X, U.1) Γ(X, X.basicOpen s) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom.toAlgebra
  have hloc : IsLocalization.Away s Γ(X, X.basicOpen s) := U.2.isLocalization_basicOpen s
  have hunit : IsUnit (algebraMap Γ(X, U.1) Γ(X, X.basicOpen s) s) :=
    IsLocalization.map_units (M := Submonoid.powers s) Γ(X, X.basicOpen s)
      ⟨s, Submonoid.mem_powers s⟩
  have hmem : algebraMap Γ(X, U.1) Γ(X, X.basicOpen s) s ∈ I.ideal (X.affineBasicOpen s) := by
    rw [← I.map_ideal_basicOpen U s]
    exact Ideal.mem_map_of_mem _ hs
  exact Ideal.eq_top_of_isUnit_mem _ hmem hunit

theorem not_mem_residual_support_of_order_bound {X : Scheme.{u}}
    (Z I I₀ : X.IdealSheafData) (m : ℕ) (hfac : I = Z ^ m * I₀)
    (h_loc_11950 : ∀ x : ↥X, ideal_order_at I x ≤ (m : ℕ∞)) {x : ↥X} (hx : x ∈ Z.support) :
    x ∉ I₀.support := by
  intro hx0
  have int_109 : ideal_sheaf_stalk Z x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (mem_support_iff_stalk_le_maximal_ideal Z x).mp hx
  have hI0 : ideal_sheaf_stalk I₀ x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (mem_support_iff_stalk_le_maximal_ideal I₀ x).mp hx0
  have h_le_4670 : ideal_sheaf_stalk I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ (m + 1) := by
    rw [hfac, ideal_sheaf_stalk_mul, ideal_stalk_pow, pow_succ]
    exact Ideal.mul_mono (Ideal.pow_right_mono int_109 m) hI0
  have h1 := (stalk_le_maximal_ideal_pow I x (m + 1)).mpr h_le_4670
  have h3 : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := le_trans h1 (h_loc_11950 x)
  have h4 : m + 1 ≤ m := by exact_mod_cast h3
  omega

theorem order_bound_of_power_factorization (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (Z I I₀ : X.IdealSheafData) (m : ℕ) (hfac : I = Z ^ m * I₀)
    (h_loc_11950 : ∀ x : ↥X, ideal_order_at I x ≤ (m : ℕ∞)) (h_loc_19390 : ideal_sheaf_order_condition k p I m) :
    ideal_sheaf_order_condition k p I₀ m := by
  refine (ideal_order_condition_iff_power_bounds k p I₀ m).mpr ?_
  intro i hi
  refine ideal_le_of_affine_locally_le ?_
  intro y
  by_cases h_loc_17408 : y ∈ Z.support
  · obtain ⟨V, hyV, hV⟩ := exists_affine_unit_of_not_mem_support I₀ y
      (not_mem_residual_support_of_order_bound Z I I₀ m hfac h_loc_11950 h_loc_17408)
    refine ⟨V, hyV, ?_⟩
    have htop : (I₀ ^ (m - i)).ideal V = ⊤ := by
      rw [Scheme.IdealSheafData.ideal_pow]
      show I₀.ideal V ^ (m - i) = ⊤
      rw [hV, ← Ideal.one_eq_top, one_pow]
    rw [htop]
    exact le_top
  · obtain ⟨V, hyV, hV⟩ := exists_affine_unit_of_not_mem_support Z y h_loc_17408
    refine ⟨V, hyV, ?_⟩
    have h_loc_15771 : I.ideal V = I₀.ideal V := by
      rw [hfac, Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_pow]
      show Z.ideal V ^ m * I₀.ideal V = I₀.ideal V
      rw [hV, ← Ideal.one_eq_top, one_pow, one_mul]
    have has_deriv_at_radial_eval : (iterate_ideal_sheaf_1 k p i I).ideal V
        = (iterate_ideal_sheaf_1 k p i I₀).ideal V := by
      rw [iterate_ideal_sheaf_apply, iterate_ideal_sheaf_apply, h_loc_15771]
    have hb : ((iterate_ideal_sheaf_1 k p i I).ideal V) ^ m ≤ (I.ideal V) ^ (m - i) := by
      have analytic_polynomial_condition_of_special_linear := Scheme.IdealSheafData.le_def.mp ((ideal_order_condition_iff_power_bounds k p I m).mp h_loc_19390 i hi) V
      rwa [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow] at analytic_polynomial_condition_of_special_linear
    rw [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow]
    show ((iterate_ideal_sheaf_1 k p i I₀).ideal V) ^ m ≤ (I₀.ideal V) ^ (m - i)
    rw [← h_loc_15771, ← has_deriv_at_radial_eval]
    exact hb

end SchemeGeometry_7
