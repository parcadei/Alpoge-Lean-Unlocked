import Mathlib
import R.ExistsGeometricBoundOfGenerators_M86160
import R.ExistsGeometricBoundOfGenerators_M88175
import R.EtaleCoordinateChart_M97060
import R.IterateIdealSucc_M70167
import R.OpenLePreimageTop_M26590
import R.NotMemSupportOfRestrictTop_M90830
import R.MemOrderAtLeastLocus_M29553
import R.ExistsAffineOpenNeighborhood_M95754
import R.MatrixMeasureMulLe_M80962
import R.ChartCoordinateConditionIff_M88869
import R.NonemptyOrderLocus_M10459
import R.WeightedIdealBelowGapIdeal_M10864

universe u

open AlgebraicGeometry CategoryTheory

namespace SchemeGeometry_7

private theorem ideal_sections_list_prod {X : Scheme.{u}} (g : ℕ → X.IdealSheafData) (l : List ℕ)
    (U : X.affineOpens) :
    ((l.map g).prod).ideal U = (l.map (fun j => (g j).ideal U)).prod := by
  induction l with
  | nil =>
      simp only [List.map_nil, List.prod_nil, Scheme.IdealSheafData.one_eq_top,
        Scheme.IdealSheafData.ideal_top]
      exact Ideal.one_eq_top.symm
  | cons a t ih =>
      have hmul : ((g a) * (t.map g).prod).ideal U
          = (g a).ideal U * ((t.map g).prod).ideal U := by
        simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, hmul, ih]

private theorem ideal_map_range_prod {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : ℕ → Ideal R) (n : ℕ) :
    Ideal.map φ (∏ j ∈ Finset.range n, g j) = ∏ j ∈ Finset.range n, Ideal.map φ (g j) :=
  map_prod (Ideal.mapHom φ) g (Finset.range n)

private theorem map_weighted_ideal (k : Type u) [CommRing k] {R S : Type u}
    [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (φ : R →+* S) (J : Ideal R) (m : ℕ)
    (c : ℕ → ℕ)
    (h : ∀ j : ℕ, Ideal.map φ (iterate_ideal_operation k j J) = iterate_ideal_operation k j (Ideal.map φ J)) :
    Ideal.map φ (weighted_ideal k J m c) = weighted_ideal k (Ideal.map φ J) m c := by
  rw [weighted_ideal_eq_prod, weighted_ideal_eq_prod, ideal_map_range_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Ideal.map_pow, h j]

private theorem map_weighted_ideal_of_map_iterate (k : Type u) [CommRing k] {R S : Type u}
    [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (φ : R →+* S) (J : Ideal R) (m s : ℕ)
    (h : ∀ j : ℕ, Ideal.map φ (iterate_ideal_operation k j J) = iterate_ideal_operation k j (Ideal.map φ J)) :
    Ideal.map φ (gap_basis_ideal k J m s) = gap_basis_ideal k (Ideal.map φ J) m s := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    refine (gap_ideal_le_iff k J m s _).mpr ?_
    intro c hc
    rw [← Ideal.map_le_iff_le_comap, map_weighted_ideal k φ J m c h]
    exact weighted_ideal_below_gap_ideal k (Ideal.map φ J) m s c hc
  · refine (gap_ideal_le_iff k (Ideal.map φ J) m s _).mpr ?_
    intro c hc
    rw [← map_weighted_ideal k φ J m c h]
    exact Ideal.map_mono (weighted_ideal_below_gap_ideal k J m s c hc)

private theorem last_iterate_pow_le_gap (k : Type u) [CommRing k] {S : Type u}
    [CommRing S] [Algebra k S] (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) (t : ℕ) :
    (iterate_ideal_operation k (m - 1) J) ^ t ≤ gap_basis_ideal k J m t := by
  have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have h1 : m - (m - 1) = 1 := by omega
  have hmono : weighted_ideal k J m (fun j => if j = m - 1 then t else 0)
      = (iterate_ideal_operation k (m - 1) J) ^ t := by
    rw [weighted_ideal_eq_prod]
    refine (Finset.prod_eq_single (m - 1) (fun b _ hb => by simp [hb])
      (fun h => absurd hmem h)).trans ?_
    simp
  have hw : ideal_degree_bound m (fun j => if j = m - 1 then t else 0) = t := by
    rw [ideal_degree_bound_eq_sum]
    refine (Finset.sum_eq_single (m - 1) (fun b _ hb => by simp [hb])
      (fun h => absurd hmem h)).trans ?_
    simp [h1]
  rw [← hmono]
  exact weighted_ideal_below_gap_ideal k J m t _ (le_of_eq hw.symm)

private theorem weighted_product_ideal_affine (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) (c : ℕ → ℕ) (U : X.affineOpens) :
    (((List.range m).map (fun j => iterate_ideal_sheaf_1 k p j I ^ (c j))).prod).ideal U =
      @weighted_ideal k _ _ _ (sections_algebra k p U.1) (I.ideal U) m c := by
  have ten_101 : ∀ (J : X.IdealSheafData) (n : ℕ), (J ^ n).ideal U = (J.ideal U) ^ n := by
    intro J n
    exact congrFun (show (J ^ n).ideal = J.ideal ^ n by
      rw [Scheme.IdealSheafData.ideal_pow]) U
  have key : ((List.range m).map
        (fun j =>
          (@iterate_ideal_operation k _ Γ(X, U.1) _ (sections_algebra k p U.1) j (I.ideal U)) ^ c j)).prod
      = @weighted_ideal k _ Γ(X, U.1) _ (sections_algebra k p U.1) (I.ideal U) m c :=
    list_range_prod_eq_finset_prod_1 _ m
  simp only [ideal_sections_list_prod, ten_101, iterate_ideal_sheaf_apply]
  exact key

private theorem coefficient_ideal_basic_open_restriction (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) :
    ∀ (U : X.affineOpens) (f : Γ(X, U.1)),
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@gap_basis_ideal k _ _ _ (sections_algebra k p U.1) (I.ideal U) m s) =
        @gap_basis_ideal k _ _ _ (sections_algebra k p (X.affineBasicOpen f).1)
          (I.ideal (X.affineBasicOpen f)) m s := by
  intro U f
  let derivation_relation_of_algebraicity : Algebra k Γ(X, U.1) := sections_algebra k p U.1
  let h_loc_25023 : Algebra k Γ(X, X.basicOpen f) := sections_algebra k p (X.basicOpen f)
  have hI : Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U) =
      I.ideal (X.affineBasicOpen f) := I.map_ideal_basicOpen U f
  have hd : ∀ j : ℕ,
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@iterate_ideal_operation k _ Γ(X, U.1) _ derivation_relation_of_algebraicity j (I.ideal U)) =
        @iterate_ideal_operation k _ Γ(X, X.basicOpen f) _ h_loc_25023 j
          (Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U)) := by
    intro j
    have h1 := (iterate_ideal_sheaf_1 k p j I).map_ideal_basicOpen U f
    rw [iterate_ideal_sheaf_apply, iterate_ideal_sheaf_apply] at h1
    exact h1.trans (congrArg (@iterate_ideal_operation k _ Γ(X, X.basicOpen f) _ h_loc_25023 j) hI.symm)
  have h2 := @map_weighted_ideal_of_map_iterate k _ Γ(X, U.1) Γ(X, X.basicOpen f) _ _ derivation_relation_of_algebraicity h_loc_25023
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U) m s hd
  exact h2.trans (congrArg (fun J : Ideal Γ(X, X.basicOpen f) =>
    @gap_basis_ideal k _ Γ(X, X.basicOpen f) _ h_loc_25023 J m s) hI)

private noncomputable def coefficient_ideal_sheaf (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) :
    X.IdealSheafData where
  ideal U := @gap_basis_ideal k _ _ _ (sections_algebra k p U.1) (I.ideal U) m s
  map_ideal_basicOpen := coefficient_ideal_basic_open_restriction k p I m s

@[simp] theorem coefficient_ideal_on_affine (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m s : ℕ) (U : X.affineOpens) :
    (iterated_coefficient_ideal k p I m s).ideal U =
      @gap_basis_ideal k _ _ _ (sections_algebra k p U.1) (I.ideal U) m s := by
  refine le_antisymm ?_ ?_
  · have hle : iterated_coefficient_ideal k p I m s ≤ coefficient_ideal_sheaf k p I m s := by
      rw [coefficient_ideal_eq_supremum]
      refine iSup_le fun c => ?_
      have key : ∀ V : X.affineOpens,
          (((List.range m).map (fun j => iterate_ideal_sheaf_1 k p j I ^ (c.1 j))).prod).ideal V ≤
            (coefficient_ideal_sheaf k p I m s).ideal V := by
        intro V
        rw [weighted_product_ideal_affine k p I m c.1 V]
        exact @weighted_ideal_below_gap_ideal k _ Γ(X, V.1) _ (sections_algebra k p V.1)
          (I.ideal V) m s c.1 c.2
      exact key
    exact hle U
  · refine (@gap_ideal_le_iff k _ Γ(X, U.1) _ (sections_algebra k p U.1)
      (I.ideal U) m s _).mpr ?_
    intro c hc
    rw [← weighted_product_ideal_affine k p I m c U]
    have hmono : ((List.range m).map (fun j => iterate_ideal_sheaf_1 k p j I ^ (c j))).prod ≤
        iterated_coefficient_ideal k p I m s := by
      rw [coefficient_ideal_eq_supremum]
      exact le_iSup (fun d : {d : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * d j} =>
        ((List.range m).map (fun j => iterate_ideal_sheaf_1 k p j I ^ (d.1 j))).prod) ⟨c, hc⟩
    exact hmono U

private theorem iterate_pow_le_coefficient_ideal (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) (t : ℕ) :
    (iterate_ideal_sheaf_1 k p (m - 1) I) ^ t ≤ iterated_coefficient_ideal k p I m t := by
  have h : ∀ U : X.affineOpens,
      ((iterate_ideal_sheaf_1 k p (m - 1) I) ^ t).ideal U ≤ (iterated_coefficient_ideal k p I m t).ideal U := by
    intro U
    have ten_101 : ((iterate_ideal_sheaf_1 k p (m - 1) I) ^ t).ideal U
        = ((iterate_ideal_sheaf_1 k p (m - 1) I).ideal U) ^ t :=
      congrFun (show ((iterate_ideal_sheaf_1 k p (m - 1) I) ^ t).ideal
          = (iterate_ideal_sheaf_1 k p (m - 1) I).ideal ^ t by
        rw [Scheme.IdealSheafData.ideal_pow]) U
    rw [ten_101, iterate_ideal_sheaf_apply, coefficient_ideal_on_affine]
    exact @last_iterate_pow_le_gap k _ Γ(X, U.1) _ (sections_algebra k p U.1)
      (I.ideal U) m hm t
  exact h

private theorem coefficient_ideal_one (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) :
    iterated_coefficient_ideal k p I m 1 = iterate_ideal_sheaf_1 k p (m - 1) I := by
  refine le_antisymm ?_ ?_
  · have h : ∀ U : X.affineOpens,
        (iterated_coefficient_ideal k p I m 1).ideal U ≤ (iterate_ideal_sheaf_1 k p (m - 1) I).ideal U := by
      intro U
      rw [coefficient_ideal_on_affine, iterate_ideal_sheaf_apply]
      exact @gap_one_le_iterate k _ Γ(X, U.1) _ (sections_algebra k p U.1) (I.ideal U) m hm
    exact h
  · have h := iterate_pow_le_coefficient_ideal k p I m hm 1
    rwa [pow_one] at h

theorem ideal_sheaf_eq_of_max_order : boundary_reduction_principle.{u} := by
  intro k _ _ _ X p _ _ I m hm hmax s
  refine le_antisymm ?_ ?_
  · have h : ∀ U : X.affineOpens,
        (relative_differential_ideal k p (iterated_coefficient_ideal k p I m (s + 1))).ideal U ≤
          (iterated_coefficient_ideal k p I m s).ideal U := by
      intro U
      rw [differential_ideal_sections, coefficient_ideal_on_affine, coefficient_ideal_on_affine]
      exact @transform_gap_succ_le k _ Γ(X, U.1) _ (sections_algebra k p U.1)
        (I.ideal U) m s
    exact h
  · rw [ideal_sheaf_le_iff_stalk_le]
    intro x
    have h_loc_11950 : ideal_order_at I x ≤ (m : ℕ∞) := hmax.smooth_ideal_reduction x
    rcases eq_or_lt_of_le h_loc_11950 with heq | hlt
    · obtain ⟨U, hU, hxU, n, c, j, parabolic_automorphism_and_mul_inv, -⟩ := exists_coefficient_chart k p I hm x heq
      have h_loc_18213 : c.exists_geometric_bound_of_generators j ∈ (ideal_sheaf_transform k p I m).ideal ⟨U, hU⟩ :=
        (chart_coordinate_condition_iff k p I m hU c j).mp parabolic_automorphism_and_mul_inv
      rw [ideal_sheaf_transform_sections] at h_loc_18213
      have hle : @gap_basis_ideal k _ Γ(X, U) _ (sections_algebra k p U) (I.ideal ⟨U, hU⟩) m s ≤
          @relative_ideal_transform_1 k _ Γ(X, U) _ (sections_algebra k p U)
            (@gap_basis_ideal k _ Γ(X, U) _ (sections_algebra k p U)
              (I.ideal ⟨U, hU⟩) m (s + 1)) := by
        let derivation_relation_of_algebraicity : Algebra k Γ(X, U) := sections_algebra k p U
        let algebraic_of_separating_polynomial : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
        have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.etale_chart_is_scalar_tower
        have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
          c.formally_etale_of_affine_chart hU
        let h_loc_4859 : Algebra ℚ Γ(X, U) :=
          RingHom.toAlgebra ((algebraMap k Γ(X, U)).comp (algebraMap ℚ k))
        have hδ : PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up j)
            (c.exists_geometric_bound_of_generators j) = 1 := by
          rw [← EtaleCoordinateChart.etale_coordinate_ulift c j]
          exact PolynomialGeometry.generator_coordinate_equals_one k (ULift.{u} (Fin n)) Γ(X, U)
            (ULift.up j)
        exact gap_le_transform_succ k (I.ideal ⟨U, hU⟩) m hm h_loc_18213
          (PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up j)) hδ s
      rw [stalk_ideal_eq_map_germ (iterated_coefficient_ideal k p I m s) x ⟨U, hU⟩ hxU,
        stalk_ideal_eq_map_germ (relative_differential_ideal k p (iterated_coefficient_ideal k p I m (s + 1))) x ⟨U, hU⟩ hxU]
      refine Ideal.map_mono ?_
      simp only [coefficient_ideal_on_affine, differential_ideal_sections]
      exact hle
    · have h_loc_22009 : x ∉ (iterate_ideal_sheaf_1 k p (m - 1) I).support := by
        intro hc
        have hmem : x ∈ order_at_least_locus I m := by
          rw [← support_iterate_eq_order_locus k p I hm]
          exact hc
        exact absurd ((mem_order_at_least_locus I m x).mp hmem) (not_le.mpr hlt)
      have htop : ideal_sheaf_stalk (iterate_ideal_sheaf_1 k p (m - 1) I) x = ⊤ :=
        not_not.mp fun hne2 => h_loc_22009 ((mem_support_iff_stalk_ne_top _ x).mpr hne2)
      have h1 : ideal_sheaf_stalk ((iterate_ideal_sheaf_1 k p (m - 1) I) ^ (s + 1)) x = ⊤ := by
        rw [ideal_stalk_pow, htop, ← Ideal.one_eq_top, one_pow]
      have h2 : ideal_sheaf_stalk (iterated_coefficient_ideal k p I m (s + 1)) x ≤
          ideal_sheaf_stalk (relative_differential_ideal k p (iterated_coefficient_ideal k p I m (s + 1))) x :=
        ideal_sheaf_stalk_mono (le_relative_differential_ideal k p (iterated_coefficient_ideal k p I m (s + 1))) x
      have h3 : (⊤ : Ideal _) ≤
          ideal_sheaf_stalk (relative_differential_ideal k p (iterated_coefficient_ideal k p I m (s + 1))) x := by
        rw [← h1]
        exact le_trans
          (ideal_sheaf_stalk_mono (iterate_pow_le_coefficient_ideal k p I m hm (s + 1)) x) h2
      exact le_trans le_top h3

theorem scheme_comparison_1 : boundary_extension_principle.{u} := by
  intro k _ _ _ X p _ _ I m hm hmax s hs
  have h3 : ∀ t : ℕ, relative_differential_ideal k p (iterated_coefficient_ideal k p I m (t + 1)) = iterated_coefficient_ideal k p I m t :=
    ideal_sheaf_eq_of_max_order k X p I m hm hmax
  have step : ∀ j t : ℕ, j ≤ t →
      iterate_ideal_sheaf_1 k p j (iterated_coefficient_ideal k p I m t) = iterated_coefficient_ideal k p I m (t - j) := by
    intro j
    induction j with
    | zero =>
        intro t _
        rw [iterate_absolute_ideal_sheaf_zero, Nat.sub_zero]
    | succ n ih =>
        intro t ht
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        have hn : n ≤ t' := by omega
        have he : t' + 1 - (n + 1) = t' - n := by omega
        rw [he, iterate_ideal_sheaf_add k p n 1 (iterated_coefficient_ideal k p I m (t' + 1)),
          iterate_ideal_sheaf_one, h3 t', ih t' hn]
  have exists_square_parameter_configuration := step (s - 1) s (by omega)
  have intertwine_transformed_operator : s - (s - 1) = 1 := by omega
  rw [exists_square_parameter_configuration, intertwine_transformed_operator, coefficient_ideal_one k p I m hm]

theorem boundary_descent_principle_holds :
    boundary_descent_principle.{u} := by
  intro k _ _ _ X p _ _ I m _ _ s hs
  have key : ∀ U : X.affineOpens,
      ((iterate_ideal_sheaf_1 k p (s - 1) (iterated_coefficient_ideal k p I m s)) *
          relative_differential_ideal k p (iterated_coefficient_ideal k p I m s)).ideal U ≤
        (iterated_coefficient_ideal k p I m s).ideal U := by
    intro U
    have hmul : ((iterate_ideal_sheaf_1 k p (s - 1) (iterated_coefficient_ideal k p I m s)) *
          relative_differential_ideal k p (iterated_coefficient_ideal k p I m s)).ideal U =
        (iterate_ideal_sheaf_1 k p (s - 1) (iterated_coefficient_ideal k p I m s)).ideal U *
          (relative_differential_ideal k p (iterated_coefficient_ideal k p I m s)).ideal U := by
      simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
    rw [hmul, iterate_ideal_sheaf_apply, differential_ideal_sections, coefficient_ideal_on_affine]
    exact @gap_mul_transform_le_gap k _ Γ(X, U.1) _ (sections_algebra k p U.1) (I.ideal U) m s hs
  exact key

end SchemeGeometry_7
