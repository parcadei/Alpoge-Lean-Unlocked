import Mathlib
import R.SchemeResolutionProperty_M25534
import R.RestrictCoordinateIdeal_M86799
import R.CoordinateImageEqAlgebraMap_M14291
import R.ExistsGeometricBoundOfGenerators_M86160
import R.AppTopCompApply_M67315
import R.ExistsGeometricBoundOfGenerators_M88175
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.IterateIdealSucc_M70167
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.SumSmulDerivationApply_M01054
import R.ExistsAffineOpenNeighborhood_M95754
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry_7

theorem support_subset_order_locus_of_le_pow {X : Scheme.{u}} (Z I : X.IdealSheafData) (m : ℕ)
    (h : I ≤ Z ^ m) : (Z.support : Set X) ⊆ order_at_least_locus I m := by
  intro x hx
  rw [mem_order_locus_iff_stalk_le_pow]
  have h1 : ideal_sheaf_stalk I x ≤ ideal_sheaf_stalk (Z ^ m) x := ideal_sheaf_stalk_mono h x
  rw [ideal_stalk_pow] at h1
  refine h1.trans (Ideal.pow_right_mono ?_ m)
  exact (mem_support_iff_stalk_le_maximal_ideal Z x).mp hx

private theorem coe_mem_support_iff {X : Scheme.{u}} (I : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (x : U) :
    (x : X) ∈ I.support ↔ I.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf x).asIdeal := by
  have := hU.isLocalization_stalk x
  rw [mem_support_iff_stalk_le_maximal_ideal, stalk_ideal_eq_map_germ I (x : X) ⟨U, hU⟩ x.2]
  constructor
  · intro hle y hy
    have h2 : (X.presheaf.germ U (x : X) x.2).hom y ∈
        IsLocalRing.maximalIdeal ↑(X.presheaf.stalk (x : X)) := hle (Ideal.mem_map_of_mem _ hy)
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (X.presheaf.stalk (x : X)) (hU.primeIdealOf x).asIdeal y).mp h2
  · intro hle
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (X.presheaf.stalk (x : X)) (hU.primeIdealOf x).asIdeal y).mpr (hle hy)

private theorem prime_ideal_of_from_spec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (q : PrimeSpectrum Γ(X, U)) : ∃ x : U, hU.primeIdealOf x = q := by
  have hmem : hU.fromSpec.base q ∈ U := by
    have h1 : hU.fromSpec.base q ∈ Set.range hU.fromSpec.base := ⟨q, rfl⟩
    rw [hU.range_fromSpec] at h1
    exact h1
  refine ⟨⟨hU.fromSpec.base q, hmem⟩, ?_⟩
  have hinj : Function.Injective hU.fromSpec.base := hU.fromSpec.isOpenEmbedding.injective
  apply hinj
  exact hU.fromSpec_primeIdealOf ⟨hU.fromSpec.base q, hmem⟩

private theorem not_mem_prime_of_mem_basic_open {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (g : Γ(X, U)) (x : U) (hxg : (x : X) ∈ X.basicOpen g) :
    g ∉ (hU.primeIdealOf x).asIdeal := by
  have := hU.isLocalization_stalk x
  have hunit : IsUnit ((X.presheaf.germ U (x : X) x.2).hom g) :=
    (X.mem_basicOpen g (x : X) x.2).mp hxg
  intro hmem
  have h2 := (IsLocalization.AtPrime.to_map_mem_maximal_iff
    (X.presheaf.stalk (x : X)) (hU.primeIdealOf x).asIdeal g).mpr hmem
  exact (IsLocalRing.mem_maximalIdeal _).mp h2 hunit

private theorem ideal_le_of_support_subset {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (Z J : X.IdealSheafData) (h_loc_1568 : (Z.ideal ⟨U, hU⟩).IsRadical)
    (hsupp : ∀ x : X, x ∈ Z.support → x ∈ U → x ∈ J.support) :
    J.ideal ⟨U, hU⟩ ≤ Z.ideal ⟨U, hU⟩ := by
  have h_loc_7723 : (Z.ideal ⟨U, hU⟩).radical = Z.ideal ⟨U, hU⟩ := h_loc_1568.radical
  rw [← h_loc_7723, Ideal.radical_eq_sInf]
  refine le_sInf ?_
  rintro q ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩
  obtain ⟨x, hxq⟩ := prime_ideal_of_from_spec hU ⟨q, rat_norm_inv_two_le_one⟩
  have h_loc_16496 : (hU.primeIdealOf x).asIdeal = q := congrArg PrimeSpectrum.asIdeal hxq
  have h_loc_21712 : (x : X) ∈ Z.support := by
    refine (coe_mem_support_iff Z hU x).mpr ?_
    rw [h_loc_16496]
    exact tangent_size_one_of_height_axioms
  have hxJ := hsupp (x : X) h_loc_21712 x.2
  have hfin := (coe_mem_support_iff J hU x).mp hxJ
  rw [h_loc_16496] at hfin
  exact hfin

private theorem ideal_eq_top_off_support {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : X.affineOpens) (hW : ∀ y : X, y ∈ W.1 → y ∉ Z.support) : Z.ideal W = ⊤ := by
  by_contra eva_108
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ eva_108
  have : P.IsPrime := hP.isPrime
  obtain ⟨x, hxq⟩ := prime_ideal_of_from_spec W.2 ⟨P, hP.isPrime⟩
  have h_loc_16496 : (W.2.primeIdealOf x).asIdeal = P := congrArg PrimeSpectrum.asIdeal hxq
  refine hW (x : X) x.2 ?_
  refine (coe_mem_support_iff Z W.2 x).mpr ?_
  rw [h_loc_16496]
  exact hle

private theorem le_pow_of_basic_open_cover {X : Scheme.{u}} (Z I : X.IdealSheafData) (m : ℕ)
    (hloc : ∀ (V : X.affineOpens) (x : X), x ∈ V.1 →
      ∃ g : Γ(X, V.1), x ∈ X.basicOpen g ∧
        I.ideal (X.affineBasicOpen g) ≤ Z.ideal (X.affineBasicOpen g) ^ m) :
    I ≤ Z ^ m := by
  have key : ∀ V : X.affineOpens, I.ideal V ≤ (Z ^ m).ideal V := by
    intro V
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
    intro a ha
    by_contra hcon
    have hcol : ((Z.ideal V) ^ m).colon (Ideal.span {a}) ≠ ⊤ := by
      intro htop
      have h1 : (1 : Γ(X, V.1)) ∈ ((Z.ideal V) ^ m).colon (Ideal.span {a}) := by
        rw [htop]; exact Submodule.mem_top
      have h2 := Submodule.mem_colon.mp h1 a (Ideal.mem_span_singleton_self a)
      rw [smul_eq_mul, one_mul] at h2
      exact hcon h2
    obtain ⟨P, hP, hle_118⟩ := Ideal.exists_le_maximal _ hcol
    have : P.IsPrime := hP.isPrime
    obtain ⟨x, hxq⟩ := prime_ideal_of_from_spec V.2 ⟨P, hP.isPrime⟩
    have h_loc_16496 : (V.2.primeIdealOf x).asIdeal = P := congrArg PrimeSpectrum.asIdeal hxq
    obtain ⟨g, hxg, h_le_472⟩ := hloc V (x : X) x.2
    have h_loc_5630 : g ∉ P := by
      have hg := not_mem_prime_of_mem_basic_open V.2 g x hxg
      rw [h_loc_16496] at hg
      exact hg
    let _ : Algebra Γ(X, V.1) Γ(X, X.basicOpen g) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom.toAlgebra
    have : IsLocalization.Away g Γ(X, X.basicOpen g) := V.2.isLocalization_basicOpen g
    have hI : Ideal.map (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) (I.ideal V) =
        I.ideal (X.affineBasicOpen g) := I.map_ideal_basicOpen V g
    have int_109 : Ideal.map (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) (Z.ideal V) =
        Z.ideal (X.affineBasicOpen g) := Z.map_ideal_basicOpen V g
    have hmem : (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) a ∈
        Ideal.map (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) ((Z.ideal V) ^ m) := by
      rw [Ideal.map_pow, int_109]
      exact h_le_472 (hI ▸ Ideal.mem_map_of_mem _ ha)
    rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g)] at hmem
    obtain ⟨⟨map_polynomial_family_comp, cont_diff_at_smul_fderiv_apply⟩, heq⟩ := hmem
    rw [← map_mul] at heq
    obtain ⟨tm, hct⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers g)
      Γ(X, X.basicOpen g)).mp heq
    have h_loc_15134 : ((tm : Γ(X, V.1)) * (cont_diff_at_smul_fderiv_apply : Γ(X, V.1))) * a ∈ (Z.ideal V) ^ m := by
      have h3 : ((tm : Γ(X, V.1)) * (cont_diff_at_smul_fderiv_apply : Γ(X, V.1))) * a
          = (tm : Γ(X, V.1)) * (a * (cont_diff_at_smul_fderiv_apply : Γ(X, V.1))) := by ring
      rw [h3, hct]
      exact Ideal.mul_mem_left _ _ map_polynomial_family_comp.2
    have h_loc_3020 : ((tm : Γ(X, V.1)) * (cont_diff_at_smul_fderiv_apply : Γ(X, V.1))) ∈
        ((Z.ideal V) ^ m).colon (Ideal.span {a}) := by
      refine Submodule.mem_colon.mpr ?_
      intro q hq
      obtain ⟨cc, rfl⟩ := Ideal.mem_span_singleton'.mp hq
      have h4 : ((tm : Γ(X, V.1)) * (cont_diff_at_smul_fderiv_apply : Γ(X, V.1))) • (cc * a)
          = cc * (((tm : Γ(X, V.1)) * (cont_diff_at_smul_fderiv_apply : Γ(X, V.1))) * a) := by
        rw [smul_eq_mul]; ring
      rw [h4]
      exact Ideal.mul_mem_left _ _ h_loc_15134
    obtain ⟨i, hi⟩ := tm.2
    obtain ⟨j, hj⟩ := cont_diff_at_smul_fderiv_apply.2
    have polynomial_criterion_of_level_bounds : (tm : Γ(X, V.1)) * (cont_diff_at_smul_fderiv_apply : Γ(X, V.1)) = g ^ (i + j) := by
      rw [← hi, ← hj, pow_add]
    have h_loc_3566 : g ^ (i + j) ∈ P := polynomial_criterion_of_level_bounds ▸ hle_118 h_loc_3020
    exact h_loc_5630 (hP.isPrime.mem_of_pow_mem _ h_loc_3566)
  exact key

private theorem is_unit_of_pos_nat (k : Type*) [Field k] [CharZero k]
    (R : Type*) [CommRing R] [Algebra k R] {r : ℕ} (hr : 1 ≤ r) : IsUnit ((r : ℕ) : R) := by
  have h0 : ((r : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ((r : ℕ) : R) = algebraMap k R ((r : ℕ) : k) := (map_natCast (algebraMap k R) r).symm
  rw [h1]
  exact IsUnit.map (algebraMap k R) (IsUnit.mk0 ((r : ℕ) : k) h0)

theorem coordinate_stratum_ideal_sections {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : EtaleCoordinateChart p U n) (Z : X.IdealSheafData) (S : Finset (Fin n))
    (h : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) :
    (Z.ideal ⟨U, hU⟩).IsRadical := by
  classical
  have is_unit_of_matrix_base_change : Ideal.map c.blowup_chart_map (coordinate_ideal_of_finset k n S) = Z.ideal ⟨U, hU⟩ :=
    c.map_coordinate_ideal_1 hU Z S h
  have hg := coordinate_ideal_quotient_map k n S c.blowup_chart_map (c.blowup_chart_map_etale hU)
    (Z.ideal ⟨U, hU⟩) is_unit_of_matrix_base_change.symm
  let _ : Algebra (polynomial_space_1 k (n - S.card)) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
    RingHom.toAlgebra
      (((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)).comp c.blowup_chart_map).comp (remaining_coordinate_inclusion k n S).toRingHom)
  have : Algebra.Etale (polynomial_space_1 k (n - S.card)) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) := hg
  have h_loc_10644 : IsReduced (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) := by
    refine isReduced_ofLocalizationMaximal _ ?_
    intro q hq
    have : q.IsPrime := hq.isPrime
    have := regular_local_etale_at_prime k (n - S.card)
      (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) q
    have : IsDomain (Localization.AtPrime q) := inferInstance
    exact ⟨fun x hx => hx.eq_zero⟩
  exact (Ideal.isRadical_iff_quotient_reduced _).mpr h_loc_10644

theorem coordinate_stratum_local_equations {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {U : X.Opens}
    (hU : IsAffineOpen U) {n : ℕ} (c : EtaleCoordinateChart p U n) (Z : X.IdealSheafData)
    (S : Finset (Fin n)) (h : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (m : ℕ)
    (I : X.IdealSheafData)
    (h_loc_11950 : ∀ x : X, x ∈ Z.support → x ∈ U → x ∈ order_at_least_locus I m) :
    I.ideal ⟨U, hU⟩ ≤ Z.ideal ⟨U, hU⟩ ^ m := by
  classical
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0
    rw [pow_zero, Ideal.one_eq_top]
    exact le_top
  let h_loc_5870 : Algebra k Γ(X, U) := sections_algebra k p U
  let algebraic_of_separating_polynomial : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
  have h_loc_3154 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.etale_chart_is_scalar_tower
  have h_loc_10003 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
    c.formally_etale_of_affine_chart hU
  let xs : {i : Fin n // i ∈ S} → Γ(X, U) := fun i => c.exists_geometric_bound_of_generators i.1
  let LieDirectSumDecomposition : {i : Fin n // i ∈ S} → Derivation k Γ(X, U) Γ(X, U) :=
    fun i => PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up i.1)
  have hD : ∀ i j : {i : Fin n // i ∈ S}, LieDirectSumDecomposition i (xs j) = if i = j then 1 else 0 := by
    intro i j
    show (PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up i.1))
        (c.exists_geometric_bound_of_generators j.1) = if i = j then 1 else 0
    rw [← c.etale_coordinate_ulift j.1, PolynomialGeometry.coordinate_derivation_generator]
    have hiff : (ULift.up.{u} i.1 = ULift.up.{u} j.1) ↔ i = j := by
      constructor
      · intro hh
        exact Subtype.ext (congrArg ULift.down hh)
      · intro hh
        rw [hh]
    by_cases hij : i = j
    · rw [if_pos (hiff.mpr hij), if_pos hij]
    · rw [if_neg (fun hh => hij (hiff.mp hh)), if_neg hij]
  have hrange : Set.range xs = c.exists_geometric_bound_of_generators '' (S : Set (Fin n)) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.1, i.2, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  have hlo_136 : Ideal.span (Set.range xs) = Z.ideal ⟨U, hU⟩ := by
    rw [hrange, c.ideal_eq_span_coordinates hU Z S h]
  have hunit : ∀ r : ℕ, 1 ≤ r → IsUnit ((r : ℕ) : Γ(X, U)) := by
    intro r hr
    exact is_unit_of_pos_nat k Γ(X, U) hr
  have hbase : iterate_ideal_operation k (m - 1) (I.ideal ⟨U, hU⟩) ≤ Z.ideal ⟨U, hU⟩ := by
    have h1 : (iterate_ideal_sheaf_1 k p (m - 1) I).ideal ⟨U, hU⟩ ≤ Z.ideal ⟨U, hU⟩ := by
      refine ideal_le_of_support_subset hU Z (iterate_ideal_sheaf_1 k p (m - 1) I)
        (coordinate_stratum_ideal_sections p hU c Z S h) ?_
      intro y hy hyU
      have h2 : ((iterate_ideal_sheaf_1 k p (m - 1) I).support : Set X) = order_at_least_locus I m :=
        support_iterate_eq_order_locus k p I hm
      have h3 : y ∈ order_at_least_locus I m := h_loc_11950 y hy hyU
      rw [← h2] at h3
      exact h3
    calc iterate_ideal_operation k (m - 1) (I.ideal ⟨U, hU⟩)
        = (iterate_ideal_sheaf_1 k p (m - 1) I).ideal ⟨U, hU⟩ :=
          (iterate_ideal_sheaf_apply k p (m - 1) I ⟨U, hU⟩).symm
      _ ≤ Z.ideal ⟨U, hU⟩ := h1
  have key : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      iterate_ideal_operation k (m - j) (I.ideal ⟨U, hU⟩) ≤ Z.ideal ⟨U, hU⟩ ^ j := by
    intro j
    induction j with
    | zero => intro hj; exact absurd hj (by omega)
    | succ j ih =>
      intro _ hjm
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · subst hj0
        simpa using hbase
      · intro f hf
        have h_mem_1612 : f ∈ iterate_ideal_operation k (m - j) (I.ideal ⟨U, hU⟩) :=
          iterate_ideal_mono k (show m - (j + 1) ≤ m - j by omega) _ hf
        have h_mem_1994 : f ∈ Z.ideal ⟨U, hU⟩ ^ j := ih hj0 (by omega) h_mem_1612
        have transformed_vector_eigenvalue : ∀ i : {i : Fin n // i ∈ S}, (LieDirectSumDecomposition i) f ∈ Z.ideal ⟨U, hU⟩ ^ j := by
          intro i
          refine ih hj0 (by omega) ?_
          have h4 : (LieDirectSumDecomposition i) f ∈ relative_ideal_transform_1 k (iterate_ideal_operation k (m - (j + 1)) (I.ideal ⟨U, hU⟩)) :=
            derivation_mem_differential_ideal_1 k _ (LieDirectSumDecomposition i) hf
          rw [← iterate_ideal_succ] at h4
          exact iterate_ideal_mono k (show m - (j + 1) + 1 ≤ m - j by omega) _ h4
        have hf' : f ∈ Ideal.span (Set.range xs) ^ j := by rw [hlo_136]; exact h_mem_1994
        have h_diff_50 : ∀ i : {i : Fin n // i ∈ S}, (LieDirectSumDecomposition i) f ∈ Ideal.span (Set.range xs) ^ j := by
          intro i
          rw [hlo_136]
          exact transformed_vector_eigenvalue i
        have hres := coordinate_derivation_unit_bound k xs LieDirectSumDecomposition hD (hunit j hj0) hf' h_diff_50
        rw [hlo_136] at hres
        exact hres
  have hfin := key m hm le_rfl
  rw [Nat.sub_self, iterate_ideal_zero] at hfin
  exact hfin

theorem ideal_power_containment_of_local {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z I : X.IdealSheafData)
    (m : ℕ)
    (h_loc_84 : ∀ x : X, x ∈ Z.support →
      ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n) (S : Finset (Fin n)),
        restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S)
    (h_loc_11950 : (Z.support : Set X) ⊆ order_at_least_locus I m) :
    I ≤ Z ^ m := by
  refine le_pow_of_basic_open_cover Z I m ?_
  intro V x hx
  by_cases h_loc_21712 : x ∈ Z.support
  · obtain ⟨U, hxU, n, c, S, hS⟩ := h_loc_84 x h_loc_21712
    obtain ⟨g, hgU, hxg⟩ := V.2.exists_basicOpen_le (⟨x, hxU⟩ : U) hx
    refine ⟨g, hxg, ?_⟩
    have h_loc_20194 : IsAffineOpen (X.basicOpen g) := V.2.basicOpen g
    have h_loc_9070 : restrict_ideal_sheaf Z (X.basicOpen g) = (c.exists_algebraically_closed_lift hgU).coordinate_stratum_ideal_1 S :=
      restrict_coordinate_ideal hgU c Z S hS
    exact coordinate_stratum_local_equations p h_loc_20194 (c.exists_algebraically_closed_lift hgU) Z S h_loc_9070 m I
      (fun y hy _ => h_loc_11950 hy)
  · have h_loc_17948 : IsOpen ((Z.support : Set X)ᶜ) := Z.support.2.isOpen_compl
    have h_mem_1366 : x ∈ (⟨(Z.support : Set X)ᶜ, h_loc_17948⟩ : X.Opens) := h_loc_21712
    obtain ⟨g, h_loc_13552, hxg⟩ :=
      V.2.exists_basicOpen_le (⟨x, h_mem_1366⟩ : (⟨(Z.support : Set X)ᶜ, h_loc_17948⟩ : X.Opens)) hx
    refine ⟨g, hxg, ?_⟩
    have htop : Z.ideal (X.affineBasicOpen g) = ⊤ := by
      refine ideal_eq_top_off_support Z (X.affineBasicOpen g) ?_
      intro y hy
      have hy' : y ∈ X.basicOpen g := hy
      exact h_loc_13552 hy'
    rw [htop, ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top]
    exact le_top

theorem ideal_boundary_of_smooth_center {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z I : X.IdealSheafData)
    (E : List X.IdealSheafData) (hE : boundary_resolution_condition p Z E) (m : ℕ)
    (h_loc_11950 : (Z.support : Set X) ⊆ order_at_least_locus I m) :
    I ≤ Z ^ m := by
  refine ideal_power_containment_of_local p Z I m ?_ h_loc_11950
  unfold boundary_resolution_condition at hE
  intro x hx
  obtain ⟨U, hxU, n, c, _, S, _, _, _, int_109⟩ := hE x hx
  exact ⟨U, hxU, n, c, S, int_109⟩

theorem le_power_iff_support_condition {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z I : X.IdealSheafData)
    (E : List X.IdealSheafData) (hE : boundary_resolution_condition p Z E) (m : ℕ) :
    I ≤ Z ^ m ↔ (Z.support : Set X) ⊆ order_at_least_locus I m :=
  ⟨fun h => support_subset_order_locus_of_le_pow Z I m h,
   fun h => ideal_boundary_of_smooth_center p Z I E hE m h⟩

end SchemeGeometry_7
