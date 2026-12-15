import Mathlib
import R.ExistsGeometricBoundOfGenerators_M88175
import R.ExistsGeometricBoundOfGenerators_M03951
import R.ResidueTensorDifferentialMul_M66133

open scoped TensorProduct

namespace SchemeGeometry_7
namespace PolynomialGeometry

section h_arg_13230

private theorem exists_finite_spanning_subfamily {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ι : Type*} [DecidableEq ι] (C : Set V) (map_polynomial_family_comp : ι → V) :
    ∀ (n : ℕ) (J : Finset ι), J.card ≤ n →
      Submodule.span K (C ∪ map_polynomial_family_comp '' (↑J : Set ι)) = ⊤ →
      ∃ J' : Finset ι, Submodule.span K (C ∪ map_polynomial_family_comp '' (↑J' : Set ι)) = ⊤ ∧
        ∀ j ∈ J', Submodule.span K (C ∪ map_polynomial_family_comp '' (↑(J'.erase j) : Set ι)) ≠ ⊤ := by
  intro n
  induction n with
  | zero =>
      intro J hcard blo_104
      refine ⟨J, blo_104, fun j hj => ?_⟩
      have hpos : 0 < J.card := Finset.card_pos.mpr ⟨j, hj⟩
      exact absurd hcard (by omega)
  | succ n ih =>
      intro J hcard blo_104
      by_cases hs : ∃ j ∈ J, Submodule.span K (C ∪ map_polynomial_family_comp '' (↑(J.erase j) : Set ι)) = ⊤
      · obtain ⟨j, h_mem_362, h_loc_21592⟩ := hs
        refine ih (J.erase j) ?_ h_loc_21592
        have hce : (J.erase j).card = J.card - 1 := Finset.card_erase_of_mem h_mem_362
        omega
      · push Not at hs
        exact ⟨J, blo_104, hs⟩

private theorem span_insert_coordinate {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ι : Type*} [DecidableEq ι] {C : Set V} {map_polynomial_family_comp : ι → V} {J : Finset ι} {eventually_eq_of_equal_invariants : ι}
    (h_loc_21070 : Submodule.span K (C ∪ map_polynomial_family_comp '' (↑J : Set ι)) = ⊤)
    (hb : map_polynomial_family_comp eventually_eq_of_equal_invariants ∈ Submodule.span K (C ∪ map_polynomial_family_comp '' (↑(J.erase eventually_eq_of_equal_invariants) : Set ι))) :
    Submodule.span K (C ∪ map_polynomial_family_comp '' (↑(J.erase eventually_eq_of_equal_invariants) : Set ι)) = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← h_loc_21070, Submodule.span_le]
  rintro v (wed_100 | ⟨j, hj, rfl⟩)
  · exact Submodule.subset_span (Set.mem_union_left _ wed_100)
  · by_cases h_loc_15441 : j = eventually_eq_of_equal_invariants
    · rw [h_loc_15441]
      exact hb
    · exact Submodule.subset_span (Set.mem_union_right _
        ⟨j, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨h_loc_15441, Finset.mem_coe.mp hj⟩), rfl⟩)

theorem exists_basis_extending_independent {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V) (h : ℕ)
    (c : Fin h → V) (hc : LinearIndependent K c) :
    ∃ (J : Finset ι) (B : Module.Basis (Fin h ⊕ {j : ι // j ∈ J}) K V),
      (∀ i : Fin h, B (Sum.inl i) = c i) ∧
        ∀ j : {j : ι // j ∈ J}, B (Sum.inr j) = b (j : ι) := by
  classical
  have h_loc_11480 : Submodule.span K
      (Set.range c ∪ (⇑b) '' (↑(Finset.univ : Finset ι) : Set ι)) = ⊤ := by
    refine le_antisymm le_top ?_
    have hsub : Set.range (⇑b) ⊆ Set.range c ∪ (⇑b) '' (↑(Finset.univ : Finset ι) : Set ι) := by
      rintro _ ⟨i, rfl⟩
      exact Set.mem_union_right _ ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i), rfl⟩
    calc (⊤ : Submodule K V) = Submodule.span K (Set.range (⇑b)) := b.span_eq.symm
      _ ≤ _ := Submodule.span_mono hsub
  obtain ⟨J, h_loc_21070, h_arg_13404⟩ :=
    exists_finite_spanning_subfamily (K := K) (Set.range c) (⇑b)
      (Finset.univ : Finset ι).card Finset.univ le_rfl h_loc_11480
  have hrange : Set.range (Sum.elim c (fun j : {j : ι // j ∈ J} => b (j : ι)))
      = Set.range c ∪ (⇑b) '' (↑J : Set ι) := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      cases x with
      | inl i => exact Set.mem_union_left _ ⟨i, rfl⟩
      | inr j => exact Set.mem_union_right _ ⟨(j : ι), Finset.mem_coe.mpr j.2, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr ⟨j, Finset.mem_coe.mp hj⟩, rfl⟩
  have hli : LinearIndependent K (Sum.elim c (fun j : {j : ι // j ∈ J} => b (j : ι))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : (∑ i : Fin h, g (Sum.inl i) • c i)
        + (∑ j : {j : ι // j ∈ J}, g (Sum.inr j) • b (j : ι)) = 0 := by
      rw [Fintype.sum_sum_type] at hg
      exact hg
    have hz : ∀ j : {j : ι // j ∈ J}, g (Sum.inr j) = 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ := hcon
      have hsplit : (∑ j : {j : ι // j ∈ J}, g (Sum.inr j) • b (j : ι))
          = g (Sum.inr eventually_eq_of_equal_invariants) • b (eventually_eq_of_equal_invariants : ι)
            + ∑ j ∈ Finset.univ.erase eventually_eq_of_equal_invariants, g (Sum.inr j) • b (j : ι) :=
        (Finset.add_sum_erase Finset.univ
          (fun j : {j : ι // j ∈ J} => g (Sum.inr j) • b (j : ι)) (Finset.mem_univ eventually_eq_of_equal_invariants)).symm
      rw [hsplit] at hg'
      have hA : (∑ i : Fin h, g (Sum.inl i) • c i)
          ∈ Submodule.span K (Set.range c ∪ (⇑b) '' (↑(J.erase (eventually_eq_of_equal_invariants : ι)) : Set ι)) := by
        refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span (Set.mem_union_left _ ⟨i, rfl⟩)
      have hB : (∑ j ∈ Finset.univ.erase eventually_eq_of_equal_invariants, g (Sum.inr j) • b (j : ι))
          ∈ Submodule.span K (Set.range c ∪ (⇑b) '' (↑(J.erase (eventually_eq_of_equal_invariants : ι)) : Set ι)) := by
        refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
        have eva_108 : (j : ι) ≠ (eventually_eq_of_equal_invariants : ι) := by
          intro hh
          exact (Finset.ne_of_mem_erase hj) (Subtype.ext hh)
        exact Submodule.subset_span (Set.mem_union_right _
          ⟨(j : ι), Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨eva_108, j.2⟩), rfl⟩)
      have h_loc_23743 : g (Sum.inr eventually_eq_of_equal_invariants) • b (eventually_eq_of_equal_invariants : ι)
          ∈ Submodule.span K (Set.range c ∪ (⇑b) '' (↑(J.erase (eventually_eq_of_equal_invariants : ι)) : Set ι)) := by
        have local_valuation_transfer_of_variable_family : g (Sum.inr eventually_eq_of_equal_invariants) • b (eventually_eq_of_equal_invariants : ι)
            = ((∑ i : Fin h, g (Sum.inl i) • c i)
                + (g (Sum.inr eventually_eq_of_equal_invariants) • b (eventually_eq_of_equal_invariants : ι)
                  + ∑ j ∈ Finset.univ.erase eventually_eq_of_equal_invariants, g (Sum.inr j) • b (j : ι)))
              - (∑ i : Fin h, g (Sum.inl i) • c i)
              - ∑ j ∈ Finset.univ.erase eventually_eq_of_equal_invariants, g (Sum.inr j) • b (j : ι) := by
          abel
        rw [local_valuation_transfer_of_variable_family, hg']
        exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.zero_mem _) hA) hB
      have h_loc_23280 : b (eventually_eq_of_equal_invariants : ι)
          ∈ Submodule.span K (Set.range c ∪ (⇑b) '' (↑(J.erase (eventually_eq_of_equal_invariants : ι)) : Set ι)) := by
        have eval2_smul_of_is_homogeneous := Submodule.smul_mem _ (g (Sum.inr eventually_eq_of_equal_invariants))⁻¹ h_loc_23743
        rwa [smul_smul, inv_mul_cancel₀ hj0, one_smul] at eval2_smul_of_is_homogeneous
      exact h_arg_13404 (eventually_eq_of_equal_invariants : ι) eventually_eq_of_equal_invariants.2 (span_insert_coordinate h_loc_21070 h_loc_23280)
    intro x
    cases x with
    | inl i =>
        have house_zero_2 : (∑ j : {j : ι // j ∈ J}, g (Sum.inr j) • b (j : ι)) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hz j, zero_smul]
        rw [house_zero_2, add_zero] at hg'
        exact Fintype.linearIndependent_iff.mp hc (fun i => g (Sum.inl i)) hg' i
    | inr j => exact hz j
  have commuting_matrix_polynomial_relation : (⊤ : Submodule K V)
      ≤ Submodule.span K (Set.range (Sum.elim c (fun j : {j : ι // j ∈ J} => b (j : ι)))) := by
    rw [hrange]
    exact le_of_eq h_loc_21070.symm
  refine ⟨J, Module.Basis.mk hli commuting_matrix_polynomial_relation, fun i => ?_, fun j => ?_⟩
  · exact Module.Basis.mk_apply hli commuting_matrix_polynomial_relation (Sum.inl i)
  · exact Module.Basis.mk_apply hli commuting_matrix_polynomial_relation (Sum.inr j)

end h_arg_13230

section h_arg_8722

variable (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S] (S' : Type*) [CommRing S']
  [Algebra (MvPolynomial ι k) S] [Algebra (MvPolynomial ι k) S'] [Algebra S S']
  [IsScalarTower (MvPolynomial ι k) S S']

theorem algebra_map_coordinate (i : ι) :
    algebraMap S S' (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S' i := by
  rw [chart_coordinate_eq_pullback, chart_coordinate_eq_pullback]
  exact (IsScalarTower.algebraMap_apply (MvPolynomial ι k) S S' (MvPolynomial.X i)).symm

end h_arg_8722

section h_arg_11107

variable (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
  (S : Type*) [CommRing S] (S' : Type*) [CommRing S']
  [Algebra k S] [Algebra k S'] [Algebra (MvPolynomial ι k) S] [Algebra (MvPolynomial ι k) S']
  [Algebra S S'] [IsScalarTower k (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S']
  [IsScalarTower k S S'] [IsScalarTower (MvPolynomial ι k) S S']
  [Algebra.FormallyEtale (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S']

private theorem polynomial_algebra_base_change
    (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (S : Type*) [CommRing S] (S' : Type*) [CommRing S']
    [Algebra k S] [Algebra k S'] [Algebra (MvPolynomial ι k) S] [Algebra (MvPolynomial ι k) S']
    [Algebra S S'] [IsScalarTower k (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S']
    [IsScalarTower k S S'] [IsScalarTower (MvPolynomial ι k) S S']
    [Algebra.FormallyEtale (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S']
    (ω : KaehlerDifferential k S) (i : ι) :
    (kaehler_differential_basis k ι S').repr (KaehlerDifferential.map k k S S' ω) i
      = algebraMap S S' ((kaehler_differential_basis k ι S).repr ω i) := by
  have hb : ∀ j : ι, KaehlerDifferential.map k k S S' (kaehler_differential_basis k ι S j)
      = kaehler_differential_basis k ι S' j := by
    intro j
    simp only [kaehler_basis_eq_differential, KaehlerDifferential.map_D,
      algebra_map_coordinate]
  have hω : ω = ∑ j : ι, (kaehler_differential_basis k ι S).repr ω j • kaehler_differential_basis k ι S j :=
    ((kaehler_differential_basis k ι S).sum_repr ω).symm
  have key : KaehlerDifferential.map k k S S' ω
      = ∑ j : ι, algebraMap S S' ((kaehler_differential_basis k ι S).repr ω j) • kaehler_differential_basis k ι S' j := by
    conv_lhs => rw [hω]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [map_smul, hb j]
    exact algebra_compatible_smul S' ((kaehler_differential_basis k ι S).repr ω j) (kaehler_differential_basis k ι S' j)
  rw [key]
  simp only [Module.Basis.repr_sum_self]

theorem differential_det_base_change (v : ι → S) :
    algebraMap S S' ((kaehler_differential_basis k ι S).det fun i : ι => KaehlerDifferential.D k S (v i)) =
      (kaehler_differential_basis k ι S').det
        fun i : ι => KaehlerDifferential.D k S' (algebraMap S S' (v i)) := by
  have h_loc_21243 : (algebraMap S S').mapMatrix
        ((kaehler_differential_basis k ι S).toMatrix fun i : ι => KaehlerDifferential.D k S (v i))
      = (kaehler_differential_basis k ι S').toMatrix
        fun i : ι => KaehlerDifferential.D k S' (algebraMap S S' (v i)) := by
    ext i j
    have h0 : KaehlerDifferential.D k S' (algebraMap S S' (v j))
        = KaehlerDifferential.map k k S S' (KaehlerDifferential.D k S (v j)) := by
      simp only [KaehlerDifferential.map_D]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Module.Basis.toMatrix_apply, h0]
    exact (polynomial_algebra_base_change k ι S S' (KaehlerDifferential.D k S (v j)) i).symm
  rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det, h_loc_21243]

end h_arg_11107

section Criterion

theorem smooth_polynomial_basis (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (T : Type*) [CommRing T] [Algebra k T] [Algebra (MvPolynomial ι k) T]
    [IsScalarTower k (MvPolynomial ι k) T] [Algebra.FormallySmooth k T]
    (e : Module.Basis ι T (KaehlerDifferential k T)) (w : ι → T)
    (hw : ∀ i : ι, w i = PolynomialIdentities.exists_geometric_bound_of_generators k ι T i)
    (dif_105 : IsUnit (e.det fun i : ι => KaehlerDifferential.D k T (w i))) :
    Algebra.FormallyEtale (MvPolynomial ι k) T := by
  have h_loc_24996 : (fun i : ι => KaehlerDifferential.D k T (PolynomialIdentities.exists_geometric_bound_of_generators k ι T i)) =
      fun i : ι => KaehlerDifferential.D k T (w i) := by
    funext i
    rw [hw i]
  have h : IsUnit (e.det fun i : ι =>
      KaehlerDifferential.D k T (PolynomialIdentities.exists_geometric_bound_of_generators k ι T i)) := by
    rw [h_loc_24996]
    exact dif_105
  exact PolynomialIdentities.formally_etale_of_differential_basis k ι T e h

theorem differential_basis_of_unit_det_1 {k : Type*} [CommRing k] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : Type*} [CommRing T] [Algebra k T] [Algebra.FormallySmooth k T]
    (e : Module.Basis ι T (KaehlerDifferential k T)) (w : ι → T)
    (dif_105 : IsUnit (e.det fun i : ι => KaehlerDifferential.D k T (w i))) :
    letI : Algebra (MvPolynomial ι k) T :=
      (MvPolynomial.aeval w : MvPolynomial ι k →ₐ[k] T).toRingHom.toAlgebra
    Algebra.FormallyEtale (MvPolynomial ι k) T := by
  let h_loc_856 : Algebra (MvPolynomial ι k) T :=
    (MvPolynomial.aeval w : MvPolynomial ι k →ₐ[k] T).toRingHom.toAlgebra
  have is_unit_of_matrix_base_change : ∀ p : MvPolynomial ι k,
      algebraMap (MvPolynomial ι k) T p = MvPolynomial.aeval w p := fun _ => rfl
  have h_loc_3208 : IsScalarTower k (MvPolynomial ι k) T :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [is_unit_of_matrix_base_change, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  show Algebra.FormallyEtale (MvPolynomial ι k) T
  refine smooth_polynomial_basis k ι T e w (fun i => ?_) dif_105
  show w i = algebraMap (MvPolynomial ι k) T (MvPolynomial.X i)
  rw [is_unit_of_matrix_base_change, MvPolynomial.aeval_X]

end Criterion

section Generators

theorem span_range_mul_units {A : Type*} [CommRing A] {n : ℕ}
    (y z c : Fin n → A) (hc : ∀ i, IsUnit (c i)) (hz : ∀ i, z i = y i * c i) :
    Ideal.span (Set.range z) = Ideal.span (Set.range y) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro w ⟨i, rfl⟩
    rw [SetLike.mem_coe, hz i]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro w ⟨i, rfl⟩
    obtain ⟨v, wed_100⟩ := hc i
    have hy : y i = z i * (↑v⁻¹ : A) := by
      rw [hz i, ← wed_100, mul_assoc, Units.mul_inv, mul_one]
    rw [SetLike.mem_coe, hy]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem localized_coordinate_system (k : Type*) [CommRing k] (S : Type*) [CommRing S] [Algebra k S]
    (q : Ideal S) [q.IsPrime] (A : Type*) [CommRing A] [Algebra S A] [Algebra k A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] (h : ℕ) (y : Fin h → A)
    (hlo_136 : Ideal.span (Set.range y) = IsLocalRing.maximalIdeal A)
    (hindep : LinearIndependent (IsLocalRing.ResidueField A)
      fun i : Fin h =>
        (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (y i)) :
    ∃ s : Fin h → S,
      (∀ i : Fin h, s i ∈ q) ∧
      Ideal.span (Set.range fun i : Fin h => algebraMap S A (s i)) =
        IsLocalRing.maximalIdeal A ∧
      LinearIndependent (IsLocalRing.ResidueField A)
        fun i : Fin h =>
          (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            KaehlerDifferential.D k A (algebraMap S A (s i)) := by
  classical
  choose p hp using fun i : Fin h =>
    IsLocalization.surj (M := q.primeCompl) (S := A) (y i)
  obtain ⟨s, c, hcu, hmul⟩ : ∃ (s : Fin h → S) (c : Fin h → A),
      (∀ i, IsUnit (c i)) ∧ ∀ i, algebraMap S A (s i) = y i * c i :=
    ⟨fun i => (p i).1, fun i => algebraMap S A ((p i).2 : S),
      fun i => IsLocalization.map_units (M := q.primeCompl) (S := A) ((p i).2),
      fun i => (hp i).symm⟩
  have h_mem_1144 : ∀ i : Fin h, y i ∈ IsLocalRing.maximalIdeal A := by
    intro i
    rw [← hlo_136]
    exact Ideal.subset_span ⟨i, rfl⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · intro i
    by_contra hni
    have hunit : IsUnit (algebraMap S A (s i)) :=
      IsLocalization.map_units (M := q.primeCompl) (S := A) ⟨s i, hni⟩
    have hmem : algebraMap S A (s i) ∈ IsLocalRing.maximalIdeal A := by
      rw [hmul i]
      exact Ideal.mul_mem_right _ _ (h_mem_1144 i)
    exact mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hmem) hunit
  · refine Eq.trans ?_ hlo_136
    exact span_range_mul_units y
      (fun i : Fin h => algebraMap S A (s i)) c hcu hmul
  · have eva_108 : ∀ i : Fin h, IsLocalRing.residue A (c i) ≠ 0 := fun i =>
      ((hcu i).map (IsLocalRing.residue A)).ne_zero
    have h_loc_24996 : (fun i : Fin h => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (s i))) =
        fun i : Fin h => IsLocalRing.residue A (c i) •
          ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (y i)) := by
      funext i
      rw [hmul i]
      exact KaehlerDifferential.residue_tensor_differential_mul k A (y i) (c i) (h_mem_1144 i)
    have aeval_smul_of_homogeneous_2 : ((fun i : Fin h => Units.mk0 (IsLocalRing.residue A (c i)) (eva_108 i)) •
        fun i : Fin h => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (y i)) =
        fun i : Fin h => IsLocalRing.residue A (c i) •
          ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (y i)) := by
      funext i
      simp [Units.smul_def]
    have key := hindep.units_smul
      (fun i : Fin h => Units.mk0 (IsLocalRing.residue A (c i)) (eva_108 i))
    rw [h_loc_24996, ← aeval_smul_of_homogeneous_2]
    exact key

end Generators

end PolynomialGeometry
end SchemeGeometry_7
