import P.CoreHypotheses_M83913
import P.TorusApproximationOfLinearMaps_M81413
import P.LaurentConditionOfNotMem_M61021
import P.CoeffMemRing_M42369
import P.SpanEqTopIffNoCommonZero_M76226
import P.ExistsScalarModKerSq_M45558
import P.FgAdjoinAndIsTranscendenceBasis_M13634

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization

open PolynomialHomogenization_1



private theorem aeval_pair_mem {S T : Type} [CommRing S] [CommRing T] [Algebra S T] (A : Subalgebra S T)
    {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) S) : MvPolynomial.aeval ![y, z] Q ∈ A := by
  have h : MvPolynomial.aeval ![y, z] Q ∈ Algebra.adjoin S (Set.range ![y, z]) := by
    rw [← MvPolynomial.aeval_range]
    exact ⟨Q, rfl⟩
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hy
  · exact hz

private theorem map_bivariate_aeval_1 {L T : Type} [Field L] [CommRing T] [Algebra L T] (A : Subalgebra L T)
    (χ : A →ₐ[L] L) {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) L) :
    χ ⟨MvPolynomial.aeval ![y, z] Q, aeval_pair_mem A hy hz Q⟩ =
      MvPolynomial.eval ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] Q := by
  have h1 : (⟨MvPolynomial.aeval ![y, z] Q, aeval_pair_mem A hy hz Q⟩ : A) =
      MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q := by
    apply Subtype.ext
    change MvPolynomial.aeval ![y, z] Q = A.val (MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q)
    have wed_100 : (fun i => A.val (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![y, z] := by
      funext i
      fin_cases i <;> rfl
    rw [MvPolynomial.comp_aeval_apply, wed_100]
  have wed_100 : (fun i => χ (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [h1, MvPolynomial.comp_aeval_apply, wed_100]
  rfl

theorem polynomial_reduction_principle : auxiliary_family_condition := by
  intro hS hSR h_loc_21030 R _ _ g C hg h_loc_18716 hC
  set N := (4 * g + 2) ^ 4 with h_loc_22791
  have hunit : ∀ k : ℕ, 0 < k → k ≤ N → IsUnit (k : R) := by
    intro k hk h_loc_21313
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk h_loc_21313
    have h : IsUnit ((small g : ℕ) : R) := h_loc_18716
    rw [small, hc, Nat.cast_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have h_loc_11898 : 4 * g + 1 ≤ N := by
    have : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  have hu : IsUnit ((4 * g + 1 : ℕ) : R) := hunit _ (by omega) h_loc_11898
  have hcop : (4 * g + 1).Coprime (4 * g) := by
    rw [Nat.coprime_comm, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hrel : ∀ (t : Fin (4 * g + 1) → Fin (N + 1)) (u : Fin (4 * g) → Fin (N + 1)),
      ∃ F, matrix_local_bound (4 * g + 1) (4 * g) (pair_decomposition_series C t) (homogeneous_polynomial_window_estimate C u) F := fun t u =>
    (hS.relation R (4 * g + 1) (4 * g) _ _ (by omega) (by omega) hcop (pair_series_satisfies_laurent_condition hC t)
      (homogeneous_window_laurent_condition hC u)).2.2.2 g C inferInstance hC (pair_series_mem t) (polynomial_window_mem_ring u)
  choose F hF using hrel
  set D : (Fin (4 * g + 1) → Fin (N + 1)) × (Fin (4 * g) → Fin (N + 1)) → R⸨X⸩ := fun l =>
    (↑hu.unit⁻¹ : R) • MvPolynomial.aeval ![pair_decomposition_series C l.1, homogeneous_polynomial_window_estimate C l.2] (MvPolynomial.pderiv 1 (F l.1 l.2))
    with h_arg_1973
  have hD : ∀ l, D l ∈ C.ring := fun l =>
    smul_mem_subalgebra _ _ (aeval_pair_mem _ (pair_series_mem l.1) (polynomial_window_mem_ring l.2) _)
  have hm := laurent_bound_of_matrix_local_bound (by omega) hu (pair_series_satisfies_laurent_condition hC 0) (homogeneous_window_laurent_condition hC 0) (hF 0 0)
  obtain ⟨r, δ, hδ⟩ := MultivariatePolynomialCoefficients.exists_finite_laurent_test_family hC D hD (0, 0) hm
  refine ⟨r, δ, fun L _ _ ρ => ?_⟩
  have hC' := BaseChange.normalized_gap_basis_map ρ hC
  have h_loc_4797 : ∀ i j : Fin (N + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j := by
    have key : ∀ i j : Fin (N + 1), (i : ℕ) < j → ((i : ℕ) : L) ≠ ((j : ℕ) : L) := by
      intro i j hij heq
      have h2 : IsUnit (ρ ((j - i : ℕ) : R)) := (hunit _ (by omega) (by omega)).map ρ
      rw [map_natCast, Nat.cast_sub hij.le, heq, sub_self] at h2
      exact not_isUnit_zero h2
    intro i j hij
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd hij (key i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (key j i h)
  have : Algebra.FiniteType L (C.map ρ).ring := by
    refine (Subalgebra.fg_iff_finiteType (C.map ρ).ring).1 ⟨((Set.finite_Iic (4 * g + 1)).image (C.map ρ).f).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, ← FinsuppSpan_2.ring_eq_adjoin_initial_gap_basis hC']
  have hF' : ∀ t u, matrix_local_bound (4 * g + 1) (4 * g) (pair_decomposition_series (C.map ρ) t) (homogeneous_polynomial_window_estimate (C.map ρ) u)
      (MvPolynomial.map ρ (F t u)) := fun t u => by
    rw [← map_pair_decomposition_series, ← map_homogeneous_window]
    exact matrix_local_bound_map ρ (hF t u)
  rw [hδ L ρ, IntegralIdeal.span_eq_top_iff_no_common_zero (L := L),
    IntegralPolynomialValues.finite_grid_interpolation hSR h_loc_21030 hC' hg h_loc_4797 h_loc_11898 _ hF']
  refine forall_congr' fun χ => ?_
  have h_loc_6441 : ∀ l, (D l).map ρ = ρ (↑hu.unit⁻¹ : R) • MvPolynomial.aeval
      ![pair_decomposition_series (C.map ρ) l.1, homogeneous_polynomial_window_estimate (C.map ρ) l.2] (MvPolynomial.pderiv 1 (MvPolynomial.map ρ (F l.1 l.2))) := by
    intro l
    rw [h_arg_1973, BaseChange.submodule_map_smul, map_aeval_bivariate, map_pair_decomposition_series, map_homogeneous_window, MvPolynomial.pderiv_map]
  have key : ∀ l, χ ⟨(D l).map ρ, BaseChange.map_mem_decomposition_ring ρ (hD l)⟩ = ρ (↑hu.unit⁻¹ : R) *
      MvPolynomial.eval ![χ ⟨pair_decomposition_series (C.map ρ) l.1, pair_series_mem l.1⟩, χ ⟨homogeneous_polynomial_window_estimate (C.map ρ) l.2, polynomial_window_mem_ring l.2⟩]
        (MvPolynomial.pderiv 1 (MvPolynomial.map ρ (F l.1 l.2))) := by
    intro l
    have hmem := aeval_pair_mem (C.map ρ).ring (pair_series_mem l.1) (polynomial_window_mem_ring l.2)
      (MvPolynomial.pderiv 1 (MvPolynomial.map ρ (F l.1 l.2)))
    have h1 : (⟨(D l).map ρ, BaseChange.map_mem_decomposition_ring ρ (hD l)⟩ : (C.map ρ).ring) =
        algebraMap L (C.map ρ).ring (ρ (↑hu.unit⁻¹ : R)) * ⟨_, hmem⟩ := by
      apply Subtype.ext
      change (D l).map ρ = (algebraMap L (C.map ρ).ring (ρ (↑hu.unit⁻¹ : R)) * ⟨_, hmem⟩ : (C.map ρ).ring).1
      rw [h_loc_6441 l, laurent_series_smul_eq_mul]
      rfl
    rw [h1, map_mul, AlgHom.commutes, map_bivariate_aeval_1]
    rfl
  have eva_108 : ρ (↑hu.unit⁻¹ : R) ≠ 0 := ((Units.isUnit _).map ρ).ne_zero
  simp only [key, ne_eq, mul_eq_zero, eva_108, false_or, Prod.exists]

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
