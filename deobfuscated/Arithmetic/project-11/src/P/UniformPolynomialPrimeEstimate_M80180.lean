import P.SumShiftedStepsEqSumIntegerSteps_M04268
import P.UnimodularTupleSumIdentity_M66005

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.PrimeCounting_1
open Ari_102 Ari_102.DenseRationalPlaceSystem MetricCone

private theorem uniform_polynomial_prime_estimate {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {k : ℕ} (E : IntegralUnimodularTuple A k) {s : ℤ}
    {u G : ℕ} (hk : 2 ≤ k) (hs : s ≠ 0) (hu : (u : ℤ) ∣ s) (h₀ : E.uniform_polynomial_criterion (0, 1))
    (hs' : E.uniform_polynomial_criterion ((s : ℚ), 1)) (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, FinitePrimeBounds_1.subspace_pair_weight ℓ ((G : ℝ) * u.factorization ℓ) ((E.exi_113 (0, 1)).step a)
      ((E.exi_113 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ PolynomialMatrixMethods.hypersurface_stabilizer_condition E ℓ := by
  set f : ℤ → ℝ := fun a => FinitePrimeBounds_1.subspace_pair_weight ℓ ((G : ℝ) * u.factorization ℓ)
    ((E.exi_113 (0, 1)).step a) ((E.exi_113 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hI₀ : weighted_atlas_transform.is_bounded_integral_filtration (E.exi_113 (0, 1)) E.arithmetic_compatibility_of_three_comparisons := by
    have h := E.toData_1.integral_filtration_at_infty (p := ((0 : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData_1.fiber_value_eq_of_criterion h₀] at h
  have hI₁ : weighted_atlas_transform.is_bounded_integral_filtration (E.exi_113 ((s : ℚ), 1)) E.arithmetic_compatibility_of_three_comparisons := by
    have h := E.toData_1.integral_filtration_at_infty (p := ((s : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData_1.fiber_value_eq_of_criterion hs'] at h
  have h_loc_16545 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons)).image fun j : ℕ => (E.arithmetic_compatibility_of_three_comparisons : ℤ) - j with hI
  have hout : ∀ a ∉ I, f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.arithmetic_compatibility_of_three_comparisons : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.arithmetic_compatibility_of_three_comparisons : ℝ) := by exact_mod_cast h
      have e₀ : (E.exi_113 (0, 1)).step (a : ℝ) = ⊤ :=
        top_unique (hI₀.2.1 ▸ (E.exi_113 (0, 1)).anti hc)
      have e₁ : (E.exi_113 ((s : ℚ), 1)).step ((a : ℝ) - G * k) = ⊤ :=
        top_unique (hI₁.2.1 ▸ (E.exi_113 ((s : ℚ), 1)).anti (by linarith))
      simp only [hf, FinitePrimeBounds_1.subspace_pair_weight, e₀,         e₁, Closed_1.exists_group_factorization]
      rw [(A.pl ℓ).T.ree_100 le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.arithmetic_compatibility_of_three_comparisons : ℤ) < a := by
        by_contra h'
        exact ha (Finset.mem_image.2 ⟨(E.arithmetic_compatibility_of_three_comparisons - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
      have hc : (E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e₀ : (E.exi_113 (0, 1)).step (a : ℝ) = ⊥ :=
        le_bot_iff.1 (hI₀.2.2 ▸ (E.exi_113 (0, 1)).anti hc)
      simp only [hf, FinitePrimeBounds_1.subspace_pair_weight, e₀, DenseRationalPlaceSystem.local_image_bot]
      rw [(A.pl ℓ).T.ree_100 bot_le, ENNReal.toReal_zero]
  have combine_arithmetic_bounds : ∀ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons),
      f ((E.arithmetic_compatibility_of_three_comparisons : ℤ) - j) ≤ A.prime_subspace_weight ℓ (PolynomialMatrixMethods.ev 0 (j + 1)) (E.map_111 (j + 1)) := by
    intro j _
    have h := unimodular_tuple_local_norm_bound E ℓ s u j G hk hs hu h₀ hs'
    rw [padicValInt.of_nat, ← Nat.factorization_def _ ℓ.2] at h
    simp only [hf, FinitePrimeBounds_1.subspace_pair_weight, DenseRationalPlaceSystem.matrix_weight_eq_to_real]
    push_cast
    exact ENNReal.toReal_mono
      (DenseRationalPlaceSystem.prime_bound_sum_ne_top ℓ (d.summable _ _ (DenseRationalPlaceSystem.generated_sublattice_of_weight_parity E.toData_1 E.fin (j + 1)))) h
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ =>
          ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), f ((E.arithmetic_compatibility_of_three_comparisons : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ PolynomialMatrixMethods.hypersurface_stabilizer_condition E ℓ := Finset.sum_le_sum combine_arithmetic_bounds

theorem finite_prime_condition_24 : prime_lattice_reindexing_condition := by
  intro A d k E s u G L a₀ hk hs hu h₀ hs' hL
  set f : ℤ → ℝ := fun a => PrimeIndexedFamilies.local_pair_weight_1 A u G ((E.exi_113 (0, 1)).step a)
    ((E.exi_113 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ unimodular_tuple_height d E := by
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ number_field_zeta_condition.ResidueDerivationData.ultrametric_theta_torsion_criterion u, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            FinitePrimeBounds_1.subspace_pair_weight ℓ ((G : ℝ) * u.factorization ℓ) ((E.exi_113 (0, 1)).step a)
              ((E.exi_113 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, PrimeIndexedFamilies.local_pair_weight_1, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ number_field_zeta_condition.ResidueDerivationData.ultrametric_theta_torsion_criterion u, PolynomialMatrixMethods.hypersurface_stabilizer_condition E ℓ * Real.log ℓ :=
          Finset.sum_le_sum fun ℓ _ => by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (uniform_polynomial_prime_estimate d E hk hs hu h₀ hs' ℓ _)
              (Real.log_natCast_nonneg _)
      _ ≤ unimodular_tuple_height d E := sum_stabilizer_log_le d E h₀ _
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le (s := Finset.Ioc a₀ (a₀ + L))
    ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩ (f := fun a => (L : ℝ) * f a)
    (g := fun _ => unimodular_tuple_height d E) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      simpa using mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg L))
  exact ⟨a, (Finset.mem_Ioc.1 ha).1, (Finset.mem_Ioc.1 ha).2, hle⟩

end ExplicitBounds_1.PrimeCounting_1
