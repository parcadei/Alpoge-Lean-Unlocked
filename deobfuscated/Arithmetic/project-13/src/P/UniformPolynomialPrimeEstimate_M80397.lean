import P.SmoothTransitionChainRule_M87777

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.E.BlockNormalForm
open Ari_102 Ari_102.DenseRationalPlaceSystem MetricCone

theorem uniform_polynomial_prime_estimate (h5 : curve_point_bound_3) {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {k : ℕ} (E : IntegralUnimodularTuple A k) {s : ℤ}
    {u G : ℕ}
    (hk : 2 ≤ k) (hs : s ≠ 0) (hu : (u : ℤ) ∣ s) (h0 : E.uniform_polynomial_criterion (0, 1)) (h1 : E.uniform_polynomial_criterion ((s : ℚ), 1))
    (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, FinitePrimeBounds_1.subspace_pair_weight ℓ ((G : ℝ) * u.factorization ℓ) ((E.exi_113 (0, 1)).step a)
      ((E.exi_113 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ PolynomialMatrixMethods.hypersurface_stabilizer_condition E ℓ := by
  set f : ℤ → ℝ := fun a => FinitePrimeBounds_1.subspace_pair_weight ℓ ((G : ℝ) * u.factorization ℓ)
      ((E.exi_113 (0, 1)).step a)
    ((E.exi_113 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : weighted_atlas_transform.is_bounded_integral_filtration (E.exi_113 (0, 1)) E.arithmetic_compatibility_of_three_comparisons := by
    have h := E.toData_1.integral_filtration_at_infty (p := ((0 : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData_1.fiber_value_eq_of_criterion h0] at h
  have hI1 : weighted_atlas_transform.is_bounded_integral_filtration (E.exi_113 ((s : ℚ), 1)) E.arithmetic_compatibility_of_three_comparisons := by
    have h := E.toData_1.integral_filtration_at_infty (p := ((s : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData_1.fiber_value_eq_of_criterion h1] at h
  have h_loc_16545 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons)).image (fun j : ℕ => (E.arithmetic_compatibility_of_three_comparisons : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.arithmetic_compatibility_of_three_comparisons : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.arithmetic_compatibility_of_three_comparisons : ℝ) := by exact_mod_cast h
      have e0 : (E.exi_113 (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.exi_113 (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.exi_113 ((s : ℚ), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.exi_113 ((s : ℚ), 1)).anti  (show (a : ℝ) - G * k ≤ -(E.arithmetic_compatibility_of_three_comparisons : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, FinitePrimeBounds_1.subspace_pair_weight, e0,         e1, Closed_1.exists_group_factorization]
      rw [(A.pl ℓ).T.ree_100 le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.arithmetic_compatibility_of_three_comparisons : ℤ) < a := by
        by_contra h'
        push_neg at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.arithmetic_compatibility_of_three_comparisons - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.exi_113 (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.exi_113 (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, FinitePrimeBounds_1.subspace_pair_weight, e0, DenseRationalPlaceSystem.local_image_bot]
      rw [(A.pl ℓ).T.ree_100 bot_le, ENNReal.toReal_zero]
  have wed_100 : (padicValInt ℓ (u : ℤ) : ℝ) = (u.factorization ℓ : ℝ) := by
    rw [padicValInt.of_nat, Nat.factorization_def _ ℓ.2]
  have combine_arithmetic_bounds : ∀ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons),
      f ((E.arithmetic_compatibility_of_three_comparisons : ℤ) - j) ≤ A.prime_subspace_weight ℓ (PolynomialMatrixMethods.ev 0 (j + 1)) (E.map_111 (j + 1)) := by
    intro j _
    have h_loc_9592 := h5 A k E ℓ s (u : ℤ) j G hk hs hu h0 h1
    rw [wed_100] at h_loc_9592
    have eva_108 : A.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 (j + 1)) (E.map_111 (j + 1)) ≠ ⊤ :=
      DenseRationalPlaceSystem.prime_bound_sum_ne_top ℓ (d.summable _ _ (DenseRationalPlaceSystem.generated_sublattice_of_weight_parity E.toData_1 E.fin (j + 1)))
    simp only [hf, FinitePrimeBounds_1.subspace_pair_weight, DenseRationalPlaceSystem.matrix_weight_eq_to_real]
    push_cast
    exact ENNReal.toReal_mono eva_108 h_loc_9592
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ =>
            ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), f ((E.arithmetic_compatibility_of_three_comparisons : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), A.prime_subspace_weight ℓ (PolynomialMatrixMethods.ev 0 (j + 1)) (E.map_111 (j + 1)) :=
        Finset.sum_le_sum combine_arithmetic_bounds
    _ = PolynomialMatrixMethods.hypersurface_stabilizer_condition E ℓ := rfl

theorem prime_measure_bound_holds : prime_measure_bound_1 := by
  intro h1 h5 A d k E s u G L a₀ hk hs hu h0 hs1 hL
  set f : ℤ → ℝ := fun a => ArithmeticHypotheses.subobject_comparison_value A u G ((E.exi_113 (0, 1)).step a)
    ((E.exi_113 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ conjugate_point_condition d E := by
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ number_field_zeta_condition.ResidueDerivationData.ultrametric_theta_torsion_criterion u, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            FinitePrimeBounds_1.subspace_pair_weight ℓ ((G : ℝ) * u.factorization ℓ) ((E.exi_113 (0, 1)).step a)
              ((E.exi_113 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, ArithmeticHypotheses.subobject_comparison_value, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ number_field_zeta_condition.ResidueDerivationData.ultrametric_theta_torsion_criterion u, Real.log ℓ * PolynomialMatrixMethods.hypersurface_stabilizer_condition E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (uniform_polynomial_prime_estimate h5 d E hk hs hu h0 hs1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ number_field_zeta_condition.ResidueDerivationData.ultrametric_theta_torsion_criterion u, PolynomialMatrixMethods.hypersurface_stabilizer_condition E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ conjugate_point_condition d E := h1 A d k E h0 _
  have eva_108 : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le eva_108 (f := fun a => (L : ℝ) * f a)
    (g := fun _ => conjugate_point_condition d E) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩

end w_arith.E.BlockNormalForm
