import P.HasDensityBound_M46407
import P.ExistsCommonExceptionalInteger_M45260

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace PrimeRamification
variable {A : MaskedCoefficientBounds} {k : ℕ}

theorem local_matrix_error_ne_top (E : A.B.IntegralUnimodularTuple k) (ℓ : Nat.Primes) (e : ℕ) :
    A.B.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 e) (E.map_111 e) ≠ ⊤ := by
  have sum := A.dg.summable (PolynomialMatrixMethods.ev 0 e) (E.map_111 e) (E.generated_polynomial_filtrations (fun v => (E.fin v).2) e e).2
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem prime_density_bound_of_unimodular_tuple (backward_orbit_weight : PrimeDistributions.has_density_bound) (E : A.B.IntegralUnimodularTuple k) {s u : A.Pol_101} {G : ℕ} (hk : 2 ≤ k)
    (hs : s ≠ 0) (hu : u ∣ s) (h0 : E.uniform_polynomial_criterion (0, 1)) (h1 : E.uniform_polynomial_criterion ((s : A.F), 1)) (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, A.B.prime_submodule_distance ℓ (u ^ G) ((E.exi_113 (0, 1)).step a) ((E.exi_113 ((s : A.F), 1)).step ((a : ℝ) - G * k)) ≤
      PrimeDistributions.local_tuple_weight A E ℓ := by
  set f : ℤ → ℝ := fun a => A.B.prime_submodule_distance ℓ (u ^ G) ((E.exi_113 (0, 1)).step a)
    ((E.exi_113 ((s : A.F), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : weighted_atlas_transform.is_bounded_integral_filtration (E.exi_113 (0, 1)) E.arithmetic_compatibility_of_three_comparisons := E.fiber_value_eq_of_criterion h0 ▸ E.integral_filtration_at_infty h0.1
  have hI1 : weighted_atlas_transform.is_bounded_integral_filtration (E.exi_113 ((s : A.F), 1)) E.arithmetic_compatibility_of_three_comparisons := E.fiber_value_eq_of_criterion h1 ▸ E.integral_filtration_at_infty h1.1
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
      have e1 : (E.exi_113 ((s : A.F), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.exi_113 ((s : A.F), 1)).anti (show (a : ℝ) - G * k ≤ -(E.arithmetic_compatibility_of_three_comparisons : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, PrimeLocalModels.prime_submodule_distance, e0, e1]
      rw [(A.exi_101 ℓ).T.ree_100 le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.arithmetic_compatibility_of_three_comparisons : ℤ) < a := by
        by_contra h'
        rw [not_lt] at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.arithmetic_compatibility_of_three_comparisons - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.exi_113 (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.exi_113 (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, PrimeLocalModels.prime_submodule_distance, e0]
      rw [(A.exi_101 ℓ).T.ree_100 (((A.B.disjoint_average_norm_dist_bounds ℓ).mono bot_le).trans le_sup_left), ENNReal.toReal_zero]
  have combine_arithmetic_bounds : ∀ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons),
      f ((E.arithmetic_compatibility_of_three_comparisons : ℤ) - j) ≤ (A.B.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 (j + 1)) (E.map_111 (j + 1))).toReal := by
    intro j _
    have exists_square_parameter_configuration := backward_orbit_weight A E ℓ s u j G hk hs hu h0 h1
    simp only [hf, PrimeLocalModels.prime_submodule_distance]
    push_cast
    exact ENNReal.toReal_mono (local_matrix_error_ne_top E ℓ (j + 1)) exists_square_parameter_configuration
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ => ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), f ((E.arithmetic_compatibility_of_three_comparisons : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (A.B.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 (j + 1)) (E.map_111 (j + 1))).toReal :=
        Finset.sum_le_sum combine_arithmetic_bounds
    _ = PrimeDistributions.local_tuple_weight A E ℓ := rfl

theorem sum_log_bounds_le (k R H : ℕ) :
    400 * ((k * R : ℕ) : ℝ) ^ 2 * Real.log (2 * (H : ℝ) * (k * R : ℕ)) ≤ prime_counting_scale 2000 k R H := by
  have exh_100 : 0 ≤ Real.log (2 * (H : ℝ) * (k * R : ℕ)) := by
    have h := Real.log_natCast_nonneg (2 * H * (k * R))
    push_cast at h ⊢
    exact h
  have hsq : (0 : ℝ) ≤ ((k * R : ℕ) : ℝ) ^ 2 := by positivity
  unfold prime_counting_scale
  push_cast at exh_100 hsq ⊢
  nlinarith [mul_nonneg hsq exh_100]

end PrimeRamification

open PrimeRamification in
theorem prime_bound_of_log_weight (h_loc_2605 : PrimeDistributions.prime_log_weight_bound) (backward_orbit_weight : PrimeDistributions.has_density_bound) : prime_counting_condition := by
  intro A k R H N z C q s u G L a₀ hk hs hu hN hsN hL
  have h0 : C.E.uniform_polynomial_criterion (0, 1) := by
    have h := NumberFieldPrimeMeasures.finite_arithmetic_condition.exists_common_exceptional_integer C (s := 0) fun v e => hN v (by exact_mod_cast e.symm)
    simpa using h
  have h1 : C.E.uniform_polynomial_criterion ((s : A.F), 1) := NumberFieldPrimeMeasures.finite_arithmetic_condition.exists_common_exceptional_integer C hsN
  have h_loc_5339 : C.exi_113 0 = C.E.exi_113 (0, 1) := by simp [MaskedCoefficientBounds.FixedPairDecomposition.exi_113]
  have h_loc_4634 : C.E.arithmetic_compatibility_of_three_comparisons = k * R := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, C.range]
  set conjugate_point_condition : ℝ := ∑ v, A.D (z v) - A.D (C.exi_113 0) + prime_counting_scale 2000 k R H with h_mem_1889
  set f : ℤ → ℝ := fun a => A.B.prime_pair_weight_2 q (u ^ G) ((C.exi_113 0).step a) ((C.exi_113 s).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ conjugate_point_condition := by
    classical
    set S := (number_field_zeta_condition.ResidueDerivationData.ultrametric_theta_torsion_criterion (Algebra.norm ℤ (u ^ G)).natAbs).erase q with hS
    have hT := h_loc_2605 A C.E h0 S
    rw [h_loc_4634, C.bounded_weight_decomposition] at hT
    simp only [C.scaled_pair_sum] at hT
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ S, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L), A.B.prime_submodule_distance ℓ (u ^ G) ((C.E.exi_113 (0, 1)).step a)
            ((C.E.exi_113 ((s : A.F), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, PrimeLocalModels.prime_pair_weight_2, Finset.mul_sum, MaskedCoefficientBounds.FixedPairDecomposition.exi_113, hS]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ S, Real.log ℓ * PrimeDistributions.local_tuple_weight A C.E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (prime_density_bound_of_unimodular_tuple backward_orbit_weight C.E hk hs hu h0 h1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ S, PrimeDistributions.local_tuple_weight A C.E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ conjugate_point_condition := by
          rw [h_mem_1889, h_loc_5339]
          linarith [sum_log_bounds_le k R H]
  have eva_108 : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le eva_108 (f := fun a => (L : ℝ) * f a)
    (g := fun _ => conjugate_point_condition) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩

end w_arith.AllDegreesForm_1.EquivariantRadialContraction
