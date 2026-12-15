import P.ComputableNatMul_M94390
import P.ExpNatLeThreePow_M34456
import P.ExpNatLeThreePow_M53760
import P.EffectiveSignThresholdOfBounds_M05302
import P.PrimrecNatPow_M59894
import P.IntegralRelationOfRelativelyClosed_M15990
import P.FinitePolynomialPrinciple_M35734
import P.SkolemPositivityPropertyHolds_M97048

noncomputable section

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial

theorem sign_threshold_combination (h_loc_10636 : skolem_positivity_property) (h_loc_23090 : skolem_positivity_criterion_3)
    {B N : ℕ → ℕ → ℕ} (hF : skolem_positivity_bound_condition B) (hS : SignThresholdWith_1 N) :
    skolem_positivity_bound_3 (combined_finset_bound B N) := by
  intro k H a u hu r hr s β Q complex_function_pairing hstab m hm
  classical
  rcases Nat.eq_zero_or_pos s with hs0 | hs0
  · subst hs0
    have h1 := complex_function_pairing.2.2.2 m
    rw [expPolySum_1, Finset.univ_eq_empty, Finset.sum_empty] at h1
    have h2 : u (skolemPeriod_1 k * m + r) = 0 := by exact_mod_cast h1
    omega
  obtain ⟨K, _, _, σ, τ, exists_weighted_homogeneous_monic_relation, hτ, nonvanishing_on_closed_ball_of_frequently⟩ := hF k H a u hu
  obtain ⟨t, h_loc_7685, differential_regularity, compatible_differential_systems, hD0, h_loc_20842, h_loc_12144, hQb, h_loc_5029⟩ := nonvanishing_on_closed_ball_of_frequently r hr
  obtain ⟨h_loc_18314, -, -⟩ := h_loc_23090 k H a u hu r hr s β Q complex_function_pairing
  have h_loc_4019 : ∀ i, ∃ j, σ (h_loc_7685 j) = β i ∧ C (σ compatible_differential_systems)⁻¹ * (differential_regularity j).map σ = Q i := fun i =>
    exponential_polynomial_representation_comparison h_loc_10636 complex_function_pairing.1 complex_function_pairing.2.1 complex_function_pairing.2.2.1 h_loc_5029.1 h_loc_5029.2.1
      (fun m => (complex_function_pairing.2.2.2 m).symm.trans (h_loc_5029.2.2.2 m)) i
  choose f h_lt_674 h_mem_1557 using h_loc_4019
  have h_loc_19600 : ∀ x : K, positivity_bound (B k H) x → number_field_height x ≤ B k H := by
    intro x hx
    have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
    have h1 : positivity_bound ((B k H : ℝ) + 1) x :=
      ⟨hx.1, fun σ' => (hx.2 σ').trans (by linarith)⟩
    have h2 := log_height_property K 1 ((B k H : ℝ) + 1) ![x] (by linarith)
      (fun j => by fin_cases j; exact h1)
    have h3 : number_field_height x = formHeight_1 ![x] := rfl
    have h4 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < B k H + 1)
    rw [h3]
    linarith
  have hmul : ∀ x y : K, number_field_height (x * y) ≤ number_field_height x + number_field_height y :=
    fun x y => (ideal_logarithm_bound period_matrix_bound_principle_holds K x y).1
  have hinv : ∀ x : K, number_field_height x⁻¹ = number_field_height x := fun x => by
    simpa using ideal_arithmetic_bound period_matrix_bound_principle_holds K x (-1)
  have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
  obtain ⟨h_arg_14588, h_loc_12658⟩ : ∃ h_arg_14588 : Fin s → K, h_arg_14588 = fun i => h_loc_7685 (f i) := ⟨_, rfl⟩
  obtain ⟨ArithmeticAnalyticParametrization, hPK⟩ : ∃ ArithmeticAnalyticParametrization : Fin s → K[X], ArithmeticAnalyticParametrization = fun i => C compatible_differential_systems⁻¹ * differential_regularity (f i) := ⟨_, rfl⟩
  have h_loc_24720 : (fun i => σ (h_arg_14588 i)) = β := funext fun i => by rw [h_loc_12658]; exact h_lt_674 i
  have h_loc_19612 : (fun i => (ArithmeticAnalyticParametrization i).map σ) = Q := funext fun i => by
    rw [hPK]
    simp only
    rw [Polynomial.map_mul, map_C, map_inv₀]
    exact h_mem_1557 i
  have hα0 : ∀ i, h_arg_14588 i ≠ 0 := fun i h0 => complex_function_pairing.2.1 i (by
    have h1 : σ (h_arg_14588 i) = β i := congrFun h_loc_24720 i
    rw [← h1, h0, map_zero])
  have h_le_594 : ∀ i, number_field_height (h_arg_14588 i) ≤ ((2 * B k H : ℕ) : ℝ) := fun i => by
    have h1 := h_loc_19600 _ (h_loc_12144 (f i))
    rw [h_loc_12658]; push_cast; linarith
  have h_loc_15897 : ∀ i j, number_field_height ((ArithmeticAnalyticParametrization i).coeff j) ≤ ((2 * B k H : ℕ) : ℝ) := fun i j => by
    rw [hPK]
    simp only
    rw [coeff_C_mul]
    have h1 := hmul compatible_differential_systems⁻¹ ((differential_regularity (f i)).coeff j)
    rw [hinv] at h1
    have h2 := h_loc_19600 _ (hQb (f i) j)
    have h3 := h_loc_19600 _ h_loc_20842
    push_cast
    linarith
  have hs : s ≤ k := by
    have h1 : ∑ _i : Fin s, 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have h_mem_811 : ∀ i, (Q i).natDegree ≤ k := fun i => by
    have h1 : (Q i).natDegree + 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.single_le_sum (f := fun i => (Q i).natDegree + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have h_loc_6280 : (Finset.univ.sup fun i => (ArithmeticAnalyticParametrization i).natDegree) ≤ k := Finset.sup_le fun i _ => by
    have h1 : (ArithmeticAnalyticParametrization i).natDegree = (Q i).natDegree := by
      rw [← congrFun h_loc_19612 i, natDegree_map_eq_of_injective σ.injective]
    rw [h1]
    exact h_mem_811 i
  obtain ⟨L, c, E, y, h_lt_325, -, -, h_le_7749, hch, h_mem_1902, h_loc_17422, -, hpos, exi_115⟩ :=
    exp_poly_phase_decomposition σ τ hτ s (2 * B k H) h_arg_14588 ArithmeticAnalyticParametrization hα0 h_le_594 h_loc_15897
  rw [h_loc_24720, h_loc_19612] at hpos exi_115
  set d := Module.finrank ℚ K with hd
  set D₀ := skolem_positivity_bound_of_n_beta s (positivity_bound_1 s d (2 * (2 * B k H) * torsionBound_1 d)) with h_loc_8654
  set hc := 2 * (2 * B k H) + 2 * (2 * B k H) * torsionBound_1 d + 2 with h_loc_6867
  set X₀ := effective_height_bound d s (2 * s) D₀ k hc with h_le_5730
  have hg : ∀ r' ε, r' < L → ε < 2 → ∀ x : ℝ, (X₀ : ℝ) < x → ∀ z, all_coordinates_norm_one z →
      0 ≤ (laurent_polynomial_eval (fun i => (c r' ε i).eval₂ σ (x : ℂ)) E z).re := by
    intro r' ε hr' hε x hx z hz
    refine real_laurent_family_estimate D₀ (c r' ε) E h_le_7749 σ (h_loc_17422 r' ε)
      (fun x' hx' => height_exponent_recursion_bound σ D₀ k hc (c r' ε) E h_le_7749
        (fun i => (h_mem_1902 r' ε i).trans h_loc_6280) (hch r' ε hr' hε) hx') (exi_115 hstab r' ε) hx hz
  have h_loc_8442 : (X₀ : ℝ) < m := by
    have h1 : X₀ ≤ finite_size_threshold k (B k H) :=
      le_trans (Finset.le_sup (f := fun d => effective_height_bound d s (2 * s)
          (skolem_positivity_bound_of_n_beta s (positivity_bound_1 s d (2 * (2 * B k H) * torsionBound_1 d))) k
          (2 * (2 * B k H) + 2 * (2 * B k H) * torsionBound_1 d + 2))
          (Finset.mem_range.2 (Nat.lt_succ_of_le exists_weighted_homogeneous_monic_relation)))
        (Finset.le_sup (f := fun n => (Finset.range (k.factorial + 1)).sup fun d =>
          effective_height_bound d n (2 * n)
            (skolem_positivity_bound_of_n_beta n (positivity_bound_1 n d (2 * (2 * B k H) * torsionBound_1 d))) k
            (2 * (2 * B k H) + 2 * (2 * B k H) * torsionBound_1 d + 2))
          (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
    have h2 : finite_size_threshold k (B k H) + 1 ≤ m := (le_max_right _ _).trans hm
    exact_mod_cast (show X₀ < m by omega)
  have hV : 0 ≤ dominantPart_1 β Q m m := by
    have h_mem_1416 : 2 * (L * (m / 2 / L) + m / 2 % L) + m % 2 = m := by
      rw [Nat.div_add_mod (m / 2) L, Nat.div_add_mod m 2]
    have h1 := hpos (m / 2 % L) (m % 2) (m / 2 / L) (m : ℝ)
      (hg _ _ (Nat.mod_lt _ h_lt_325) (Nat.mod_lt _ (by norm_num)) (m : ℝ) h_loc_8442)
    rwa [h_mem_1416] at h1
  have h_loc_4948 : N k H ≤ m := (le_max_left _ _).trans hm
  have h_lt_1150 := hS k H a u hu r hr s β Q complex_function_pairing hs0 m h_loc_4948
  by_contra hneg
  push_neg at hneg
  have hu0 : (u (skolemPeriod_1 k * m + r) : ℝ) < 0 := by exact_mod_cast hneg
  have := mul_nonpos_of_nonpos_of_nonneg hu0.le hV
  linarith

theorem effective_polynomial_finset : skolem_positivity_condition := by
  have h_loc_23090 : skolem_positivity_criterion_3 := skolem_positivity_condition_holds skolem_positivity_property_holds finite_polynomial_principle
  obtain ⟨B, hBc, hB⟩ := extension_bound_computable_1
  obtain ⟨N, h_le_2560, hN⟩ := effective_sign_threshold_of_bounds h_loc_23090 extension_bound_computable_1
  exact ⟨combined_finset_bound B N, computable_sign_bound hBc h_le_2560,
    sign_threshold_combination skolem_positivity_property_holds h_loc_23090 hB hN⟩

end w_arith.Roth_1.Positivity_1
