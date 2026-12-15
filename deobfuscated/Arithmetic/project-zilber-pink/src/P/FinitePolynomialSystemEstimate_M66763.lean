module

public import P.PeriodUniformization_M53389
public import P.PrimeWindowTransformEstimate_M76655
public import P.RationalPointDistanceBound_M23593
public import P.GaloisOptionIndexBound_M99251
public import P.ExistsBoundedResidueCoefficients_M90386
public import P.ScaledCoefficientErrorEstimate_M12954
public import P.ArithmeticScaleBounds_M43624
public import P.ExceptionalFiberHeightLeSum_M16567
public import P.NonnegOfInvariantApproximation_M63565
public import P.ResidueParameterEstimate_M71572
public import P.FixedTripotentDistLe_M13728
public import P.NatCastLeNextPow_M14052
public import P.LogShiftLeSq_M36154
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.EqZeroOfDerivationRelation_M87397
public import P.ScaleProductNonneg_M08964

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform ResidueWeight

theorem finite_polynomial_system_estimate (h : galois_field_measure_condition) : galois_field_bound := by
  obtain ⟨c', h_le_2307, hL⟩ := galois_option_index_bound h
  refine ⟨2000 * (c' + 100), ?_⟩
  intro w sc g h_loc_2028 q₀ hq₀ σ₀ σ₁ _ _ _ _ j hcard a hst hti hle fin_100 lo hi h_arg_1825 h_arg_2324 h_le_6179 hlh h_le_7013 h_loc_12721 hint weight_difference_bound
    N _ h_arg_11094 h_arg_10458 _ _ _ _ X T₀ T₁ h_mem_2028 h_loc_22292 h_loc_732 Alg_100 _ U hU hU₀ hU₁ hQb hE h_loc_7919 hN u u' h_ne_zero_489 hu hu' V₀ V₀' h_ne_zero_1096 h_arg_4087
    h_arg_528 h_arg_13932 x x' hx hx'
  have h_loc_15467 : FiniteMeasureScaleBounds c' sc g := FiniteMeasureScaleBounds.mono (by omega) h_loc_2028
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have : NeZero (q₀ : ℕ) := ⟨q₀.prop.ne_zero⟩
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ (by linarith)).trans h_loc_2028.2.2.2.1
  obtain ⟨k, h_arg_1200⟩ : ∃ k : ℕ, k = ⌈sc.T ^ 60⌉₊ := ⟨_, rfl⟩
  have h_le_498 : sc.T ^ 60 ≤ k := h_arg_1200 ▸ Nat.le_ceil _
  have h_loc_1954 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ]; nlinarith only [pow_pos adj_101 60, hT]
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ (by linarith)
    rw [h_arg_1200]; linarith only [h1, h2, h3]
  have prime_measure_eq_4 : 3 ≤ k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ (by linarith) (by norm_num)
    have : (3 : ℝ) ≤ k := by linarith only [h1, h_le_498, hT]
    exact_mod_cast this
  have h_loc_21077 := valuation_adapted_coordinate_condition.log_shift_le_sq hT (Nat.cast_nonneg k) h_loc_1954 (Nat.cast_nonneg ((q₀ : ℕ))) hq₀
  obtain ⟨cN, ul, h_inj_175, hcb, h_arg_2662, h_loc_332, h_arg_11163, h_arg_12408⟩ :=
    exists_bounded_residue_coefficients sc.ω (T := sc.T ^ 2) (by nlinarith) k (q₀ : ℕ) (u := u) (u' := u')
      (by rw [← Int.cast_abs]; nlinarith only [hu, hT]) (by rw [← Int.cast_abs]; nlinarith only [hu', hT]) h_loc_21077
  have h_loc_8098 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 (by linarith)
  have h_mem_1528 : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have := indexed_polynomial_family_parameter_condition.sum_weights_of_support_subset sc.ω (le_refl sc.ω.S)
      rw [hS, Finset.sum_empty] at this
      norm_num at this
    have := (sc.exists_computable_growth_exponent P hP).2
    have : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    linarith
  have h_le_8832 : ∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ Alg_100 β ∧ (Alg_100 β : ℝ) ≤ Real.exp sc.T := fun β =>
    ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_loc_8098 (by omega)) (by positivity)) (hQb β).1,
      (hQb β).2⟩
  have h_loc_22110 : (Alg_100 (.inr j) : ℝ) * sc.T ^ c' ≤ N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (Nat.cast_nonneg _)) h_loc_7919
  have outside_exceptional_primes := fun v : Fin k => hL w sc g h_loc_15467 σ₀ σ₁ j hcard a hst hti hle fin_100 h_arg_1825 h_arg_2324 N h_arg_11094 h_arg_10458 X T₀ T₁ h_loc_732 Alg_100 U
    hU hU₀ hU₁ h_le_8832 hE h_loc_22110 hN k h_loc_1954 (cN v) (by linarith [(hcb v).1]) (hcb v).2.1
  choose z h_arg_11973 hzint h_loc_5154 h_arg_14016 using outside_exceptional_primes
  let D : weighted_atlas_transform.Data_1 w.A.M k :=
    { g := fun v => gal_200 (cN v)
      det := fun v => by simp [gal_200, Matrix.det_fin_two]
      exists_uniform_weight_relation := fun v v' hvv' => by
        intro hc
        apply hvv'
        apply h_inj_175
        simp [gal_200] at hc
        exact_mod_cast hc.symm
      z := z
      R := fun _ => ⌈2 * fin_100 * sc.T ^ 4⌉₊ + 4
      int := hzint }

  set V : Option (σ₀ ⊕ σ₁) → characteristic_locus → ℤ := fun α => α.elim (exists_uniform_adjoint_residual_bound X) fun β => exists_uniform_adjoint_residual_bound (U β) with h_arg_13208
  set b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0 := fun α m μ => fin_100.toNNReal * a α m μ with h_arg_12842
  set pair_indexed_matrix : ℝ := g.β * sc.T ^ 2 with h_arg_5208
  set R₀ : ℕ := ⌈2 * fin_100 * sc.T ^ 4⌉₊ + 4 with h_arg_3195
  have h_le_7560 : 0 ≤ fin_100 := g.beta_condition.le.trans h_arg_1825
  obtain ⟨h_le_3142, h_loc_4851, h_le_6343, he₁, h_loc_17232, h_loc_13880, valuation_condition_of_analytic_hypotheses, h_le_8580, h_arg_4837⟩ := scale_product_nonneg (c := 2000 * (c' + 100)) (by omega) hT
    h_loc_2028.2.2.2.1 h_le_7560 h_arg_2324 sc.ramification_index_pos h_loc_2028.1.1 h_le_7013 h_le_498
  have h_le_1699 : 1 ≤ g.β := by
    obtain ⟨-, -, -, h_loc_22088, -⟩ := h_loc_2028
    exact (one_le_pow₀ (by linarith)).trans h_loc_22088
  have h_lt_763 : g.β * Real.exp (g.K * g.η) < sc.lo := by
    obtain ⟨-, -, h_loc_12435, -, h_arg_9598, -⟩ := h_loc_2028
    have h1 : 1 < g.β * sc.T := one_lt_mul_of_le_of_lt h_le_1699 (by linarith)
    calc g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_loc_12435 g.beta_condition.le
      _ < (g.β * sc.T) ^ (2000 * (c' + 100)) := lt_self_pow₀ h1 (by omega)
      _ ≤ sc.lo := h_arg_9598
  have aev_102 := residue_parameter_estimate hst hti hle (h_le_7469 := sc.lo) h_le_7560 h_le_1699 h_lt_763
  have hb : ∀ α, nonnegative_function_family_bound sc.n (b α) := by
    exact aev_102.1
  have h_loc_7487 : ∀ α m μ, (b α m μ : ℝ) ≤ pair_indexed_matrix := by
    exact fun α m μ => (aev_102.2.1 α m μ).trans h_arg_2324
  have hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    exact aev_102.2.2
  have prime_lower_bound : ∀ P ∈ sc.ω.S, sc.lo ≤ (P : ℝ) := by
    exact fun P hP => (sc.exists_computable_growth_exponent P hP).1
  have h_le_4595 : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T := by
    intro P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    calc sc.n * Real.log P ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.exists_computable_growth_exponent P hP).2) (Nat.cast_nonneg _)
      _ ≤ sc.T := sc.log_bound_eq
  have hsg := ordered_weight_scale_estimate (n := sc.n) (i := (none : Option (σ₀ ⊕ σ₁))) (j := some (Sum.inr j)) (pair_indexed_matrix := pair_indexed_matrix) (lo := lo) (hi := hi)
    (lt_of_lt_of_le g.beta_condition h_arg_1825) h_le_7013 (by omega) valuation_condition_of_analytic_hypotheses hint weight_difference_bound
  have h_le_5990 : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ := by
    exact hsg.1
  have h_loc_5178 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ := by
    exact hsg.2.1
  have h_loc_15610 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → μ ≤ pair_indexed_matrix ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ := by
    exact hsg.2.2
  have h_loc_11553 : ∀ α, Loc (V α) := by
    intro α
    cases α with
    | none => exact h_loc_732.1.comp (fun t => ((t.1).val : ℤ))
    | some β => exact (hU β).1.comp (fun t => (t.val : ℤ))
  have exists_residue_coordinates : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), prime_power_residue_condition_1 (sc.τ / 4) E V := by
    exact separated_scale_weight_bound (by omega) h_loc_2028 j h_loc_732 hU₀ hU₁ hQb hE h_loc_7919
  have h_le_3295 : sc.T ^ (100 * c' + 10000) ≤ g.β :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega)) h_loc_2028.2.2.2.1
  have h_loc_14104 : (g.β * sc.T) ^ (100 * c' + 10000) ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_right₀ h_loc_8098 (by omega)) h_loc_2028.2.2.2.2.2.1
  have he : sc.e ≤ (sc.T ^ (100 * c' + 10000))⁻¹ :=
    h_loc_2028.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)))
  have h_loc_487 : sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_eq_1
  have h_le_4697 : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.bound_trans_eq
  have hlo_133 : ∀ (u₁ : ℤ) (V₁ : characteristic_locus → ℤ) (y : w.A.M.F), Real.log (1 + |(u₁ : ℝ)|) ≤ sc.T → (∀ v, cN v ≠ u₁) →
      sc.ω.hol_101 (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
        (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u₁) →
      Loc V₁ → thi_100 (fun ω => V₁ ω ≠ exists_uniform_adjoint_residual_bound X ω + u₁ * exists_uniform_adjoint_residual_bound (U (.inr j)) ω) ≤ sc.τ / 4 →
      w.galois_approximation_condition sc a (fun α => α.elim V₁ fun β => exists_uniform_adjoint_residual_bound (U β)) y →
      dist ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((u₁ : ℚ), 1)).exists_maximal_ideal_of_valuation) (fin_100.toNNReal • y) ≤
        3 * (g.β * (sc.T ^ 190)⁻¹ + fin_100 * sc.e) + 2 * pair_indexed_matrix * sc.T ^ 2 / k + 10 := by
    intro u₁ V₁ y hu₁ h_arg_4396 residue_injective_outside_exception hV₁ h_arg_10820 hy
    exact ball_weight_family_estimate w sc g j hst hT h_le_3295 h_loc_14104 h_arg_1825 h_arg_2324 h_le_7013 hcard h_loc_1954 prime_measure_eq_4 (by funext α m μ; rfl) hb h_loc_7487 hsupp
      prime_lower_bound h_le_4595 h_le_5990 h_loc_5178 rfl (fun β => rfl) h_loc_11553 exists_residue_coordinates h_inj_175 h_loc_332 D h_arg_3195 (fun v => rfl) (fun v => rfl) h_arg_11973
      h_loc_5154 h_arg_14016 u₁ V₁ y hu₁ h_arg_4396 residue_injective_outside_exception hV₁ h_arg_10820 hy
  have h_loc_4589 : sc.ω.hol_101 (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
      (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u) :=
    indexed_polynomial_family_parameter_condition.hol_101.mono _ h_arg_12408 le_rfl fun P _ hP => ⟨hP.1, fun v => (hP.2 v).1⟩
  have h_loc_23917 : sc.ω.hol_101 (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
      (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u') :=
    indexed_polynomial_family_parameter_condition.hol_101.mono _ h_arg_12408 le_rfl fun P _ hP => ⟨hP.1, fun v => (hP.2 v).2⟩
  have exists_normalized_moment_derivative := hlo_133 u V₀ x (by rw [← Int.cast_abs]; exact hu) (fun v => (hcb v).2.2.1) h_loc_4589 h_ne_zero_1096 h_arg_528 hx
  have has_deriv_at_linear_mul_difference := hlo_133 u' V₀' x' (by rw [← Int.cast_abs]; exact hu') (fun v => (hcb v).2.2.2) h_loc_23917 h_arg_4087 h_arg_13932 hx'
  obtain ⟨period_lattice_transform, h_arg_1479⟩ : ∃ period_lattice_transform : ℕ, period_lattice_transform = ⌈g.β / sc.T ^ 10⌉₊ := ⟨_, rfl⟩
  have h_le_677 : g.β / sc.T ^ 10 ≤ period_lattice_transform := h_arg_1479 ▸ Nat.le_ceil _
  have h_loc_23630 : (period_lattice_transform : ℝ) ≤ g.β / sc.T ^ 10 + 1 := h_arg_1479 ▸ (Nat.ceil_lt_add_one (by linarith only [h_le_8580])).le
  have h_loc_3709 : 1 ≤ period_lattice_transform := by
    have : (1 : ℝ) ≤ period_lattice_transform := by linarith only [h_le_677, h_le_8580]
    exact_mod_cast this
  have h_le_8779 : 0 ≤ 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := div_nonneg (by positivity) sc.ω.lambda_pos.le
  have h_lt_598 : sc.ω.hol_101 ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) fun P =>
      Function.Injective fun v => (cN v : ZMod (P : ℕ)) :=
    indexed_polynomial_family_parameter_condition.hol_101.mono _ h_arg_12408 (le_add_of_nonneg_left (inv_nonneg.2 (pow_nonneg adj_101.le _))) fun P _ hP => hP.1
  have h_loc_11586 : ∀ v, sc.ω.hol_101 ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) fun P =>
      ∀ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
        prime_power_residue_condition_1 (sc.τ / 4) E (fun α => α.elim (exists_uniform_adjoint_residual_bound X) fun β => exists_uniform_adjoint_residual_bound (U β)) →
        dist (w.A.map_105 P (D.z v)) (w.homogeneous_mem_span_of_degree_gt P sc.n (fin_100.toNNReal • a)
          (row_transvection E none (some (.inr j)) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤ g.β * (sc.T ^ 190)⁻¹ :=
    fun v => indexed_polynomial_family_parameter_condition.hol_101.mono _ (h_arg_14016 v) (le_add_of_nonneg_right h_le_8779) fun P _ hP => hP
  have h_loc_5865 : valuation_neighborhood_condition q₀ D.exi_107 (u : ZMod (q₀ : ℕ)) period_lattice_transform ≤ g.β ^ 2 * sc.T ^ 40 :=
    prime_ball_extension_bound w sc g h_le_2307 h_loc_2028 q₀ hq₀ j hcard a hst hti hle h_arg_1825 h_arg_2324 h_le_6179 hlh h_le_7013 h_loc_12721 hint weight_difference_bound X T₀ T₁
      h_mem_2028 h_loc_22292 h_loc_732 U hU hU₀ hU₁ hQb hE h_loc_7919 hN h_arg_1200 cN h_inj_175 (fun v => ⟨(hcb v).1, (hcb v).2.1⟩) ul h_arg_2662 h_loc_332
      h_arg_11163 rfl h_lt_598 D (fun v => rfl) (fun v => rfl) h_arg_11973 h_loc_5154 h_loc_11586 h_arg_1479 _
  have residue_pair_value_1 : ∀ u₁ : ℤ, (∀ v, cN v ≠ u₁) → D.uniform_polynomial_criterion ((u₁ : ℚ), 1) := by
    intro u₁ hu₁
    refine ⟨by simp [Prod.ext_iff], fun v wed_100 => hu₁ v ?_⟩
    simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, D, gal_200] at wed_100
    exact_mod_cast (by linarith : (cN v : ℚ) = u₁)
  have pairing_sub_left := rational_point_distance_bound q₀ D (by omega) (R₀ := R₀) (fun v => le_rfl) h_loc_3709 (h_ne_zero_489.symm.dvd)
    (residue_pair_value_1 u fun v => (hcb v).2.2.1) (residue_pair_value_1 u' fun v => (hcb v).2.2.2)
  have hnum := scaled_coefficient_error_estimate (β := g.β) (T := sc.T) (fin_100 := fin_100) (pair_indexed_matrix := pair_indexed_matrix) (e := sc.e) (e₁ := g.β * (sc.T ^ 190)⁻¹)
    (R₀ := R₀) (Ord := valuation_neighborhood_condition q₀ D.exi_107 (u : ZMod (q₀ : ℕ)) period_lattice_transform) (k := k) (q := period_lattice_transform) hT h_arg_4837 le_rfl h_le_3142 h_loc_4851 h_le_6343
    he₁ h_loc_17232 h_le_498 h_le_677 h_loc_23630 (Nat.cast_nonneg _) h_loc_13880 (neighborhood_value_nonneg _ _ _ _) h_loc_5865
  have hmid : dist ((w.A.pl q₀).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((u : ℚ), 1)).exists_maximal_ideal_of_valuation))
      ((w.A.pl q₀).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((u' : ℚ), 1)).exists_maximal_ideal_of_valuation)) ≤
      √(4 * (8 * period_lattice_transform * R₀ + 4 * (R₀ + 1) * valuation_neighborhood_condition q₀ D.exi_107 (u : ZMod (q₀ : ℕ)) period_lattice_transform / (period_lattice_transform * k) + 20 * (R₀ + 1))) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by exact_mod_cast pairing_sub_left))
  calc dist ((w.A.pl q₀).exists_fixed_tripotent_of_idempotent (fin_100.toNNReal • x)) ((w.A.pl q₀).exists_fixed_tripotent_of_idempotent (fin_100.toNNReal • x'))
      ≤ dist ((w.A.pl q₀).exists_fixed_tripotent_of_idempotent (fin_100.toNNReal • x)) ((w.A.pl q₀).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((u : ℚ), 1)).exists_maximal_ideal_of_valuation)) +
        dist ((w.A.pl q₀).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((u : ℚ), 1)).exists_maximal_ideal_of_valuation))
          ((w.A.pl q₀).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((u' : ℚ), 1)).exists_maximal_ideal_of_valuation)) +
        dist ((w.A.pl q₀).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((u' : ℚ), 1)).exists_maximal_ideal_of_valuation)) ((w.A.pl q₀).exists_fixed_tripotent_of_idempotent (fin_100.toNNReal • x')) :=
        dist_triangle4 _ _ _ _
    _ ≤ g.β / sc.T := by
        have e1 := (Ari_102.Place_1.dist_fixed_tripotent_le (w.A.pl q₀) _ _).trans ((dist_comm _ _).le.trans exists_normalized_moment_derivative)
        have e2 := (Ari_102.Place_1.dist_fixed_tripotent_le (w.A.pl q₀) _ _).trans has_deriv_at_linear_mul_difference
        linarith

end com_125
