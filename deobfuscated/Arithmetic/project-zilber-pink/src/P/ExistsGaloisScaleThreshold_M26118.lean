module
public import P.PeriodUniformization_M74610
public import P.GaloisFieldMeasureCondition_M09036
public import P.EquivariantFamilyEstimate_M88789
public import P.RationalPeriodUniformizationBound_M06866
public import P.GaloisApproximationErrorEstimate_M41656
public import P.IsRatSmul_M97998
public import P.NonnegOfInvariantApproximation_M68529
public import P.UniformizationOfVectorAction_M97003
public import P.FrameMeasureNonneg_M68230
public import P.UniformModularSpecialization_M23547
public import P.ScaledRangeSumBound_M14305
public import P.InversePowerErrorLe_M45416
public import P.UniformFamilyIntegralBound_M08896
public import P.EventuallyAndOfFieldExtensions_M51302

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

open Classical in
theorem exists_galois_scale_threshold_1 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (hH : galois_field_measure_condition L) :
    ∃ c' : ℕ, 1 ≤ c' ∧ ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), w.ball_scale_condition c' sc g → w.GeneratedFunctionAlgebra sc.ω →
      w.extension_set_of_finset ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (h_arg_11094 h_arg_10458 : Type) [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
      (N : ℕ) [NeZero N] (Alg_100 : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (Alg_100 γ)] (integer_index_set : NumberFieldScaleData w sc g c' σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100),
    ∀ (k : ℕ), (k : ℝ) ≤ sc.T ^ 61 →
    ∀ v : ℤ, |v| ≤ (k : ℤ) + 2 →
    ∃ z : w.W.M.F, w.type_a_weight_parity_condition z ∧ is_bounded_integral_filtration z (⌈2 * integer_index_set.fin_100 * sc.T ^ 4⌉₊ + 4) ∧ w.height_1 z ≤ (g.β * sc.T) ^ c' ∧
      sc.ω.hol_101 (sc.T ^ 190)⁻¹ fun P =>
        ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
          w.prime_power_approximation_1 P sc.n (sc.τ / 4) E integer_index_set.V →
          dist (w.dist_le_of_rare_residue_error P z) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n integer_index_set.b
            (row_transvection E (none, integer_index_set.τ) (some (.inr integer_index_set.j), integer_index_set.τ) (v : ZMod ((P : ℕ) ^ sc.n)))) ≤
            g.β * (sc.T ^ 190)⁻¹ := by
  obtain ⟨cH, h_mem_1800⟩ := hH 200
  refine ⟨3 * cH + 1001, by omega, ?_⟩
  intro w sc g h_arg_7968 hIn h_lt_1085 σ₀ σ₁ _ _ _ _ h_arg_11094 h_arg_10458 _ _ _ _ N _ Alg_100 _ integer_index_set k hk v wed_100
  have h_loc_6818 : w.finite_ball_scale_bound cH sc g sc.T := (FlatUltrafilterModel.ball_scale_condition.mono w (by omega) h_arg_7968).2
  obtain ⟨⟨he, -⟩, -, -, h_loc_22088, hlo, hΛ, -, -, -⟩ := h_arg_7968.1
  have hT := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : 1 ≤ sc.T := by linarith
  have h_le_3295 : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ pol_110 (by omega)) h_loc_22088
  have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) h_le_3295
  have h_mem_2083 : 100 ≤ g.β * sc.T := by nlinarith
  have h_loc_8098 : 1 ≤ g.β * sc.T := by linarith
  have h_loc_7228 := integer_index_set.beta_le_mul
  have h_loc_16947 := integer_index_set.le_scaled_bound
  have h_le_7560 : 0 ≤ integer_index_set.fin_100 := by linarith
  have h_loc_20470 : ((integer_index_set.fin_100.toNNReal : ℝ)) = integer_index_set.fin_100 := Real.coe_toNNReal _ h_le_7560
  have continuous_matrix_eq : 1 ≤ (g.β * sc.T) ^ (3 * cH + 1001) := one_le_pow₀ h_loc_8098
  have h_le_4651 : 1000 ≤ 3 * cH + 1000 := by omega
  have hD1 : 1 ≤ Fintype.card w.D := w.one_le_card_domain
  have h_loc_10746 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hD1
  have h_loc_22745 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.card_eq_finrank_1, ← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank ℚ L
  have h_le_7275 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
    rw [Fintype.card_prod, h_loc_22745]; push_cast; linarith [integer_index_set.card]
  have h_loc_10123 : 1 ≤ Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) := Fintype.card_pos
  have h_loc_13336 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) := by exact_mod_cast h_loc_10123
  have h_loc_10976 : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast Fintype.card_pos
    exact le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h1) integer_index_set.card
  have h_loc_15926 : 0 ≤ w.extension_set_of_finset := le_trans (by positivity) w.card_domain_le_bound
  have hinv : (sc.T ^ 1000)⁻¹ ≤ (sc.T ^ (4 * 200 + 4))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by norm_num))
  have h_le_1055 : sc.τ ≤ (sc.T ^ 1000)⁻¹ := tau_le_inv_pow_1 hT (by omega : 1000 ≤ 3 * cH + 1001) sc.ramification_index_pos he sc.tau_eq_1
  have h_le_1176 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) := by
    intro P hP
    have h1 := (sc.exists_computable_growth_exponent P hP).1
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ (3 * cH + 1001) := by
      calc g.β * sc.T = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ h_loc_8098 (by omega)
    have : (7 : ℝ) ≤ (P : ℕ) := by linarith
    exact_mod_cast this
  have h_loc_8499 : ∀ α, siegel_uniformization_1 (GaloisMeasures_2.coefficient_family_condition_1 integer_index_set v α) := fun α => by
    cases α with
    | none => exact GaloisMeasures_2.uniformization_of_vector_action integer_index_set v
    | some γ => exact integer_index_set.uniform_comparison γ
  have h_le_6259 : ∀ x : ℕ, 0 < x → (Fintype.card w.D : ℝ) * Real.log x ≤ sc.T → (x : ℝ) ≤ Real.exp sc.T := by
    intro x hx h
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have hlo_200 : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
    have : Real.log x ≤ sc.T := le_trans (le_mul_of_one_le_left hlo_200 h_loc_10746) h
    exact (Real.log_le_iff_le_exp hx').1 this
  have h_mono_11 : ∀ x : ℝ, sc.Y ^ sc.n * (g.β * sc.T) ^ (3 * cH + 1001) ≤ x → 0 ≤ x →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ x := by
    intro x hx hx0
    rcases le_or_gt (sc.Y ^ sc.n) 0 with h | h
    · have : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    · have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_loc_8098 (by omega : cH ≤ 3 * cH + 1001)) h.le
      linarith
  have h_loc_22110 : (Alg_100 (.inr integer_index_set.j) : ℝ) ≤ N := by
    have : (Alg_100 (.inr integer_index_set.j) : ℝ) ≤ Alg_100 (.inr integer_index_set.j) * sc.T ^ (3 * cH + 1001) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ pol_110)
    linarith [integer_index_set.index_bounds.1]
  have h_le_7324 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ (GaloisMeasures_2.coordinate_lift_mul_vec N Alg_100 α : ℝ) := fun α => by
    cases α with
    | none => exact h_mono_11 _ (((integer_index_set.uniform_power_bounds _).1).trans h_loc_22110) (by positivity)
    | some γ => exact h_mono_11 _ (integer_index_set.uniform_power_bounds γ).1 (by positivity)
  have h_loc_19973 : ∀ α, (GaloisMeasures_2.coordinate_lift_mul_vec N Alg_100 α : ℝ) ≤ Real.exp sc.T := fun α => by
    cases α with
    | none => exact h_le_6259 N (NeZero.pos N) integer_index_set.index_bounds.2
    | some γ => exact h_le_6259 _ (NeZero.pos _) (integer_index_set.uniform_power_bounds γ).2
  have J : ∀ i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L), w.EquivariantApproximation sc.ω i.2 (GaloisMeasures_2.coordinate_lift_mul_vec N Alg_100 i.1) sc.n (integer_index_set.a i)
      (sc.T ^ cH) (g.β * sc.T ^ cH) (sc.T ^ 200)⁻¹ (sc.T ^ (4 * 200 + 4))⁻¹ (sc.T ^ 200)⁻¹ := fun i =>
    Classical.choice (h_mem_1800 w i.2 sc g h_loc_6818 (integer_index_set.a i) (GaloisMeasures_2.coordinate_lift_mul_vec N Alg_100 i.1) (integer_index_set.concatenate_intervals i) (integer_index_set.scaled_pair_bound i)
      (integer_index_set.le_one i) (h_le_7324 i.1) (h_loc_19973 i.1))
  have h_ne_zero_1056 := g.beta_condition
  have h_loc_20888 : (g.β * sc.T) ^ (3 * cH + 1000) ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ h_loc_8098 (by omega)) hΛ
  obtain ⟨-, ⟨y, hyR, -, h_loc_18241⟩, -⟩ := w.equivariant_family_estimate_1 (δ := (sc.T ^ 200)⁻¹) J integer_index_set.concatenate_intervals
    (GaloisMeasures_2.coefficient_family_condition_1 integer_index_set v) h_loc_8499 (fun _ => 1) (fun _ => le_rfl)
    (N := Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) le_rfl h_loc_10123 (one_le_pow₀ pol_110) (by positivity)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)) (by positivity) (by positivity) hIn
    (GaloisMeasures_2.log_scale_parameter_bound_1 hT h_le_1699 h_loc_13336 h_le_7275 (Nat.cast_nonneg _) h_loc_10976 h_loc_15926 h_lt_1085 h_loc_20888)
  simp only [one_mul] at h_loc_18241
  have h_loc_4509 := FlatUltrafilterModel.PeriodUniformization.smul w integer_index_set.concatenate_intervals h_loc_18241 integer_index_set.fin_100.toNNReal
  have hy1 := IsRat.is_rat_smul hyR integer_index_set.fin_100.toNNReal
  have hb : ∀ i, nonnegative_function_family_bound sc.n (integer_index_set.b i) := fun i => nonnegative_function_family_bound.smul (integer_index_set.concatenate_intervals i) integer_index_set.fin_100.toNNReal
  have h_loc_1740 : (Fintype.card w.D : ℝ) * ((((k + 2) * Alg_100 (.inr integer_index_set.j) : ℕ)) : ℝ) / N ≤ 3 * (sc.T ^ 939)⁻¹ := by
    have h_ne_zero_368 : (0 : ℝ) < Alg_100 (.inr integer_index_set.j) := by exact_mod_cast NeZero.pos _
    have hD0 : (0 : ℝ) < Fintype.card w.D := by linarith
    have lie_103 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have h_loc_7919 : (Alg_100 (.inr integer_index_set.j) : ℝ) * sc.T ^ (3 * cH + 1000) ≤ N / Fintype.card w.D := by
      rw [le_div_iff₀ hD0]
      have h1 := integer_index_set.index_bounds.1
      have e1 : sc.T ^ (3 * cH + 1001) = sc.T ^ (3 * cH + 1000) * sc.T := pow_succ _ _
      rw [e1] at h1
      have hp : 0 ≤ (Alg_100 (.inr integer_index_set.j) : ℝ) * sc.T ^ (3 * cH + 1000) := by positivity
      calc (Alg_100 (.inr integer_index_set.j) : ℝ) * sc.T ^ (3 * cH + 1000) * Fintype.card w.D
          ≤ (Alg_100 (.inr integer_index_set.j) : ℝ) * sc.T ^ (3 * cH + 1000) * sc.T := mul_le_mul_of_nonneg_left h_loc_10976 hp
        _ = (Alg_100 (.inr integer_index_set.j) : ℝ) * (sc.T ^ (3 * cH + 1000) * sc.T) := by ring
        _ ≤ N := h1
    have h2 := scaled_width_le_inv_pow hT h_le_4651 hk h_ne_zero_368 h_loc_7919
    have e : (Fintype.card w.D : ℝ) * ((((k + 2) * Alg_100 (.inr integer_index_set.j) : ℕ)) : ℝ) / N
        = ((k : ℝ) + 2) * Alg_100 (.inr integer_index_set.j) / (N / Fintype.card w.D) := by
      push_cast
      field_simp
    rw [e]
    exact h2
  have hsum : 2 * (sc.τ / 4) + Fintype.card w.D * ((((k + 2) * Alg_100 (.inr integer_index_set.j) : ℕ)) : ℝ) / N ≤
      (sc.T ^ (4 * 200 + 4))⁻¹ := by
    have := combined_width_le_inv_pow hT sc.tau_pos.le h_le_1055 h_loc_1740
    linarith
  have hmono : ∀ (P : Nat.Primes) {ε ε' : ℝ}
      (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n)) (V : Option (σ₀ ⊕ σ₁) → characteristic_locus → 𝓞 L),
      w.prime_power_approximation_1 P sc.n ε E V → ε ≤ ε' → w.prime_power_approximation_1 P sc.n ε' E V :=
    fun P _ _ E V h hle => ⟨h.1, fun α τ' => (h.2 α τ').trans hle⟩
  have h_exists_185 := GaloisMeasures_2.integer_coordinate_card_bound integer_index_set v wed_100
  have h_loc_1938 : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
      w.prime_power_approximation_1 P sc.n (sc.T ^ (4 * 200 + 4))⁻¹ E (fun α => w.conjugate_integer_family 1 (GaloisMeasures_2.coefficient_family_condition_1 integer_index_set v α)) := by
    intro P hP
    obtain ⟨E, hE⟩ := FlatUltrafilterModel.ball_scale_family_comparison (by omega) h_arg_7968 hIn integer_index_set P hP
    exact ⟨_, hmono P _ _ (GaloisMeasures_2.conjugate_action_disagreement integer_index_set P sc.n v E hE h_exists_185) hsum⟩
  have h_loc_6445 : ∀ P ∈ sc.ω.S, ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
      siegel_uniformization_1 (fun o i => E i o) → isi_100 (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n integer_index_set.b E) ≤ integer_index_set.fin_100 * sc.T := by
    intro P hP E hE
    refine (w.exists_derivation_over_algebraic_extension.uniform_family_integral_bound P (h_le_1176 P hP) hb (ϱ := integer_index_set.fin_100.toNNReal) (fun i μ _ => ?_) hE).trans ?_
    · show integer_index_set.fin_100.toNNReal * integer_index_set.a i 0 μ ≤ integer_index_set.fin_100.toNNReal
      exact mul_le_of_le_one_right (by positivity) (integer_index_set.le_one i 0 μ)
    · rw [h_loc_20470]
      apply mul_le_mul_of_nonneg_left _ h_le_7560
      have hP1 : (1 : ℝ) ≤ (P : ℕ) := by
        have := h_le_1176 P hP
        exact_mod_cast (by omega : 1 ≤ (P : ℕ))
      have h_loc_19448 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
      have h_le_110 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) h_loc_19448
      have hlo_200 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
      have hnl : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T :=
        le_trans (mul_le_mul_of_nonneg_left h_le_110 (Nat.cast_nonneg _)) sc.log_bound_eq
      have key := mul_le_mul h_le_7275 hnl (mul_nonneg (Nat.cast_nonneg _) hlo_200) adj_101.le
      calc Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * sc.n * Real.log ((P : ℕ) : ℝ))
          ≤ Real.sqrt (sc.T * sc.T) := Real.sqrt_le_sqrt (by rw [mul_assoc]; exact key)
        _ = sc.T := Real.sqrt_mul_self adj_101.le
  obtain ⟨h_loc_20222, h_loc_10928⟩ := inverse_power_error_le_2 hT h_le_7275
  obtain ⟨he1, hfin⟩ := scale_error_bounds hT (Nat.cast_nonneg _) h_le_7275 h_le_3295 h_loc_16947
  obtain ⟨z, h_arg_11973, h_loc_16594, h_loc_5154, -, hzy⟩ := w.rational_period_uniformization_bound (ζ := sc.T) hb hy1 h_loc_4509 hIn
    (lt_of_le_of_lt h_loc_20222 h_loc_10928) h_loc_1938 (fun P hP E hE => h_loc_6445 P hP E (by convert hE)) (le_trans h_le_1699 h_loc_7228) hT adj_101.le le_rfl (by positivity)
    (by rw [h_loc_20470]; exact mul_le_of_le_one_right h_le_7560 he1)
  refine ⟨z, h_arg_11973, h_loc_16594, ?_, ?_⟩
  · refine h_loc_5154.trans (hy1.ht.trans ?_)
    rw [h_loc_20470]
    refine le_trans (GaloisMeasures_2.coefficient_growth_estimate hT h_le_1699 h_loc_13336 h_le_7275 h_loc_15926 h_lt_1085 h_le_7560 h_loc_16947) ?_
    exact pow_le_pow_right₀ h_loc_8098 (by omega)
  ·
    refine indexed_polynomial_family_parameter_condition.hol_101.mono _ h_loc_4509 h_loc_20222 (fun P hP hQ E hE => ?_)
    have hle_121 := hmono P _ _ (GaloisMeasures_2.conjugate_action_disagreement integer_index_set P sc.n v E hE h_exists_185) hsum
    have hd := hQ _ hle_121
    change dist _ (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n integer_index_set.b _) ≤ _ at hd
    rw [GaloisMeasures_2.homogeneous_mem_span integer_index_set P (h_le_1176 P hP) E (by convert hE.1), h_loc_20470] at hd
    have hz' := hzy
    rw [h_loc_20470] at hz'
    calc dist (w.dist_le_of_rare_residue_error P z) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n integer_index_set.b
          (row_transvection E (none, integer_index_set.τ) (some (.inr integer_index_set.j), integer_index_set.τ) (v : ZMod ((P : ℕ) ^ sc.n))))
        ≤ dist (w.dist_le_of_rare_residue_error P z) (w.dist_le_of_rare_residue_error P (integer_index_set.fin_100.toNNReal • y)) + dist (w.dist_le_of_rare_residue_error P (integer_index_set.fin_100.toNNReal • y))
          (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n integer_index_set.b
            (row_transvection E (none, integer_index_set.τ) (some (.inr integer_index_set.j), integer_index_set.τ) (v : ZMod ((P : ℕ) ^ sc.n)))) :=
          dist_triangle _ _ _
      _ ≤ dist z (integer_index_set.fin_100.toNNReal • y) +
          integer_index_set.fin_100 * (41 * (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * (sc.T ^ 200)⁻¹ +
            (sc.T ^ 200)⁻¹) := add_le_add (w.residue_projection_nonexpansive P z _) hd
      _ ≤ g.β * (sc.T ^ 190)⁻¹ := by linarith

end com_125.Field.Quantitative_1
