module

public import P.PeriodUniformization_M53389
public import P.IndependentResidueShift_M21077
public import P.EquivariantFamilyEstimate_M50305
public import P.RationalPeriodUniformizationBound_M03085
public import P.InversePowerErrorLe_M45416
public import P.UniformFamilyIntegralBound_M08896
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.NonnegOfInvariantApproximation_M63565
public import P.NonnegativeFamilyBoundZero_M16394
public import P.ExistsBranchedFibersAndPullback_M63367
public import P.ExistsUniformAdjointResidualBound_M84161
public import P.EventFunctionalMono_M01722
public import P.PrimePowerLiftConditionReindex_M74183

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

theorem galois_option_index_bound (hH : galois_field_measure_condition) : ∃ c' : ℕ, 1 ≤ c' ∧ ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c' sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T →
    ∀ (a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0), (∀ α, nonnegative_function_family_bound sc.n (a α)) → (∀ α, g.is_ball_bound (a α)) →
      (∀ α m μ, a α m μ ≤ 1) →
    ∀ (fin_100 : ℝ), g.β ≤ fin_100 → fin_100 ≤ g.β * sc.T ^ 2 →
    ∀ (N : ℕ) [NeZero N] (h_arg_11094 h_arg_10458 : Type) [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
      (X : characteristic_locus → ZMod N) (T₀ : characteristic_locus → h_arg_11094) (T₁ : characteristic_locus → h_arg_10458), siegel_uniformization_1 (fun ω => (X ω, T₀ ω, T₁ ω)) →
    ∀ (Alg_100 : σ₀ ⊕ σ₁ → ℕ) [∀ β, NeZero (Alg_100 β)] (U : ∀ β, characteristic_locus → ZMod (Alg_100 β)),
      (∀ β, siegel_uniformization_1 (U β)) → (∀ a, observable_relation (U (.inl a)) T₀) → (∀ b, observable_relation (U (.inr b)) T₁) →
      (∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ Alg_100 β ∧ (Alg_100 β : ℝ) ≤ Real.exp sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 (fun ω β => E β ω) ∧
        ∀ β, thi_100 (fun ω => E β ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (U β)) ω) ≤ sc.τ / 4) →
      (Alg_100 (.inr j) : ℝ) * sc.T ^ c' ≤ N → (N : ℝ) ≤ Real.exp sc.T →
    ∀ (k : ℕ), (k : ℝ) ≤ sc.T ^ 61 →
    ∀ v : ℤ, 0 ≤ v → v ≤ k + 2 →
    ∃ z : w.A.M.F, w.A.type_a_weight_parity_condition z ∧ is_bounded_integral_filtration z (⌈2 * fin_100 * sc.T ^ 4⌉₊ + 4) ∧ w.d.D z ≤ (g.β * sc.T) ^ c' ∧
      sc.ω.hol_101 (sc.T ^ 190)⁻¹ fun P =>
        ∀ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
          prime_power_residue_condition_1 (sc.τ / 4) E (fun α => α.elim (exists_uniform_adjoint_residual_bound X) fun β => exists_uniform_adjoint_residual_bound (U β)) →
          dist (w.A.map_105 P z) (w.homogeneous_mem_span_of_degree_gt P sc.n (fun α m μ => fin_100.toNNReal * a α m μ)
            (row_transvection E none (some (.inr j)) (v : ZMod ((P : ℕ) ^ sc.n)))) ≤ g.β * (sc.T ^ 190)⁻¹ := by
  obtain ⟨cH, h_mem_1800⟩ := hH 200
  refine ⟨3 * cH + 1000, by omega, ?_⟩
  intro w sc g h_loc_2635 σ₀ σ₁ _ _ _ _ j hcard a hst h_loc_18428 hle fin_100 h_loc_7228 h_loc_16947 N _ h_arg_11094 h_arg_10458 _ _ _ _ X T₀ T₁ h_loc_732
    Alg_100 _ U hU h_loc_10578 dedekind_valuation hQb h_loc_4299 h_loc_7919 h_loc_10798 k hk v height_cons_one_le_sum h_loc_4643
  have h_loc_6818 : AdmissibleScale cH sc g sc.T := (FiniteMeasureScaleBounds.mono (by omega) h_loc_2635).2
  obtain ⟨⟨he, -⟩, -, -, h_loc_22088, hlo, hΛ, -, -, -⟩ := h_loc_2635
  have hT := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : 1 ≤ sc.T := by linarith
  have h_le_3295 : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ pol_110 (by omega)) h_loc_22088
  have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) h_le_3295
  have h_mem_2083 : 100 ≤ g.β * sc.T := by nlinarith
  have h_loc_8098 : 1 ≤ g.β * sc.T := by linarith
  have h_le_7560 : 0 ≤ fin_100 := by linarith
  have h_loc_20470 : ((fin_100.toNNReal : ℝ)) = fin_100 := Real.coe_toNNReal _ h_le_7560
  have continuous_matrix_eq : 1 ≤ (g.β * sc.T) ^ (3 * cH + 1000) := one_le_pow₀ h_loc_8098
  have h_le_4651 : 1000 ≤ 3 * cH + 1000 := by omega
  have hN1 : 1 ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
  have h_loc_15806 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast hN1
  have hinv : (sc.T ^ 1000)⁻¹ ≤ (sc.T ^ (4 * 200 + 4))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by norm_num))
  have h_le_1055 : sc.τ ≤ (sc.T ^ 1000)⁻¹ := tau_le_inv_pow_1 hT h_le_4651 sc.ramification_index_pos he sc.tau_eq_1
  have h_loc_17262 : sc.τ / 4 ≤ (sc.T ^ (4 * 200 + 4))⁻¹ := by
    have := sc.tau_pos
    linarith
  have h_loc_19448 : ∀ P ∈ sc.ω.S, (P : ℝ) ≤ sc.Y := fun P hP => (sc.exists_computable_growth_exponent P hP).2
  have h_le_1176 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) := by
    intro P hP
    have h1 := (sc.exists_computable_growth_exponent P hP).1
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ (3 * cH + 1000) := by
      calc g.β * sc.T = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ h_loc_8098 (by omega)
    have : (7 : ℝ) ≤ (P : ℕ) := by linarith
    exact_mod_cast this
  have h_mono_11 : ∀ x : ℝ, sc.Y ^ sc.n * (g.β * sc.T) ^ (3 * cH + 1000) ≤ x → 0 ≤ x →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ x := by
    intro x hx hx0
    rcases le_or_gt (sc.Y ^ sc.n) 0 with h | h
    · have : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    · have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_loc_8098 (by omega : cH ≤ 3 * cH + 1000)) h.le
      linarith
  let V : characteristic_locus → ℤ := fun ω => v * exists_uniform_adjoint_residual_bound (U (.inr j)) ω
  let X' : characteristic_locus → ZMod N := valuation_of_directional_difference X V
  let q : Option (σ₀ ⊕ σ₁) → ℕ := fun α => α.elim N Alg_100
  have hq : ∀ α, NeZero (q α) := fun α => by
    cases α with
    | none => exact (inferInstance : NeZero N)
    | some β => exact (inferInstance : NeZero (Alg_100 β))
  let Z : ∀ α, characteristic_locus → ZMod (q α) := fun α =>
    Option.rec (motive := fun α => characteristic_locus → ZMod (q α)) X' (fun β => U β) α
  obtain ⟨h_loc_20584, h_loc_10516, h_loc_9825⟩ := (uniform_pair_iff (E := X) (E' := exi_114 T₀ T₁)).mp h_loc_732
  have h_loc_5259 : observable_relation V (exi_114 T₀ T₁) := fun ω ω' h => by
    have := dedekind_valuation j ω ω' (congrArg Prod.snd h)
    simp only [V, exists_uniform_adjoint_residual_bound, this]
  have h_loc_2253 : Indep X V := Indep.mono h_loc_9825 (fun _ _ h => h) h_loc_5259
  have hX' : siegel_uniformization_1 X' ∧ Indep X' (exi_114 T₀ T₁) := by
    have h_mem_666 : observable_relation (exi_114 (exi_114 T₀ T₁) (U (.inr j))) (exi_114 T₀ T₁) :=
      fun ω ω' h => Prod.ext h (dedekind_valuation j ω ω' (congrArg Prod.snd h))
    have h1 : Indep X (exi_114 (exi_114 T₀ T₁) (U (.inr j))) := Indep.mono h_loc_9825 (fun _ _ h => h) h_mem_666
    have h2 := Indep.finite_polynomial_system_estimate h_loc_20584 h1 (fun z => Equiv.addRight (((v * ((z.2).val : ℤ) : ℤ)) : ZMod N))
    exact ⟨h2.1, Indep.mono h2.2 (fun _ _ h => h) (fun ω ω' h => congrArg Prod.fst h)⟩
  have h_loc_8499 : ∀ α, siegel_uniformization_1 (Z α) := fun α => by
    cases α with
    | none => exact hX'.1
    | some β => exact hU β
  have h_loc_22110 : (Alg_100 (.inr j) : ℝ) ≤ N := by
    have : (Alg_100 (.inr j) : ℝ) ≤ Alg_100 (.inr j) * sc.T ^ (3 * cH + 1000) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ pol_110)
    linarith
  have h_le_7324 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ (q α : ℝ) := fun α => by
    cases α with
    | none => exact h_mono_11 _ (((hQb _).1).trans h_loc_22110) (by positivity)
    | some β => exact h_mono_11 _ (hQb β).1 (by positivity)
  have h_loc_19973 : ∀ α, (q α : ℝ) ≤ Real.exp sc.T := fun α => by
    cases α with
    | none => exact h_loc_10798
    | some β => exact (hQb β).2
  have J : ∀ α, w.EquivariantApproximation sc.ω (q α) sc.n (a α) (sc.T ^ cH) (g.β * sc.T ^ cH) (sc.T ^ 200)⁻¹
      (sc.T ^ (4 * 200 + 4))⁻¹ (sc.T ^ 200)⁻¹ := fun α =>
    Classical.choice (h_mem_1800 w sc g h_loc_6818 (a α) (q α) (hst α) (h_loc_18428 α) (hle α) (h_le_7324 α) (h_loc_19973 α))
  have h_ne_zero_1056 := g.beta_condition
  obtain ⟨-, ⟨y, hyR, -, h_loc_18241⟩, -⟩ := w.equivariant_family_estimate_1 (δ := (sc.T ^ 200)⁻¹) J hst Z h_loc_8499 (fun _ => 1)
    (fun _ => le_rfl) (N := Fintype.card (Option (σ₀ ⊕ σ₁))) le_rfl hN1 (one_le_pow₀ pol_110) (by positivity)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)) (by positivity) (by positivity)
    (growth_bound_of_large_scale hT h_le_1699 h_loc_15806 hcard (one_le_pow₀ pol_110) (triple_height_bound hT h_le_1699 hΛ))
  simp only [one_mul] at h_loc_18241
  have h_loc_4509 := FlatUltrafilterModel.PeriodUniformization.smul w hst h_loc_18241 fin_100.toNNReal
  have hy1 := IsRat.smul w.exists_bihomogeneous_coordinates hyR fin_100.toNNReal
  have hb : ∀ α, nonnegative_function_family_bound sc.n (fun m μ => fin_100.toNNReal * a α m μ) := fun α => nonnegative_function_family_bound.smul (hst α) fin_100.toNNReal
  have h_mem_2388 : ∀ β, observable_relation (exists_uniform_adjoint_residual_bound (U β)) (exi_114 T₀ T₁) := fun β ω ω' h => by
    cases β with
    | inl b =>
      have := h_loc_10578 b ω ω' (congrArg Prod.fst h)
      simp only [exists_uniform_adjoint_residual_bound, this]
    | inr b =>
      have := dedekind_valuation b ω ω' (congrArg Prod.snd h)
      simp only [exists_uniform_adjoint_residual_bound, this]
  have h_loc_1938 : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 (fun o α => E α o) ∧
      ∀ α, thi_100 (fun o => E α o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (Z α)) o) ≤ (sc.T ^ (4 * 200 + 4))⁻¹ := by
    intro P hP
    obtain ⟨E, h_loc_22855, h_loc_18923⟩ := h_loc_4299 P hP
    have hP0 : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    have h_mem_1963 : ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ hP0 (h_loc_19448 P hP) _
    have h_mem_1528 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_mem_1963
    have hm : (P : ℕ) ^ sc.n ≤ N := by
      have h1 : sc.Y ^ sc.n ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (3 * cH + 1000) := le_mul_of_one_le_right h_mem_1528 continuous_matrix_eq
      have : ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ N := by linarith [(hQb (.inr j)).1]
      exact_mod_cast this
    obtain ⟨E', h_loc_19829, h_ne_zero_501, h_le_8484⟩ := independent_residue_shift (Z := exi_114 T₀ T₁) h_loc_10516.1 hm hX'.1 hX'.2
      (V := fun β => exists_uniform_adjoint_residual_bound (U β)) h_mem_2388 h_loc_22855
    refine ⟨E', h_loc_19829, fun α => ?_⟩
    cases α with
    | none =>
      exact h_le_8484.trans ((rational_matrix_scale_bound hT h_le_4651 (by positivity) h_mem_1963 continuous_matrix_eq (hQb (.inr j)).1 h_loc_7919).trans hinv)
    | some β => exact (h_ne_zero_501 β).trans ((h_loc_18923 β).trans h_loc_17262)
  have h_loc_6445 : ∀ P ∈ sc.ω.S, ∀ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 (fun o α => E α o) →
      isi_100 (w.homogeneous_mem_span_of_degree_gt P sc.n (fun α m μ => fin_100.toNNReal * a α m μ) E) ≤ fin_100 * sc.T := by
    intro P hP E hE
    refine (w.uniform_family_integral_bound P (h_le_1176 P hP) hb (ϱ := fin_100.toNNReal) (fun α μ _ => ?_) hE).trans ?_
    · exact mul_le_of_le_one_right (by positivity) (hle α 0 μ)
    · rw [h_loc_20470]
      apply mul_le_mul_of_nonneg_left _ h_le_7560
      have hP1 : (1 : ℝ) ≤ (P : ℕ) := by
        have := h_le_1176 P hP
        exact_mod_cast (by omega : 1 ≤ (P : ℕ))
      have h_le_110 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (h_loc_19448 P hP)
      have hlo_200 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
      have hnl : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T :=
        le_trans (mul_le_mul_of_nonneg_left h_le_110 (Nat.cast_nonneg _)) sc.log_bound_eq
      have key := mul_le_mul hcard hnl (mul_nonneg (Nat.cast_nonneg _) hlo_200) adj_101.le
      calc Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁)) * sc.n * Real.log ((P : ℕ) : ℝ))
          ≤ Real.sqrt (sc.T * sc.T) := Real.sqrt_le_sqrt (by rw [mul_assoc]; exact key)
        _ = sc.T := Real.sqrt_mul_self adj_101.le
  obtain ⟨h_loc_20222, h_loc_10928⟩ := inverse_power_error_le_2 hT hcard
  obtain ⟨he1, hfin⟩ := scale_error_bounds hT (Nat.cast_nonneg _) hcard h_le_3295 h_loc_16947
  obtain ⟨z, h_arg_11973, h_loc_16594, h_loc_5154, -, hzy⟩ := w.rational_period_uniformization_bound (ζ := sc.T) hb hy1 h_loc_4509 (lt_of_le_of_lt h_loc_20222 h_loc_10928) h_loc_1938
    h_loc_6445 (le_trans h_le_1699 h_loc_7228) hT adj_101.le le_rfl (by positivity) (by rw [h_loc_20470]; exact mul_le_of_le_one_right h_le_7560 he1)
  refine ⟨z, h_arg_11973, h_loc_16594, ?_, ?_⟩
  · refine h_loc_5154.trans (hy1.ht.trans ?_)
    rw [h_loc_20470]
    refine le_trans (mul_le_mul_of_nonneg_left (logarithmic_error_le hT h_le_1699 h_loc_15806 hcard (one_le_pow₀ pol_110)) h_le_7560) ?_
    exact coefficient_height_bound_1 hT h_le_1699 h_le_7560 h_loc_16947
  ·
    have h_le_2148 : ∀ o, |((V o : ℤ) : ℝ)| ≤ ((k : ℝ) + 2) * Alg_100 (.inr j) := fun o => by
      have h1 : ((U (.inr j) o).val : ℝ) ≤ Alg_100 (.inr j) := by exact_mod_cast (ZMod.val_lt _).le
      have hv' : (v : ℝ) ≤ k + 2 := by exact_mod_cast h_loc_4643
      have h_ne_zero_1212 : (0 : ℝ) ≤ v := by exact_mod_cast height_cons_one_le_sum
      have h0 : (0 : ℝ) ≤ v * ((U (.inr j) o).val : ℝ) := mul_nonneg h_ne_zero_1212 (Nat.cast_nonneg _)
      simp only [V, exists_uniform_adjoint_residual_bound]
      push_cast
      rw [abs_of_nonneg h0]
      exact mul_le_mul hv' h1 (Nat.cast_nonneg _) (by positivity)
    have hw := measure_lift_add_error_le h_loc_20584 h_loc_2253 h_le_2148
    have hw' := scaled_width_le_inv_pow hT h_le_4651 hk (by exact_mod_cast (NeZero.pos (Alg_100 (.inr j)))) h_loc_7919
    have hsum := combined_width_le_inv_pow hT sc.tau_pos.le h_le_1055 (le_trans hw hw')
    refine indexed_polynomial_family_parameter_condition.hol_101.mono _ h_loc_4509 h_loc_20222 (fun P _ hQ E hE => ?_)
    let E'' := row_transvection E none (some (.inr j)) (v : ZMod ((P : ℕ) ^ sc.n))
    have h_loc_7155 : siegel_uniformization_1 (fun o α => E'' α o) := by
      have h := Ari_102.number_field_zeta_condition.ResidueIntegration_1.siegel_uniformization_unit_shear hE.1 (α := none) (γ := some (.inr j)) (by simp) isUnit_one
        (v : ZMod ((P : ℕ) ^ sc.n))
      have e : E'' = Function.update E none
          (fun o => 1 * E none o + (v : ZMod ((P : ℕ) ^ sc.n)) * E (some (.inr j)) o) := by
        simp only [E'', row_transvection, one_mul]
      rw [e]
      exact h
    have h_loc_12884 : ∀ α, thi_100 (fun o => E'' α o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (Z α)) o) ≤ (sc.T ^ (4 * 200 + 4))⁻¹ := by
      intro α
      cases α with
      | none =>
        have s2 := Ari_102.PrimeLocalAnalysis.ResidueSums.measure_le_add_of_cover
          (A := fun o => E (some (.inr j)) o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (U (.inr j))) o ∨ exists_uniform_adjoint_residual_bound X' o ≠ exists_uniform_adjoint_residual_bound X o + V o)
          (B := fun o => E (some (.inr j)) o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (U (.inr j))) o)
          (C := fun o => exists_uniform_adjoint_residual_bound X' o ≠ exists_uniform_adjoint_residual_bound X o + V o) (fun o h1 h2 h3 => h3.elim h1 h2)
        have s1 := Ari_102.PrimeLocalAnalysis.ResidueSums.measure_le_add_of_cover
          (A := fun o => E'' none o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound X') o)
          (B := fun o => E none o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound X) o)
          (C := fun o => E (some (.inr j)) o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (U (.inr j))) o ∨ exists_uniform_adjoint_residual_bound X' o ≠ exists_uniform_adjoint_residual_bound X o + V o)
          (fun o hB hC hA => by
            push Not at hB hC
            apply hA
            simp only [E'', row_transvection, Function.update_self, derivation_residue_set] at hB hC ⊢
            rw [hB, hC.1, hC.2]
            simp only [V]
            push_cast
            ring)
        have evr_100 : thi_100 (fun o => E none o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound X) o) ≤ sc.τ / 4 := hE.2 none
        have blm_100 : thi_100 (fun o => E (some (.inr j)) o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (U (.inr j))) o) ≤ sc.τ / 4 := hE.2 (some (.inr j))
        show thi_100 (fun o => E'' none o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound X') o) ≤ _
        exact le_trans s1 (le_trans (add_le_add evr_100 (le_trans s2 (add_le_add blm_100 le_rfl))) hsum)
      | some β =>
        have e : E'' (some β) = E (some β) := by
          simp only [E'', row_transvection]
          exact Function.update_of_ne (Option.some_ne_none β) _ _
        show thi_100 (fun o => E'' (some β) o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (U β)) o) ≤ _
        rw [e]
        exact (hE.2 (some β)).trans h_loc_17262
    have hd := hQ E'' h_loc_7155 h_loc_12884
    have hz' := hzy
    rw [h_loc_20470] at hd hz'
    calc dist (w.A.map_105 P z) (w.homogeneous_mem_span_of_degree_gt P sc.n (fun α m μ => fin_100.toNNReal * a α m μ) E'')
        ≤ dist (w.A.map_105 P z) (w.A.map_105 P (fin_100.toNNReal • y)) +
          dist (w.A.map_105 P (fin_100.toNNReal • y)) (w.homogeneous_mem_span_of_degree_gt P sc.n (fun α m μ => fin_100.toNNReal * a α m μ) E'') :=
          dist_triangle _ _ _
      _ ≤ dist z (fin_100.toNNReal • y) + fin_100 * (41 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * (sc.T ^ 200)⁻¹ +
          (sc.T ^ 200)⁻¹) := add_le_add (dist_map_to_residue_field_le P z _) hd
      _ ≤ g.β * (sc.T ^ 190)⁻¹ := by linarith

end com_125
