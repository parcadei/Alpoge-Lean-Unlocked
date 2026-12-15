module
public import P.PrimeUltrascaleBounds_M93821
public import P.LowerScaleLeHeight_M20510
public import P.NonnegOfInvariantApproximation_M63565

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

namespace FiniteWeightEstimates

theorem nonnegative_family_bound_mono {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : nonnegative_function_family_bound m a) (hmn : m ≤ n) : nonnegative_function_family_bound n a :=
  ⟨h.1, h.2.1, h.2.2.1, fun j hj => h.2.2.2 j (hmn.trans hj)⟩

end FiniteWeightEstimates

theorem uniform_endpoint_growth_estimate (hS : galois_field_measure_condition) (c' : ℕ) (hc' : 1 ≤ c') :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∃ (sc₂ : RationalUltrascale) (Q₂ : σ → ℕ) (_ : ∀ α, NeZero (Q₂ α)) (_ : ∀ α, w.InvariantPairApproximation sc₂ (Q₂ α) (st α)),
      sc₂.ω = sc.ω ∧ sc₂.n = sc.n ∧ sc₂.lo = sc.lo ∧ sc₂.Y = sc.Y ∧ sc.T ≤ sc₂.T ∧ sc.e ≤ sc₂.e ∧
      sc₂.G = sc.G ∧ sc₂.τ = sc.τ ∧ FiniteMeasureScaleBounds c' sc₂ g ∧
      (∀ α, Real.exp (sc.T / 100) * sc.T ^ c ≤ Q₂ α) ∧ (∀ α, Real.log (Q₂ α) ≤ 2 * sc.T) ∧
      multiplicity_scale_condition e Q₂ (H * (g.β * sc.T) ^ c) 1 := by

  obtain ⟨ci, hci⟩ := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.UnipotentFactorBounds.exists_refined_ultrascale hS c' 2 hc' le_rfl
  refine ⟨ci, ?_⟩
  intro c hc w sc g hR hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_loc_4613
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have hβ : 1 ≤ g.β := (one_le_pow₀ pol_110).trans hR.2.2.2.1
  have h_mem_2083 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ pol_110
  have hG' : (g.β * sc.T) ^ ci ≤ sc.G := (pow_le_pow_right₀ h_mem_2083 hc).trans hG
  obtain ⟨sc', hω, hn, hlo, hY, h_loc_10516, -, hee, h_le_5658, hτ, h_loc_2635, -, -, h_cont_47⟩ := hci w sc g (FiniteMeasureScaleBounds.mono hc hR) hG'
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈Real.exp (3 * sc.T / 2)⌉₊ := ⟨_, rfl⟩
  have hK1 : Real.exp (3 * sc.T / 2) ≤ K := hK ▸ Nat.le_ceil _
  have hK2 : (K : ℝ) < Real.exp (3 * sc.T / 2) + 1 := hK ▸ Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h_loc_13761 : 0 < K := by exact_mod_cast (Real.exp_pos _).trans_le hK1
  have h_ne_zero_368 : ∀ α, 0 < Q α := fun α => Nat.pos_of_ne_zero (NeZero.ne (Q α))
  have h_lt_421 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast h_ne_zero_368 α
  have h_loc_3705 : ∀ α, (1 : ℝ) ≤ Q α := fun α => by exact_mod_cast h_ne_zero_368 α
  have h_mem_608 : ∀ α, (Q α : ℝ) ≤ Real.exp (sc.T / 100) := fun α => by
    rw [← Real.exp_log (h_lt_421 α)]
    exact Real.exp_le_exp.mpr (h_loc_4613.pointwise_pos α)
  have hme_102 : ∀ α, sc.T ^ c ≤ (Q α : ℝ) := fun α => by
    have h1 := h_loc_4613.hundred_le_Q α
    have h2 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    have h3 : 0 ≤ sc.T ^ c := pow_nonneg (by linarith) _
    nlinarith
  have h_le_3419 : ∀ α, Real.exp (3 * sc.T / 2) ≤ ((K * Q α : ℕ) : ℝ) := fun α => by
    push_cast
    calc Real.exp (3 * sc.T / 2) ≤ K := hK1
      _ = K * 1 := (mul_one _).symm
      _ ≤ K * Q α := mul_le_mul_of_nonneg_left (h_loc_3705 α) (Nat.cast_nonneg _)
  have h_loc_14674 : ∀ α, ((K * Q α : ℕ) : ℝ) ≤ Real.exp (2 * sc.T) := fun α => by
    push_cast
    have he1 : 1 ≤ Real.exp (3 * sc.T / 2) := Real.one_le_exp (by linarith)
    have intertwine_transformed_operator : 2 ≤ Real.exp (49 * sc.T / 100) := by
      have := Real.add_one_le_exp (49 * sc.T / 100)
      have := sc.hundred_le_thirtieth_power
      linarith
    calc (K : ℝ) * Q α ≤ (Real.exp (3 * sc.T / 2) + 1) * Real.exp (sc.T / 100) :=
          mul_le_mul hK2.le (h_mem_608 α) (h_lt_421 α).le (by positivity)
      _ ≤ (2 * Real.exp (3 * sc.T / 2)) * Real.exp (sc.T / 100) := by gcongr; linarith
      _ = 2 * Real.exp (3 * sc.T / 2 + sc.T / 100) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp (49 * sc.T / 100) * Real.exp (3 * sc.T / 2 + sc.T / 100) := by gcongr
      _ = Real.exp (2 * sc.T) := by rw [← Real.exp_add]; congr 1; ring
  have eva_108 : ∀ α, NeZero (K * Q α) := fun α => ⟨(Nat.mul_pos h_loc_13761 (h_ne_zero_368 α)).ne'⟩
  have hF : ∀ α, Nonempty (w.InvariantPairApproximation sc' (K * Q α) (st α)) := fun α =>
    h_cont_47 (st α) (K * Q α) (FiniteWeightEstimates.nonnegative_family_bound_mono (h_loc_4613.concatenate_intervals α) h_loc_4613.depth) (h_loc_4613.tiles α) (h_loc_4613.le_one α)
      (h_le_3419 α) (h_loc_14674 α)
  refine ⟨sc', fun α => K * Q α, eva_108, fun α => (hF α).some, hω, hn, hlo, hY, ?_, hee, h_le_5658, hτ, h_loc_2635,
    ?_, ?_, ?_⟩
  · rw [h_loc_10516]
    nlinarith
  · intro α
    show Real.exp (sc.T / 100) * sc.T ^ c ≤ ((K * Q α : ℕ) : ℝ)
    push_cast
    calc Real.exp (sc.T / 100) * sc.T ^ c ≤ Real.exp (3 * sc.T / 2) * Q α :=
          mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (hme_102 α) (pow_nonneg (by linarith) _)
            (Real.exp_pos _).le
      _ ≤ K * Q α := mul_le_mul_of_nonneg_right hK1 (h_lt_421 α).le
  · intro α
    show Real.log ((K * Q α : ℕ) : ℝ) ≤ 2 * sc.T
    have hp : (0 : ℝ) < ((K * Q α : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos h_loc_13761 (h_ne_zero_368 α)
    calc Real.log ((K * Q α : ℕ) : ℝ) ≤ Real.log (Real.exp (2 * sc.T)) := Real.log_le_log hp (h_loc_14674 α)
      _ = 2 * sc.T := Real.log_exp _
  · intro π
    have hg := h_loc_4613.mul_weight_bound π
    show H * (g.β * sc.T) ^ c * 1 * ((K * Q (e.lo π) : ℕ) : ℝ) ≤ ((K * Q (e.up π) : ℕ) : ℝ)
    push_cast
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    calc H * (g.β * sc.T) ^ c * 1 * (K * Q (e.lo π)) = K * (H * (g.β * sc.T) ^ c * 1 * Q (e.lo π)) := by ring
      _ ≤ K * Q (e.up π) := mul_le_mul_of_nonneg_left hg hK0

end ExtendedRiemannHypothesis_1.BlockNormalForm
