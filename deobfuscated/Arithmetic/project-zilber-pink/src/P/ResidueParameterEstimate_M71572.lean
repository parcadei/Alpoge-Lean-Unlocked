module

public import P.PeriodUniformization_M53389
public import P.IndependentResidueShift_M21077
public import P.HomogeneousSpanEqCoreRelation_M00286

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

theorem residue_parameter_estimate {g : FiniteSetWithZeroAndFinset} {n : ℕ} {σ : Type} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, nonnegative_function_family_bound n (a α))
    (h_mem_1067 : ∀ α, g.is_ball_bound (a α)) (harnack_imaginary_part : ∀ α m μ, a α m μ ≤ 1) {fin_100 h_le_7469 : ℝ} (h_measurable_7 : 0 ≤ fin_100)
    (h_le_1699 : 1 ≤ g.β) (hK : g.β * Real.exp (g.K * g.η) < h_le_7469) :
    (∀ α, nonnegative_function_family_bound n ((fin_100.toNNReal • a) α)) ∧ (∀ α m μ, ((fin_100.toNNReal • a) α m μ : ℝ) ≤ fin_100) ∧
      ∀ α m μ, (fin_100.toNNReal • a) α m μ ≠ 0 → 1 < μ ∧ μ < h_le_7469 := by
  have hc : ((fin_100.toNNReal : ℝ)) = fin_100 := Real.coe_toNNReal _ h_measurable_7
  refine ⟨fun α => ?_, fun α m μ => ?_, fun α m μ eva_108 => ?_⟩
  · obtain ⟨hmeas, ⟨B, hB⟩, hanti, house_zero_2⟩ := ha α
    refine ⟨fun m => ?_, ⟨fin_100.toNNReal * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · exact (hmeas m).const_mul _
    · exact mul_le_mul_of_nonneg_left (hB m μ) zero_le
    · exact mul_le_mul_of_nonneg_left (hanti m μ) zero_le
    · funext μ
      show fin_100.toNNReal * a α m μ = 0
      rw [house_zero_2 m hm]
      simp
  · show ((fin_100.toNNReal * a α m μ : ℝ≥0) : ℝ) ≤ fin_100
    have h1 : (a α m μ : ℝ) ≤ 1 := by exact_mod_cast harnack_imaginary_part α m μ
    rw [NNReal.coe_mul, hc]
    calc fin_100 * (a α m μ : ℝ) ≤ fin_100 * 1 := mul_le_mul_of_nonneg_left h1 h_measurable_7
      _ = fin_100 := mul_one fin_100
  · have hne' : a α m μ ≠ 0 := fun h => eva_108 (by
      show fin_100.toNNReal * a α m μ = 0
      rw [h, mul_zero])
    have hex : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i := by
      by_contra h
      push Not at h
      exact hne' ((h_mem_1067 α).2 m μ h)
    obtain ⟨i, hi, hμ⟩ := hex
    obtain ⟨hμ1, h_le_8774⟩ := hμ
    have hη := g.inv_sq_pos
    have hβ := g.beta_condition
    have mul_vec_mem_kernel : (0 : ℝ) ≤ (i : ℝ) * g.η := by positivity
    have h_le_5400 : 1 ≤ Real.exp ((i : ℝ) * g.η) := Real.one_le_exp mul_vec_mem_kernel
    have h_loc_21171 : ((i : ℝ) + 1) * g.η ≤ (g.K : ℝ) * g.η := by
      have : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_right this hη.le
    have h_le_5467 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((g.K : ℝ) * g.η) := Real.exp_le_exp.mpr h_loc_21171
    constructor
    · calc (1 : ℝ) ≤ g.β := h_le_1699
        _ ≤ g.β * Real.exp ((i : ℝ) * g.η) := le_mul_of_one_le_right hβ.le h_le_5400
        _ < μ := hμ1
    · calc μ ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) := h_le_8774
        _ ≤ g.β * Real.exp ((g.K : ℝ) * g.η) := mul_le_mul_of_nonneg_left h_le_5467 hβ.le
        _ < h_le_7469 := hK

theorem ordered_weight_scale_estimate {n : ℕ} {σ : Type} {i j : σ} {a : σ → ℕ → ℝ → ℝ≥0} {β T fin_100 lo hi pair_indexed_matrix : ℝ} {k : ℕ}
    (h_measurable_7 : 0 < fin_100) (h_arg_13229 : hi ≤ pair_indexed_matrix) (hk : 0 < k) (valuation_condition_of_analytic_hypotheses : 2 * hi / k ≤ β / T ^ 2)
    (hint : ∀ m μ, a j m μ ≤ a i m μ ∧ a i (m + 1) μ ≤ a j m μ)
    (weight_difference_bound : ∀ m μ, (a i m μ : ℝ) - a j m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ β / T ^ 2 ≤ fin_100 * ((a i m μ : ℝ) - a j m μ) ∧
      fin_100 * ((a i m μ : ℝ) - a j m μ) ≤ μ) :
    (∀ m μ, (fin_100.toNNReal • a) j m μ ≤ (fin_100.toNNReal • a) i m μ ∧
      (fin_100.toNNReal • a) i (m + 1) μ ≤ (fin_100.toNNReal • a) j m μ) ∧
    (∀ m μ, ((fin_100.toNNReal • a) i m μ : ℝ) - (fin_100.toNNReal • a) j m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ ((fin_100.toNNReal • a) i m μ : ℝ) - (fin_100.toNNReal • a) j m μ ∧
        ((fin_100.toNNReal • a) i m μ : ℝ) - (fin_100.toNNReal • a) j m μ ≤ μ) ∧
    (∀ m μ, ((fin_100.toNNReal • a) i m μ : ℝ) - (fin_100.toNNReal • a) j m μ ≠ 0 →
      μ ≤ pair_indexed_matrix ∧ 2 * μ / k ≤ ((fin_100.toNNReal • a) i m μ : ℝ) - (fin_100.toNNReal • a) j m μ ∧
        ((fin_100.toNNReal • a) i m μ : ℝ) - (fin_100.toNNReal • a) j m μ ≤ μ) := by
  have hc : ((fin_100.toNNReal : ℝ)) = fin_100 := Real.coe_toNNReal _ h_measurable_7.le
  have hdiff : ∀ m μ, ((fin_100.toNNReal • a) i m μ : ℝ) - (fin_100.toNNReal • a) j m μ =
      fin_100 * ((a i m μ : ℝ) - a j m μ) := by
    intro m μ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, hc]
    ring
  have h_lt_380 : (0 : ℝ) < k := by exact_mod_cast hk
  have hlo_102 : ∀ m μ, ((fin_100.toNNReal • a) i m μ : ℝ) - (fin_100.toNNReal • a) j m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ ((fin_100.toNNReal • a) i m μ : ℝ) - (fin_100.toNNReal • a) j m μ ∧
        ((fin_100.toNNReal • a) i m μ : ℝ) - (fin_100.toNNReal • a) j m μ ≤ μ := by
    intro m μ eva_108
    rw [hdiff] at eva_108 ⊢
    have hne' : (a i m μ : ℝ) - a j m μ ≠ 0 := fun h => eva_108 (by rw [h, mul_zero])
    obtain ⟨⟨hlo, hhi⟩, h1, h2⟩ := weight_difference_bound m μ hne'
    refine ⟨⟨hlo, hhi⟩, ?_, h2⟩
    calc 2 * μ / k ≤ 2 * hi / k := by gcongr
      _ ≤ β / T ^ 2 := valuation_condition_of_analytic_hypotheses
      _ ≤ _ := h1
  refine ⟨fun m μ => ⟨?_, ?_⟩, hlo_102, fun m μ eva_108 => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hint m μ).1 zero_le
  · exact mul_le_mul_of_nonneg_left (hint m μ).2 zero_le
  · obtain ⟨⟨-, hhi⟩, h1, h2⟩ := hlo_102 m μ eva_108
    exact ⟨hhi.trans h_arg_13229, h1, h2⟩

theorem coefficient_scale_bound (w : FlatUltrafilterModel) (sc : RationalUltrascale) {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, nonnegative_function_family_bound sc.n (a α)) {V : σ → characteristic_locus → ℤ} {x : w.A.M.F} (hx : w.galois_approximation_condition sc a V x) {fin_100 : ℝ}
    (h_measurable_7 : 0 ≤ fin_100) :
    (fin_100.toNNReal • x).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ w.WeightedFiberEstimate (fin_100.toNNReal • x) (fin_100 * sc.G) (fin_100 * sc.G) (fin_100 * sc.e) ∧
      sc.ω.hol_101 (1 / 10) fun P => ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), prime_power_residue_condition_1 sc.τ E V →
        dist (w.A.map_105 P (fin_100.toNNReal • x)) (w.homogeneous_mem_span_of_degree_gt P sc.n (fin_100.toNNReal • a) E) ≤ fin_100 * sc.e := by
  obtain ⟨h_loc_21451, ⟨y, hy, hdy⟩, h_loc_22551⟩ := hx
  have hc : ((fin_100.toNNReal : ℝ)) = fin_100 := Real.coe_toNNReal _ h_measurable_7
  refine ⟨?_, ⟨fin_100.toNNReal • y, ?_, ?_⟩, ?_⟩
  · rw [Mri_100.residue_weight_eq_succ, h_loc_21451, mul_zero]
  · have h := IsRat.smul w.exists_bihomogeneous_coordinates hy fin_100.toNNReal
    rwa [hc] at h
  · rw [MetricCone.dist_smul_smul, hc]
    exact mul_le_mul_of_nonneg_left hdy h_measurable_7
  · unfold indexed_polynomial_family_parameter_condition.hol_101 at h_loc_22551 ⊢
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) h_loc_22551
    intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 ?_⟩
    intro E hE
    have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP.1
    rw [FlatUltrafilterModel.weighted_span_nnreal_smul w P h7 ha fin_100.toNNReal hE.1, DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul, hc]
    exact mul_le_mul_of_nonneg_left (hQ E hE.1 hE.2) h_measurable_7

theorem separated_scale_weight_bound {c : ℕ} (hc : 2 ≤ c) {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (h_loc_2028 : FiniteMeasureScaleBounds c sc g) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) {N : ℕ} [NeZero N] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094]
    [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {X : characteristic_locus → ZMod N} {T₀ : characteristic_locus → h_arg_11094} {T₁ : characteristic_locus → h_arg_10458}
    (h_loc_732 : siegel_uniformization_1 fun ω => (X ω, T₀ ω, T₁ ω)) {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ β, NeZero (Alg_100 β)] {U : ∀ β, characteristic_locus → ZMod (Alg_100 β)}
    (hU₀ : ∀ a, observable_relation (U (.inl a)) T₀) (hU₁ : ∀ b, observable_relation (U (.inr b)) T₁)
    (hQb : ∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Alg_100 β ∧ (Alg_100 β : ℝ) ≤ Real.exp sc.T)
    (h_arg_529 : ∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 (fun ω β => E β ω) ∧
      ∀ β, thi_100 (fun ω => E β ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (U β)) ω) ≤ sc.τ / 4)
    (h_loc_8813 : (Alg_100 (.inr j) : ℝ) * sc.T ^ c ≤ N) :
    ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
      prime_power_residue_condition_1 (sc.τ / 4) E (fun α => α.elim (exists_uniform_adjoint_residual_bound X) fun β => exists_uniform_adjoint_residual_bound (U β)) := by
  intro P hP
  obtain ⟨E, h_loc_22855, h_loc_18923⟩ := h_arg_529 P hP
  have h_loc_7792 : siegel_uniformization_1 (exi_114 X (exi_114 T₀ T₁)) := h_loc_732
  have int_109 : Loc (exi_114 T₀ T₁) := (siegel_uniformization_1.snd h_loc_7792).1
  have hX : siegel_uniformization_1 X := siegel_uniformization_1.exists_level_three_translate h_loc_7792
  have hXZ : Indep X (exi_114 T₀ T₁) := siegel_uniformization_1.alg_100 h_loc_7792
  have hV : ∀ β, observable_relation (exists_uniform_adjoint_residual_bound (U β)) (exi_114 T₀ T₁) := by
    intro β ω ω' h
    obtain ⟨h0, h1⟩ : T₀ ω = T₀ ω' ∧ T₁ ω = T₁ ω' := Prod.ext_iff.mp h
    rcases β with a | b
    · show ((U (.inl a) ω).val : ℤ) = ((U (.inl a) ω').val : ℤ)
      rw [hU₀ a ω ω' h0]
    · show ((U (.inr b) ω).val : ℤ) = ((U (.inr b) ω').val : ℤ)
      rw [hU₁ b ω ω' h1]
  obtain ⟨⟨-, h_mem_1684⟩, -, -, h_loc_22088, -⟩ := h_loc_2028
  have hT := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hc1 : 1 ≤ c := by omega
  have hme_102 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ pol_110
  have h_le_2385 : sc.T ≤ sc.T ^ c := le_self_pow₀ pol_110 (by omega)
  have h_le_1699 : (1 : ℝ) ≤ g.β := by linarith
  have h_mem_2083 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_le_424 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_mem_2083 hc
  have h_le_5024 : 4 * g.β ≤ (g.β * sc.T) ^ c := by nlinarith
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
  have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
  have h_mem_1963 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_loc_19448 _
  have h_ne_zero_1186 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
  obtain ⟨hQ, -⟩ := hQb (.inr j)
  have h_ne_zero_368 : (0 : ℝ) ≤ (Alg_100 (.inr j) : ℝ) := by positivity
  have h_loc_7919 : (Alg_100 (.inr j) : ℝ) ≤ N := le_trans (le_mul_of_one_le_right h_ne_zero_368 hme_102) h_loc_8813
  have hPQ : ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ N := by
    calc ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ c := by gcongr
      _ ≤ Alg_100 (.inr j) := hQ
      _ ≤ N := h_loc_7919
  have hm : (P : ℕ) ^ sc.n ≤ N := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ N := by
      calc ((P : ℕ) : ℝ) ^ sc.n = ((P : ℕ) : ℝ) ^ sc.n * 1 := (mul_one _).symm
        _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := by gcongr; exact one_le_pow₀ h_mem_2083
        _ ≤ N := hPQ
    exact_mod_cast this
  obtain ⟨E', h_loc_19829, h_arg_2682, h_loc_10753⟩ := independent_residue_shift int_109 hm hX hXZ hV h_loc_22855
  refine ⟨E', h_loc_19829, ?_⟩
  rintro (_ | β)
  · refine h_loc_10753.trans ?_
    have h_le_1119 : (0 : ℝ) < N := by
      have : (0 : ℝ) < (N : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
      exact this
    have h_lt_1188 : (0 : ℝ) < g.β := g.beta_condition
    have h4 : 4 * g.β * ((P : ℕ) : ℝ) ^ sc.n ≤ N := by
      calc 4 * g.β * ((P : ℕ) : ℝ) ^ sc.n = ((P : ℕ) : ℝ) ^ sc.n * (4 * g.β) := by ring
        _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := by gcongr
        _ ≤ N := hPQ
    push_cast
    rw [div_le_iff₀ h_le_1119]
    have heq : g.β⁻¹ / 4 * (4 * g.β * ((P : ℕ) : ℝ) ^ sc.n) = ((P : ℕ) : ℝ) ^ sc.n := by
      field_simp
    calc ((P : ℕ) : ℝ) ^ sc.n = g.β⁻¹ / 4 * (4 * g.β * ((P : ℕ) : ℝ) ^ sc.n) := heq.symm
      _ ≤ sc.τ / 4 * N :=
        mul_le_mul (by linarith) h4 (mul_nonneg (by linarith) h_ne_zero_1186) (by linarith [sc.tau_pos])
  · exact (h_arg_2682 β).trans (h_loc_18923 β)

end com_125
