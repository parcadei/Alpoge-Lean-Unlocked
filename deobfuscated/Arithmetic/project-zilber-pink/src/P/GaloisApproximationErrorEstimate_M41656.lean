module
public import P.InvariantPairApproximation_M30483
public import P.GeneratedAlgebraOfIdealBounds_M44901
public import P.ResidueParameterEstimate_M71572
public import P.PeriodUniformization_M74610
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.BasisResidueIndependence_M70171

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace FlatUltrafilterModel

theorem galois_approximation_error_estimate (w : FlatUltrafilterModel L) (sc : RationalUltrascale) {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ∀ i, nonnegative_function_family_bound sc.n (a i)) {V : ν → characteristic_locus → 𝓞 L} {x : w.W.M.F}
    (hx : w.galois_approximation_condition sc a V x) {fin_100 : ℝ} (h_measurable_7 : 0 ≤ fin_100) :
    (fin_100.toNNReal • x).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ w.WeightedFiberEstimate (fin_100.toNNReal • x) (fin_100 * sc.G) (fin_100 * sc.G) (fin_100 * sc.e) ∧
      sc.ω.hol_101 (1 / 10) fun P =>
        ∀ E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), w.prime_power_approximation_1 P sc.n sc.τ E V →
          dist (w.dist_le_of_rare_residue_error P (fin_100.toNNReal • x))
            (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n ((fin_100.toNNReal • a) i) (E i)) ≤ fin_100 * sc.e := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨h_loc_21451, ⟨y, hy, hdy⟩, h_loc_22551⟩ := hx
  have hc : ((fin_100.toNNReal : ℝ)) = fin_100 := Real.coe_toNNReal _ h_measurable_7
  refine ⟨?_, ⟨fin_100.toNNReal • y, ?_, ?_⟩, ?_⟩
  · rw [Mri_100.residue_weight_eq_succ, h_loc_21451, mul_zero]
  · have h := hy.smul fin_100.toNNReal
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
    have hU : siegel_uniformization_1 fun o i => E i o := by convert hE.1
    have hm := com_125.FlatUltrafilterModel.weighted_span_nnreal_smul w.exists_derivation_over_algebraic_extension P h7 ha fin_100.toNNReal hU
    have key : dist (w.dist_le_of_rare_residue_error P (fin_100.toNNReal • x)) (com_125.FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt w.exists_derivation_over_algebraic_extension P sc.n (fin_100.toNNReal • a) E) ≤ fin_100 * sc.e := by
      rw [hm, FlatUltrafilterModel.residue_algebra_map_mul]
      refine (MetricCone.dist_smul_smul _ _ _).le.trans ?_
      rw [hc]
      exact mul_le_mul_of_nonneg_left (hQ E hE) h_measurable_7
    exact key

theorem ball_scale_family_comparison {w : FlatUltrafilterModel L} {c : ℕ} (hc : 2 ≤ c) {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (h_loc_2028 : w.ball_scale_condition c sc g)
    (hω : w.GeneratedFunctionAlgebra sc.ω) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
    {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
    {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (Alg_100 γ)] (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100) :
    ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
      w.prime_power_approximation_1 P sc.n (sc.τ / 4) E integer_index_set.V := by
  classical
  rcases integer_index_set with ⟨j, τS, hcard, a, hst, hon, hle, fin_100, h_loc_7228, h_loc_16947, hint, weight_difference_bound, h_arg_7644, X, T₀, T₁, hc₀, hc₁,
    h_loc_732, U, hlo_105, hU₀, hU₁, hQb, local_galois_condition, hN⟩
  have h_loc_8813 := hN.1
  intro P hP
  have h_loc_14536 : P ∈ w.GermExpressionBound := hω hP
  obtain ⟨E, h_loc_22855, h_loc_18923⟩ := local_galois_condition P hP
  have h_loc_7792 : siegel_uniformization_1 (exi_114 X (exi_114 T₀ T₁)) := h_loc_732
  have int_109 : Loc (exi_114 T₀ T₁) := (siegel_uniformization_1.snd h_loc_7792).1
  have hX : siegel_uniformization_1 X := siegel_uniformization_1.exists_level_three_translate h_loc_7792
  have hXZ : Indep X (exi_114 T₀ T₁) := siegel_uniformization_1.alg_100 h_loc_7792
  have hV : ∀ i : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L),
      observable_relation (fun o => w.pow_100 P sc.n (i.2 • w.conjugate_integer_family 1 (U i.1) o)) (exi_114 T₀ T₁) := by
    rintro ⟨γ, τ'⟩ o o' h
    obtain ⟨h0, h1⟩ : T₀ o = T₀ o' ∧ T₁ o = T₁ o' := Prod.ext_iff.mp h
    rcases γ with a | b
    · show w.pow_100 P sc.n (τ' • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (U (.inl a) o)) = w.pow_100 P sc.n (τ' • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (U (.inl a) o'))
      rw [hU₀ a o o' h0]
    · show w.pow_100 P sc.n (τ' • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (U (.inr b) o)) = w.pow_100 P sc.n (τ' • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (U (.inr b) o'))
      rw [hU₁ b o o' h1]
  have h_loc_18075 := h_loc_2028.1
  obtain ⟨⟨-, h_mem_1684⟩, -, -, h_loc_22088, -⟩ := h_loc_18075
  have hT := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hme_102 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ pol_110
  have h_le_2385 : sc.T ≤ sc.T ^ c := le_self_pow₀ pol_110 (by omega)
  have h_le_1699 : (1 : ℝ) ≤ g.β := by linarith
  have h_mem_2083 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_le_7391 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ h_mem_2083 (by omega)
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
  have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
  have h_mem_1963 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_loc_19448 _
  have h_loc_4999 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by
    have : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (P.2.one_lt).le
    exact one_le_pow₀ this
  obtain ⟨hQ, h_le_6758⟩ := hQb (.inr j)
  have h_ne_zero_368 : (0 : ℝ) ≤ (Alg_100 (.inr j) : ℝ) := by positivity
  have h_loc_7919 : (Alg_100 (.inr j) : ℝ) ≤ N := le_trans (le_mul_of_one_le_right h_ne_zero_368 hme_102) h_loc_8813
  have hPQ : ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ Alg_100 (.inr j) := by
    calc ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ c := by gcongr
      _ ≤ Alg_100 (.inr j) := hQ
  have h_loc_16438 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := by positivity
  have hm : (P : ℕ) ^ sc.n ≤ N := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ N := by
      calc ((P : ℕ) : ℝ) ^ sc.n = ((P : ℕ) : ℝ) ^ sc.n * 1 := (mul_one _).symm
        _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := by gcongr; exact one_le_pow₀ h_mem_2083
        _ ≤ Alg_100 (.inr j) := hPQ
        _ ≤ N := h_loc_7919
    exact_mod_cast this
  obtain ⟨E', h_loc_19829, h_arg_2682, h_loc_10753⟩ := basis_residue_independence int_109 hm (w.is_transcendence_basis_sum_elim 1)
    (fun τ' : L ≃ₐ[ℚ] L => (w.prime_power_reduction P h_loc_14536 sc.n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))
    (w.reduction_comp_galois h_loc_14536 sc.n) hX hXZ hV (by convert h_loc_22855)
  have hQe : Real.exp 1 ≤ (Alg_100 (.inr j) : ℝ) := by
    have h_loc_4200 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    calc Real.exp 1 ≤ 3 := h_loc_4200
      _ ≤ sc.T := by linarith
      _ ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) h_le_1699
      _ ≤ (g.β * sc.T) ^ c := h_le_7391
      _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := le_mul_of_one_le_left h_loc_16438 h_loc_4999
      _ ≤ Alg_100 (.inr j) := hPQ
  have h_loc_12726 : (1 : ℝ) ≤ Real.log (Alg_100 (.inr j)) := by
    rw [Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])]
    exact hQe
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by positivity
  have h_loc_24193 : (Fintype.card w.D : ℝ) ≤ sc.T := by
    calc (Fintype.card w.D : ℝ) = (Fintype.card w.D : ℝ) * 1 := (mul_one _).symm
      _ ≤ (Fintype.card w.D : ℝ) * Real.log (Alg_100 (.inr j)) := mul_le_mul_of_nonneg_left h_loc_12726 has_matrix_derivative_at_ratio
      _ ≤ sc.T := h_le_6758
  have h_le_1119 : (0 : ℝ) < N := by
    have : (0 : ℝ) < (N : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    exact this
  have h_lt_1188 : (0 : ℝ) < g.β := g.beta_condition
  have h_ne_zero_1186 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
  have h4 : 4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n) ≤ N := by
    have hk : 4 * g.β * sc.T ≤ (g.β * sc.T) ^ c * sc.T ^ c := by
      calc 4 * g.β * sc.T = (g.β * sc.T) * 4 := by ring
        _ ≤ (g.β * sc.T) ^ c * sc.T ^ c := mul_le_mul h_le_7391 (by linarith) (by norm_num) h_loc_16438
    calc 4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n)
        ≤ 4 * g.β * (sc.T * ((P : ℕ) : ℝ) ^ sc.n) := by gcongr
      _ = ((P : ℕ) : ℝ) ^ sc.n * (4 * g.β * sc.T) := by ring
      _ ≤ ((P : ℕ) : ℝ) ^ sc.n * ((g.β * sc.T) ^ c * sc.T ^ c) := by gcongr
      _ = (((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c) * sc.T ^ c := by ring
      _ ≤ (Alg_100 (.inr j) : ℝ) * sc.T ^ c := by gcongr
      _ ≤ N := h_loc_8813
  have hlo_101 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / N ≤ sc.τ / 4 := by
    push_cast
    rw [div_le_iff₀ h_le_1119]
    have heq : g.β⁻¹ / 4 * (4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n)) =
        (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n := by
      field_simp
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n
        = g.β⁻¹ / 4 * (4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n)) := heq.symm
      _ ≤ sc.τ / 4 * N :=
        mul_le_mul (by linarith) h4 (mul_nonneg (by positivity) (mul_nonneg has_matrix_derivative_at_ratio h_ne_zero_1186))
          (by linarith [sc.tau_pos])
  let idx : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ((σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ⊕ (L ≃ₐ[ℚ] L) :=
    fun i => i.1.elim (Sum.inr i.2) fun γ => Sum.inl (γ, i.2)
  have hidx : Function.Bijective idx := by
    refine ⟨?_, ?_⟩
    · let inv : ((σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ⊕ (L ≃ₐ[ℚ] L) → Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) :=
        fun k => k.elim (fun i => (some i.1, i.2)) fun τ => (none, τ)
      have hinv : Function.LeftInverse inv idx := by
        rintro ⟨_ | γ, τ⟩ <;> rfl
      exact hinv.injective
    · rintro (⟨γ, τ⟩ | τ)
      · exact ⟨(some γ, τ), rfl⟩
      · exact ⟨(none, τ), rfl⟩
  have hrd : ∀ z : 𝓞 L, w.pow_100 P sc.n z = w.prime_power_reduction P h_loc_14536 sc.n z := by
    intro z
    unfold FlatUltrafilterModel.pow_100
    rw [dif_pos h_loc_14536]
    rfl
  refine ⟨fun i => E' (idx i), ?_, ?_⟩
  · have := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_19829
      (Equiv.arrowCongr (Equiv.ofBijective idx hidx).symm (Equiv.refl _))
    convert this using 1
    all_goals first
      | (funext o; funext i; rfl)
      | rfl
      | exact Subsingleton.elim _ _
      | (funext o; rfl)
  · rintro (_ | γ) τ'
    · refine le_trans (Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono fun o ho => ⟨τ', ?_⟩) (h_loc_10753.trans hlo_101)
      intro hc'
      apply ho
      show E' (Sum.inr τ') o = w.pow_100 P sc.n (τ' • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X o))
      rw [hc', hrd]
      rfl
    · exact (h_arg_2682 (γ, τ')).trans (h_loc_18923 γ τ')

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
