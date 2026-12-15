module
public import P.MapProductLeDegreeFiltration_M98476
public import P.GaloisFieldMeasureCondition_M09036
public import P.PlaceBoundOutsideSmallException_M44868
public import P.ExistsGaloisScaleThreshold_M26118
public import P.ScaledIntegerAvoidanceBound_M98990
public import P.GaloisScaleUniformEstimate_M15420
public import P.NonnegOfInvariantApproximation_M68529
public import P.ExpLePowMulExp_M69055
public import P.AggregateProfilesComparison_M85515
public import P.AuxiliaryScaleBounds_M69716
public import P.LogarithmicExpressionLe_M34820

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_family_size_estimate (hH : galois_field_measure_condition L) :
    ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), w.ball_scale_condition c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (h_arg_11094 h_arg_10458 : Type) [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
      (N : ℕ) [NeZero N] (Alg_100 : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (Alg_100 γ)] (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100)
      (F : Finset (𝓞 L)), F.card ≤ 2 → Nonempty (PairedUltrafilterData integer_index_set F) := by
  classical
  obtain ⟨c', h_le_2307, hL⟩ := exists_galois_scale_threshold_1 hH
  refine ⟨2000 * (c' + 100), ?_⟩
  intro w sc g h_loc_2028 σ₀ σ₁ _ _ _ _ h_arg_11094 h_arg_10458 _ _ _ _ N _ Alg_100 _ integer_index_set F hF
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hω : w.GeneratedFunctionAlgebra sc.ω := h_loc_2028.2.2.1.generated_algebra_of_ideal_bounds
  have extension_size_le : w.extension_set_of_finset ≤ sc.T := by
    rcases le_or_gt w.extension_set_of_finset 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num : (10 : ℕ) ≠ 0)).trans h_loc_2028.2.2.2
  obtain ⟨k, h_arg_1200⟩ : ∃ k : ℕ, k = ⌈sc.T ^ 60⌉₊ := ⟨_, rfl⟩
  have h_loc_1954 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ]; nlinarith only [pow_pos adj_101 60, hT]
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ pol_110
    rw [h_arg_1200]; linarith only [h1, h2, h3]
  obtain ⟨cN, h_inj_175, hcb⟩ := exists_injective_negative_avoiding k F hF
  have h_loc_15467 : w.ball_scale_condition c' sc g := FlatUltrafilterModel.ball_scale_condition.mono w (by omega) h_loc_2028
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_2028.1.2.2.2.1
  have h_mem_2083 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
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
  let h_loc_24914 : NumberFieldScaleData w sc g c' σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100 :=
    { integer_index_set with
      uniform_power_bounds := fun γ => ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_2083 (by omega))
          (by positivity)) (integer_index_set.uniform_power_bounds γ).1, (integer_index_set.uniform_power_bounds γ).2⟩
      index_bounds := ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by omega)) (Nat.cast_nonneg _))
          integer_index_set.index_bounds.1, integer_index_set.index_bounds.2⟩ }
  have outside_exceptional_primes := fun v : Fin k => hL w sc g h_loc_15467 hω extension_size_le σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100 h_loc_24914 k h_loc_1954 (cN v)
    (abs_le.mpr ⟨(hcb v).1, by linarith [(hcb v).2.1]⟩)
  choose z h_arg_11973 hzint h_loc_5154 h_arg_14016 using outside_exceptional_primes
  let D : weighted_atlas_transform.Data_1 w.W.M k :=
    { g := fun v => toF (weighted_incidence_operator ((cN v : ℤ) : 𝓞 L))
      det := fun v => by simp [weighted_incidence_operator, Matrix.det_fin_two]
      exists_uniform_weight_relation := fun v v' hvv' => by
        intro hc
        apply hvv'
        apply h_inj_175
        simp [weighted_incidence_operator] at hc
        first
          | exact_mod_cast hc
          | exact_mod_cast hc.symm
      z := z
      R := fun _ => integer_index_set.R₀
      int := hzint }
  have hg : ∀ v, D.g v = toF (weighted_incidence_operator ((cN v : ℤ) : 𝓞 L)) := fun v => rfl
  have hR : ∀ v, D.R v = integer_index_set.R₀ := fun v => rfl
  obtain ⟨hI, -⟩ := MeasureExtension.coordinate_injective h_le_2307 le_rfl h_loc_2028 integer_index_set h_arg_1200 cN h_inj_175
    (fun v => ⟨(hcb v).1, (hcb v).2.1⟩) D hg hR h_arg_11973 h_loc_5154 h_arg_14016
  obtain ⟨hnz, exists_bounded_lattice_generators_1, con_105, hfl, hsq, hlo_101⟩ := MeasureExtension.aggregate_profiles_comparison h_le_2307 le_rfl h_loc_2028 integer_index_set h_arg_1200 hI
  have hneg := MeasureExtension.polynomial_data_scale_bound h_le_2307 le_rfl h_loc_2028 integer_index_set h_arg_1200 hI
  have h_loc_21451 := MeasureExtension.polynomial_data_scale_estimate h_le_2307 le_rfl h_loc_2028 integer_index_set h_arg_1200 hI
  have hfp := MeasureExtension.weighted_transform_scale_bound h_le_2307 le_rfl h_loc_2028 integer_index_set h_arg_1200 hI
  have hfi := MeasureExtension.weighted_transform_scale_estimate h_le_2307 le_rfl h_loc_2028 integer_index_set h_arg_1200 hI
  have he0 := sc.ramification_index_pos
  have h_loc_13965 : (1 : ℝ) ≤ sc.T ^ 900 := one_le_pow₀ pol_110
  have h_le_7127 : sc.e ≤ (sc.T ^ 900)⁻¹ :=
    h_loc_2028.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega)))
  have he1 : sc.e ≤ 1 := h_le_7127.trans (inv_le_one_of_one_le₀ h_loc_13965)
  have h_loc_487 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le pol_110
    have h2 : 0 ≤ sc.e / sc.T := by positivity
    exact sc.tau_eq_1.trans ((pow_le_of_le_one h2 (h1.trans he1) (by norm_num)).trans h1)
  have h3 : 3 * (sc.τ / 4) ≤ (sc.T ^ 900)⁻¹ := by linarith [sc.tau_pos]
  have h_le_790 : (sc.T ^ 901)⁻¹ ≤ (sc.T ^ 900)⁻¹ / 3 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith)) (by positivity)
  exact ⟨{
    k := k
    hk := h_arg_1200
    cN := cN
    injectivity_proof_eq := h_inj_175
    place_bounds := fun v => ⟨(hcb v).1, (hcb v).2.1⟩
    placewise_bound := fun v => (hcb v).2.2
    D := D
    hg := hg
    hR := hR
    err := g.β ^ 2 * sc.T ^ 30
    error_bound_nonneg := by positivity
    valuation_derivation_change_le := le_rfl
    nonzero_proof_eq := hnz
    norm_eq_shifted_matrix_norm := exists_bounded_lattice_generators_1
    index_le_of_coeff_not_dvd := con_105
    card_transporter_mul_card_le := hfl
    square_proof_eq := hsq
    neg := hneg
    galois_compatibility_1 := by
      intro u hu h_loc_1774 t mem_base_of_mem_dvr_localizations ht Θ _ _ hΘ Z int_109 κ hκ A₀ h_inj_43 hA
      obtain ⟨y, hy1, hy2, h_loc_18248⟩ := scaled_integer_avoidance_bound hI h3 u hu h_loc_1774 mem_base_of_mem_dvr_localizations ht Z int_109 hΘ κ (hκ.trans h_le_790) A₀ h_inj_43
        (fun γ hγ o o' h => congrArg (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1)) (hA γ hγ o o' h))
      have hG : integer_index_set.map_111 t A₀ = galois_weight_sum sc.n integer_index_set.b integer_index_set.j integer_index_set.τ A₀ t := rfl
      exact ⟨y, hy1, hy2, by
        rw [hG, show ultrascale_ball_index sc g = ceil_sq_mul_sq (g.β * sc.T ^ 2) sc.T from rfl]; linarith [hlo_101]⟩
    galois_compatibility_4 := by
      intro t mem_base_of_mem_dvr_localizations ht Θ _ _ hΘ Z int_109 κ hκ A₀ h_inj_43 hA
      obtain ⟨y, hy1, hy2, h_loc_18248⟩ := galois_scale_uniform_estimate hI h3 mem_base_of_mem_dvr_localizations ht Z int_109 hΘ κ (hκ.trans h_le_790) A₀ h_inj_43
        (fun γ hγ o o' h => congrArg (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1)) (hA γ hγ o o' h))
      have hG : integer_index_set.map_111 t A₀ = galois_weight_sum sc.n integer_index_set.b integer_index_set.j integer_index_set.τ A₀ t := rfl
      exact ⟨y, hy1, hy2, by
        rw [hG, show ultrascale_ball_index sc g = ceil_sq_mul_sq (g.β * sc.T ^ 2) sc.T from rfl]; linarith [hlo_101]⟩
    fixed_point_eq := hfp
    fiber_eq_1 := hfi
    mean := h_loc_21451 }⟩

end com_125.Field.Quantitative_1
