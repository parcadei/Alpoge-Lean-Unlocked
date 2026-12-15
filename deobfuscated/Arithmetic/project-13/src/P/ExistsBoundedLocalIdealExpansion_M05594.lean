import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.ResidueMeasureTheorem_M77512

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply incidence_update FilteredValuationUnit)

namespace prime_decomposition_condition
variable {A : MaskedCoefficientBounds} {n : ℕ} {L : ArithmeticScaleData A n}

private theorem two_le_rho (h : L.ScaleSeparationBounds) : 2 ≤ L.ρ := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.hundred_le_u_of_scale_separation.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h_loc_102 : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  exact_mod_cast h_loc_102.trans hρ

private theorem two_le_epsilon_div_ten (h : L.ScaleSeparationBounds) : 2 ≤ L.ε / 10 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.hundred_le_u_of_scale_separation.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h5 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  have h_loc_10886 : (20 : ℝ) ≤ (L.U : ℝ) ^ 25 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have key : 20 * (L.U : ℝ) ^ 5 ≤ L.S.lam := by
    calc 20 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 := by gcongr
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := hl
  rw [ArithmeticScaleData.ε, div_div, le_div_iff₀ (by positivity)]
  linarith

private theorem scale_error_le_epsilon_div_hundred (h : L.ScaleSeparationBounds) {G : ℝ} (hG : G ≤ n * L.S.κ * (L.U : ℝ) ^ 2) :
    2 * G / ((L.ρ - 1 : ℕ) : ℝ) ≤ L.ε / 100 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.hundred_le_u_of_scale_separation.1
  have hn : (n : ℝ) ≤ L.U / 10 := by
    have : ((10 * n : ℕ) : ℝ) ≤ L.U := by exact_mod_cast h.hundred_le_u_of_scale_separation.2.2
    push_cast at this
    linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := h.lam.2.2
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h_loc_9606 : (0 : ℝ) < L.S.lam := lt_of_lt_of_le (by positivity) hl
  have two := two_le_rho h
  have hc : ((L.ρ - 1 : ℕ) : ℝ) = (L.ρ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  have h_loc_102 : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have cpos : (0 : ℝ) < ((L.ρ - 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ L.ρ := by exact_mod_cast two
    rw [hc]; linarith
  have continuous_local_contribution : (L.U : ℝ) ^ 9 * L.S.lam / 2 ≤ ((L.ρ - 1 : ℕ) : ℝ) := by rw [hc]; linarith
  have h_loc_20248 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  rw [div_le_iff₀ cpos]
  calc 2 * G ≤ 2 * ((L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) * (L.U : ℝ) ^ 2) := by
        have := L.S.parameter_nonneg_4
        have : (n : ℝ) * L.S.κ ≤ (L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) :=
          mul_le_mul hn hκ this (by positivity)
        nlinarith [sq_nonneg (L.U : ℝ)]
    _ = 2 / 25 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 3 := by ring
    _ ≤ (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 4 / 200 := by
        have : 2 / 25 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 4 / 200 := by
          have : 0 ≤ (L.U : ℝ) ^ 3 := by positivity
          nlinarith
        nlinarith [sq_nonneg (L.S.lam : ℝ)]
    _ = L.ε / 100 * ((L.U : ℝ) ^ 9 * L.S.lam / 2) := by
        rw [ArithmeticScaleData.ε]; field_simp; ring
    _ ≤ L.ε / 100 * ((L.ρ - 1 : ℕ) : ℝ) := by
        have : 0 ≤ L.ε / 100 := by rw [ArithmeticScaleData.ε]; positivity
        gcongr
end prime_decomposition_condition

open prime_decomposition_condition in
theorem finite_arithmetic_bound_1 : disjoint_blocks_core_extension_condition := by
  intro h_loc_21951 h_loc_12706 h_arg_10365 h_le_3460 A n L h 𝒜 σ _ _ _ _ 𝒜' _ _ Z Z' φ w w' a y g k D e m hk exists_map_of_commuting_action hD
    rep pro_100 loc off gram_form_eq_sum card sum
  set c : ℝ≥0 := ((L.ρ - 1 : ℕ) : ℝ≥0) with h_arg_12545
  have two := two_le_rho h
  have cpos : 0 < c := by rw [h_arg_12545]; exact_mod_cast (by omega : 0 < L.ρ - 1)
  have f1 : A.type_a_weight_parity_condition (k⁻¹ • y) := exists_map_of_commuting_action.smul k⁻¹
  obtain ⟨y₃, f₃, h_arg_8350, D₃, d₃⟩ :=
    A.exists_scaled_filtration_approximation_1 (f1.prime_weight_bound_of_uniform_estimate c) (Mri_100.bounded_filtration_truncate (k⁻¹ • y) c) 1
  have scaled_pair_sum : weighted_atlas_transform.is_bounded_integral_filtration y₃ L.ρ := by
    have e1 : ⌈((1 : ℝ≥0) : ℝ) * (c : ℝ)⌉₊ + 1 = L.ρ := by
      rw [NNReal.coe_one, one_mul, h_arg_12545, NNReal.coe_natCast, Nat.ceil_natCast]
      omega
    rwa [e1] at h_arg_8350
  have hD1 : A.D (k⁻¹ • y) ≤ D := by
    have e1 := A.density_shift_smul k⁻¹ 0 y
    rw [Mri_100.scalar_action_zero] at e1
    rw [e1, NNReal.coe_inv]
    calc (k : ℝ)⁻¹ * A.D y ≤ (k : ℝ)⁻¹ * (k * D) := by gcongr
      _ = D := by field_simp
  refine ⟨g • y₃, ⟨f₃.aeval_preserves_congruence g, RealScaleEstimates.bounded_filtration_permute scaled_pair_sum g, ?_⟩, ?_⟩
  · change A.D (A.toNormalizedMeasureAction.aeval_preserves_congruence g y₃) ≤ D
    rw [A.degree_invariant_of_weight_parity g f₃]
    calc A.D y₃ ≤ (1 : ℝ≥0) * A.D ((k⁻¹ • y).prime_weight_bound_of_uniform_estimate c) := D₃
      _ ≤ A.D (k⁻¹ • y) := by rw [NNReal.coe_one, one_mul]; exact A.level_bound_antitone f1 c
      _ ≤ D := hD1
  refine (h_loc_21951 L.S).mono rep le_rfl fun P hP hR => ?_
  have hπ : 0 < L.π := h.analytic_component_size.1
  have hπ' : L.π ≤ 1 / 1000 := h.analytic_component_size.2.1
  have m1 := (h_le_3460 L.S P Z w (k • a) y (k * e) (90 * L.π) hP hR).smul k⁻¹
  rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at m1
  have prime_bound_of_valuation_reduction : ((k⁻¹ : ℝ≥0) : ℝ) * (k * e) = e := by
    rw [NNReal.coe_inv]; field_simp
  rw [prime_bound_of_valuation_reduction] at m1
  have add_le_mul_add_div : L.S.weighted_realization_estimate P Z w a y₃ (e + L.ε / 100 + 2) (90 * L.π) := by
    refine ⟨m1.1, fun E hE => ?_⟩
    have pl := h_arg_10365 L.S P w E hP m1.1 hE.1
    have exists_of_even_theta_bounds : 0 ≤ g_of_lefschetz_and_symmetric_operators L.S a 0 := Real.sqrt_nonneg _
    have h_le_2082 : g_of_lefschetz_and_symmetric_operators L.S a 0 ^ 2 ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by
      have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
      have local_test_mul_left : 0 ≤ (n : ℝ) * L.S.κ := mul_nonneg n.cast_nonneg L.S.parameter_nonneg_4
      calc g_of_lefschetz_and_symmetric_operators L.S a 0 ^ 2 ≤ (√(n * L.S.κ) * ∑ x, (a x : ℝ)) ^ 2 :=
            pow_le_pow_left₀ exists_of_even_theta_bounds (h_loc_12706 L.S a 0).2.1 2
        _ = n * L.S.κ * (∑ x, (a x : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt local_test_mul_left]
        _ ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by gcongr
    have h_le_4546 : dist ((L.S.field_range_le_of_ratios_generate w a P E).prime_weight_bound_of_uniform_estimate c) (L.S.field_range_le_of_ratios_generate w a P E) ≤ L.ε / 100 := by
      refine (pl.clip a c cpos).trans ?_
      have := scale_error_le_epsilon_div_hundred h h_le_2082
      rwa [h_arg_12545, NNReal.coe_natCast]
    have d1 : dist (A.map_105 P y₃) (A.map_105 P ((k⁻¹ • y).prime_weight_bound_of_uniform_estimate c)) ≤ 2 := by
      refine ((A.dist_map_to_residue_field_le P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      simpa only [one_smul] using d₃
    have d2 : dist (A.map_105 P ((k⁻¹ • y).prime_weight_bound_of_uniform_estimate c)) ((L.S.field_range_le_of_ratios_generate w a P E).prime_weight_bound_of_uniform_estimate c) ≤ e := by
      rw [A.map_prime_weight_bound]
      refine ((Mri_100.lipschitz_scaled_projection c).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact m1.2 E hE
    linarith [dist_triangle (A.map_105 P y₃) (A.map_105 P ((k⁻¹ • y).prime_weight_bound_of_uniform_estimate c)) (L.S.field_range_le_of_ratios_generate w a P E),
      dist_triangle (A.map_105 P ((k⁻¹ • y).prime_weight_bound_of_uniform_estimate c)) ((L.S.field_range_le_of_ratios_generate w a P E).prime_weight_bound_of_uniform_estimate c) (L.S.field_range_le_of_ratios_generate w a P E)]
  have mul_pow_add_sq_le := (h_le_3460 L.S P Z w a y₃ _ _ hP add_le_mul_add_div).mab_100 y₃ _ L.π (by rw [dist_self, zero_add])
    (by linarith)
  obtain ⟨E, hE⟩ := pro_100 P hP
  have polynomial_comparison := (h_le_3460 L.S P Z w a y₃ _ _ hP mul_pow_add_sq_le).reset Z' φ w' g L.π (100 * L.π) loc ⟨E, hE⟩ off
    gram_form_eq_sum (by linarith)
  have h_le_4703 : 0 ≤ L.S.exists_uniform_approximation_exponent (L.π + L.π + 100 * L.π) := by
    unfold SubobjectIntervalQuotient.exists_uniform_approximation_exponent; positivity
  have h_loc_24585 := h.analytic_component_size.2.2.2.2.2 (L.π + L.π + 100 * L.π) (by linarith) (by linarith)
  have h_loc_17128 : (Fintype.card 𝒜' : ℝ) ≤ L.N := by exact_mod_cast card
  have step : (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * L.S.exists_uniform_approximation_exponent (L.π + L.π + 100 * L.π) ≤
      L.U * L.N * L.S.exists_uniform_approximation_exponent (L.π + L.π + 100 * L.π) := by
    have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
    gcongr
  have e2 := two_le_epsilon_div_ten h
  refine (h_le_3460 L.S P Z' w' a (g • y₃) _ _ hP polynomial_comparison).mab_100 (g • y₃) (e + L.ε / 2) _
    (by rw [dist_self, zero_add]; linarith) le_rfl

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

namespace prime_degree_condition_3

variable {A : MaskedCoefficientBounds} {n : ℕ}

theorem epsilon_nonneg_1 (L : ArithmeticScaleData A n) : 0 ≤ L.ε := by
  unfold ArithmeticScaleData.ε
  positivity

theorem height_nonneg_of_separation {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) : 0 ≤ L.h := by
  have blo_104 : 0 ≤ L.J := by
    have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg L.U).trans hL.size.2.2.2
    have hH : (0 : ℝ) ≤ L.H := zero_le_one.trans hL.size.2.2.1
    exact (mul_nonneg (by positivity) (add_nonneg hH hx)).trans hL.size.1
  unfold ArithmeticScaleData.h
  positivity

theorem first_scale_nonneg {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.prime_density_constant.2.2.1

theorem periodic_submodule_mono (S : SubobjectIntervalQuotient A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → augmented_index_sum} {w : σ → 𝒜 → A.Pol_101} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.PeriodicSubmodule Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.PeriodicSubmodule Z w a y e' p' m' := by
  unfold SubobjectIntervalQuotient.PeriodicSubmodule SubobjectIntervalQuotient.hol_101 SubobjectIntervalQuotient.weighted_realization_estimate at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.one_le_dim)),
    fun P hP h_loc_24806 => ⟨(hq P hP h_loc_24806).1, fun E hE => ((hq P hP h_loc_24806).2 E ?_).trans he⟩⟩
  unfold modular_observable_condition at *
  exact ⟨hE.1, hE.2.trans hp⟩

theorem mono {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.Pol_101} {a : σ × Fin n → ℝ≥0} {D D' : ℝ} {c c' : ℕ}
    (h : L.Lift z w a D c) (hD : D + c * L.h ≤ D' + c' * L.h) (hc : c ≤ c') :
    L.Lift z w a D' c' := by
  intro Z int_109
  obtain ⟨y, ⟨exists_map_of_commuting_action, h_loc_19286, exists_gl_of_dyadic_inverse⟩, hr⟩ := h Z int_109
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨y, ⟨exists_map_of_commuting_action, h_loc_19286, exists_gl_of_dyadic_inverse.trans hD⟩, periodic_submodule_mono _ hr (mul_le_mul_of_nonneg_right hc' (epsilon_nonneg_1 L))
    le_rfl (mul_le_mul_of_nonneg_right hc' (first_scale_nonneg hL))⟩

theorem exists_bounded_local_ideal_expansion (hp : number_field_prime_condition_7) (L : ArithmeticScaleData A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.Pol_101) (hw : ∀ P, projective_direction_relation P w) :
    L.Lift z w 0 0 0 := by
  classical
  intro Z _
  refine ⟨0, ⟨MaskedCoefficientBounds.type_a_weight_parity_condition.exists_bounded_local_ideal_expansion, weighted_atlas_transform.is_bounded_integral_filtration.mono PrimeLocalAnalysis.AverageEstimates.bounded_integral_filtration_zero (Nat.zero_le _),
    by simp [A.degree_zero_1]⟩, ?_⟩
  unfold SubobjectIntervalQuotient.PeriodicSubmodule SubobjectIntervalQuotient.hol_101 SubobjectIntervalQuotient.weighted_realization_estimate
  refine ⟨∅, by simp, fun P hP _ => ⟨hw P, fun E hE => ?_⟩⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings := ((hp L.S P w E hP (hw P) hE.1).metric 0 0).2.1
  have h0 : g_of_lefschetz_and_symmetric_operators L.S (0 : σ × Fin n → ℝ≥0) 0 = 0 := by simp [g_of_lefschetz_and_symmetric_operators, map_111]
  rw [h0, gauge_eq_zero_iff] at exists_ad_nilpotent_eigenvector_of_row_pairings
  have h_loc_10644 : A.map_105 P 0 = 0 := gauge_eq_zero_iff.1 (by rw [MaskedCoefficientBounds.integrality_test_map_residue]; exact gauge_eq_zero_iff.2 rfl)
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings, h_loc_10644, dist_self]
  simp

theorem exists_complementary_rank_minor (hp : number_field_prime_condition_7) {L : ArithmeticScaleData A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.Pol_101} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {τ : Type} [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ha : ∀ q, q.1 ∉ Set.range f → a q = 0) :
    L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c := by
  classical
  intro Z int_109
  obtain ⟨y, hy, hr⟩ := h Z int_109
  refine ⟨y, hy, ?_⟩
  unfold SubobjectIntervalQuotient.PeriodicSubmodule SubobjectIntervalQuotient.hol_101 SubobjectIntervalQuotient.weighted_realization_estimate at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP h_loc_24806 => ⟨(hq P hP h_loc_24806).1.comp f hf, fun E hE => ?_⟩⟩
  rw [← ((hp L.S P w E hP (hq P hP h_loc_24806).1 hE.1).sub f a _ hf (fun _ _ => rfl) ha).2]
  exact (hq P hP h_loc_24806).2 E hE

theorem lift_change_index (hm : prime_arithmetic_condition_3) {L : ArithmeticScaleData A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.Pol_101} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜')
    (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.Pol_101) (hf : Function.Injective f) (hz : z' ∘ f = z)
    (hw : ∀ α v, gram_form_eq_quadratic_of_sum w' α v = gram_form_eq_quadratic_of_sum w α (v ∘ f)) : L.Lift z' w' a D c := by
  classical
  intro Z' hZ'
  have int_109 : CharZeroCoordinateData (Z' ∘ f) z 0 := by
    have := w_arith.E.residue_measure_theorem.1 Z' z' 0 hZ' ⟨f, hf⟩
    rwa [show ((⟨f, hf⟩ : 𝒜 ↪ 𝒜') : 𝒜 → 𝒜') = f from rfl, hz] at this
  obtain ⟨y, hy, hr⟩ := h _ int_109
  refine ⟨y, hy, ?_⟩
  unfold SubobjectIntervalQuotient.PeriodicSubmodule SubobjectIntervalQuotient.hol_101 at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP h_loc_24806 => ?_⟩
  have off : uniform_polynomial_criterion (permute_configuration 1 (Z' ∘ f)) (cont_diff_at_complex_linear_apply (fun v => v ∘ f) Z') 0 := by
    change PrimeLocalAnalysis.thi_100 (fun ω => ∃ α, Z' (f α) ω ≠ Z' (f α) ω) ≤ 0
    simp [PrimeLocalAnalysis.thi_100]
  have gram_form_eq_sum : weight_map_compatible (fun v : 𝒜' → ℤ => v ∘ f) w w' :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf.extend_apply u 0 α⟩⟩, hw⟩
  simpa using (hm L.S P _ w a y _ _ hP (hq P hP h_loc_24806)).carry Z' _ w' 1 0 (fun α => int_109.1 α) off gram_form_eq_sum

theorem lift_single_coordinate (hf : prime_decomposition_condition) (hb : number_field_prime_condition_13) {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) (z : ℝ)
    (hz : L.x ≤ z) (hB : L.Base z) (j : Fin n) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) 0 1 := by
  intro Z int_109
  obtain ⟨y, R, ⟨exists_map_of_commuting_action, -, hy⟩, hr⟩ := hB j Z int_109
  have hπ : 0 < L.π := hL.analytic_component_size.1
  have extended_function_family : L.S.Inv_100 Z L.π := by
    have h2 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by
      have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.hundred_le_u_of_scale_separation.1
      have h3 : (1 : ℝ) ≤ L.N := by exact_mod_cast hL.analytic_component_size.2.2.2.2.1
      have h4 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith
    have hle : 2 * (Fintype.card Unit : ℝ) * Real.exp (n * L.S.residue_polynomial_1 - L.x) ≤ L.π := by
      rw [Fintype.card_unit, Nat.cast_one, mul_one]
      exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.analytic_component_size.2.2.1
    intro P hP
    obtain ⟨E, hE⟩ := (hb Z (fun _ => z) L.x int_109).1 L.S (fun _ => hz) P hP
    unfold modular_observable_condition at *
    exact ⟨E, hE.1, hE.2.trans hle⟩
  have hrep : L.S.PeriodicSubmodule Z (fun _ _ : Unit => 1) ((1 : ℝ≥0) • Pi.single ((), j) 1) y
      ((1 : ℝ≥0) * (L.ε / 2)) (90 * L.π) (L.μ₁ / 2) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact periodic_submodule_mono _ hr le_rfl (by linarith) le_rfl
  have hD : A.D y ≤ (1 : ℝ≥0) * (0 + ((1 : ℕ) : ℝ) * L.h) := by
    simp only [NNReal.coe_one, Nat.cast_one, one_mul, zero_add]
    linarith [height_nonneg_of_separation hL]
  have off : uniform_polynomial_criterion (permute_configuration 1 (cont_diff_at_complex_linear_apply id Z)) Z L.π := by
    change PrimeLocalAnalysis.thi_100 (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ L.π
    simpa [PrimeLocalAnalysis.thi_100] using hπ.le
  have hsum : ∑ q, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q : ℝ) ≤ L.U := by
    have h1 : ∑ q, (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q = 1 := by simp
    rw [← NNReal.coe_sum, h1, NNReal.coe_one]
    exact_mod_cast (by have := hL.hundred_le_u_of_scale_separation.1; omega : 1 ≤ L.U)
  obtain ⟨y', hy', hr'⟩ := hf L hL Z Z id _ _ _ y 1 1 _ _ _ one_pos exists_map_of_commuting_action hD hrep extended_function_family
    (fun α => int_109.1 α) off ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    (by simpa using hL.analytic_component_size.2.2.2.2.1) hsum
  refine ⟨y', hy', periodic_submodule_mono _ hr' ?_ le_rfl ?_⟩
  · simp only [Nat.cast_one, one_mul]
    linarith
  · simp only [Nat.cast_one, one_mul]
    linarith [first_scale_nonneg hL]

end prime_degree_condition_3

theorem finite_nonnegative_real_property : prime_degree_of_decomposition := by
  intro _ hp hm hb hf A n L hL
  exact ⟨fun z hz hB j => prime_degree_condition_3.lift_single_coordinate hf hb hL z hz hB j, fun z w =>
    ⟨prime_degree_condition_3.exists_bounded_local_ideal_expansion hp L z w, fun _ _ _ h =>
      ⟨fun _ _ hD hc => prime_degree_condition_3.mono hL h hD hc, fun f hf ha => prime_degree_condition_3.exists_complementary_rank_minor hp h f hf ha,
        fun f z' w' hf hz hw => prime_degree_condition_3.lift_change_index hm h f z' w' hf hz hw⟩⟩⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition

variable {n : ℕ} {σ : Type}

private theorem sum_fin_ite_succ_eq {M : Type} [AddCommMonoid M] {k : ℕ} (hk : k ≤ n) (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = k then f i else 0) = if 0 < k then f (k - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin n)
      (fun i _ hi => ite_eq_right fun e => hi (Fin.ext (by simp; omega))) (by simp),
      ite_eq_left (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

private theorem selector_sum_eq (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (f : ℕ → ℝ) :
    ∑ i : Fin n, (relation_of_nonmembership o (α, i) : ℝ) * f i = if 0 < o α then f (o α - 1) else 0 := by
  rw [← sum_fin_ite_succ_eq ho]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [relation_of_nonmembership]
  split_ifs <;> simp

private theorem threshold_coordinate_eq (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (l : ℕ) :
    norm_kronecker_eq_mul (fun j : Fin n => relation_of_nonmembership o (α, j)) l = if l < o α then 1 else 0 := by
  rw [norm_kronecker_eq_mul, Finset.sum_congr rfl (g := fun i : Fin n =>
      if (i : ℕ) + 1 = o α then (if l ≤ (i : ℕ) then (1 : ℝ≥0) else 0) else 0)
    fun i _ => by simp only [relation_of_nonmembership]; split_ifs <;> rfl,
    sum_fin_ite_succ_eq ho fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega

private theorem diagonal_integral_eq_mul (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (κ : ℝ) :
    number_field_zeta_condition.paired_integrals_eq_diagonal n κ (fun j : Fin n => relation_of_nonmembership o (α, j)) = o α * κ := by
  rw [number_field_zeta_condition.paired_integrals_eq_diagonal, Finset.sum_congr rfl fun i _ => mul_assoc _ _ _,
    selector_sum_eq o ho fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    ring
  · simp [Nat.eq_zero_of_not_pos h]

private theorem threshold_pairing_eq_sum_min [Fintype σ] [DecidableEq σ] {A : MaskedCoefficientBounds} (S : SubobjectIntervalQuotient A n) {o o' : σ → ℕ}
    (ho : ∀ α, o α ≤ n) (ho' : ∀ α, o' α ≤ n) :
    map_111 S (fun q => (relation_of_nonmembership o q : ℝ)) (fun q => (relation_of_nonmembership o' q : ℝ)) =
      (∑ α, min (o α) (o' α) : ℕ) * S.κ := by
  simp only [map_111, Fintype.sum_prod_type]
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  have inner : ∀ i : Fin n, ∑ β, ∑ j : Fin n,
      (relation_of_nonmembership o (α, i) : ℝ) * sum_100 σ n S.κ (α, i) (β, j) * relation_of_nonmembership o' (β, j) =
        (relation_of_nonmembership o (α, i) : ℝ) *
          if 0 < o' α then ((min (i : ℕ) (o' α - 1) : ℕ) + 1) * S.κ else 0 := by
    intro i
    rw [Finset.sum_eq_single α
      (fun β _ hβ => Finset.sum_eq_zero fun j _ => by simp [sum_100, Ne.symm hβ]) (by simp),
      ← selector_sum_eq o' (ho' α) fun j => ((min (i : ℕ) j : ℕ) + 1 : ℝ) * S.κ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [sum_100, ite_true]
    ring
  rw [Finset.sum_congr rfl fun i _ => inner i,
    selector_sum_eq o (ho α) fun i => if 0 < o' α then ((min i (o' α - 1) : ℕ) + 1 : ℝ) * S.κ else 0]
  split_ifs with h h'
  · rw [show min (o α) (o' α) = min (o α - 1) (o' α - 1) + 1 by omega]
    push_cast
    ring
  · simp [Nat.eq_zero_of_not_pos h']
  · simp [Nat.eq_zero_of_not_pos h]

theorem core_compatibility_hypothesis_holds : core_compatibility_hypothesis := by
  intro A n S σ _ _ o ho
  have com_109 := S.parameter_nonneg_4
  refine ⟨?_, ?_, fun α l => threshold_coordinate_eq o (ho α) l, fun o' ho' => threshold_pairing_eq_sum_min S ho ho', ?_⟩
  · simp only [g_of_lefschetz_and_symmetric_operators, Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [threshold_pairing_eq_sum_min S ho ho, Real.sq_sqrt (by positivity)]
    simp
  · rw [Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.sum_congr rfl fun i _ => (mul_one (relation_of_nonmembership o (α, i) : ℝ)).symm,
      selector_sum_eq o (ho α) fun _ => 1]
    split_ifs with h
    · exact_mod_cast h
    · positivity
  · intro B _ top bot hP
    have hb : ∀ β, o (bot β) ≤ n := fun β => ho _
    refine ⟨fun β l => ?_, ?_⟩
    · simp only [threshold_coordinate_eq o (ho _), hP.2 β]
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp
    · simp only [diagonal_integral_eq_mul o (ho _), total_order, Finset.card_filter]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hP.2 β]
      split_ifs with h
      · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]
        ring
      · simp [not_not.mp h]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end
