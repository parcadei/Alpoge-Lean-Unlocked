module
public import P.GaloisFieldMeasureCondition_M09036
public import P.GaloisNumberFieldCondition_M71675
public import P.ProjectiveKobayashiChain_M22455
public import P.FiniteUnionLeSum_M19182
public import P.GaloisPrimeWeight_M29208
public import P.BasisCoordinatesMod_M45971
public import P.TendstoOfFlatValuationTransfer_M82165
public import P.ExistsProjectiveChainExponent_M22348
public import P.GaloisDisagreementEstimate_M10906
public import P.ProjectiveChainInductionEstimate_M35570
public import P.TowerExponentialBound_M50072
public import P.ValuationMatrixLeSqrt_M33990
public import P.NormFinsetSumLe_M33164
public import P.CoordinateMeasureEquivariant_M18102
public import P.NonnegOfInvariantApproximation_M68529
public import P.FamilyBoundComponent_M59124
public import P.UniformBasisCoordinates_M00621

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NumberField NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem filtration_polynomial_data (hH : galois_field_measure_condition L) (hR : galois_number_field_condition_4 L) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset),
    w.ball_scale_condition c sc g →
    ∀ (p₀ : PadicComplexValuation L), ((p₀.1.P : ℕ) ∈ com_125.exceptional_primes L) → ((p₀.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L), R ≤ sc.n + 1 →
    ∀ (C : ProjectiveKobayashiChain g sc.n R τ₀ τ₁ (((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T))),
    ∀ (N₀ u : ℕ), 1 ≤ N₀ → Nat.Coprime N₀ (p₀.1.P : ℕ) →
      sc.T ^ c * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) ≤ (u : ℝ) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((N₀ * u : ℕ) : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log ((N₀ * u : ℕ) : ℝ) ≤ sc.T →
    ∀ [NeZero (N₀ * u)] (J : w.scaled_measure_family sc (N₀ * u) fun τ' => (C.S R τ').concatenate_intervals) (X : characteristic_locus → mem_of_coordinate_extension w.D (N₀ * u)),
      siegel_uniformization_1 X →
      matrix_family_bilinear_form (w.coordinate_measure J X) (witt_lift_matrix_condition w.W fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (w.conjugate_integer_family 1 X o)) ≤ 1 / sc.T := by
  obtain ⟨isa_101, h_loc_18930⟩ := com_125.Field.IntegralBasisPrimeParameters.projective_chain_induction_estimate hR
  obtain ⟨cS, hS⟩ := tower_exponential_bound hH isa_101
  refine ⟨max cS 8, ?_⟩
  intro w sc g h_loc_2028 p₀ hp₀ h_loc_12004 R τ₀ τ₁ h_loc_5131 C N₀ u hN₀ hcop hu hM exh_100 _ J X hX
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have he : sc.e ≤ (sc.T ^ 8)⁻¹ :=
    h_loc_2028.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (le_max_right _ _)))
  have hq₀ : (1 : ℝ) ≤ ((p₀.1.P : ℕ) : ℝ) := by exact_mod_cast p₀.1.P.2.one_lt.le
  have ten_101 : (1 : ℝ) ≤ ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) :=
    Real.one_le_rpow hq₀ (by positivity)
  have h_le_7587 : (100 : ℝ) ≤ (u : ℝ) := by
    have h_loc_9582 : sc.T ≤ sc.T ^ max cS 8 := le_self_pow₀ pol_110 (by omega)
    nlinarith
  have h_le_7843 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
  have h_loc_23474 : (3 : ℝ) ≤ ((N₀ * u : ℕ) : ℝ) := by push_cast; nlinarith
  have h_le_2254 : 1 ≤ Real.log ((N₀ * u : ℕ) : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h_loc_23474
  have h_loc_20489 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = (Fintype.card w.D : ℝ) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L, ← NumberField.RingOfIntegers.rank L,
      Module.finrank_eq_card_basis (w.is_transcendence_basis_sum_elim 1)]
  have hd : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
    rw [h_loc_20489]
    exact le_trans (le_mul_of_one_le_right (by positivity) h_le_2254) exh_100
  have int_109 : Loc fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (w.conjugate_integer_family 1 X o) := by
    obtain ⟨I, hI⟩ := hX.1
    exact ⟨I, fun x y h => congrArg (fun t => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) t)) (hI h)⟩
  haveI : NeZero N₀ := ⟨by omega⟩
  have h_le_5243 : (Fintype.card w.D : ℝ) * Real.log (N₀ : ℝ) ≤ sc.T := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) ?_) (by positivity)) exh_100
    have : (1 : ℝ) ≤ (u : ℝ) := by linarith
    push_cast; nlinarith
  have hcard : Real.log (Fintype.card (mem_of_coordinate_extension w.D N₀)) ≤ sc.T := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    exact h_le_5243
  rcases Nat.eq_zero_or_pos R with hlo_118 | h_lt_205
  · subst hlo_118
    have hz : ∀ τ', (C.S 0 τ').concatenate_intervals = 0 := by
      intro τ'
      funext m μ
      simp [ValuativeRankOneBounds.concatenate_intervals, C.eq_zero_of_ne_nonzero]
    exact GaloisSubgroups_1.galois_observable_estimate w J hz hX _ int_109 hcard he hd
  · have h_loc_11394 : w.ball_scale_condition cS sc g := FlatUltrafilterModel.ball_scale_condition.mono w (le_max_left _ _) h_loc_2028
    have h_subset_95 : sc.T ^ cS * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) ≤ (u : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ pol_110 (le_max_left _ _)) (by positivity)) hu
    have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_2028.2.1.2.2.1
    have h_mem_2083 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
    have h_mem_1528 : 0 ≤ sc.Y := by linarith [(com_125.RationalUltrascale.rational_ultrascale_bounds sc).1]
    have submodule_integrality : sc.Y ^ sc.n * (g.β * sc.T) ^ (cS * (sc.n + 2)) ≤ ((N₀ * u : ℕ) : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_2083
        (Nat.mul_le_mul_right _ (le_max_left _ _))) (pow_nonneg h_mem_1528 _)) hM
    obtain ⟨sc', G, h_le_7775, G₀, e₀, ε₀, κ, ExtendedLieSubalgebraData, coordinate_relation_set, h_loc_8030, hq, first_period_eq, h_loc_23842, hA, hT', hN1, hN2, hβ, lie_bracket_eq_zero_of_ne, h_loc_8506, hκ,
      h_le_4378, h_arg_14434, hω, hn, hlo, hY, h_loc_10516, hee, h_le_5658, h_mem_1613, height_bound_scaled_monomial, hnorm, h_arg_7904, J', hJ'⟩ :=
      hS w sc g h_loc_11394 p₀ hp₀ h_loc_12004 R τ₀ τ₁ h_loc_5131 h_lt_205 C N₀ u hN₀ hcop h_subset_95 submodule_integrality exh_100
    have theta_pos_1 : ((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) ≤ ((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T) := by
      rw [hq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 1 / sc'.T ≤ 1 / sc.T := one_div_le_one_div_of_le adj_101 h_loc_10516
      linarith
    let C' : ProjectiveKobayashiChain g sc'.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T)) :=
      { S := C.S
        l := C.l
        Lw := C.Lw
        residue_field_map_factorization_1 := C.residue_field_map_factorization_1
        valuation_eval_le_one := by rw [hn]; exact C.valuation_eval_le_one
        eq_zero_of_ne_nonzero := C.eq_zero_of_ne_nonzero
        weight_sequence_bounds := by rw [h_le_7775]; exact fun r hr => (C.weight_sequence_bounds r hr).trans theta_pos_1
        siegel_generator_step_pow := by rw [h_le_7775]; exact C.siegel_generator_step_pow
        integer_data_eq_1 := by rw [h_le_7775]; exact C.integer_data_eq_1 }
    have h_loc_15885 : Nat.Coprime N₀ (G.q₀ : ℕ) := by rw [hq]; exact hcop
    have h_loc_20074 : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_lt_1269 : (0 : ℝ) < ((N₀ * u : ℕ) : ℝ) := by linarith
    have h_loc_1096 : (Fintype.card w.D : ℝ) * Real.log (G.M 0 : ℝ) ≤ sc.T :=
      le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log h_loc_20074 (by exact_mod_cast first_period_eq)) (by positivity)) exh_100
    have h_loc_15676 := G.reconstruct_basis_coordinates_mod (Nat.zero_le G.n)
    have h_loc_24386 : siegel_uniformization_1 fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M 0) (G.exi_138 0 o) := G.uniform_basis_coordinates (Nat.zero_le G.n)
    have h_diff : Loc fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (G.exi_138 0 o) := by
      obtain ⟨I, hI⟩ := h_loc_24386.1
      refine ⟨I, fun x y h => ?_⟩
      have e := congrArg (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1)) (hI h)
      have hx := congrFun h_loc_15676 x
      have hy := congrFun h_loc_15676 y
      beta_reduce at hx hy e
      rw [hx, hy] at e
      show basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (G.exi_138 0 x) = basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (G.exi_138 0 y)
      rw [e]
    have h_loc_24036 : H (fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (G.exi_138 0 o)) ≤ sc.T := (com_125.entropy_le_log_card_of_loc h_diff).trans hcard
    have h_lt_1150 : ∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
        -κ ≤ matrix_family_bilinear_form (witt_lift_matrix_condition w.W fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (G.exi_138 0 o))
          ((coordinate_relation_set (G.n - k) k τ').Y fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M k) (G.exi_138 k o)) :=
      fun k _ hk τ' => h_arg_7904 _ _ h_diff h_loc_24036 _ _ _ _ (G.uniform_basis_coordinates hk.le)
    have h_loc_14065 := h_loc_18930 w sc sc' g p₀ τ₀ τ₁ G C' G₀ e₀ ε₀ h_loc_8030 hT' hN1 hN2 hβ lie_bracket_eq_zero_of_ne (h_le_7775 ▸ h_lt_205) h_loc_1096 ExtendedLieSubalgebraData coordinate_relation_set hnorm
      N₀ h_loc_15885 h_le_5243 hA κ h_loc_8506 hκ h_lt_1150
    have h_le_6719 : 0 ≤ sc'.τ := sc'.tau_pos.le
    have h_le_1486 : 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * ((N₀ * u : ℕ) : ℝ) :=
      height_bound_scaled_monomial.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast first_period_eq) h_le_6719)
    choose J₁ hJ₁ using fun τ' => FlatUltrafilterModel.InvariantPairApproximation.small_range_specialization w (J τ') hω hn hlo hY h_loc_10516 hee h_le_5658 h_mem_1613 h_le_1486
    obtain ⟨X', hX', hpr⟩ := coordinate_lift_disagreement (w.is_transcendence_basis_sum_elim 1) first_period_eq X hX
    have hρ : thi_100 (fun o => w.conjugate_integer_family 1 X o ≠ w.conjugate_integer_family 1 X' o) ≤ sc'.τ / 4 :=
      hpr.trans ((div_le_iff₀ h_lt_1269).2 h_loc_23842)
    have hc : w.extension_set_of_finset ≤ sc'.T := by
      have hlo_156 := h_loc_2028.2.2.2
      rcases le_or_gt w.extension_set_of_finset 1 with h | h
      · linarith
      · have : w.extension_set_of_finset ≤ w.extension_set_of_finset ^ 10 := le_self_pow₀ h.le (by norm_num)
        linarith
    have trace_bound_of_entry_bounds := galois_coordinate_comparison_1 w J₁ J' hc first_period_eq hX hX' hρ le_rfl (fun t => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ t)
      (hcard.trans h_loc_10516)
    have homogeneous_component_mem_move := GaloisExtensions_1.galois_pairing_estimate w J' hX' h_loc_24386 (fun x => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) x))
    have hF0 : witt_lift_matrix_condition w.W ((fun x => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) x)) ∘ fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M 0) (G.exi_138 0 o)) =
        witt_lift_matrix_condition w.W fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (G.exi_138 0 o) := by
      congr 1
      funext o
      have hx := congrFun h_loc_15676 o
      beta_reduce at hx
      show basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M 0) (G.exi_138 0 o))) = _
      rw [hx]
    have h_loc_10918 : w.coordinate_measure J' (fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M 0) (G.exi_138 0 o)) =
        prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => (coordinate_relation_set G.n 0 τ').Y fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M 0) (G.exi_138 0 o) := by
      unfold FlatUltrafilterModel.coordinate_measure
      simp only [hJ']
    have hm1 : w.coordinate_measure J₁ X = w.coordinate_measure J X := by
      unfold FlatUltrafilterModel.coordinate_measure
      simp only [hJ₁]
    have h1 : matrix_family_bilinear_form (w.coordinate_measure J' X') (witt_lift_matrix_condition w.W ((fun t => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ t) ∘ w.conjugate_integer_family 1 X')) ≤ 1 / (2 * sc.T) := by
      have e1 : matrix_family_bilinear_form (w.coordinate_measure J' X') (witt_lift_matrix_condition w.W ((fun t => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ t) ∘ w.conjugate_integer_family 1 X')) =
          matrix_family_bilinear_form (w.coordinate_measure J' X') (witt_lift_matrix_condition w.W ((fun x => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) x)) ∘ X')) := rfl
      rw [e1, homogeneous_component_mem_move, hF0, h_loc_10918, matrix_family_pairing_comm]
      exact h_loc_14065
    have exists_normalized_moment_derivative : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by
      rw [← h_loc_20489]
      exact_mod_cast Fintype.card_pos (α := L ≃ₐ[ℚ] L)
    have h2 : 40 * (Fintype.card w.D : ℝ) * sc'.e * √sc'.T ≤ 1 / (4 * sc.T) := by
      have hx : 0 ≤ sc'.e * √sc'.T := mul_nonneg sc'.ramification_index_pos.le (Real.sqrt_nonneg _)
      have hlo_139 : 40 * (Fintype.card w.D : ℝ) ≤ 100 * (Fintype.card w.D : ℝ) ^ 2 := by nlinarith only [exists_normalized_moment_derivative]
      calc 40 * (Fintype.card w.D : ℝ) * sc'.e * √sc'.T = (40 * (Fintype.card w.D : ℝ)) * (sc'.e * √sc'.T) := by
            ring
        _ ≤ (100 * (Fintype.card w.D : ℝ) ^ 2) * (sc'.e * √sc'.T) := mul_le_mul_of_nonneg_right hlo_139 hx
        _ = 100 * (Fintype.card w.D : ℝ) ^ 2 * sc'.e * √sc'.T := by ring
        _ ≤ 1 / (4 * sc.T) := h_le_4378
    have h_loc_6344 : 100 * sc.e * sc.T ≤ 1 := by
      have h_loc_9582 : sc.e * sc.T ^ 8 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 8)
        rwa [inv_mul_cancel₀ (by positivity)] at this
      have h7 : (100 : ℝ) ≤ sc.T ^ 7 := h_loc_22210.trans (le_self_pow₀ pol_110 (by norm_num))
      have := mul_le_mul_of_nonneg_left h7 (mul_nonneg sc.ramification_index_pos.le adj_101.le)
      linarith only [h_loc_9582, this]
    have h_loc_9387 : 100 * sc'.e * sc'.T ≤ 1 := by
      have h_loc_23033 : (100 : ℝ) ≤ sc'.T := sc'.hundred_le_thirtieth_power
      have h2' : sc'.e * sc'.T ^ 2 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right lie_bracket_eq_zero_of_ne (by positivity : (0 : ℝ) ≤ sc'.T ^ 2)
        rwa [inv_mul_cancel₀ (by positivity)] at this
      have := mul_le_mul_of_nonneg_left h_loc_23033 (mul_nonneg sc'.ramification_index_pos.le (by linarith : (0 : ℝ) ≤ sc'.T))
      linarith only [h2', this]
    have hn1 := GaloisExtensions_1.coordinate_measure_test_bound w J hX
    have hn2 := GaloisExtensions_1.galois_scale_comparison w J J' hX hX' hn h_loc_6344 h_loc_9387
    have hsq : √sc.T ≤ sc.T :=
      (Real.sqrt_le_sqrt (by nlinarith only [pol_110] : sc.T ≤ sc.T ^ 2)).trans_eq (Real.sqrt_sq adj_101.le)
    have h_le_2848 : isi_100 (w.coordinate_measure J₁ X) + isi_100 (w.coordinate_measure J' X') ≤ 5 * sc.T ^ 2 := by
      rw [hm1]
      have a1 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (2 * √sc.T) ≤ sc.T * (2 * sc.T) :=
        mul_le_mul hd (by linarith) (by positivity) adj_101.le
      have a2 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (3 * √sc.T) ≤ sc.T * (3 * sc.T) :=
        mul_le_mul hd (by linarith) (by positivity) adj_101.le
      linarith only [hn1, hn2, a1, a2]
    have hf : com_125.exists_uniform_approximation_exponent (sc'.τ / 4) sc'.T ≤ 2 * (sc.T ^ 10)⁻¹ := by
      rw [hT']
      exact GaloisExtensions_1.approximation_error_le_inv_pow_1 h_loc_22210 (by positivity) (by linarith)
    have h3 : 2 * com_125.exists_uniform_approximation_exponent (sc'.τ / 4) sc'.T * (isi_100 (w.coordinate_measure J₁ X) + isi_100 (w.coordinate_measure J' X')) ≤ 1 / (4 * sc.T) := by
      have eq_zero_of_rat_mul_integral : 0 ≤ com_125.exists_uniform_approximation_exponent (sc'.τ / 4) sc'.T := Real.sqrt_nonneg _
      have hs0 : 0 ≤ isi_100 (w.coordinate_measure J₁ X) + isi_100 (w.coordinate_measure J' X') := add_nonneg (matrix_norm_nonneg _) (matrix_norm_nonneg _)
      have evr_100 : 2 * com_125.exists_uniform_approximation_exponent (sc'.τ / 4) sc'.T * (isi_100 (w.coordinate_measure J₁ X) + isi_100 (w.coordinate_measure J' X')) ≤
          2 * (2 * (sc.T ^ 10)⁻¹) * (5 * sc.T ^ 2) :=
        mul_le_mul (by linarith) h_le_2848 hs0 (by positivity)
      have h7 : (80 : ℝ) ≤ sc.T ^ 7 := by linarith [le_self_pow₀ pol_110 (by norm_num : 7 ≠ 0)]
      have blm_100 : 2 * (2 * (sc.T ^ 10)⁻¹) * (5 * sc.T ^ 2) ≤ 1 / (4 * sc.T) := by
        rw [show 2 * (2 * (sc.T ^ 10)⁻¹) * (5 * sc.T ^ 2) = 20 * sc.T ^ 2 / sc.T ^ 10 by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left h7 (pow_pos adj_101 3).le
        linarith only [this]
      exact evr_100.trans blm_100
    have hsum : 1 / (2 * sc.T) + 1 / (4 * sc.T) + 1 / (4 * sc.T) = 1 / sc.T := by field_simp; ring
    rw [← hm1]
    have h_loc_1143 : matrix_family_bilinear_form (w.coordinate_measure J₁ X) (witt_lift_matrix_condition w.W fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (w.conjugate_integer_family 1 X o)) ≤
        matrix_family_bilinear_form (w.coordinate_measure J' X') (witt_lift_matrix_condition w.W ((fun t => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ t) ∘ w.conjugate_integer_family 1 X')) +
          40 * (Fintype.card w.D : ℝ) * sc'.e * √sc'.T +
          2 * com_125.exists_uniform_approximation_exponent (sc'.τ / 4) sc'.T * (isi_100 (w.coordinate_measure J₁ X) + isi_100 (w.coordinate_measure J' X')) := trace_bound_of_entry_bounds
    linarith

end com_125.Field.Quantitative_1
