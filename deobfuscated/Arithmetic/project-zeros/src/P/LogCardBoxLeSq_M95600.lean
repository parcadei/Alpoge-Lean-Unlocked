module

public import P.InjectiveFiberMapEstimate_M13121
public import P.SubstitutionOneInvariant_M57401
public import P.ExistsInverseErrorScale_M14576

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueSets

private theorem scaled_modulus_le_twice {σ Pl h_arg_11590 : Type} (e : endpoint_order_condition Pl h_arg_11590 σ) {a : ℕ} (ha : a ≤ 2) (Q : σ → ℕ) (α : σ) :
    e.skew_adjoint_of_hermitian_contraction a Q α ≤ 2 * Q α := by
  unfold endpoint_order_condition.skew_adjoint_of_hermitian_contraction
  rcases e.symm α with ⟨π, i⟩ | i
  · simp only
    split_ifs
    · exact Nat.mul_le_mul_right _ ha
    · exact (Nat.div_le_self _ _).trans (by omega)
  · simp only
    omega

private theorem log_card_box_le_sq {σ : Type} [Fintype σ] [DecidableEq σ] (M : σ → ℕ) [∀ α, NeZero (M α)] (C : ℝ)
    (hC : ∀ α, Real.log (M α) ≤ C) : Real.log (Fintype.card (Box M)) ≤ Fintype.card σ * C := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod]
  · calc ∑ α, Real.log (Fintype.card (ZMod (M α)) : ℕ) = ∑ α, Real.log (M α) := by simp [ZMod.card]
      _ ≤ ∑ _α : σ, C := Finset.sum_le_sum fun α _ => hC α
      _ = Fintype.card σ * C := by simp
  · intro α _
    simp [ZMod.card, NeZero.ne]

private theorem approximation_exponent_mono {x x' T : ℝ} (h0 : 0 ≤ x) (h : x ≤ x') (h' : x' ≤ 1 / 2) (hT : 0 ≤ T) :
    exists_uniform_approximation_exponent x T ≤ exists_uniform_approximation_exponent x' T := by
  unfold exists_uniform_approximation_exponent
  apply Real.sqrt_le_sqrt
  have hb := Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans h, by linarith⟩ h
  nlinarith


theorem endpoint_modulus_comparison_2 {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_arg_11590] {e : endpoint_order_condition Pl h_arg_11590 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (ha : e.AuxiliarySizeBounds a q) (h_loc_11852 : e.AuxiliarySizeBounds a Q) (polynomial_differentiation : a ≤ 2)
    (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (h_le_6175 : 1 ≤ Hn) (weight_difference_bound : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (blo_104 : 4 ≤ J)
    (h_loc_12039 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.InvariantPairApproximation sc (e.skew_adjoint_of_hermitian_contraction a Q α) (st' α)) (h_loc_19163 : ∀ π, w.InvariantPairApproximation sc (Q (e.lo π)) (st' (e.lo π))) (Z : Inv_100 w (Box q)) :
    Le (fun b c => single_variable_substitution e 1 (fun π => -box_place_difference e a b c π) b)
      (square_corner_bounds_map 1 e.transform_box (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100))
      (square_corner_bounds_map 1 e.transform_box (square_corner_bounds_map 1 (e.box_place_color a wi) (exi_108 (e.ex a wi) (e.extended_padic_condition ha wi) Z)))
      (prime_power_residue_family_condition.neg_mul_error_bound sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  have harnack_imaginary_part : 1 ≤ a := ha.1
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
  have h_le_188 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ pol_110 (by norm_num)
  refine ⟨fun d => ?_, fun A X h_le_5470 => ?_⟩
  · refine Function.bijective_iff_has_inverse.mpr
      ⟨fun b => single_variable_substitution e 1 (fun π => box_place_difference e a b d π) b, fun b => ?_, fun b => ?_⟩
    · simp only [substitution_one_invariant, FiniteResidues_2.substitution_add]
      convert FiniteResidues_2.substitution_zero e b using 2
      funext π
      simp
    · simp only [substitution_one_invariant, FiniteResidues_2.substitution_add]
      convert FiniteResidues_2.substitution_zero e b using 2
      funext π
      simp
  ·
    have h_loc_11725 : ∀ π, sc.T ^ 10 ≤ (e.skew_adjoint_of_hermitian_contraction a Q (e.lo π) : ℝ) := by
      intro π
      have hq : e.skew_adjoint_of_hermitian_contraction a Q (e.lo π) = Q (e.lo π) / a := by simp [endpoint_order_condition.skew_adjoint_of_hermitian_contraction, FiniteResidues_2.symm_lo_apply]
      have haq : a ≤ q (e.lo π) := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (ha.2 π)
      have ha0 : (0 : ℝ) < a := by exact_mod_cast harnack_imaginary_part
      rw [hq, Nat.cast_div (h_loc_11852.2 π) ha0.ne', le_div_iff₀ ha0]
      have h1 := hQ (e.lo π)
      have h2 : (a : ℝ) ≤ q (e.lo π) := by exact_mod_cast haq
      nlinarith
    have h_le_5598 : ∀ π, 4 ≤ e.skew_adjoint_of_hermitian_contraction a Q (e.lo π) := by
      intro π
      have : (4 : ℝ) ≤ e.skew_adjoint_of_hermitian_contraction a Q (e.lo π) := by linarith [h_loc_11725 π]
      exact_mod_cast this
    have he0 : 0 ≤ sc.e := sc.ramification_index_pos.le
    have h_le_4907 : 0 ≤ sc.τ := sc.tau_pos.le
    have hx' : 2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ ≤ 1 / 2 := by
      have hi : (sc.T ^ 10)⁻¹ ≤ 1 / 100 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h_loc_6344 : sc.e / sc.T ≤ 1 / 100 := by
        have h1 : sc.e ≤ 1 / sc.T := sc.linear_count_le_log_cube
        have h2 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_loc_22210
        exact (div_le_self he0 pol_110).trans (h1.trans h2)
      have hτ : sc.τ ≤ 1 / 100 :=
        sc.tau_eq_1.trans ((pow_le_of_le_one (by positivity) (h_loc_6344.trans (by norm_num)) (by norm_num)).trans h_loc_6344)
      linarith
    have hδ : ∀ π, 50 * sc.e + 20 * exists_uniform_approximation_exponent (2 * (1 / (e.skew_adjoint_of_hermitian_contraction a Q (e.lo π) : ℝ)) + 2 * sc.τ) sc.T ≤
        50 * sc.e + 20 * exists_uniform_approximation_exponent (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := by
      intro π
      have first_period_eq : (0 : ℝ) < sc.T ^ 10 := by positivity
      have hinv : 1 / (e.skew_adjoint_of_hermitian_contraction a Q (e.lo π) : ℝ) ≤ (sc.T ^ 10)⁻¹ := by
        rw [one_div]; exact inv_anti₀ first_period_eq (h_loc_11725 π)
      have := approximation_exponent_mono (x := 2 * (1 / (e.skew_adjoint_of_hermitian_contraction a Q (e.lo π) : ℝ)) + 2 * sc.τ) (by positivity)
        (by linarith) hx' adj_101.le (T := sc.T)
      linarith
    obtain ⟨y, hy0, h_arg_9691, h_loc_22349, h_loc_22616, -⟩ := exists_inverse_error_scale sc hT
    have h_loc_4598 : (Fintype.card σ : ℝ) ≤ y := hσ.trans h_loc_22616
    have h_loc_2990 : ∀ α, Real.log (2 * Q α : ℕ) ≤ 1 + y := by
      intro α
      have h_ne_zero_368 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      push_cast
      rw [Real.log_mul (by norm_num) h_ne_zero_368.ne']
      have exc_100 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith [h_loc_21966 α]
    have h_loc_1783 : ∀ α, q α ≤ Q α := by
      intro α
      have h1 := hQ α
      have h2 : (q α : ℝ) ≤ Q α := by nlinarith [(Nat.cast_nonneg (q α) : (0 : ℝ) ≤ q α)]
      exact_mod_cast h2
    have h_le_2254 : ∀ (P : σ → ℕ) [∀ α, NeZero (P α)], (∀ α, P α ≤ 2 * Q α) → ∀ α, Real.log (P α) ≤ 1 + y := by
      intro P _ hP α
      refine le_trans (Real.log_le_log ?_ ?_) (h_loc_2990 α)
      · exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      · exact_mod_cast hP α
    have hH : H (exi_114 (fun o => e.transform_box (A o)) (fun o => e.transform_box (X o))) ≤ sc.G := by
      have hloc : Loc (exi_114 (fun o => e.transform_box (A o)) (fun o => e.transform_box (X o))) :=
        ResidueSums.loc_map_two h_le_5470.1 h_le_5470.1 (fun c _ => (e.transform_box c.1, e.transform_box c.2))
      refine (entropy_le_log_card_of_loc hloc).trans ?_
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have h1 := log_card_box_le_sq (e.skew_adjoint_of_hermitian_contraction a Q) (1 + y) (h_le_2254 _ (fun α => scaled_modulus_le_twice e polynomial_differentiation Q α))
      have h2 := log_card_box_le_sq (e.skew_adjoint_of_hermitian_contraction a q) (1 + y)
        (h_le_2254 _ (fun α => (scaled_modulus_le_twice e polynomial_differentiation q α).trans (by have := h_loc_1783 α; omega)))
      have hyT : 4 * y ^ 2 ≤ sc.T := by
        have hy1 : (1 : ℝ) ≤ y := by linarith
        have h_le_4173 : y ≤ y ^ 7 := le_self_pow₀ hy1 (by norm_num)
        have h_loc_7592 : y ^ 9 = y ^ 2 * y ^ 7 := by ring
        rw [← h_loc_22349, h_loc_7592]
        have hy2 : (0 : ℝ) ≤ y ^ 2 := by positivity
        nlinarith
      have hc0 : (0 : ℝ) ≤ Fintype.card σ := by positivity
      nlinarith [sc.cubic_splitting_bound]
    obtain ⟨-, hd⟩ := trace_bound_of_large_coordinates e J' (square_corner_bounds_map 1 (e.box_place_color a wi) (exi_108 (e.ex a wi) (e.extended_padic_condition ha wi) Z)) harnack_imaginary_part
      (A := A) (X := X) h_le_5470 h_le_5598 hδ hH Finset.univ
    have h_loc_24996 : (fun o => shifted_box_point e a Finset.univ (A o) (X o)) =
        fun o => single_variable_substitution e 1 (fun π => -box_place_difference e a (A o) (X o) π) (A o) :=
      funext fun o => box_substitution_singleton e a (A o) (X o)
    rw [h_loc_24996, Finset.card_univ] at hd
    have hPl : Fintype.card Pl ≤ Fintype.card σ :=
      Fintype.card_le_of_injective (fun π => e.lo π) (fun _ _ h => FiniteResidues_2.lo_injective e h)
    exact hd.trans (prime_power_residue_error_le sc hT hPl Fintype.card_pos hσ)

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies
