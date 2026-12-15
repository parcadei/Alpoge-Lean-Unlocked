module

public import P.RationalBoxApproximation_M51188
public import P.NegMulErrorBound_M48366

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.LogarithmicParameters

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

set_option maxHeartbeats 800000 in
theorem endpoint_auxiliary_scale_bound {sc : RationalUltrascale} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : endpoint_order_condition Pl h_arg_11590 σ} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)]
    (ha : e.AuxiliarySizeBounds a q) (polynomial_differentiation : a ≤ 2) {Hn lo U : ℝ} (h_le_6175 : 1 ≤ Hn) (hT : 2 ≤ sc.T)
    (hq : ∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U)
    (Q' : σ → ℕ) [∀ α, NeZero (Q' α)] (hQ' : ∀ α, (e.skew_adjoint_of_hermitian_contraction a q α : ℝ) * sc.T ^ 10 ≤ Q' α)
    (h_arg_3242 : ∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U - Real.log Hn - 20 * Real.log sc.T) :
    ∃ (Q₀ : σ → ℕ) (_ : ∀ α, NeZero (Q₀ α)) (_ : ∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q₀ α)),
      e.AuxiliarySizeBounds a Q₀ ∧ (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α) ∧
      (∀ α, lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U) ∧
      (∀ α, (Q' α : ℝ) * sc.T ^ 4 ≤ e.skew_adjoint_of_hermitian_contraction a Q₀ α) ∧
      (∀ α, lo ≤ Real.log (e.skew_adjoint_of_hermitian_contraction a Q₀ α) ∧ Real.log (e.skew_adjoint_of_hermitian_contraction a Q₀ α) ≤ U) ∧
      ∀ π, Hn * sc.T ^ 4 * Q₀ (e.lo π) ≤ Q₀ (e.up π) := by
  classical
  have adj_101 : (0:ℝ) < sc.T := by linarith
  have ha0 : 0 < a := ha.1
  have h_loc_6012 : (1:ℝ) ≤ a := by exact_mod_cast ha.1
  have h_loc_23515 : (a:ℝ) ≤ 2 := by exact_mod_cast polynomial_differentiation
  have h_loc_2032 : (0:ℝ) < Hn := by linarith
  have hs : (0:ℝ) < sc.T ^ 10 := by positivity
  set u : ℝ := sc.T ^ 4 with hu
  have h_le_8562 : (16:ℝ) ≤ u := by
    have h : (2:ℝ) ^ 4 ≤ sc.T ^ 4 := by gcongr
    rw [hu]; norm_num at h; linarith
  have h_loc_3705 : ∀ β, (1:ℝ) ≤ Q' β := fun β => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q' β))
  have tangent_size_one_of_height_axioms : ∀ β, (1:ℝ) ≤ q β := fun β => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q β))
  have hbound : ∀ β, (Q' β : ℝ) * Hn * u ^ 5 ≤ Real.exp U := by
    intro β
    have h := (h_arg_3242 β).2
    have hQp : (0:ℝ) < Q' β := by linarith [h_loc_3705 β]
    have hpos : (0:ℝ) < (Q' β : ℝ) * Hn * u ^ 5 := by positivity
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, hu, Real.log_pow]
    push_cast
    linarith
  have key : ∀ X : ℝ, 0 ≤ X → X * Hn * u ^ 5 ≤ Real.exp U →
      8 * (X * u) ≤ Real.exp U ∧ 40 * (Hn * u ^ 2 * X) ≤ Real.exp U := by
    intro X hX h
    have h4 : (16:ℝ) ^ 4 ≤ u ^ 4 := by gcongr
    have h3 : (16:ℝ) ^ 3 ≤ u ^ 3 := by gcongr
    have h_lt_332 : 8 ≤ Hn * u ^ 4 := by nlinarith
    have hu3 : 40 ≤ u ^ 3 := by nlinarith
    have h_loc_20584 : 0 ≤ X * u := mul_nonneg hX (by linarith)
    have h_ne_zero_374 : 0 ≤ Hn * u ^ 2 * X := mul_nonneg (by positivity) hX
    constructor
    · calc 8 * (X * u) = (X * u) * 8 := by ring
        _ ≤ (X * u) * (Hn * u ^ 4) := mul_le_mul_of_nonneg_left h_lt_332 h_loc_20584
        _ = X * Hn * u ^ 5 := by ring
        _ ≤ _ := h
    · calc 40 * (Hn * u ^ 2 * X) = (Hn * u ^ 2 * X) * 40 := by ring
        _ ≤ (Hn * u ^ 2 * X) * u ^ 3 := mul_le_mul_of_nonneg_left hu3 h_ne_zero_374
        _ = X * Hn * u ^ 5 := by ring
        _ ≤ _ := h
  have h_loc_15882 : ∀ (x : ℕ) (β : σ), (Q' β : ℝ) ≤ x → (x : ℝ) ≤ Real.exp U →
      lo ≤ Real.log x ∧ Real.log x ≤ U := by
    intro x β h1 h2
    have hx : (0:ℝ) < x := lt_of_lt_of_le (by linarith [h_loc_3705 β]) h1
    refine ⟨le_trans (h_arg_3242 β).1 (Real.log_le_log (by linarith [h_loc_3705 β]) h1), ?_⟩
    have := Real.log_le_log hx h2
    rwa [Real.log_exp] at this
  have lifted_modulus_apply : ∀ (r : σ → ℕ) (π : Pl), e.skew_adjoint_of_hermitian_contraction a r (e.up π) = a * r (e.up π) := by
    intro r π; simp [endpoint_order_condition.skew_adjoint_of_hermitian_contraction, endpoint_order_condition.up]
  have contraction_lower_endpoint : ∀ (r : σ → ℕ) (π : Pl), e.skew_adjoint_of_hermitian_contraction a r (e.lo π) = r (e.lo π) / a := by
    intro r π; simp [endpoint_order_condition.skew_adjoint_of_hermitian_contraction, endpoint_order_condition.lo]
  have h_loc_19689 : ∀ (r : σ → ℕ) (j : h_arg_11590), e.skew_adjoint_of_hermitian_contraction a r (e (Sum.inr j)) = r (e (Sum.inr j)) := by
    intro r j; simp [endpoint_order_condition.skew_adjoint_of_hermitian_contraction]
  obtain ⟨c, hc⟩ : ∃ c : σ → ℕ, ∀ β, c β = ⌈(Q' β : ℝ) * u⌉₊ := ⟨_, fun _ => rfl⟩
  have nonvanishing_on_closed_ball_of_frequently : ∀ β, (Q' β : ℝ) * u ≤ c β := fun β => by rw [hc]; exact Nat.le_ceil _
  have hcu : ∀ β, (c β : ℝ) ≤ 2 * ((Q' β : ℝ) * u) := fun β => by
    have h1 : (1:ℝ) ≤ Q' β * u := by nlinarith [h_loc_3705 β]
    have h2 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ Q' β * u by linarith)
    rw [hc]; linarith
  obtain ⟨d, hd⟩ : ∃ d : Pl → ℕ, ∀ π, d π = ⌈Hn * u * ((a * c (e.lo π) : ℕ) : ℝ)⌉₊ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Q₀, h_monic_37⟩ : ∃ Q₀ : σ → ℕ, ∀ α, Q₀ α = Sum.elim
      (fun p : Pl × Fin 2 => if p.2 = 0 then c α + d p.1 else a * c α) (fun _ => c α) (e.symm α) :=
    ⟨_, fun _ => rfl⟩
  have h_loc_22335 : ∀ π, Q₀ (e.up π) = c (e.up π) + d π := by
    intro π; rw [h_monic_37]; simp [endpoint_order_condition.up]
  have h_loc_8283 : ∀ π, Q₀ (e.lo π) = a * c (e.lo π) := by
    intro π; rw [h_monic_37]; simp [endpoint_order_condition.lo]
  have h_mem_1981 : ∀ j, Q₀ (e (Sum.inr j)) = c (e (Sum.inr j)) := by
    intro j; rw [h_monic_37]; simp
  have szp_100 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α ∧ (Q' α : ℝ) ≤ Q₀ α ∧ (Q₀ α : ℝ) ≤ Real.exp U ∧
      (Q' α : ℝ) * u ≤ e.skew_adjoint_of_hermitian_contraction a Q₀ α ∧ (e.skew_adjoint_of_hermitian_contraction a Q₀ α : ℝ) ≤ Real.exp U := by
    have height_linear_forms_le : ∀ π, (q (e.up π) : ℝ) * sc.T ^ 10 ≤ Q₀ (e.up π) ∧ (Q' (e.up π) : ℝ) ≤ Q₀ (e.up π) ∧
        (Q₀ (e.up π) : ℝ) ≤ Real.exp U ∧ (Q' (e.up π) : ℝ) * u ≤ e.skew_adjoint_of_hermitian_contraction a Q₀ (e.up π) ∧
        (e.skew_adjoint_of_hermitian_contraction a Q₀ (e.up π) : ℝ) ≤ Real.exp U := by
      intro π
      have h := hQ' (e.up π)
      rw [lifted_modulus_apply] at h
      push_cast at h
      rw [lifted_modulus_apply, h_loc_22335]
      push_cast
      have h_loc_16678 := h_loc_3705 (e.up π)
      have hQl := h_loc_3705 (e.lo π)
      have h_loc_9540 := nonvanishing_on_closed_ball_of_frequently (e.up π)
      have h_loc_1459 := hcu (e.up π)
      have h_loc_20606 := hcu (e.lo π)
      have has_matrix_derivative_at_ratio : (0:ℝ) ≤ d π := Nat.cast_nonneg _
      have h_loc_17165 : (q (e.up π) : ℝ) * sc.T ^ 10 ≤ Q' (e.up π) := by
        have : (q (e.up π) : ℝ) * sc.T ^ 10 ≤ a * q (e.up π) * sc.T ^ 10 := by
          have : (0:ℝ) ≤ q (e.up π) * sc.T ^ 10 := by positivity
          nlinarith
        linarith
      have h_loc_19575 : (Q' (e.up π) : ℝ) ≤ Q' (e.up π) * u := by nlinarith
      have hac : (a : ℝ) * c (e.lo π) ≤ 4 * ((Q' (e.lo π) : ℝ) * u) := by
        have : (0:ℝ) ≤ c (e.lo π) := Nat.cast_nonneg _
        nlinarith
      have h_le_4336 : (d π : ℝ) ≤ 5 * (Hn * u ^ 2 * Q' (e.lo π)) := by
        have h2 := Nat.ceil_lt_add_one
          (show (0:ℝ) ≤ Hn * u * ((a * c (e.lo π) : ℕ) : ℝ) by positivity)
        rw [← hd] at h2
        push_cast at h2
        have h3 : Hn * u * ((a : ℝ) * c (e.lo π)) ≤ Hn * u * (4 * ((Q' (e.lo π) : ℝ) * u)) :=
          mul_le_mul_of_nonneg_left hac (by positivity)
        have h4 : (1:ℝ) ≤ Hn * u ^ 2 * Q' (e.lo π) := by
          have : (1:ℝ) ≤ u ^ 2 := by nlinarith
          have : (1:ℝ) ≤ Hn * u ^ 2 := by nlinarith
          nlinarith
        nlinarith
      have shifted_commutator_sandwich_eq_zero := (key _ (by linarith) (hbound (e.up π))).1
      have mul_106 := (key _ (by linarith) (hbound (e.lo π))).2
      have hsum : (c (e.up π) : ℝ) + d π ≤ Real.exp U / 2 := by nlinarith
      have h_loc_544 : (0:ℝ) ≤ (c (e.up π) : ℝ) + d π := by positivity
      refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
      · nlinarith
      · nlinarith
    have hlo : ∀ π, (q (e.lo π) : ℝ) * sc.T ^ 10 ≤ Q₀ (e.lo π) ∧ (Q' (e.lo π) : ℝ) ≤ Q₀ (e.lo π) ∧
        (Q₀ (e.lo π) : ℝ) ≤ Real.exp U ∧ (Q' (e.lo π) : ℝ) * u ≤ e.skew_adjoint_of_hermitian_contraction a Q₀ (e.lo π) ∧
        (e.skew_adjoint_of_hermitian_contraction a Q₀ (e.lo π) : ℝ) ≤ Real.exp U := by
      intro π
      obtain ⟨m, hm⟩ := ha.2 π
      have h := hQ' (e.lo π)
      rw [contraction_lower_endpoint, hm, Nat.mul_div_cancel_left m ha0] at h
      rw [contraction_lower_endpoint, h_loc_8283, Nat.mul_div_cancel_left _ ha0, hm]
      push_cast
      have hQl := h_loc_3705 (e.lo π)
      have h_loc_9540 := nonvanishing_on_closed_ball_of_frequently (e.lo π)
      have h_loc_1459 := hcu (e.lo π)
      have hc0 : (0:ℝ) ≤ c (e.lo π) := Nat.cast_nonneg _
      have h_loc_19575 : (Q' (e.lo π) : ℝ) ≤ Q' (e.lo π) * u := by nlinarith
      have shifted_commutator_sandwich_eq_zero := (key _ (by linarith) (hbound (e.lo π))).1
      have hm0 : (0:ℝ) ≤ m * sc.T ^ 10 := by positivity
      have hac : (c (e.lo π) : ℝ) ≤ a * c (e.lo π) := by nlinarith
      refine ⟨?_, by linarith, by nlinarith, h_loc_9540, by linarith⟩
      have : (a : ℝ) * m * sc.T ^ 10 ≤ 2 * (m * sc.T ^ 10) := by nlinarith
      have : 2 * (Q' (e.lo π) : ℝ) ≤ Q' (e.lo π) * u := by nlinarith
      nlinarith
    have local_valuation_transfer_of_variable_family : ∀ j, (q (e (Sum.inr j)) : ℝ) * sc.T ^ 10 ≤ Q₀ (e (Sum.inr j)) ∧
        (Q' (e (Sum.inr j)) : ℝ) ≤ Q₀ (e (Sum.inr j)) ∧ (Q₀ (e (Sum.inr j)) : ℝ) ≤ Real.exp U ∧
        (Q' (e (Sum.inr j)) : ℝ) * u ≤ e.skew_adjoint_of_hermitian_contraction a Q₀ (e (Sum.inr j)) ∧
        (e.skew_adjoint_of_hermitian_contraction a Q₀ (e (Sum.inr j)) : ℝ) ≤ Real.exp U := by
      intro j
      have h := hQ' (e (Sum.inr j))
      rw [h_loc_19689] at h
      rw [h_loc_19689, h_mem_1981]
      have hQl := h_loc_3705 (e (Sum.inr j))
      have h_loc_9540 := nonvanishing_on_closed_ball_of_frequently (e (Sum.inr j))
      have h_loc_1459 := hcu (e (Sum.inr j))
      have h_loc_19575 : (Q' (e (Sum.inr j)) : ℝ) ≤ Q' (e (Sum.inr j)) * u := by nlinarith
      have shifted_commutator_sandwich_eq_zero := (key _ (by linarith) (hbound (e (Sum.inr j)))).1
      refine ⟨by linarith, by linarith, by linarith, h_loc_9540, by linarith⟩
    intro α
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · exact height_linear_forms_le π
      · exact hlo π
    · exact local_valuation_transfer_of_variable_family j
  refine ⟨Q₀, fun α => ⟨?_⟩, fun α => ⟨?_⟩, ⟨ha.1, fun π => ?_⟩, fun α => (szp_100 α).1,
    fun α => h_loc_15882 _ α (szp_100 α).2.1 (szp_100 α).2.2.1, fun α => (szp_100 α).2.2.2.1,
    fun α => h_loc_15882 _ α (by nlinarith [(szp_100 α).2.2.2.1, h_loc_3705 α]) (szp_100 α).2.2.2.2, fun π => ?_⟩
  · have h1 : (0:ℝ) < Q₀ α := lt_of_lt_of_le (mul_pos (by linarith [tangent_size_one_of_height_axioms α]) hs) (szp_100 α).1
    exact Nat.pos_iff_ne_zero.mp (by exact_mod_cast h1)
  · have h1 : (0:ℝ) < e.skew_adjoint_of_hermitian_contraction a Q₀ α :=
      lt_of_lt_of_le (mul_pos (by linarith [h_loc_3705 α]) (by linarith)) (szp_100 α).2.2.2.1
    exact Nat.pos_iff_ne_zero.mp (by exact_mod_cast h1)
  · rw [h_loc_8283]; exact dvd_mul_right a _
  · rw [h_loc_8283, h_loc_22335, hd]
    have h1 := Nat.le_ceil (Hn * u * ((a * c (e.lo π) : ℕ) : ℝ))
    have h0 : (0:ℝ) ≤ c (e.up π) := Nat.cast_nonneg _
    push_cast at h1 ⊢
    linarith

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.LogarithmicParameters
