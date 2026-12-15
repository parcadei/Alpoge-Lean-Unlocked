import P.AnalyticLocalSection_M20876
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace finite_scale_index.holds_after_finite_extension
open SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms

private lemma exists_uniform_root_bound {d : Type} [Fintype d] (P : Polynomial (MvPolynomial d ℂ))
    (wei_121 : d → ℂ) (h0 : MvPolynomial.eval wei_121 P.leadingCoeff ≠ 0) :
    ∃ R : ℝ, ∀ᶠ w in 𝓝 wei_121, ∀ y : ℂ, residue_weighted_subobject P w y = 0 → ‖y‖ ≤ R := by
  set n := P.natDegree
  have hcont : ∀ i, Continuous fun w : d → ℂ => MvPolynomial.eval w (P.coeff i) :=
    fun i => MvPolynomial.continuous_eval _
  set M : ℝ := ∑ i ∈ Finset.range n, (‖MvPolynomial.eval wei_121 (P.coeff i)‖ + 1)
  set δ : ℝ := ‖MvPolynomial.eval wei_121 P.leadingCoeff‖ / 2
  have hδ : 0 < δ := half_pos (norm_pos_iff.2 h0)
  refine ⟨max 1 (M / δ), ?_⟩
  have h1 : ∀ᶠ w in 𝓝 wei_121, δ < ‖MvPolynomial.eval w (P.coeff n)‖ :=
    continuousAt_const.eventually_lt (hcont n).norm.continuousAt (half_lt_self (norm_pos_iff.2 h0))
  have h2 : ∀ᶠ w in 𝓝 wei_121, ∀ i ∈ Finset.range n,
      ‖MvPolynomial.eval w (P.coeff i)‖ < ‖MvPolynomial.eval wei_121 (P.coeff i)‖ + 1 :=
    (Filter.eventually_all_finset _).2 fun i _ =>
      (hcont i).norm.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
  filter_upwards [h1, h2] with w hw1 exists_norm_reduction y hy
  by_contra hlt
  have hlt' : max 1 (M / δ) < ‖y‖ := lt_of_not_ge hlt
  have hy1 : 1 < ‖y‖ := (le_max_left _ _).trans_lt hlt'
  have h_mem_436 : M / δ < ‖y‖ := (le_max_right _ _).trans_lt hlt'
  set c : ℕ → ℂ := fun i => MvPolynomial.eval w (P.coeff i)
  have hsum : ∑ i ∈ Finset.range n, c i * y ^ i + c n * y ^ n = 0 := by
    rw [← Finset.sum_range_succ]
    unfold residue_weighted_subobject at hy
    rw [Polynomial.eval_eq_sum_range' (n := n + 1)
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))] at hy
    simpa [c, Polynomial.coeff_map] using hy
  have htop : c n * y ^ n = -∑ i ∈ Finset.range n, c i * y ^ i := by linear_combination hsum
  have hei_109 : ‖∑ i ∈ Finset.range n, c i * y ^ i‖ * ‖y‖ ≤ M * ‖y‖ ^ n := by
    calc ‖∑ i ∈ Finset.range n, c i * y ^ i‖ * ‖y‖
        ≤ (∑ i ∈ Finset.range n, ‖c i‖ * ‖y‖ ^ i) * ‖y‖ :=
          mul_le_mul_of_nonneg_right
            (norm_sum_le_of_le _ fun i _ => by rw [norm_mul, norm_pow]) (norm_nonneg _)
      _ = ∑ i ∈ Finset.range n, ‖c i‖ * ‖y‖ ^ (i + 1) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ Finset.range n, (‖MvPolynomial.eval wei_121 (P.coeff i)‖ + 1) * ‖y‖ ^ n :=
          Finset.sum_le_sum fun i hi => mul_le_mul (exists_norm_reduction i hi).le
            (pow_le_pow_right₀ hy1.le (Finset.mem_range.1 hi)) (by positivity) (by positivity)
      _ = M * ‖y‖ ^ n := by rw [Finset.sum_mul]
  have key : δ * ‖y‖ ^ (n + 1) ≤ M * ‖y‖ ^ n := by
    calc δ * ‖y‖ ^ (n + 1) ≤ ‖c n‖ * ‖y‖ ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hw1.le (by positivity)
      _ = ‖c n * y ^ n‖ * ‖y‖ := by rw [norm_mul, norm_pow, pow_succ]; ring
      _ = ‖∑ i ∈ Finset.range n, c i * y ^ i‖ * ‖y‖ := by rw [htop, norm_neg]
      _ ≤ M * ‖y‖ ^ n := hei_109
  have hpos : 0 < ‖y‖ ^ n := pow_pos (one_pos.trans hy1) n
  have hmul : δ * ‖y‖ * ‖y‖ ^ n ≤ M * ‖y‖ ^ n := by
    calc δ * ‖y‖ * ‖y‖ ^ n = δ * ‖y‖ ^ (n + 1) := by rw [pow_succ]; ring
      _ ≤ M * ‖y‖ ^ n := key
  have hle : δ * ‖y‖ ≤ M := le_of_mul_le_mul_right hmul hpos
  have : ‖y‖ ≤ M / δ := (le_div_iff₀ hδ).2 (by linarith)
  linarith

theorem analytic_continuity_condition_holds_3 : analytic_continuity_condition_7 := by
  intro g m d e _ _ _ U Q wei_121 hw0
  have hlc : ∀ j, MvPolynomial.eval wei_121 (Q.P j).leadingCoeff ≠ 0 := by
    intro j hj
    obtain ⟨c, hc⟩ := Q.lc j
    exact hw0 (by rw [hc, map_mul, hj, zero_mul])
  choose R hR using fun j => exists_uniform_root_bound (Q.P j) wei_121 (hlc j)
  set B : ℝ := ∑ j, |R j|
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => abs_nonneg (R j)
  have h_loc_13832 : ∀ j, R j ≤ B := fun j => (le_abs_self _).trans
    (Finset.single_le_sum (fun i _ => abs_nonneg (R i)) (Finset.mem_univ j))
  obtain ⟨K', h_loc_3919, hK', h_loc_758⟩ :=
    U.proper (closedBall (0 : m → ℂ) B) (isCompact_closedBall _ _)
  refine ⟨K' ×ˢ closedBall (0 : e → ℂ) B, hK'.prod (isCompact_closedBall _ _),
    fun q hq => h_loc_3919 hq.1, ?_⟩
  filter_upwards [Filter.eventually_all.2 hR] with w hw q hq
  obtain ⟨-, h_mem_1223, hroots⟩ := hq
  have noe_100 : ∀ j, ‖Sum.elim (U.x q.1) q.2 j‖ ≤ B := fun j => (hw j _ (hroots j)).trans (h_loc_13832 j)
  obtain ⟨γ, hγ, h_mem_88⟩ := h_loc_758 q.1 h_mem_1223
    (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hB).2 fun i => noe_100 (Sum.inl i)))
  exact ⟨γ, hγ, h_mem_88,
    mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hB).2 fun k => noe_100 (Sum.inr k))⟩

end finite_scale_index.holds_after_finite_extension
