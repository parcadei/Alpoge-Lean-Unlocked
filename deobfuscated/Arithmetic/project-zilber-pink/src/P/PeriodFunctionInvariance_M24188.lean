import Mathlib
import P.AnalyticLocalSection_M21610
import P.ExistsCommonPolynomialDenominator_M63649
import P.PolynomialContinuityConditionHolds_M11101
import P.ArithmeticActionMulAndMem_M85095
import P.OneMatrixAction_M96409
import P.RootPairingCases_M72181
import P.ExistsBranchedFibersAndPullback_M30276
import P.DifferentialRegularityHolds_M87250
import P.OneMatrixAction_M36434

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.DifferentiableContinuity_3
open Matrix Complex MvPolynomial Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem invariant_period_of_signed_level {M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (hL : Sig_100 g M 𝒯) (j : FiniteRelationWitnesses g M) :
    InvariantPeriodFunction M 1 (fun τ => number_field_evaluation_estimate M τ j) := by
  simpa [eval_X] using (binary_map_spec g M 𝒯 hL).2.2.2.2.2.2.2 1 (X j) (isHomogeneous_X ℂ j)

private theorem inverse_arithmetic_action (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) : arithmeticAction_1 (γ⁻¹).1 (arithmeticAction_1 γ.1 τ) = τ := by
  obtain ⟨h1, h2, h3, h4⟩ := nondegenerate_matrix_conditions_hold g
  have hmul : exists_derivation_over_algebraic_extension (γ⁻¹).1 * exists_derivation_over_algebraic_extension γ.1 = 1 := by
    have h : (γ⁻¹).1 * γ.1 = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel]
      rfl
    have hm := Matrix.map_mul (L := (γ⁻¹).1) (M := γ.1) (f := Int.castRingHom ℚ)
    simp only [Int.coe_castRingHom] at hm
    unfold exists_derivation_over_algebraic_extension
    rw [← hm, h, Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [h1, h1, ← ((h4 _ (h2 γ).1).2 τ hτ).2.2 _ (h2 γ⁻¹).1, hmul, (h3 τ).1]

private theorem invariant_period_family {M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (hL : Sig_100 g M 𝒯)
    {𝔩 : Lie g} {τ₀ : WittCoordinateLift g} (hN : lie_subspace_compatible 𝔩 τ₀) {κ : Type} [Fintype κ] (B : FiniteRelationWitnesses g M ⊕ κ → ℕ)
    (U : FiniteRelationWitnesses g M ⊕ κ → WittCoordinateLift g → ℂ) (hU : ∀ i, InvariantPeriodFunction M (B i) (U i)) (hB : ∀ j, B (.inl j) = 1)
    (dedekind_valuation : ∀ j τ, U (.inl j) τ = number_field_evaluation_estimate M τ j) (T : Finset (FiniteRelationWitnesses g M)) (hT : T ∈ 𝒯)
    (x : FiniteRelationWitnesses g M ⊕ κ → ℂ) (hx : x ∈ closure (con_100 B U (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀)))
    (h_loc_6446 : ∏ i ∈ T, x (.inl i) ≠ 0) : x ∈ con_100 B U (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) := by
  obtain ⟨hstab, -, -, hnz, -, -, -, -⟩ := binary_map_spec g M 𝒯 hL
  have hcard : T.card = 4 ^ g := by
    obtain ⟨-, -, c, c', η, -, -, -, -, -, hb⟩ := hL
    exact hb.card T hT
  have h_ne_zero_192 : T.Nonempty := Finset.card_pos.1 (by rw [hcard]; positivity)
  set N := 4 ^ g
  set p : ℝ := ‖∏ i ∈ T, x (.inl i)‖
  set ε : ℝ := p / (2 * (‖fun j => x (.inl j)‖ ^ N + 1))
  have hp : 0 < p := norm_pos_iff.2 h_loc_6446
  have hε : 0 < ε := by positivity
  obtain ⟨K, hKs, hK, h_le_363⟩ := differential_continuity_condition_holds g M 𝒯 hL ε hε
  obtain ⟨xs, h_arg_6728, hxs⟩ := mem_closure_iff_seq_limit.1 hx
  choose s hs τ hτ h_arg_7917 using h_arg_6728
  let F : (FiniteRelationWitnesses g M ⊕ κ → ℂ) → ℝ := fun z => ‖∏ i ∈ T, z (.inl i)‖ - ε * ‖fun j => z (.inl j)‖ ^ N
  have hFc : Continuous F := by fun_prop
  have h_ne_zero_818 : 0 < F x := by
    have hq : 0 ≤ ‖fun j => x (.inl j)‖ ^ N := by positivity
    have h2 : ε * ‖fun j => x (.inl j)‖ ^ N ≤ p / 2 := by
      rw [show ε * ‖fun j => x (.inl j)‖ ^ N =
          p / 2 * (‖fun j => x (.inl j)‖ ^ N / (‖fun j => x (.inl j)‖ ^ N + 1)) by
        simp only [ε]; field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    show 0 < p - ε * _
    linarith
  have exi_115 : ∀ᶠ n in atTop, 0 < F (xs n) := (hFc.tendsto x |>.comp hxs).eventually_const_lt h_ne_zero_818
  have hloc : ∀ n, 0 < F (xs n) → ∃ γ ∈ trace_span_of_paired_scalars g M, ∃ τ' ∈ K, τ n = arithmeticAction_1 γ.1 τ' := by
    intro n hn
    have height_bihomogeneous_le : (fun j => xs n (.inl j)) = s n • number_field_evaluation_estimate M (τ n) := by
      funext j
      simp [h_arg_7917 n (.inl j), hB, dedekind_valuation]
    have height_bound_prod : ∏ i ∈ T, xs n (.inl i) = s n ^ N * exists_bounded_eliminant_of_invariant_family M T (τ n) := by
      simp only [h_arg_7917, hB, dedekind_valuation, pow_one, exists_bounded_eliminant_of_invariant_family]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
    have hsn : 0 < ‖s n‖ ^ N := by
      have := hs n
      positivity
    have hF : F (xs n) = ‖s n‖ ^ N * (‖exists_bounded_eliminant_of_invariant_family M T (τ n)‖ - ε * ‖number_field_evaluation_estimate M (τ n)‖ ^ N) := by
      show ‖∏ i ∈ T, xs n (.inl i)‖ - ε * ‖fun j => xs n (.inl j)‖ ^ N = _
      rw [height_bound_prod, height_bihomogeneous_le, norm_smul, norm_mul, norm_pow, mul_pow]
      ring
    have := pos_of_mul_pos_right (hF ▸ hn) hsn.le
    exact h_le_363 T hT (τ n) (hτ n).1 (by linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 exi_115
  choose γ hγ τ' h_arg_3082 hττ' using fun n => hloc (n + N₀) (hN₀ _ (Nat.le_add_left _ _))
  have : FirstCountableTopology (WittCoordinateLift g) := UniformSpace.firstCountableTopology (Fin g → Fin g → ℂ)
  obtain ⟨τ'', h_mem_1428, φ, hφ, hlim⟩ := hK.tendsto_subseq h_arg_3082
  have h_loc_7064 := hKs h_mem_1428
  have to_homogeneous_elimination_data : ∀ n, ∃ c : ℂ, c ≠ 0 ∧ number_field_evaluation_estimate M (τ (n + N₀)) = c • number_field_evaluation_estimate M (τ' n) := by
    intro n
    rw [hττ' n]
    exact (hstab (γ n)).1 (hγ n) (τ' n) (hKs (h_arg_3082 n))
  choose c hc h_arg_13437 using to_homogeneous_elimination_data
  set t : ℕ → ℂ := fun n => s (n + N₀) * c n
  have hrep : ∀ n i, xs (n + N₀) i = t n ^ B i * U i (τ' n) := by
    intro n i
    rw [h_arg_7917, (hU i).inv (τ' n) (hKs (h_arg_3082 n)) (τ (n + N₀)) (hτ _).1 (c n) (h_arg_13437 n), mul_pow]
    ring
  have h_loc_8677 : ∀ i, Tendsto (fun n => U i (τ' (φ n))) atTop (𝓝 (U i τ'')) := fun i =>
    ((hU i).integral_of_derivation_valuation_bounds.continuousOn τ'' h_loc_7064).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hKs (h_arg_3082 _)⟩)
  have hxs' : Tendsto (fun n => xs (φ n + N₀)) atTop (𝓝 x) :=
    hxs.comp ((tendsto_add_atTop_nat N₀).comp hφ.tendsto_atTop)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (hnz τ'' h_loc_7064)
  have hden : Tendsto (fun n => number_field_evaluation_estimate M (τ' (φ n)) j) atTop (𝓝 (number_field_evaluation_estimate M τ'' j)) := by
    simpa [dedekind_valuation] using h_loc_8677 (.inl j)
  have ht : Tendsto (fun n => t (φ n)) atTop (𝓝 (x (.inl j) / number_field_evaluation_estimate M τ'' j)) := by
    refine ((tendsto_pi_nhds.1 hxs' (.inl j)).div hden hj).congr' ?_
    filter_upwards [hden.eventually_ne hj] with n hn
    show xs (φ n + N₀) (.inl j) / number_field_evaluation_estimate M (τ' (φ n)) j = t (φ n)
    rw [hrep, hB, dedekind_valuation, pow_one, mul_div_assoc, div_self hn, mul_one]
  set σ := x (.inl j) / number_field_evaluation_estimate M τ'' j
  have h_loc_17434 : ∀ i, x i = σ ^ B i * U i τ'' := fun i =>
    tendsto_nhds_unique (tendsto_pi_nhds.1 hxs' i)
      (((ht.pow (B i)).mul (h_loc_8677 i)).congr fun n => (hrep (φ n) i).symm)
  have hσ : σ ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := h_ne_zero_192
    exact h_loc_6446 (Finset.prod_eq_zero hi (by rw [h_loc_17434, h0, hB]; simp))
  have hmem : ∀ n, τ' n ∈ mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) := fun n =>
    ⟨(γ n)⁻¹, inv_mem (hγ n), τ (n + N₀), hτ _, by rw [hττ' n, inverse_arithmetic_action _ (hKs (h_arg_3082 n))]⟩
  have nonvanishing_on_closed_ball_of_frequently : τ'' ∈ closure (mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀)) :=
    mem_closure_of_tendsto hlim (Eventually.of_forall fun n => hmem (φ n))
  obtain ⟨δ, hδ, ρ, hρ, h_loc_4956⟩ := ((polynomial_elimination_of_matrix_data g 𝔩 τ₀ hN).2 (trace_span_of_paired_scalars g M)).1 τ'' h_loc_7064 nonvanishing_on_closed_ball_of_frequently
  obtain ⟨d, hd, h_arg_14452⟩ := (hstab δ).1 hδ ρ hρ.1
  refine ⟨σ * d, mul_ne_zero hσ hd, ρ, hρ, fun i => ?_⟩
  rw [h_loc_17434 i, h_loc_4956, (hU i).inv ρ hρ.1 (arithmeticAction_1 δ.1 ρ) (h_loc_4956 ▸ h_loc_7064) d h_arg_14452, mul_pow, mul_assoc]

private theorem period_function_invariance {M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (hL : Sig_100 g M 𝒯)
    {𝔩 : Lie g} {τ₀ : WittCoordinateLift g} (hN : lie_subspace_compatible 𝔩 τ₀) {κ : Type} [Fintype κ] (B : FiniteRelationWitnesses g M ⊕ κ → ℕ)
    (U : FiniteRelationWitnesses g M ⊕ κ → WittCoordinateLift g → ℂ) (hU : ∀ i, InvariantPeriodFunction M (B i) (U i)) (hB : ∀ j, B (.inl j) = 1)
    (dedekind_valuation : ∀ j τ, U (.inl j) τ = number_field_evaluation_estimate M τ j) (x : FiniteRelationWitnesses g M ⊕ κ → ℂ)
    (hx : x ∈ con_100 B U (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀)) :
    ∃ (Φ : (Fin (dyadic_quadratic_valuation_bound 𝔩 τ₀ + 1) → ℂ) → FiniteRelationWitnesses g M ⊕ κ → ℂ) (r : ℝ), 0 < r ∧ Φ 0 = x ∧
      DifferentiableOn ℂ Φ (Metric.ball 0 r) ∧ Function.Injective (fderiv ℂ Φ 0) ∧
      ∀ w ∈ Metric.ball (0 : Fin (dyadic_quadratic_valuation_bound 𝔩 τ₀ + 1) → ℂ) r, Φ w ∈ con_100 B U (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) := by
  obtain ⟨s, hs, τ, hτ, h_loc_24550⟩ := hx
  obtain ⟨-, polynomial_continuity_10, -⟩ := polynomial_continuity_condition_holds_3 g 𝔩 τ₀ hN
  obtain ⟨h_lt_1106, hws, h_le_3771⟩ := polynomial_continuity_10 τ hτ
  have h_loc_84 := root_pairing_cases g 𝔩 τ h_lt_1106
  rw [hws, h_le_3771] at h_loc_84
  obtain ⟨D, Φ, hC⟩ := h_loc_84
  obtain ⟨h_loc_23680, hinj⟩ := differential_regularity_holds_1 g M 𝒯 hL (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) τ (dyadic_quadratic_valuation_bound 𝔩 τ₀) D Φ (fun _ h => h.1) hC
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hC.op 0 hC.zero
  have hs0 : 0 < ‖s‖ := norm_pos_iff.2 hs
  set r := min r₁ ‖s‖ with hr
  have hr0 : 0 < r := lt_min hr₁ hs0
  set Ψ : (Fin (dyadic_quadratic_valuation_bound 𝔩 τ₀ + 1) → ℂ) → FiniteRelationWitnesses g M ⊕ κ → ℂ :=
    fun w i => (s + w 0) ^ B i * U i (Φ (Fin.tail w)) with hΨ
  have htail : ∀ w ∈ Metric.ball (0 : Fin (dyadic_quadratic_valuation_bound 𝔩 τ₀ + 1) → ℂ) r, Fin.tail w ∈ D := by
    intro w hw
    apply hball
    rw [mem_ball_zero_iff] at hw ⊢
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i => ?_)
      (lt_of_lt_of_le hw (min_le_left _ _))
    exact norm_le_pi_norm w i.succ
  have h_mem_2305 : ∀ w ∈ Metric.ball (0 : Fin (dyadic_quadratic_valuation_bound 𝔩 τ₀ + 1) → ℂ) r, s + w 0 ≠ 0 := by
    intro w hw h
    rw [mem_ball_zero_iff] at hw
    have h0 : w 0 = -s := by linear_combination h
    have : ‖w 0‖ < ‖s‖ := lt_of_le_of_lt (norm_le_pi_norm w 0) (lt_of_lt_of_le hw (min_le_right _ _))
    rw [h0, norm_neg] at this
    exact lt_irrefl _ this
  have hdiff : DifferentiableOn ℂ Ψ (Metric.ball 0 r) := by
    have hT : Differentiable ℂ (fun w : Fin (dyadic_quadratic_valuation_bound 𝔩 τ₀ + 1) → ℂ => Fin.tail w) :=
      differentiable_pi.2 fun j => differentiable_apply j.succ
    refine differentiableOn_pi.2 fun i => ?_
    refine (((differentiable_const s).add (differentiable_apply 0)).pow (B i)).differentiableOn.mul ?_
    exact (h_loc_23680 (U i) (hU i).integral_of_derivation_valuation_bounds).comp hT.differentiableOn htail
  refine ⟨Ψ, r, hr0, ?_, hdiff, ?_, ?_⟩
  · funext i
    have h0 : Fin.tail (0 : Fin (dyadic_quadratic_valuation_bound 𝔩 τ₀ + 1) → ℂ) = 0 := rfl
    simp only [hΨ, h0, hC.val, h_loc_24550, Pi.zero_apply, add_zero]
  · let π : (FiniteRelationWitnesses g M ⊕ κ → ℂ) →L[ℂ] (FiniteRelationWitnesses g M → ℂ) :=
      ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (.inl j)
    have hcomp : (fun w : Fin (dyadic_quadratic_valuation_bound 𝔩 τ₀ + 1) → ℂ => (s + w 0) • number_field_evaluation_estimate M (Φ (Fin.tail w))) = π ∘ Ψ := by
      funext w j
      simp [π, hΨ, hB, dedekind_valuation, smul_eq_mul]
    have h_loc_9102 : HasFDerivAt Ψ (fderiv ℂ Ψ 0) 0 :=
      (hdiff.differentiableAt (Metric.ball_mem_nhds 0 hr0)).hasFDerivAt
    have h := hinj s hs
    rw [hcomp, (π.hasFDerivAt.comp 0 h_loc_9102).fderiv, ContinuousLinearMap.coe_comp] at h
    exact h.of_comp
  · intro w hw
    refine ⟨s + w 0, h_mem_2305 w hw, Φ (Fin.tail w), ?_, fun i => rfl⟩
    rw [← hC.prime_degree_bounds_map_cast_int_matrix]
    exact ⟨_, htail w hw, rfl⟩

theorem smooth_continuity_of_height_bound (hF : zilber_pink_height_bound_1) : smooth_continuity_condition_2 := by
  intro g M 𝒯 hL 𝔩 τ₀ hN κ _ b u hu
  dsimp only
  intro x hx ⟨T, hT, h_loc_6446⟩
  set B : FiniteRelationWitnesses g M ⊕ κ → ℕ := Sum.elim (fun _ => 1) b
  set U : FiniteRelationWitnesses g M ⊕ κ → WittCoordinateLift g → ℂ := Sum.elim (fun i τ => number_field_evaluation_estimate M τ i) u
  have hU : ∀ i, InvariantPeriodFunction M (B i) (U i) := by
    rintro (j | i)
    exacts [invariant_period_of_signed_level hL j, hu i]
  have hB : ∀ j, B (.inl j) = 1 := fun _ => rfl
  have dedekind_valuation : ∀ j τ, U (.inl j) τ = number_field_evaluation_estimate M τ j := fun _ _ => rfl
  have h_loc_7128 := polynomial_differentiability g M 𝒯 hL 𝔩 τ₀ hN (FiniteRelationWitnesses g M ⊕ κ) B U hU
  have hh : ∀ y : FiniteRelationWitnesses g M ⊕ κ → ℂ, eval y (∏ i ∈ T, X (.inl i)) = ∏ i ∈ T, y (.inl i) := by
    intro y
    simp [map_prod]
  refine hF (FiniteRelationWitnesses g M ⊕ κ) _ (∏ i ∈ T, X (.inl i)) (dyadic_quadratic_valuation_bound 𝔩 τ₀ + 1) (con_100 B U (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀)) h_loc_7128.1 rfl
    h_loc_7128.2 ?_ ?_ x hx (by rwa [hh])
  · intro y hy hyT
    rw [hh] at hyT
    exact invariant_period_family hL hN B U hU hB dedekind_valuation T hT y hy hyT
  · intro y hy _
    exact period_function_invariance hL hN B U hU hB dedekind_valuation y hy

end SiegelGeometry.DifferentiableContinuity_3
