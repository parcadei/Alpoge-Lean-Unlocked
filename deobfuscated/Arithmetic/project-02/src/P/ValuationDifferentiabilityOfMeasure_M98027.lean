import P.ExistsRightInverseMinorBound_M05259
import P.ExistsExponentialCountingParameters_M28784

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open Hyperbolic_1 (exists_bounded_radical_certificate)

private lemma boundary_flags_id {X : Type} [TopologicalSpace X] {n : ℕ} (U : BoundaryClosedFlags X n) : U.Isc_100 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' {x} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  refine ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, ?_, ?_⟩
  · exact
    { toFun := fun e => (⟨e.1, mem_univ _⟩, ⟨x, rfl⟩)
      invFun := fun z => ⟨z.1.1, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  · intro _
    rfl

private lemma boundary_condition_const {X : Type} [TopologicalSpace X] {n : ℕ} (U : BoundaryClosedFlags X n) (c : ℂ) :
    U.is_differentiable_function fun _ => c := by
  refine ⟨fun O σ _ => differentiableOn_const c, 0, ‖c‖, fun x _ => ?_⟩
  simp

private lemma sum_norm_sq_nonneg {X ι : Type} [Fintype ι] (W : ι → X → ℂ) (x : X) : 0 ≤ w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq W x := by
  simp only [w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate]
  positivity

private lemma integral_le_of_pointwise_bound {X : Type} {n : ℕ} (U : BoundaryClosedFlags X n) {K : ℝ≥0∞} (hK : K ≠ ⊤) {g g' : X → ℝ≥0∞}
    (hg : ∀ x ∈ U.Ω, g x ≤ K * g' x) : U.paired_integrals_eq_diagonal g ≤ K * U.paired_integrals_eq_diagonal g' := by
  unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
  calc ∫⁻ ξ, ∑' x : U.exists_nearby_value_with_bounded_finset ξ, g x ≤ ∫⁻ ξ, K * ∑' x : U.exists_nearby_value_with_bounded_finset ξ, g' x := by
        refine lintegral_mono fun ξ => ?_
        rw [← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_le_tsum fun x => hg x x.2.1
    _ = K * ∫⁻ ξ, ∑' x : U.exists_nearby_value_with_bounded_finset ξ, g' x := lintegral_const_mul' _ _ hK

private lemma wei_110 {k m : ℕ} (hk : 0 < k) {C₁ C h_arg_5984 s P : ℝ} (hC₁ : 1 ≤ C₁) (hC : 1 ≤ C)
    {ThetaLevelHypotheses hx fx : ℂ} (hs : 0 ≤ s) (hP : 0 ≤ P) (hN : ‖hx‖ ^ 2 * (1 + P) ≤ C * (1 + s))
    (hf : ‖fx‖ ^ 2 ≤ C₁ * Real.exp (k * h_arg_5984)) :
    ‖ThetaLevelHypotheses * hx ^ m‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(h_arg_5984 + m * Real.log (1 + s)))) ≤
      ENNReal.ofReal (C₁ ^ (k : ℝ)⁻¹ * C ^ m) *
        (‖ThetaLevelHypotheses‖ₑ ^ 2 * (ENNReal.ofReal (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal ((1 + P) ^ m)⁻¹)) := by
  have hK : 0 < C₁ ^ (k : ℝ)⁻¹ * C ^ m := by positivity
  have square_zero_evaluation : ∀ z : ℂ, ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ 2 := fun z => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  by_cases eq_zero_of_rat_mul_integral : fx = 0
  · by_cases hF0 : ThetaLevelHypotheses = 0
    · simp [hF0]
    have htop : ENNReal.ofReal (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) = ⊤ := by
      rw [eq_zero_of_rat_mul_integral, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ENNReal.ofReal_zero]
      exact ENNReal.zero_rpow_of_neg (by simp [hk])
    rw [htop, ENNReal.top_mul (by simp; positivity),
      ENNReal.mul_top (by simp [hF0]), ENNReal.mul_top (by simp [hK])]
    exact le_top
  have ha : 0 < ‖fx‖ ^ 2 := pow_pos (norm_pos_iff.2 eq_zero_of_rat_mul_integral) 2
  have hs1 : 0 < 1 + s := by linarith
  have hP1 : 0 < 1 + P := by linarith
  have e1 : ‖ThetaLevelHypotheses * hx ^ m‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(h_arg_5984 + m * Real.log (1 + s)))) =
      ENNReal.ofReal (‖ThetaLevelHypotheses * hx ^ m‖ ^ 2 * Real.exp (-(h_arg_5984 + m * Real.log (1 + s)))) := by
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ‖ThetaLevelHypotheses * hx ^ m‖ ^ 2), square_zero_evaluation]
  have e2 : ENNReal.ofReal (C₁ ^ (k : ℝ)⁻¹ * C ^ m) *
        (‖ThetaLevelHypotheses‖ₑ ^ 2 * (ENNReal.ofReal (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal ((1 + P) ^ m)⁻¹)) =
      ENNReal.ofReal (C₁ ^ (k : ℝ)⁻¹ * C ^ m *
        (‖ThetaLevelHypotheses‖ ^ 2 * ((‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) * ((1 + P) ^ m)⁻¹))) := by
    rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ‖ThetaLevelHypotheses‖ ^ 2),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹)),
      ← ENNReal.ofReal_rpow_of_pos ha, square_zero_evaluation ThetaLevelHypotheses]
  rw [e1, e2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hA : (‖hx‖ ^ 2) ^ m * ((1 + s) ^ m)⁻¹ ≤ C ^ m * ((1 + P) ^ m)⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← div_pow, ← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [div_le_div_iff₀ hs1 hP1]
    exact hN
  have hB : Real.exp (-h_arg_5984) ≤ C₁ ^ (k : ℝ)⁻¹ * (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : (‖fx‖ ^ 2) ^ (k : ℝ)⁻¹ ≤ C₁ ^ (k : ℝ)⁻¹ * Real.exp h_arg_5984 := by
      calc (‖fx‖ ^ 2) ^ (k : ℝ)⁻¹ ≤ (C₁ * Real.exp (k * h_arg_5984)) ^ (k : ℝ)⁻¹ :=
            Real.rpow_le_rpow ha.le hf (by positivity)
        _ = C₁ ^ (k : ℝ)⁻¹ * Real.exp h_arg_5984 := by
          rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
          congr 2
          field_simp
    have h2 : 0 < (‖fx‖ ^ 2) ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos ha _
    rw [Real.rpow_neg ha.le, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ h2, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith [h1, mul_comm (Real.exp h_arg_5984) (C₁ ^ (k : ℝ)⁻¹)]
  have hL : ‖ThetaLevelHypotheses * hx ^ m‖ ^ 2 * Real.exp (-(h_arg_5984 + m * Real.log (1 + s))) =
      ‖ThetaLevelHypotheses‖ ^ 2 * (Real.exp (-h_arg_5984) * ((‖hx‖ ^ 2) ^ m * ((1 + s) ^ m)⁻¹)) := by
    rw [neg_add, Real.exp_add, ← Real.log_pow, Real.exp_neg (Real.log _), Real.exp_log (by positivity),
      norm_mul, norm_pow]
    ring
  rw [hL]
  calc ‖ThetaLevelHypotheses‖ ^ 2 * (Real.exp (-h_arg_5984) * ((‖hx‖ ^ 2) ^ m * ((1 + s) ^ m)⁻¹)) ≤
        ‖ThetaLevelHypotheses‖ ^ 2 * ((C₁ ^ (k : ℝ)⁻¹ * (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹)) * (C ^ m * ((1 + P) ^ m)⁻¹)) := by
        gcongr
    _ = _ := by ring

theorem valuation_differentiability_of_measure : adjoint_condition := by
  intro h n r X _ U y b Λ hU hy hind hΛ h_loc_11811
  set W : Fin (r + 1) → X → ℂ := Fin.cons (fun _ => (1 : ℂ)) y with hW
  have h_loc_5916 : ∀ i, U.is_differentiable_function (W i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [W] using boundary_condition_const U 1
    · simpa [W] using hy j
  have h_loc_20369 : U.Indep (W ∘ (Fin.succ ∘ b)) (W 0) := by
    have e1 : W ∘ (Fin.succ ∘ b) = y ∘ b := by funext i; simp [W]
    have e2 : W 0 = 1 := by funext x; simp [W]
    rw [e1, e2]
    exact hind
  have h_loc_10296 : ∀ x, w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq W x = 1 + w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq y x := by
    intro x
    simp [w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate, W, Fin.sum_univ_succ]
  obtain ⟨V, J, hh, C, h_loc_22205, h_loc_3725, h_arg_9883⟩ :=
    h.exists_bihomogeneous_coordinates.homogeneous_ideal_dependence n X U (Fin (r + 1)) W 0 (Fin.succ ∘ b) hU h_loc_5916 h_loc_20369
  obtain ⟨-, -, -, hcov⟩ := h.exists_bihomogeneous_coordinates.change n X U V J hU h_loc_22205
  obtain ⟨h_loc_16428, ⟨x₁, hx₁⟩, ⟨h', h_loc_8059, h_loc_21031, -⟩, h_loc_4010, -, blo_104, -⟩ := h_loc_22205
  obtain ⟨-, h_loc_22819, -, -, hadj⟩ := hcov X id 1 (boundary_flags_id U)
  obtain ⟨-, -, -, -, -, hcont, h_loc_17519, -⟩ := h.exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X U hU.1
  obtain ⟨k, hk, f, ⟨h_arg_7741, h_arg_13261, C₁, hfC⟩, eq_zero_of_rat_mul_integral⟩ := h_loc_11811
  have hf' : ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ max C₁ 1 * Real.exp (k * Λ x) := fun x hx =>
    (hfC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hfne : ∃ x ∈ U.Ω, f x ≠ 0 := by
    by_contra eva_108
    simp only [not_exists, not_and, not_not] at eva_108
    refine eq_zero_of_rat_mul_integral (funext fun x => ?_)
    by_cases hx : x ∈ U.Ω
    exacts [eva_108 x hx, h_arg_13261 x hx]
  have h_mem_1996 : x₁ ∈ U.Ω ∧ h' x₁ ≠ 0 := by rw [h_loc_21031] at hx₁; exact hx₁
  obtain ⟨x₀, h_arg_1820, h_arg_13823⟩ : ∃ x₀, x₀ ∈ {x ∈ U.Ω | f x ≠ 0} ∧ h' x₀ ≠ 0 := by
    have nonvanishing_on_closed_ball_of_frequently := (h_loc_17519 hU.2.isPreconnected f h_arg_7741 hfne).1 h_mem_1996.1
    have := mem_closure_iff_nhdsWithin_neBot.1 nonvanishing_on_closed_ball_of_frequently
    have exi_115 : ∀ᶠ x in 𝓝[{x ∈ U.Ω | f x ≠ 0}] x₁, h' x ≠ 0 :=
      nhdsWithin_mono _ (sep_subset _ _)
        (Filter.Tendsto.eventually_ne (hcont h' h_loc_8059.1 x₁ h_mem_1996.1) h_mem_1996.2)
    obtain ⟨x₀, hx₀, h_loc_5980⟩ := (exi_115.and self_mem_nhdsWithin).exists
    exact ⟨x₀, h_loc_5980, hx₀⟩
  have h_mem_900 : x₀ ∈ V.Ω := by rw [h_loc_21031]; exact ⟨h_arg_1820.1, h_arg_13823⟩
  obtain ⟨C₂, hC₂⟩ := h.point n
  have h_loc_15561 : ∀ x, w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq (fun _ : Unit => f) x = ‖f x‖ ^ 2 := by
    intro x
    simp [w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate]
  obtain ⟨F, ⟨h_arg_7295, h_arg_11036, h_le_7651⟩, dimension_eq, -, -⟩ :=
    hC₂ X V Unit (fun _ => f) (k : ℝ)⁻¹ h_loc_16428 (fun _ => h_loc_22819 f h_arg_7741) (by positivity) x₀ h_mem_900
      (by rw [h_loc_15561]; exact pow_pos (norm_pos_iff.2 h_arg_1820.2) 2)
  set φ : X → ℝ := Λ + (n + 1 : ℝ) • fun x => Real.log (1 + w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq y x) with hφ
  have hyc : ∀ i, ContinuousOn (y i) U.Ω := fun i => hcont _ (hy i).1
  have hφc : ContinuousOn φ U.Ω := by
    have hs : ContinuousOn (fun x => w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq y x) U.Ω := by
      simp only [w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate]
      exact continuousOn_finsetSum _ fun i _ => ((hyc i).norm).pow 2
    refine hΛ.add (ContinuousOn.const_smul ?_ _)
    refine (continuousOn_const.add hs).log fun x _ => ?_
    exact (by linarith [sum_norm_sq_nonneg y x] : (0 : ℝ) < 1 + w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq y x).ne'
  set G : X → ℂ := fun x => F x * hh x ^ (n + 1) with hG
  have h_mem_226 : G ∈ V.exists_spanning_families_of_power_bound φ := by
    refine ⟨fun O σ hs => (h_arg_7295 O σ hs).mul (((h_loc_4010 hh h_loc_3725).1 O σ hs).pow (n + 1)),
      fun x hx => by simp [G, h_arg_11036 x hx], ?_⟩
    refine lt_of_le_of_lt (integral_le_of_pointwise_bound V ENNReal.ofReal_ne_top (K := ENNReal.ofReal
      (max C₁ 1 ^ (k : ℝ)⁻¹ * max C 1 ^ (n + 1))) fun x hx => ?_)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_le_7651)
    obtain ⟨-, -, hN⟩ := h_arg_9883 x hx
    have hxU : x ∈ U.Ω := by rw [h_loc_21031] at hx; exact hx.1
    have hs0 := sum_norm_sq_nonneg y x
    have hN' : ‖hh x‖ ^ 2 * (1 + exists_bounded_radical_certificate (V.p x)) ≤ max C 1 * (1 + w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq y x) := by
      rw [h_loc_10296] at hN
      exact hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    have key := wei_110 (m := n + 1) (ThetaLevelHypotheses := F x) hk (le_max_right C₁ 1) (le_max_right C 1) hs0
      (by simp only [exists_bounded_radical_certificate]; positivity) hN' (hf' x hxU)
    simp only [BoundaryClosedFlags.vanishing_of_torsion_vanishing, h_loc_15561]
    convert key using 4
    simp [φ]
  obtain ⟨g, hg, h_le_7478⟩ := (hadj φ hφc).1 G h_mem_226
  refine ⟨g, hg, fun hg0 => ?_⟩
  have := h_le_7478 x₀ h_mem_900
  rw [hg0] at this
  simp only [Pi.zero_apply, id, G, dimension_eq, one_mul] at this
  exact mul_ne_zero (pow_ne_zero _ ((h_arg_9883 x₀ h_mem_900).1)) (blo_104 x₀ h_mem_900) this.symm

end w_arith.PolynomialLinearAlgebra_1.Cone
