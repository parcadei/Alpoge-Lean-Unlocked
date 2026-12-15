import P.AnalyticOnNhdValue_M80089
import P.ApproximationOfScaledPow_M28528

namespace ArithmeticAnalysis

open NumberFieldEmbeddings_1

private theorem ele_100.is_algebraic_of_null_ratios {n : ℕ} {z : ℂ} (h : ele_100 n z) : IsAlgebraic ℚ z := by
  obtain ⟨l, -, hl, rfl⟩ := h
  refine (IsIntegral.multiset_sum fun ζ hζ => ?_).isAlgebraic
  obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (hl ζ hζ)
  exact IsIntegral.of_pow hk (e ▸ isIntegral_one)

theorem System.exists_nonvanishing_cone_polynomial {σ ι S κ : Type} [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ}
    (X : System σ ι S B) {y : κ → ι} {f : ι} {l : κ} (hκ : Fintype.card κ ≤ B) (hy : X.admissible_index_map y)
    (hl : X.Dominates_1 y (y l)) (eva_108 : ∃ p ∈ X.con_100, p (y l) ≠ 0) {C : ℝ}
    (bound : ∀ s, ∀ ξ ∈ X.reduced, ‖X.value s ξ f‖ ≤ C * ‖X.value s ξ ∘ y‖) :
    polynomial_dependence_on X.con_100 (fun p => p ∘ y) fun p => p f := by
  obtain ⟨p₀, hp₀, h₀⟩ := eva_108
  obtain ⟨G, h₁, h₂, h₃⟩ := cone_estimate_of_smul_closed (τ := Option σ) (E := ℂ × (σ → ℂ))
    (T := X.add_102 y f) (by simp [add_comm]) (r := polynomial_size_majorant B) (C := C) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ d hd
      exact ⟨_, ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, rfl⟩, by funext o; simp [mul_assoc]⟩)
    (System.exists_analytic_parametrization X.analytic_on_nhd_value hy hl) (o := some l) ⟨_, ⟨p₀, hp₀, rfl⟩, h₀⟩
    (System.mem_pairing_cone_of_ne_zero X.analytic_on_nhd_value (some l) hl) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, -, rfl⟩, rfl⟩
      obtain ⟨s', coordinate_values, h_loc_11991, d, -, e⟩ := X.reduce s ξ hξ
      rw [e, smul_smul]
      change ‖(c * d) • X.value s' coordinate_values f‖ ≤ C * ‖(c * d) • (X.value s' coordinate_values ∘ y)‖
      rw [norm_smul, norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bound s' coordinate_values h_loc_11991) (norm_nonneg _))
    (System.eva_109 X.analytic_on_nhd_value) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := coordinate_power_condition_holds σ ι S B X (L ∘ₗ LinearMap.funLeft ℂ ℂ fun o : Option κ => o.elim f y)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  obtain ⟨Q, k₁, k₂, k₃, k₄⟩ := X.homogeneous_polynomial_bound_of_card_le ⟨p₀, hp₀⟩ (fun o : Option κ => o.elim f y)
    (by simpa using hκ) (P := G) h₁ (fun p hp => h₃ _ ⟨p, hp, rfl⟩) (e := Finsupp.single none (polynomial_size_majorant B)) h₂
  refine polynomial_dependence_on.vanishing_of_algebraic_coeffs k₁ k₂ (fun d => (k₃ d).is_algebraic_of_null_ratios) fun p hp => ?_
  refine Eq.trans (congrArg (fun x => MvPolynomial.eval x Q) (funext fun o => ?_)) (k₄ p hp)
  cases o <;> rfl

end ArithmeticAnalysis
