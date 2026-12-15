import P.MapSubSumZsmul_M18206
set_option autoImplicit false

namespace UniformPoints_1.UniformValuationBounds.C
open UniformBounds_1 UniformBounds_1.RestrictedValuations.SiegelGeneratorStep ValuedFieldExtensions_3.DifferentialGeneratingSystem.J
theorem reduction_compatible_div {L S : Type} [Field L] [Field S] {O : ValuationSubring L} {φ : O →+* S} (lo : IsLocalHom φ) {a a' : L} {b b' : S}
    (h : ReductionCompatible φ a b) (h' : ReductionCompatible φ a' b') (n : b' ≠ 0) : ReductionCompatible φ (a / a') (b / b') := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨m', rfl⟩ := h'
  obtain ⟨v, e⟩ := (lo.1 _ n.isUnit).exists_right_inv
  have e1 : a / a' = a * v := by rw [div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right (congrArg Subtype.val e : a' * v = 1)]
  have e2 := congrArg φ e
  rw [map_mul, map_one] at e2
  rw [e1, div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right e2, ← map_mul]
  exact ⟨mul_mem m v.2, rfl⟩
theorem hypersurface_bound_of_jacobian {S τ : Type} [Field S] [Fintype τ] {v : τ → S} (n : ∀ i, v i ≠ 0) (γ : τ → ℕ) (g P J : S) {θ : S} (exists_theta_ne_zero : θ ≠ 0) (r : ℕ) :
    g / (∏ i, v i) * ∏ i, v i = g ∧ g ^ r * P / (∏ i, v i ^ γ i) * (J / ∏ i, v i) / θ * θ = g ^ r * P / (∏ i, v i ^ (γ i + 1)) * J ∧
      g / (∏ i, v i) * J = g * (J / ∏ i, v i) := by
  refine ⟨div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun i _ => n i), ?_, by ring⟩
  simp only [div_mul_cancel₀ _ exists_theta_ne_zero, pow_succ, Finset.prod_mul_distrib]
  ring
variable (finite_bound_of_analytic_condition : etale_solution_closure_laws) {k L σ : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] {u : σ → L} {E : σ → Derivation k L L}
  (f : OrthogonalTripotentDecomposition u E) {U : ValuationSubring L} (d : DualDerivationBasis k U) {Θ a b m : L} (h_ne_zero_998 : Θ ≠ 0) (polynomial_family_relation_of_det_bound : ∀ g, EtaleSolution E U 1 g 1 → U.valuation g ≤ U.valuation Θ) {n r : ℕ}
  (H : ∀ β ≠ (0 : L), U.valuation a < U.valuation β ^ n ∨ U.valuation a ≤ U.valuation β ^ n ∧ EtaleSolution E U 1 (b * Θ) (U.valuation β ^ r) →
    EtaleSolution E U 1 m (U.valuation β))
include finite_bound_of_analytic_condition f d h_ne_zero_998 polynomial_family_relation_of_det_bound
theorem exi_122 {β : L} (h_ne_zero_720 : β ≠ 0) (h : EtaleSolution E U 1 m (U.valuation β)) : U.valuation (m / Θ) ≤ U.valuation β := by
  have p := (Valuation.pos_iff U.valuation).2 h_ne_zero_720
  have := polynomial_family_relation_of_det_bound _ (((finite_bound_of_analytic_condition k L f.fg σ u E f U d).2.2 _ _ _ h).2.2 β⁻¹ 1 (by rw [map_inv₀, inv_mul_cancel₀ p.ne']))
  rw [map_mul, map_inv₀, inv_mul_le_iff₀ p] at this
  rwa [map_div₀, div_le_iff₀ ((Valuation.pos_iff _).2 h_ne_zero_998)]
include H
theorem evr_100 {γ : U.ValueGroup} (h_ne_zero_397 : γ ≠ 0) (h : U.valuation a < γ ^ n) : U.valuation (m / Θ) ≤ γ := by
  obtain ⟨β, rfl⟩ := U.valuation_surjective γ
  have h_ne_zero_720 := (Valuation.ne_zero_iff _).1 h_ne_zero_397
  exact exi_122 finite_bound_of_analytic_condition f d h_ne_zero_998 polynomial_family_relation_of_det_bound h_ne_zero_720 (H β h_ne_zero_720 (.inl h))
theorem blm_100 (dvd_of_locally_bounded_ratio : valuation_comparison_principle_1) (n0 : 0 < n) {γ : U.ValueGroup} (h_ne_zero_397 : γ ≠ 0) (h : U.valuation a ≤ γ ^ n) (h' : U.valuation b ≤ γ ^ r) :
    U.valuation (m / Θ) ≤ γ := by
  obtain ⟨β, rfl⟩ := U.valuation_surjective γ
  have h_ne_zero_720 := (Valuation.ne_zero_iff _).1 h_ne_zero_397
  obtain ⟨-, shifted_commutator_sandwich_eq_zero, mul_106⟩ := finite_bound_of_analytic_condition k L f.fg σ u E f U d
  by_cases c : EtaleSolution E U 1 Θ 1
  · exact exi_122 finite_bound_of_analytic_condition f d h_ne_zero_998 polynomial_family_relation_of_det_bound h_ne_zero_720 (H β h_ne_zero_720 (.inr ⟨h, (mul_106 _ _ _ c).2.2 b _ (by rwa [mul_one])⟩))
  obtain ⟨z, i, exists_monic_division_degree_bound, un⟩ := (dvd_of_locally_bounded_ratio k L f.fg σ u E f U d).resolve_left fun x => c (x Θ)
  have p := (Valuation.pos_iff U.valuation).2 un.1
  have q := (Valuation.pos_iff U.valuation).2 h_ne_zero_998
  have t := H (β / z i) (div_ne_zero h_ne_zero_720 un.1) (.inl (h.trans_lt (pow_lt_pow_left₀ (by
    rw [map_div₀, lt_div_iff₀ p]
    exact mul_lt_of_lt_one_right (zero_lt_iff.2 h_ne_zero_397) un.2.1) zero_le n0.ne')))
  rw [shifted_commutator_sandwich_eq_zero z i _ _ _ exists_monic_division_degree_bound un, pow_one] at c t
  rw [one_mul, not_le] at c
  have s := un.2.2 (eval_complexity_bound E z / Θ) (by rwa [map_div₀, div_lt_one₀ q])
  rw [map_div₀, div_le_iff₀ q] at s
  rw [map_div₀, div_le_iff₀ q]
  refine (t.trans (mul_le_mul_right s _)).trans_eq ?_
  rw [map_div₀, ← mul_assoc, div_mul_cancel₀ _ p.ne']
end UniformPoints_1.UniformValuationBounds.C
