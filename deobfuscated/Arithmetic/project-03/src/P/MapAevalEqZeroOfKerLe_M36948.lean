import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace smooth_curve_analytic_condition

open Module IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def map_aeval_eq_zero_of_ker_le (τ : ValuationSubring K → K) (m : ℕ) : Submodule k K where
  carrier := {y | ∀ Q : ValuationSubring K, Over k Q → τ Q ^ m * y ∈ Q}
  add_mem' := fun {a b} ha hb Q hQ => by
    rw [mul_add]; exact add_mem (ha Q hQ) (hb Q hQ)
  zero_mem' := fun Q _ => by simp
  smul_mem' := fun c a ha Q hQ => by
    show τ Q ^ m * (c • a) ∈ Q
    rw [Algebra.smul_def, mul_left_comm]; exact mul_mem (hQ c) (ha Q hQ)

theorem exists_finite_eval_expansion {τ : ValuationSubring K → K} {m : ℕ} {y : K} :
    y ∈ map_aeval_eq_zero_of_ker_le (k := k) τ m ↔ ∀ Q : ValuationSubring K, Over k Q → τ Q ^ m * y ∈ Q := Iff.rfl

theorem tangent_submodule_eq_linearized_chart (τ : ValuationSubring K → K) (m : ℕ) : exists_tangent_submodule k τ m = map_aeval_eq_zero_of_ker_le τ m :=
  Submodule.span_eq (map_aeval_eq_zero_of_ker_le τ m)

theorem presentation_support_restriction (Q : ValuationSubring K) {t a : K} (ht : t ≠ 0)
    (h : Q.valuation (t * a) ≤ Q.valuation t) : a ∈ Q := by
  rw [← Q.valuation_le_one_iff]
  rw [map_mul] at h
  have h0 : Q.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  calc Q.valuation a = (Q.valuation t)⁻¹ * (Q.valuation t * Q.valuation a) := by
        rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    _ ≤ (Q.valuation t)⁻¹ * Q.valuation t := by gcongr
    _ = 1 := inv_mul_cancel₀ h0

theorem exists_adjoin_coeffs_of_valuation_cover (Q : ValuationSubring K) {t y : K} (n : ℕ) (ht : t ∈ Q)
    (hn : ¬ Q.valuation t < 1) (h : t ^ (n + 1) * y ∈ Q) : t ^ n * y ∈ Q := by
  have h1 : Q.valuation t = 1 := le_antisymm ((Q.valuation_le_one_iff _).2 ht) (not_lt.1 hn)
  rw [← Q.valuation_le_one_iff] at h ⊢
  simpa [map_mul, map_pow, h1] using h

theorem exists_valuation_adapted_coordinates (halg : ∀ f : K, (∀ W : ValuationSubring K, Over k W → f ∈ W) → IsAlgebraic k f)
    [FiniteDimensional k (algebraicClosure k K)] (τ : ValuationSubring K → K) :
    FiniteDimensional k (map_aeval_eq_zero_of_ker_le (k := k) τ 0) ∧
      finrank k (map_aeval_eq_zero_of_ker_le (k := k) τ 0) ≤ finrank k (algebraicClosure k K) := by
  let g : map_aeval_eq_zero_of_ker_le (k := k) τ 0 →ₗ[k] algebraicClosure k K :=
    { toFun := fun y => ⟨y.1, mem_algebraicClosure_iff.2 (halg _ fun W hW => by
        simpa using exists_finite_eval_expansion.1 y.2 W hW)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hg : Function.Injective g := fun a b h =>
    Subtype.ext (congrArg (fun z : algebraicClosure k K => (z : K)) h)
  exact ⟨Module.Finite.of_injective g hg, LinearMap.finrank_le_finrank_of_injective hg⟩

theorem con_101
    (hball : ∀ W : ValuationSubring K, Over k W → ∀ t f : K,
      f ∈ exists_ball_differentiable_scaled_chart k W t ↔ W.valuation f ≤ W.valuation t)
    (hfd : ∀ W : ValuationSubring K, Over k W → ∀ t : K, t ≠ 0 →
      FiniteDimensional k (Quot (exists_ball_differentiable_scaled_chart k W 1) (exists_ball_differentiable_scaled_chart k W t)))
    (τ : ValuationSubring K → K) (S : Finset (ValuationSubring K)) (hτ : local_derivation_condition_1 k τ S)
    (m : ℕ) [FiniteDimensional k (map_aeval_eq_zero_of_ker_le (k := k) τ m)] :
    FiniteDimensional k (map_aeval_eq_zero_of_ker_le (k := k) τ (m + 1)) ∧
      finrank k (map_aeval_eq_zero_of_ker_le (k := k) τ (m + 1)) ≤
        finrank k (map_aeval_eq_zero_of_ker_le (k := k) τ m) + ∑ Q ∈ S, finrank_quotient_eq_index k Q (τ Q) := by
  classical
  have hS : ∀ Q ∈ S, Over k Q := hτ.1
  have combine_arithmetic_bounds : ∀ Q : ValuationSubring K, Over k Q → ∀ y ∈ map_aeval_eq_zero_of_ker_le (k := k) τ (m + 1),
      τ Q ^ (m + 1) * y ∈ exists_ball_differentiable_scaled_chart k Q 1 := by
    intro Q hQ y hy
    rw [hball Q hQ, map_one, Q.valuation_le_one_iff]
    exact exists_finite_eval_expansion.1 hy Q hQ
  let g : ∀ Q : S, map_aeval_eq_zero_of_ker_le (k := k) τ (m + 1) →ₗ[k] Quot (exists_ball_differentiable_scaled_chart k Q.1 1) (exists_ball_differentiable_scaled_chart k Q.1 (τ Q.1)) :=
    fun Q => ((exists_ball_differentiable_scaled_chart k Q.1 (τ Q.1)).submoduleOf (exists_ball_differentiable_scaled_chart k Q.1 1)).mkQ ∘ₗ
      LinearMap.codRestrict (exists_ball_differentiable_scaled_chart k Q.1 1)
        (LinearMap.mulLeft k (τ Q.1 ^ (m + 1)) ∘ₗ (map_aeval_eq_zero_of_ker_le (k := k) τ (m + 1)).subtype)
        (fun y => combine_arithmetic_bounds Q.1 (hS Q.1 Q.2) y.1 y.2)
  let f := LinearMap.pi g
  have : ∀ Q : S, FiniteDimensional k (Quot (exists_ball_differentiable_scaled_chart k Q.1 1) (exists_ball_differentiable_scaled_chart k Q.1 (τ Q.1))) :=
    fun Q => hfd Q.1 (hS Q.1 Q.2) _ (hτ.2 Q.1 (hS Q.1 Q.2)).1
  have exists_det_difference_representation : ∀ y ∈ LinearMap.ker f, (y : K) ∈ map_aeval_eq_zero_of_ker_le (k := k) τ m := by
    intro y hy
    rw [exists_finite_eval_expansion]
    intro Q hQ
    by_cases h_lt_508 : Q ∈ S
    · have h1 : g ⟨Q, h_lt_508⟩ y = 0 := congrFun (LinearMap.mem_ker.1 hy) ⟨Q, h_lt_508⟩
      have h2 : τ Q ^ (m + 1) * (y : K) ∈ exists_ball_differentiable_scaled_chart k Q (τ Q) := by
        simp only [g, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero] at h1
        exact h1
      rw [hball Q hQ, pow_succ', mul_assoc] at h2
      exact presentation_support_restriction Q (hτ.2 Q hQ).1 h2
    · exact exists_adjoin_coeffs_of_valuation_cover Q m (hτ.2 Q hQ).2.1 (fun h => h_lt_508 ((hτ.2 Q hQ).2.2.1 h)) (exists_finite_eval_expansion.1 y.2 Q hQ)
  let e : LinearMap.ker f →ₗ[k] map_aeval_eq_zero_of_ker_le (k := k) τ m :=
    { toFun := fun y => ⟨y.1.1, exists_det_difference_representation y.1 y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : Function.Injective e := fun a b h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : map_aeval_eq_zero_of_ker_le (k := k) τ m => (z : K)) h))
  have : FiniteDimensional k (LinearMap.ker f) := Module.Finite.of_injective e he
  have : FiniteDimensional k (map_aeval_eq_zero_of_ker_le (k := k) τ (m + 1)) := by
    refine Module.finite_def.2
      (Submodule.fg_of_fg_map_of_fg_inf_ker f (IsNoetherian.noetherian _) ?_)
    rw [top_inf_eq]
    exact Module.Finite.iff_fg.1 inferInstance
  refine ⟨inferInstance, ?_⟩
  have hr := LinearMap.finrank_range_add_finrank_ker f
  have h1 : finrank k (LinearMap.range f) ≤ ∑ Q ∈ S, finrank_quotient_eq_index k Q (τ Q) := by
    calc finrank k (LinearMap.range f)
        ≤ finrank k (∀ Q : S, Quot (exists_ball_differentiable_scaled_chart k Q.1 1) (exists_ball_differentiable_scaled_chart k Q.1 (τ Q.1))) :=
          Submodule.finrank_le _
      _ = ∑ Q : S, finrank k (Quot (exists_ball_differentiable_scaled_chart k Q.1 1) (exists_ball_differentiable_scaled_chart k Q.1 (τ Q.1))) :=
          Module.finrank_pi_fintype k
      _ = ∑ Q ∈ S, finrank_quotient_eq_index k Q (τ Q) := Finset.sum_coe_sort S (fun Q => finrank_quotient_eq_index k Q (τ Q))
  have h2 : finrank k (LinearMap.ker f) ≤ finrank k (map_aeval_eq_zero_of_ker_le (k := k) τ m) :=
    LinearMap.finrank_le_finrank_of_injective he
  omega

end smooth_curve_analytic_condition

theorem smooth_curve_analytic_condition : counting_profile_of_arithmetic_product := by
  intro exists_finsupp_finite_place_exponents k K _ _ _ _ hK
  obtain ⟨-, halg, nonvanishing_on_closed_ball_of_frequently, hW⟩ := exists_finsupp_finite_place_exponents k K hK
  have := nonvanishing_on_closed_ball_of_frequently
  refine ⟨Module.finrank k (algebraicClosure k K), fun τ S m hτ => ?_⟩
  rw [smooth_curve_analytic_condition.tangent_submodule_eq_linearized_chart]
  have hball : ∀ W : ValuationSubring K, Over k W → ∀ t f : K,
      f ∈ exists_ball_differentiable_scaled_chart k W t ↔ W.valuation f ≤ W.valuation t := fun W hW' t f => ((hW W hW').2 t).1 f
  have hfd : ∀ W : ValuationSubring K, Over k W → ∀ t : K, t ≠ 0 →
      FiniteDimensional k (Quot (exists_ball_differentiable_scaled_chart k W 1) (exists_ball_differentiable_scaled_chart k W t)) := fun W hW' t ht =>
    ((hW W hW').2 t).2 ht
  induction m with
  | zero =>
    have h0 := smooth_curve_analytic_condition.exists_valuation_adapted_coordinates (fun f h => (halg f).1 h) τ
    exact ⟨h0.1, by simpa using h0.2⟩
  | succ n ih =>
    have := ih.1
    obtain ⟨h1, h2⟩ := smooth_curve_analytic_condition.con_101 hball hfd τ S hτ n
    refine ⟨h1, ?_⟩
    rw [add_mul, one_mul]
    have := ih.2
    omega

end w_arith.SmoothCurve_1
