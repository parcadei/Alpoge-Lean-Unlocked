import P.ExistsBihomogeneousCoordinates_M86068

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

section Length
variable {ι : Type} [Fintype ι]

theorem hyperbolic_bound_nonneg (v : ι → ℂ) : 0 ≤ exists_bounded_radical_certificate v := Finset.sum_nonneg fun _ _ => by positivity

theorem one_le_one_add_radical_bound (v : ι → ℂ) : 1 ≤ 1 + exists_bounded_radical_certificate v := le_add_of_nonneg_right (hyperbolic_bound_nonneg v)

theorem one_add_radical_bound_pos (v : ι → ℂ) : 0 < 1 + exists_bounded_radical_certificate v := one_pos.trans_le (one_le_one_add_radical_bound v)

theorem continuous_complex_coordinate_function : Continuous (exists_bounded_radical_certificate : (ι → ℂ) → ℝ) := by
  unfold Hyperbolic_1.exists_bounded_radical_certificate
  fun_prop

theorem radical_bound_eq_zero_iff (v : ι → ℂ) : exists_bounded_radical_certificate v = 0 ↔ v = 0 := by
  unfold Hyperbolic_1.exists_bounded_radical_certificate
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity]
  simp [funext_iff]

theorem norm_sq_le_energy (v : ι → ℂ) (i : ι) : ‖v i‖ ^ 2 ≤ exists_bounded_radical_certificate v :=
  Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)

theorem norm_sq_le_coordinate_bound (v : ι → ℂ) : ‖v‖ ^ 2 ≤ exists_bounded_radical_certificate v := by
  rw [← Real.le_sqrt (norm_nonneg _) (hyperbolic_bound_nonneg v), pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  exact fun i => (Real.le_sqrt (norm_nonneg _) (hyperbolic_bound_nonneg v)).2 (norm_sq_le_energy v i)

theorem quadratic_sum_le_card_mul_norm_sq (v : ι → ℂ) : exists_bounded_radical_certificate v ≤ Fintype.card ι * ‖v‖ ^ 2 := by
  have h : ∀ i ∈ Finset.univ, ‖v i‖ ^ 2 ≤ ‖v‖ ^ 2 := fun i _ => by
    gcongr
    exact norm_le_pi_norm v i
  simpa [Hyperbolic_1.exists_bounded_radical_certificate] using Finset.sum_le_card_nsmul _ _ _ h

theorem quadratic_value_smul_eq_sq_mul (c : ℂ) (v : ι → ℂ) : exists_bounded_radical_certificate (c • v) = ‖c‖ ^ 2 * exists_bounded_radical_certificate v := by
  simp [Hyperbolic_1.exists_bounded_radical_certificate, mul_pow, Finset.mul_sum]

theorem radical_bound_add_le (v w : ι → ℂ) : exists_bounded_radical_certificate (v + w) ≤ 2 * exists_bounded_radical_certificate v + 2 * exists_bounded_radical_certificate w := by
  simp only [Hyperbolic_1.exists_bounded_radical_certificate, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : ‖(v + w) i‖ ^ 2 ≤ (‖v i‖ + ‖w i‖) ^ 2 := by
    gcongr
    exact norm_add_le _ _
  nlinarith [sq_nonneg (‖v i‖ - ‖w i‖)]

theorem radical_bound_comparison {v w : ι → ℂ} (h : ‖w - v‖ ≤ 1) :
    1 + exists_bounded_radical_certificate w ≤ (2 * Fintype.card ι + 2) * (1 + exists_bounded_radical_certificate v) := by
  have h1 := radical_bound_add_le v (w - v)
  have h2 := quadratic_sum_le_card_mul_norm_sq (w - v)
  have h3 : ‖w - v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
  have h4 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [add_sub_cancel] at h1
  nlinarith [hyperbolic_bound_nonneg v, mul_nonneg h4 (hyperbolic_bound_nonneg v), mul_le_mul_of_nonneg_left h3 h4]

end Length

variable {n : ℕ}

theorem differentiable_mv_polynomial_eval (Q : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ξ : Space_1 n => MvPolynomial.eval ξ Q := by
  simp only [MvPolynomial.eval_eq']
  fun_prop

theorem is_open_polynomial_nonvanishing (Q : MvPolynomial (Fin n) ℂ) : IsOpen {ξ : Space_1 n | MvPolynomial.eval ξ Q ≠ 0} :=
  isOpen_ne_fun (differentiable_mv_polynomial_eval Q).continuous continuous_const

theorem exists_nonzero_multihomogeneous_eval {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) : ∃ ξ : Space_1 n, MvPolynomial.eval ξ Q ≠ 0 := by
  by_contra! h
  exact hQ (MvPolynomial.funext fun ξ => by simpa using h ξ)

theorem dense_eval_ne_zero {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) :
    Dense {ξ : Space_1 n | MvPolynomial.eval ξ Q ≠ 0} := by
  obtain ⟨h_loc_13854, h₀⟩ := exists_nonzero_multihomogeneous_eval hQ
  have ha : AnalyticOnNhd ℂ (fun ξ : Space_1 n => MvPolynomial.eval ξ Q) univ := AnalyticOnNhd.eval_mvPolynomial Q
  intro ξ
  rw [mem_closure_iff_frequently]
  intro h
  exact h₀ (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ ξ)
    (h.mono fun ζ hζ => by simpa using hζ) (mem_univ h_loc_13854))

private theorem exists_polynomial_growth_bound_5 (Q : MvPolynomial (Fin n) ℂ) :
    ∃ C > (0 : ℝ), ∀ ξ : Space_1 n, ‖MvPolynomial.eval ξ Q‖ ≤ C * √(1 + exists_bounded_radical_certificate ξ) ^ Q.totalDegree := by
  refine ⟨∑ d ∈ Q.support, ‖Q.coeff d‖ + 1, by positivity, fun ξ => ?_⟩
  have h1 : 1 ≤ √(1 + exists_bounded_radical_certificate ξ) := Real.one_le_sqrt.2 (one_le_one_add_radical_bound ξ)
  have h2 : ∀ i, ‖ξ i‖ ≤ √(1 + exists_bounded_radical_certificate ξ) := fun i =>
    Real.le_sqrt_of_sq_le (by linarith [norm_sq_le_energy ξ i])
  calc ‖MvPolynomial.eval ξ Q‖ ≤ ∑ d ∈ Q.support, ‖Q.coeff d‖ * √(1 + exists_bounded_radical_certificate ξ) ^ Q.totalDegree := by
        rw [MvPolynomial.eval_eq]
        refine norm_sum_le_of_le _ fun d hd => ?_
        rw [norm_mul, norm_prod]
        gcongr
        calc ∏ i ∈ d.support, ‖ξ i ^ d i‖ ≤ ∏ i ∈ d.support, √(1 + exists_bounded_radical_certificate ξ) ^ d i := by
              simp only [norm_pow]
              gcongr with i
              exact h2 i
          _ ≤ _ := by
              rw [Finset.prod_pow_eq_pow_sum]
              exact pow_le_pow_right₀ h1 (MvPolynomial.le_totalDegree hd)
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        gcongr
        linarith

theorem exists_polynomial_norm_bound (Q : MvPolynomial (Fin n) ℂ) :
    ∃ C > (0 : ℝ), ∀ ξ : Space_1 n, ‖MvPolynomial.eval ξ Q‖ ≤ C * (1 + exists_bounded_radical_certificate ξ) ^ Q.totalDegree := by
  obtain ⟨C, hC, h⟩ := exists_polynomial_growth_bound_5 Q
  refine ⟨C, hC, fun ξ => (h ξ).trans ?_⟩
  gcongr
  exact Real.sqrt_le_self_iff.2 (Or.inr (one_le_one_add_radical_bound ξ))

theorem exists_countable_ball_cover {O : Set (Space_1 n)} (hO : IsOpen O) :
    ∃ (c : ℕ → Space_1 n) (r : ℕ → ℝ), ⋃ k, ball (c k) (r k) = O := by
  obtain ⟨T, hT, hU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : {z : Space_1 n × ℝ // ball z.1 z.2 ⊆ O} => ball z.1.1 z.1.2) fun _ => isOpen_ball
  let z₀ : {z : Space_1 n × ℝ // ball z.1 z.2 ⊆ O} := ⟨(0, 0), by simp⟩
  obtain ⟨e, he⟩ := (hT.insert z₀).exists_eq_range (insert_nonempty _ _)
  refine ⟨fun k => (e k).1.1, fun k => (e k).1.2, subset_antisymm (iUnion_subset fun k => (e k).2) fun ξ hξ => ?_⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hO ξ hξ
  have hm : ξ ∈ ⋃ z ∈ T, ball z.1.1 z.1.2 := hU ▸ mem_iUnion.2 ⟨⟨(ξ, r), hb⟩, mem_ball_self hr⟩
  obtain ⟨z, hz, h_loc_25149⟩ := mem_iUnion₂.1 hm
  obtain ⟨k, rfl⟩ : z ∈ range e := he ▸ mem_insert_of_mem _ hz
  exact mem_iUnion.2 ⟨k, h_loc_25149⟩

theorem boundary_weight_nonneg {X : Type} (U : BoundaryClosedFlags X n) (x : X) : 0 ≤ U.α x := Real.log_nonneg (one_le_one_add_radical_bound _)

theorem exp_mul_boundary_weight {X : Type} (U : BoundaryClosedFlags X n) (m : ℕ) (x : X) :
    Real.exp (m * U.α x) = (1 + exists_bounded_radical_certificate (U.p x)) ^ m := by
  rw [Real.exp_nat_mul, BoundaryClosedFlags.α, Real.exp_log (one_add_radical_bound_pos _)]

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
