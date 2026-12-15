import P.ExistsLocalEvaluationCharts_M18942

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace AnalyticDifferentiation_2

variable {X ι : Type} [TopologicalSpace X] [Fintype ι] {n : ℕ} {U : BoundaryClosedFlags X n} {f : ι → X → ℂ}

theorem finite_zero_set_on_line {Δ : MvPolynomial (Fin n) ℂ} {ξ : Space_1 n} (hξ : MvPolynomial.eval ξ Δ ≠ 0) (v : Space_1 n) :
    {s : ℂ | MvPolynomial.eval (ξ + s • v) Δ = 0}.Finite := by
  let P : Polynomial ℂ := MvPolynomial.aeval (fun i => Polynomial.C (ξ i) + Polynomial.C (v i) * Polynomial.X) Δ
  have hP : ∀ s : ℂ, P.eval s = MvPolynomial.eval (ξ + s • v) Δ := fun s => by
    simp only [P]
    clear hξ P
    induction Δ using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, mul_comm s]
  have h0 : P ≠ 0 := fun h => hξ (by simpa [h] using (hP 0).symm)
  simpa only [Polynomial.IsRoot, hP] using Polynomial.finite_setOfPred_isRoot h0

theorem exists_analytic_fiber_sum (sh : extend_family_off_zero_locus) (hU : U.radial_contraction_condition) (hf : ∀ i, U.DifferentiablePointGerm (f i)) (ξ v : Space_1 n) {s : ℂ}
    (hs : MvPolynomial.eval (ξ + s • v) U.Δ ≠ 0) : ∃ (k : ℕ) (g : Fin k → ℂ → ℂ), (∀ i, AnalyticAt ℂ (g i) s) ∧
      ∀ᶠ z in 𝓝 s, ∑ᶠ x ∈ U.exists_nearby_value_with_bounded_finset (ξ + z • v), sq_le_sum_norm_pow_sq f x = sq_le_sum_norm_pow_sq g z := by
  obtain ⟨r, hr, σ, -, h1, h2⟩ := exists_local_evaluation_charts sh hU hs
  have hl : Differentiable ℂ fun z : ℂ => ξ + z • v := by fun_prop
  have ho : IsOpen ((fun z : ℂ => ξ + z • v) ⁻¹' ball (ξ + s • v) r) := isOpen_ball.preimage hl.continuous
  have hm := ho.mem_nhds (show s ∈ _ from mem_ball_self hr)
  let e := Fintype.equivFin (Fin U.finrank_adjoin_le_card_of_galois_labels × ι)
  refine ⟨_, fun j z => f (e.symm j).2 (σ (e.symm j).1 (ξ + z • v)), fun j => ?_, ?_⟩
  · exact ((hf _ _ _ (h1 _)).comp hl.differentiableOn fun _ hz => hz).analyticAt hm
  · filter_upwards [hm] with z hz
    rw [finsum_eq_sum_of_bij_on (h2 _ hz)]
    simp only [sq_le_sum_norm_pow_sq, Hyperbolic_1.exists_bounded_radical_certificate]
    rw [e.symm.sum_comp fun j => ‖f j.2 (σ j.1 (ξ + z • v))‖ ^ 2, Fintype.sum_prod_type]

theorem fiber_norm_le_polynomial_growth (sh : extend_family_off_zero_locus) (hU : U.radial_contraction_condition) {m : ℕ} (hf : ∀ i, f i ∈ U.derivation_coordinate_valuation ((m : ℝ) • U.α))
    (ξ v : Space_1 n) : ∃ C : ℝ, ∀ s : ℂ, ∑ᶠ x ∈ U.exists_nearby_value_with_bounded_finset (ξ + s • v), sq_le_sum_norm_pow_sq f x ≤ C * (1 + ‖s‖ ^ 2) ^ m := by
  choose C hC using fun i => (hf i).2.2
  have hK : ∀ s : ℂ, 1 + exists_bounded_radical_certificate (ξ + s • v) ≤ (1 + 2 * exists_bounded_radical_certificate ξ + 2 * exists_bounded_radical_certificate v) * (1 + ‖s‖ ^ 2) := fun s => by
    have h := radical_bound_add_le ξ (s • v)
    rw [quadratic_value_smul_eq_sq_mul] at h
    nlinarith [hyperbolic_bound_nonneg v, mul_nonneg (hyperbolic_bound_nonneg ξ) (sq_nonneg ‖s‖), sq_nonneg ‖s‖]
  have hK₀ : 0 ≤ 1 + 2 * exists_bounded_radical_certificate ξ + 2 * exists_bounded_radical_certificate v := by linarith [hyperbolic_bound_nonneg ξ, hyperbolic_bound_nonneg v]
  refine ⟨U.finrank_adjoin_le_card_of_galois_labels * ((∑ i, |C i|) * (1 + 2 * exists_bounded_radical_certificate ξ + 2 * exists_bounded_radical_certificate v) ^ m), fun s => ?_⟩
  by_cases hs : MvPolynomial.eval (ξ + s • v) U.Δ = 0
  · rw [fiber_empty_of_discriminant_zero hU hs, finsum_mem_empty]
    positivity
  obtain ⟨r, hr, σ, -, h1, h2⟩ := exists_local_evaluation_charts sh hU hs
  have hm := mem_ball_self (x := ξ + s • v) hr
  rw [finsum_eq_sum_of_bij_on (h2 _ hm), mul_assoc, mul_assoc, ← mul_pow, Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ (∑ i, |C i| * ((1 + 2 * exists_bounded_radical_certificate ξ + 2 * exists_bounded_radical_certificate v) * (1 + ‖s‖ ^ 2)) ^ m)
    fun j _ => Finset.sum_le_sum fun i _ => ?_).trans_eq (by simp)
  have h := hC i _ ((h1 j).2.2 _ hm).1
  rw [Pi.smul_apply, smul_eq_mul, exp_mul_boundary_weight, ((h1 j).2.2 _ hm).2] at h
  have h0 := one_add_radical_bound_pos (ξ + s • v)
  exact h.trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ h0.le (hK s) m) (by positivity) (abs_nonneg _))

end AnalyticDifferentiation_2

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
