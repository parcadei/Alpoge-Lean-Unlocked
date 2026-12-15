import P.RelationCountingBound_M57774
import P.SummableNormThetaDerivative_M50379

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion

open MvPolynomial

namespace theta_polynomial_linearity_and_product_formula

variable {g M : ℕ}

def polynomial_theta_series_summand (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M × Der_100 g M)
    (P : MvPolynomial (Fin g) ℂ) (n : (Fin g → ℤ) × (Fin g → ℤ)) : ℂ :=
  eval (fun j => ((n.1 j + ((c.1.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) + Complex.I * ((n.2 j + ((c.2.1 j : ℕ) : ℝ) / M : ℝ) : ℂ))
      P *
    theta_series_lattice_term τ (fun j => ((c.1.2 j : ℕ) : ℂ) / M) (fun j => n.1 j + ((c.1.1 j : ℕ) : ℝ) / M) *
    theta_series_lattice_term τ (fun j => ((c.2.2 j : ℕ) : ℂ) / M) (fun j => n.2 j + ((c.2.1 j : ℕ) : ℝ) / M)

theorem theta_polynomial_value_eq_tsum (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M × Der_100 g M)
    (P : MvPolynomial (Fin g) ℂ) : theta_polynomial_value τ c P = ∑' n, polynomial_theta_series_summand τ c P n := rfl

def weighted_theta_series_term (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (e : Der_100 g M) (n : Fin g → ℤ) : ℂ :=
  weighted_degree_1 s (fun j => n j + ((e.1 j : ℕ) : ℝ) / M) *
    theta_series_lattice_term τ (fun j => ((e.2 j : ℕ) : ℂ) / M) (fun j => n j + ((e.1 j : ℕ) : ℝ) / M)

theorem theta_term_multiset_prod (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (e : Der_100 g M) :
    theta_partial_derivative s M τ 0 e = ∑' n, weighted_theta_series_term s τ e n := by
  unfold theta_partial_derivative theta_multiderivative_term weighted_theta_series_term
  simp only [Pi.zero_apply, zero_add]

theorem summable_norm_theta_series_term (s : Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    (e : Der_100 g M) : Summable fun n => ‖weighted_theta_series_term s τ e n‖ :=
  summable_norm_theta_derivative s hτ _ _

theorem theta_polynomial_prod_vars {ι : Type} [DecidableEq ι] (s : Finset ι) (l : ι → Fin g)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M × Der_100 g M) (n : (Fin g → ℤ) × (Fin g → ℤ)) :
    polynomial_theta_series_summand τ c (∏ i ∈ s, X (l i)) n = ∑ t ∈ s.powerset, Complex.I ^ (s \ t).card *
      (weighted_theta_series_term (t.val.map l) τ c.1 n.1 * weighted_theta_series_term ((s \ t).val.map l) τ c.2 n.2) := by
  simp only [polynomial_theta_series_summand, weighted_theta_series_term, map_prod, eval_X]
  rw [Finset.prod_add, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp only [weighted_degree_1, Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod]
  ring

theorem summable_theta_variable_product {ι : Type} [DecidableEq ι] (s : Finset ι) (l : ι → Fin g)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (c : Der_100 g M × Der_100 g M) :
    Summable (polynomial_theta_series_summand τ c (∏ i ∈ s, X (l i))) := by
  rw [funext (theta_polynomial_prod_vars s l τ c)]
  exact summable_sum fun t _ => (summable_mul_of_summable_norm (summable_norm_theta_series_term _ hτ _)
    (summable_norm_theta_series_term _ hτ _)).mul_left _

theorem theta_polynomial_add (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M × Der_100 g M)
    (P Q : MvPolynomial (Fin g) ℂ) : polynomial_theta_series_summand τ c (P + Q) = polynomial_theta_series_summand τ c P + polynomial_theta_series_summand τ c Q := by
  funext n
  simp only [polynomial_theta_series_summand, map_add, Pi.add_apply]
  ring

theorem theta_polynomial_const_mul (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M × Der_100 g M)
    (a : ℂ) (P : MvPolynomial (Fin g) ℂ) : polynomial_theta_series_summand τ c (C a * P) = fun n => a * polynomial_theta_series_summand τ c P n := by
  funext n
  simp only [polynomial_theta_series_summand, map_mul, eval_C]
  ring

theorem monomial_eq_constant_mul_product (m : Fin g →₀ ℕ) (a : ℂ) :
    monomial m a = C a * ∏ i ∈ Finset.univ.sigma fun j => Finset.range (m j), X (R := ℂ) i.1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finset.prod_sigma]
  simp only [Finset.prod_const, Finset.card_range]

theorem summable_polynomial_theta {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    (c : Der_100 g M × Der_100 g M) (P : MvPolynomial (Fin g) ℂ) :
    Summable (polynomial_theta_series_summand τ c P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [monomial_eq_constant_mul_product, theta_polynomial_const_mul]
    exact (summable_theta_variable_product _ _ hτ c).mul_left a
  | add P Q hP hQ =>
    rw [theta_polynomial_add]
    exact hP.add hQ

end theta_polynomial_linearity_and_product_formula

open theta_polynomial_linearity_and_product_formula in
theorem theta_monomial_powerset_expansion : theta_polynomial_linearity_and_product_formula := by
  intro g M τ c hτ
  refine ⟨⟨fun P Q => ?_, fun a P => ?_⟩, fun ι _ s l => ?_⟩
  · rw [theta_polynomial_value_eq_tsum, theta_polynomial_value_eq_tsum, theta_polynomial_value_eq_tsum, theta_polynomial_add]
    exact (summable_polynomial_theta hτ c P).tsum_add (summable_polynomial_theta hτ c Q)
  · rw [theta_polynomial_value_eq_tsum, theta_polynomial_value_eq_tsum, smul_eq_C_mul, theta_polynomial_const_mul, smul_eq_mul]
    exact tsum_mul_left
  · rw [theta_polynomial_value_eq_tsum, funext (theta_polynomial_prod_vars s l τ c)]
    rw [Summable.tsum_finsetSum fun t _ => (summable_mul_of_summable_norm (summable_norm_theta_series_term _ hτ _)
      (summable_norm_theta_series_term _ hτ _)).mul_left _]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [tsum_mul_left, theta_term_multiset_prod, theta_term_multiset_prod,
      tsum_mul_tsum_of_summable_norm (summable_norm_theta_series_term _ hτ _) (summable_norm_theta_series_term _ hτ _)]

end w_arith.AbelianHeights_1.GradedOperatorExpansion
