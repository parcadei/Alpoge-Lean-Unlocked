module
public import P.WittCharacter_M62172
import P.LocalImplicitFunctionEstimate_M53441

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K]

variable (p) in
def polynomial_threshold_ideal (c : ℝ) (Q : Pol_101 K dep) : Ideal (Pol_101 K dep) :=
  Ideal.span {x | ∃ I : Mat_100 dep, finrank_adjoin_le_card_of_galois_labels p 1 I ≤ c ∧ x = D p K I Q}

theorem exists_nonzero_weighted_polynomial [CharP K p] [Infinite K] {y : RelationTerm dep} (hy : y.1.2 + 1 = dep y.1.1)
    (hy0 : y.1.2 ≠ 0)
    {Q : Pol_101 K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ weighted_polynomial_subspace p dep K 1 γ) (hp : γ < p) :
    ∃ Q₁ γ₁, Q₁ ≠ 0 ∧ Q₁ ∈ weighted_polynomial_subspace p dep K 1 γ₁ ∧ γ₁ ≤ (γ + 1) * γ ∧ Q₁ ∈ polynomial_threshold_ideal p 1 Q ∧
      Q₁ ∈ supported K {u : RelationTerm dep | u ≠ y} := by
  open PolynomialIndependence_3 in
  obtain ⟨x, hx, hxp⟩ := local_implicit_function_estimate (p := p) (K := K) hy hy0
  have hdx : finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single x 1) = exists_monic_division_degree_bound p x := by simp [weight_single_1]
  let T := conj K y (D p K (Finsupp.single x 1))
  have hT : IndicatorDecomposition T := conjugate_derivative_indicator_decomposition hy x
  have h_mem_894 (g : Polynomial (uniform_polynomial_criterion K y)) : T^[p] g = Polynomial.derivative g := by
    rw [← theta_epsilon g, iterate_conjugate_apply, hxp, theta_pderiv_eq_derivative]
  have exists_strip_exp_power (i : ℕ) : T^[i] (θ K y Q) = θ K y ((D p K (Finsupp.single x 1) ^ i) Q) :=
    iterate_conjugate_apply _ i Q
  have eq_zero_of_rat_mul_integral : θ K y Q ≠ 0 := fun h => hQ (by simpa [h] using (epsilon_theta (y := y) Q).symm)
  have exists_weighted_homogeneous_monic_relation : ((θ K y Q).natDegree : ℝ) ≤ γ := by
    obtain ⟨a, ha⟩ := support_nonempty.2 fun h =>
      eq_zero_of_rat_mul_integral (Polynomial.leadingCoeff_eq_zero.1 (ZeroMemClass.coe_eq_zero.1 h))
    have h1 := mem_weighted_polynomial_subspace_iff.1 (weighted_membership_of_relation_term hγ (θ K y Q).natDegree) a ha
    have h2 := degree_nonneg_of_effective (p := p) (ω := 1) (fun _ => zero_le_one) a
    simp only [h1, Pi.one_apply, terminal_relation_degree_eq_one hy, one_mul, mul_one] at h2
    linarith
  have hlt : (θ K y Q).natDegree < p := by exact_mod_cast exists_weighted_homogeneous_monic_relation.trans_lt hp
  haveI : CharP (uniform_polynomial_criterion K y) p := charP_of_injective_algebraMap' K p
  refine ⟨((Matrix.of fun i k : Fin ((θ K y Q).natDegree + 1) => (T^[i] (θ K y Q)).coeff k).det :
    Pol_101 K dep), ∑ i : Fin ((θ K y Q).natDegree + 1), (γ - i * exists_monic_division_degree_bound p x - i), fun h =>
    hT.derivation_complement_of_bracket h_mem_894 eq_zero_of_rat_mul_integral hlt (ZeroMemClass.coe_eq_zero.1 h), ?_, ?_, ?_, Subtype.property _⟩
  · rw [← Subalgebra.coe_val, AlgHom.map_det]
    refine det_mem_weighted_subspace (c := fun k => (k : ℝ)) fun i k => ?_
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Subalgebra.coe_val, exists_strip_exp_power]
    convert weighted_membership_of_relation_term (y := y) (derivative_mem_lower_weight_space hγ (Finsupp.single x 1) i) k using 2
    simp [hdx, terminal_relation_degree_eq_one hy]
  · have h_ne_zero_669 : 0 ≤ γ := (Nat.cast_nonneg _).trans exists_weighted_homogeneous_monic_relation
    refine (Finset.sum_le_card_nsmul _ _ γ fun i _ => ?_).trans ?_
    · nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ), (monic_division_degree_bound_pos (p := p) x).le]
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_669
  · obtain ⟨g, hg⟩ := det_mem_polynomial_span fun i : Fin ((θ K y Q).natDegree + 1) =>
      hT.nat_degree_iterate_le (θ K y Q) i
    have he := congrArg (ε K y) hg
    rw [epsilon_constant, map_sum] at he
    rw [he]
    refine Ideal.sum_mem _ fun i _ => ?_
    simp only [map_smul, exists_strip_exp_power, epsilon_theta]
    refine Ideal.mul_mem_left _ _ (bounded_derivative_set_description _ _ ?_ Q)
    have hi : ((i : ℕ) : ℝ) ≤ p := by exact_mod_cast (Nat.lt_succ_iff.1 i.2).trans hlt.le
    rw [hdx]
    nlinarith [(monic_division_degree_bound_pos (p := p) x).le]

end Ari_102.Pri_101.PolynomialElimination_2
