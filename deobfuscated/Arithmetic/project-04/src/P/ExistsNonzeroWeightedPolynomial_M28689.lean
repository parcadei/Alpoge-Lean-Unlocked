module
public import P.WittCharacter_M62172
import P.LocalImplicitFunctionEstimate_M53441

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

variable (p) in
def polynomial_threshold_ideal (c : ℝ) (Q : Pol_101 K dep) : Ideal (Pol_101 K dep) := Ideal.span {x | ∃ I : Mat_100 dep, finrank_adjoin_le_card_of_galois_labels p 1 I ≤ c ∧ x = D p K I Q}

theorem exists_nonzero_weighted_polynomial [CharP K p] [Infinite K] {y : RelationTerm dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : Pol_101 K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ weighted_polynomial_subspace p dep K 1 γ) (hp : γ < p) :
    ∃ Q₁ γ₁, Q₁ ≠ 0 ∧ Q₁ ∈ weighted_polynomial_subspace p dep K 1 γ₁ ∧ γ₁ ≤ (γ + 1) * γ ∧ Q₁ ∈ polynomial_threshold_ideal p 1 Q ∧
      Q₁ ∈ supported K {u : RelationTerm dep | u ≠ y} := by
  obtain ⟨x, hx, hxp⟩ := PolynomialIndependence_3.local_implicit_function_estimate (p := p) (K := K) hy hy0
  set E := D p K (Finsupp.single x 1) with hE
  set f := PolynomialIndependence_3.θ K y Q with hf
  have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h => hQ (by rw [← PolynomialIndependence_3.epsilon_theta (y := y) Q, ← hf, h, map_zero])
  have hdy : (1 : ι → ℝ) y.1.1 * exists_monic_division_degree_bound p y = 1 := by rw [PolynomialIndependence_3.terminal_relation_degree_eq_one hy, Pi.one_apply, one_mul]
  have hdx : finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single x 1) = exists_monic_division_degree_bound p x := by
    rw [PolynomialIndependence_3.weight_single_1, Pi.one_apply, Nat.cast_one, one_mul, one_mul]
  have hd : (f.natDegree : ℝ) ≤ γ := by
    have h0 : (f.coeff f.natDegree : Pol_101 K dep) ≠ 0 := fun h =>
      eq_zero_of_rat_mul_integral (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext h))
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have h1 := mem_weighted_polynomial_subspace_iff.1 (PolynomialIndependence_3.weighted_membership_of_relation_term hγ f.natDegree) a ha
    have h2 := degree_nonneg_of_effective (p := p) (ω := 1) (fun _ => zero_le_one) a
    rw [h1, hdy] at h2
    linarith
  have factorial_smul_divided_power : f.natDegree < p := by exact_mod_cast hd.trans_lt hp
  have : CharP (PolynomialIndependence_3.uniform_polynomial_criterion K y) p := charP_of_injective_algebraMap (algebraMap K (PolynomialIndependence_3.uniform_polynomial_criterion K y)).injective p
  have h_loc_16003 : PolynomialIndependence_3.IndicatorDecomposition (PolynomialIndependence_3.conj K y E) := PolynomialIndependence_3.conjugate_derivative_indicator_decomposition hy x
  have scaled_root_bound (g : Polynomial (PolynomialIndependence_3.uniform_polynomial_criterion K y)) : (PolynomialIndependence_3.conj K y E)^[p] g = Polynomial.derivative g := by
    rw [← PolynomialIndependence_3.theta_epsilon g, PolynomialIndependence_3.iterate_conjugate_apply, hxp, PolynomialIndependence_3.theta_pderiv_eq_derivative]
  set M := Matrix.of fun i k : Fin (f.natDegree + 1) => ((PolynomialIndependence_3.conj K y E)^[i] f).coeff k with hM
  refine ⟨(M.det : PolynomialIndependence_3.uniform_polynomial_criterion K y), ∑ i : Fin (f.natDegree + 1), (γ - i * exists_monic_division_degree_bound p x - i), ?_, ?_, ?_, ?_, M.det.2⟩
  · exact fun h => h_loc_16003.derivation_complement_of_bracket scaled_root_bound eq_zero_of_rat_mul_integral factorial_smul_divided_power (Subtype.ext h)
  · have dif_105 : ((M.det : PolynomialIndependence_3.uniform_polynomial_criterion K y) : Pol_101 K dep) = ((PolynomialIndependence_3.uniform_polynomial_criterion K y).val.mapMatrix M).det :=
      AlgHom.map_det (PolynomialIndependence_3.uniform_polynomial_criterion K y).val M
    rw [dif_105]
    refine PolynomialIndependence_3.det_mem_weighted_subspace (c := fun k => (k : ℝ)) fun i k => ?_
    have := PolynomialIndependence_3.weighted_membership_of_relation_term (y := y) (PolynomialIndependence_3.derivative_mem_lower_weight_space hγ (Finsupp.single x 1) i) k
    rwa [hdy, hdx, mul_one, ← PolynomialIndependence_3.iterate_conjugate_apply] at this
  · have h_ne_zero_669 : 0 ≤ γ := (Nat.cast_nonneg _).trans hd
    calc ∑ i : Fin (f.natDegree + 1), (γ - i * exists_monic_division_degree_bound p x - i) ≤ ∑ _i : Fin (f.natDegree + 1), γ :=
          Finset.sum_le_sum fun i _ => by
            have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
            have h2 := mul_nonneg h1 (monic_division_degree_bound_pos (p := p) x).le
            linarith
      _ = (f.natDegree + 1) * γ := by simp
      _ ≤ (γ + 1) * γ := by gcongr
  · obtain ⟨g, hg⟩ := PolynomialIndependence_3.det_mem_polynomial_span fun i : Fin (f.natDegree + 1) => h_loc_16003.nat_degree_iterate_le f i
    rw [← PolynomialIndependence_3.epsilon_constant, hM, hg, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, PolynomialIndependence_3.iterate_conjugate_apply, PolynomialIndependence_3.epsilon_theta]
    refine Ideal.mul_mem_left _ _ (PolynomialIndependence_3.bounded_derivative_set_description _ _ ?_ Q)
    have hi : ((i : ℕ) : ℝ) ≤ p := Nat.cast_le.2 (Nat.lt_succ_iff.1 i.2 |>.trans factorial_smul_divided_power.le)
    rw [hdx, ← hx, mul_comm]
    exact mul_le_mul_of_nonneg_left hi (monic_division_degree_bound_pos x).le

end Ari_102.Pri_101.PolynomialElimination_2
