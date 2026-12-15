module

public import P.DerivationCoordinateValuation_M46767
import P.WeightedSumOnCountFibre_M13762
import P.FinrankAdjoinLeCardOfGaloisLabels_M61983

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {F : MonotoneTensorFunctional P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {r : ℝ}

set_option linter.unusedSectionVars false

private def tensor_estimate_polynomial_transform (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ :=
  (weighted_polynomial_sum A t x).coeff k

private theorem poly_coeff_sum (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    tensor_estimate_polynomial_transform A k t x = ∑ z : ∀ v, Y v, ((∏ v, A v (x v) (z v)).coeff k : ℤ) * t z := by
  simp only [tensor_estimate_polynomial_transform, weighted_polynomial_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, ← Polynomial.map_prod,
    Polynomial.coeff_map, eq_intCast]

private theorem polynomial_section_value_bound (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N) (t : (∀ v, Y v) → ℚ) :
    F.val (is_term_eval_section (tensor_estimate_polynomial_transform A k t) y) ≤ F.val (is_term_eval_section t y) + F.g y * Real.log (N + 1) := by
  have exh_100 : 0 ≤ F.g y * Real.log (N + 1) := mul_nonneg (F.g_nonneg_1 y) (Real.log_nonneg (by simp))
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.number_field_polynomial_of_local_data _ y fun u => hV.elim u, F.number_field_polynomial_of_local_data t y fun u => hV.elim u]
    simpa using exh_100
  by_cases h0 : tensor_estimate_polynomial_transform A k t = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.nonneg_of_invariant_approximation _) exh_100
  have hsum : tensor_estimate_polynomial_transform A k t = ∑ j : Fin (N + 1), (FinitePolynomialFamilies.polynomial_growth_and_local_extension j).coeff k •
      map_sum_bilinear_columns (fun v a b => ((A v a b).map (Int.castRingHom ℚ)).eval (FinitePolynomialFamilies.prime_ideal_extension_step j)) t := funext fun x => by
    have exists_weighted_homogeneous_monic_relation : (weighted_polynomial_sum A t x).natDegree < N + 1 := by
      refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ => ?_)
      rw [← Polynomial.map_prod]
      exact (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_map_le.trans (hN x z))
    rw [tensor_estimate_polynomial_transform, FinitePolynomialFamilies.coefficient_interpolation_formula _ exists_weighted_homogeneous_monic_relation, Finset.sum_apply]
    exact sum_congr rfl fun j _ => congrArg _ (FinitePolynomialFamilies.eval_poly_sum (fun v a b => (A v a b).map (Int.castRingHom ℚ)) t x _)
  rw [hsum] at h0 ⊢
  simpa using F.bound_of_disjoint_prime_supports _ y (s := F.val (is_term_eval_section t y)) (fun j _ => F.exists_residue_specialization ((BasedComparisonFamily.smul _ _).trans ⟨_, fun _ => rfl⟩) y) h0

variable (hG : F.g y ≤ G) (hne_106 : 0 < G)
include hG hne_106

private theorem tensor_functional_estimate_2.tensor_estimate_polynomial_transform (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N) (h : tensor_functional_estimate_2 F ℓ G y T r) :
    tensor_functional_estimate_2 F ℓ G y (tensor_estimate_polynomial_transform A k T) (r + G * Real.log (N + 1)) := by
  refine (h.map hne_106 (FiniteConfigurations.tensor_estimate_polynomial_transform A k) (k := 0) (c := G * Real.log (N + 1)) (fun _ t => funext fun x => ?_)
    (fun m t ht => by simpa using ht.functional_condition_of_linear_combination _ (poly_coeff_sum A k t)) fun t => ?_).mono hne_106 (by simp)
  · simp only [poly_coeff_sum, Finset.sum_apply, mul_sum]
    exact sum_comm
  · exact (polynomial_section_value_bound A k hN t).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hG (Real.log_nonneg (by simp))))

theorem tensor_functional_estimate_2.lift_bound_of_functional_estimate {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : weighted_integer_polynomial_family_condition A e S T) (h0 : S ≠ 0)
    (h : tensor_functional_estimate_2 F ℓ G y T r) : is_algebraic_of_mem_adjoin_1 F ℓ G S y ≤ r := by
  obtain ⟨D, hD⟩ := Finite.exists_le fun p : (∀ v, X v) × ∀ v, Y v => (∏ v, A v (p.1 v) (p.2 v)).natDegree
  refine le_of_log_error_1 (C := G) (n := D) fun n _ => tensor_functional_estimate_2.tensor_multiplicity_bound hne_106 ?_ h0
  have hn := (h.exists_uniform_valuation_bound_of_is_algebraic hne_106 n).tensor_estimate_polynomial_transform hG hne_106 (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, A v (a i) (b i))
    (e * n) (N := n * D) fun x z => by
      rw [Finset.prod_comm]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      simpa using sum_le_sum fun i (_ : i ∈ univ) => hD (fun v => x v i, fun v => z v i)
  convert hn using 1
  exact funext fun x => (((hA.exists_uniform_valuation_bound_of_is_algebraic n) x _ le_rfl).trans (ite_eq_left rfl)).symm

omit hG hne_106 in
theorem weighted_integer_polynomial_family_condition.integer_kernel_generator_comparison {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : weighted_integer_polynomial_family_condition A e S T) (U : (∀ v, Z v) → ℚ) :
    ∃ B : ∀ v, X v × Z v → Y v × Z v → Polynomial ℤ, weighted_integer_polynomial_family_condition B e (exists_bounded_integer_kernel_generators S U) (exists_bounded_integer_kernel_generators T U) := by
  classical
  refine ⟨fun v a b => if a.2 = b.2 then A v a.1 b.1 else 0, exists_factor_weighted_sum.2 fun x => ?_⟩
  obtain ⟨q, hq, tan_101⟩ := exists_factor_weighted_sum.1 hA fun v => (x v).1
  refine ⟨q * Polynomial.C (U fun v => (x v).2), ?_, by simp [tan_101, exists_bounded_integer_kernel_generators]⟩
  rw [← mul_assoc, ← hq, weighted_polynomial_sum, weighted_polynomial_sum, sum_mul]
  refine (Fintype.sum_of_injective (fun (z : ∀ v, Y v) v => (z v, (x v).2))
    (fun z z' h => funext fun v => congrArg Prod.fst (congrFun h v)) _ _ (fun w hw => ?_) fun z => ?_).symm
  · obtain ⟨v, wed_100⟩ : ∃ v, (x v).2 ≠ (w v).2 :=
      not_forall.1 fun h => hw ⟨fun v => (w v).1, funext fun v => Prod.ext rfl (h v)⟩
    rw [prod_eq_zero (mem_univ v) (by simp [wed_100]), zero_mul]
  · simp [exists_bounded_integer_kernel_generators, mul_assoc]

end Ari_102.FiniteConfigurations
