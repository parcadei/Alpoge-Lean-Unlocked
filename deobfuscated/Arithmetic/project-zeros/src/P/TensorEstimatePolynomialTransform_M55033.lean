module

public import P.DerivationCoordinateValuation_M46767
import P.WeightedSumOnCountFibre_M13762
import P.FinrankAdjoinLeCardOfGaloisLabels_M61983

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {F : MonotoneTensorFunctional P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ}
  {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {r : ℝ}

set_option linter.unusedSectionVars false

private def tensor_estimate_polynomial_transform (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) : ℚ :=
  (weighted_polynomial_sum A t x).coeff k

private theorem poly_coeff_sum (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) :
    tensor_estimate_polynomial_transform A k t x = ∑ z : ∀ v, Y v, ((∏ v, A v (x v) (z v)).coeff k : ℤ) * t z := by
  simp only [tensor_estimate_polynomial_transform, weighted_polynomial_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C,
    ← Polynomial.map_prod, Polynomial.coeff_map, eq_intCast]

private theorem polynomial_section_value_bound (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N)
    (t : (∀ v, Y v) → ℚ) :
    F.val (is_term_eval_section (tensor_estimate_polynomial_transform A k t) y) ≤ F.val (is_term_eval_section t y) + F.g y * Real.log (N + 1) := by
  have exh_100 : 0 ≤ F.g y * Real.log (N + 1) :=
    mul_nonneg (F.g_nonneg_1 y) (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg N)))
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.number_field_polynomial_of_local_data _ y isEmptyElim, F.number_field_polynomial_of_local_data t y isEmptyElim, zero_add]
    exact exh_100
  by_cases h0 : tensor_estimate_polynomial_transform A k t = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.nonneg_of_invariant_approximation _) exh_100
  have he : tensor_estimate_polynomial_transform A k t =
      ∑ ρ : Fin (N + 1), (FinitePolynomialFamilies.polynomial_growth_and_local_extension ρ).coeff k • fun x => (weighted_polynomial_sum A t x).eval (FinitePolynomialFamilies.prime_ideal_extension_step ρ) := by
    funext x
    rw [Finset.sum_apply, tensor_estimate_polynomial_transform, FinitePolynomialFamilies.coefficient_interpolation_formula (weighted_polynomial_sum A t x) (Nat.lt_succ_of_le
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ =>
        (Polynomial.natDegree_mul_C_le _ _).trans (by
          rw [← Polynomial.map_prod]
          exact Polynomial.natDegree_map_le.trans (hN x z)))) k]
    rfl
  have := F.bound_of_disjoint_prime_supports _ y (s := F.val (is_term_eval_section t y)) (fun ρ _ => F.exists_residue_specialization ((BasedComparisonFamily.smul _ _).trans
    ⟨_, fun x => FinitePolynomialFamilies.eval_poly_sum (fun v a b => (A v a b).map (Int.castRingHom ℚ)) t x _⟩) y)
    (he ▸ h0)
  rw [he]
  exact this.trans_eq (by simp)

variable (hG : F.g y ≤ G) (hne_106 : 0 < G)
include hG hne_106

private theorem tensor_functional_estimate_2.tensor_estimate_polynomial_transform (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N)
    (h : tensor_functional_estimate_2 F ℓ G y T r) :
    tensor_functional_estimate_2 F ℓ G y (tensor_estimate_polynomial_transform A k T) (r + G * Real.log (N + 1)) := by
  simpa using tensor_functional_estimate_2.map hne_106 (Ari_102.FiniteConfigurations.tensor_estimate_polynomial_transform A k) (k := 0)
    (fun J s => funext fun x => by
      simp only [poly_coeff_sum, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm)
    (fun m s hs => by simpa using hs.functional_condition_of_linear_combination _ (poly_coeff_sum A k s))
    (fun t => (polynomial_section_value_bound A k hN t).trans (add_le_add_right (mul_le_mul_of_nonneg_right hG
      (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg N)))) _)) h

theorem tensor_functional_estimate_2.lift_bound_of_functional_estimate {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : weighted_integer_polynomial_family_condition A e S T)
    (h0 : S ≠ 0) (h : tensor_functional_estimate_2 F ℓ G y T r) : is_algebraic_of_mem_adjoin_1 F ℓ G S y ≤ r := by
  set D := ∑ v, Finset.univ.sup fun p : X v × Y v => (A v p.1 p.2).natDegree
  refine le_of_log_error_1 (C := G) (n := D) fun m _ => tensor_functional_estimate_2.tensor_multiplicity_bound hne_106 ?_ h0
  set B := fun v (a : Fin m → X v) (b : Fin m → Y v) => ∏ i, A v (a i) (b i)
  have hS : Ari_102.FiniteConfigurations.tensor_estimate_polynomial_transform B (e * m) (exists_uniform_valuation_bound_of_is_algebraic m T) = exists_uniform_valuation_bound_of_is_algebraic m S := by
    funext x
    obtain ⟨q, hq, tan_101⟩ := exists_factor_weighted_sum.1 (hA.exists_uniform_valuation_bound_of_is_algebraic m) x
    rw [Ari_102.FiniteConfigurations.tensor_estimate_polynomial_transform, hq, Polynomial.coeff_X_pow_mul']
    simp [tan_101]
  rw [← hS]
  refine tensor_functional_estimate_2.tensor_estimate_polynomial_transform hG hne_106 B (e * m) (fun a b => ?_) (h.exists_uniform_valuation_bound_of_is_algebraic hne_106 m)
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => Finset.le_sup (f := fun p => (A v p.1 p.2).natDegree)
    (Finset.mem_univ (a v i, b v i))).trans ?_
  simp

omit hG hne_106 in
theorem weighted_integer_polynomial_family_condition.integer_kernel_generator_comparison {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : weighted_integer_polynomial_family_condition A e S T)
    (U : (∀ v, Z v) → ℚ) :
    ∃ B : ∀ v, X v × Z v → Y v × Z v → Polynomial ℤ, weighted_integer_polynomial_family_condition B e (exists_bounded_integer_kernel_generators S U) (exists_bounded_integer_kernel_generators T U) := by
  classical
  refine ⟨fun v p q => if p.2 = q.2 then A v p.1 q.1 else 0, exists_factor_weighted_sum.2 fun x => ?_⟩
  obtain ⟨q, hq, tan_101⟩ := exists_factor_weighted_sum.1 hA fun v => (x v).1
  refine ⟨q * Polynomial.C (U fun v => (x v).2), ?_, by rw [Polynomial.coeff_mul_C, tan_101]; rfl⟩
  rw [← mul_assoc, ← hq]
  simp only [weighted_polynomial_sum, Finset.sum_mul]
  refine (Fintype.sum_of_injective (fun z v => (z v, (x v).2))
    (fun a b h => funext fun v => congrArg Prod.fst (congrFun h v)) _ _ (fun z hz => ?_)
    fun z => by simp [exists_bounded_integer_kernel_generators, Polynomial.C_mul, mul_assoc]).symm
  obtain ⟨v, wed_100⟩ : ∃ v, (x v).2 ≠ (z v).2 := by
    by_contra! H
    exact hz ⟨fun v => (z v).1, funext fun v => Prod.ext rfl (H v)⟩
  rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [wed_100]), zero_mul]

end Ari_102.FiniteConfigurations
