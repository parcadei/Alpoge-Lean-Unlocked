module
public import P.PermutedDensityOperator_M02563
public import P.ValuationEqOneIffExponentZero_M89840
public import P.FiniteSupportPadicValRat_M10608

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith.exists_symplectic_action_with_shift.Core NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

theorem local_weight_prod {w : IntegralFieldRealization L} {q : ℕ} (hw : Over w q) {ι : Type} (s : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ s, f i ≠ 0) : exists_invariant_of_bounded_degree w q (∏ i ∈ s, f i) = ∑ i ∈ s, exists_invariant_of_bounded_degree w q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := (DifferentialExactness.rational_field_property_2 L w q hw).1 1 one_ne_zero
    simpa using h
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      (DifferentialExactness.rational_field_property_2 L w q hw).2.1 _ _ (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

variable [IsGalois ℚ L]

theorem sum_galois_valuation_eq_norm {w : IntegralFieldRealization L} {q : ℕ} (hw : Over w q) {y : L} (hy : y ≠ 0) :
    ∑ g : L ≃ₐ[ℚ] L, exists_invariant_of_bounded_degree w q (g y) = padicValRat q (Algebra.norm ℚ y) := by
  have hN : Algebra.norm ℚ y ≠ 0 := (Algebra.norm_ne_zero_iff).2 hy
  rw [← local_weight_prod hw _ _ fun g _ => (map_ne_zero g).2 hy, ← Algebra.norm_eq_prod_automorphisms,
    ← (DifferentialExactness.rational_field_property_2 L w q hw).1 _ hN]
  simp

theorem sum_galois_log_eq_log_norm (τ : L →+* ℂ) {y : L} (hy : y ≠ 0) :
    ∑ g : L ≃ₐ[ℚ] L, Real.log ‖τ (g y)‖ = Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  rw [← Real.log_prod fun g _ => norm_ne_zero_iff.2 ((map_ne_zero τ).2 ((map_ne_zero g).2 hy)),
    ← norm_prod, ← map_prod, ← Algebra.norm_eq_prod_automorphisms]
  simp

theorem number_field_galois_property_1 : ideal_norm_condition_6 := by
  intro L _ _ _ w τ y hw hy
  have hN : Algebra.norm ℚ y ≠ 0 := (Algebra.norm_ne_zero_iff).2 hy
  have hfin : ∀ q : Nat.Primes,
      (∑ᶠ g : L ≃ₐ[ℚ] L, id (exists_invariant_of_bounded_degree (w q) q (g y)) * Real.log q) =
        (padicValRat q (Algebra.norm ℚ y) : ℝ) * Real.log (q : ℕ) := by
    intro q
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul]
    simp only [id]
    rw [sum_galois_valuation_eq_norm (hw q) hy]
  have hinf : (∑ᶠ g : L ≃ₐ[ℚ] L, id (-Real.log ‖τ (g y)‖)) =
      -Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
    rw [finsum_eq_sum_of_fintype]
    simp only [id]
    rw [Finset.sum_neg_distrib, sum_galois_log_eq_log_norm τ hy]
  have hsum := (ideal_parameter_bound.PrimeSupport.has_sum_valuation_mul_log_prime hN).tsum_eq
  rw [tsum_eq_finsum (ideal_parameter_bound.PrimeSupport.finite_support_padic_val_rat hN |>.subset
    fun q hq h => hq (by simp [h]))] at hsum
  unfold weighted_place_sum
  rw [finsum_congr hfin, hinf, hsum, add_neg_cancel, zero_div]

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
