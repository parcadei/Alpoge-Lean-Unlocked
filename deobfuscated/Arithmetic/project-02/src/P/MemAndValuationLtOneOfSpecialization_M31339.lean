module
public import P.LieSubalgebraReduction_M77372

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.nonarchimedean_condition
open MvPolynomial

private theorem exists_polynomial_on_principal_open {E : Type} [Field E] {n m : Type}
    (P : m → MvPolynomial n E) (Q : MvPolynomial n E) (q : MvPolynomial m E) :
    ∃ (N : ℕ) (q' : MvPolynomial n E), ∀ (L : Type) [Field L] [Algebra E L] (z : n → L),
      aeval z Q ≠ 0 → aeval z q' = aeval z Q ^ N * aeval (fun l => aeval z (P l) / aeval z Q) q := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by intro L _ _ z _; simp⟩
  | add p q hp hq =>
    obtain ⟨coordinate_images_linear_independent, p', hp⟩ := hp
    obtain ⟨h_loc_24430, q', hq⟩ := hq
    refine ⟨coordinate_images_linear_independent + h_loc_24430, p' * Q ^ h_loc_24430 + q' * Q ^ coordinate_images_linear_independent, ?_⟩
    intro L _ _ z hz
    simp only [map_add, map_mul, map_pow, hp L z hz, hq L z hz]
    ring
  | mul_X p l hp =>
    obtain ⟨N, p', hp⟩ := hp
    refine ⟨N + 1, p' * P l, ?_⟩
    intro L _ _ z hz
    simp only [map_mul, aeval_X, hp L z hz]
    field_simp
    ring

def mem_and_valuation_lt_one_of_specialization {K : Type} {r N : ℕ} (ξ : Fin (r + 1) → K) (Y : Fin N → Fin (r + 1) → K) :
    Option (Fin N) × Fin (r + 1) → K
  | (none, l) => ξ l
  | (some j, l) => Y j l

theorem exists_joint_measure_of_steps {k E K : Type} [Field k] [Field E] [Field K] [Algebra k E] [Algebra.IsAlgebraic k E]
    [Algebra E K] {r N : ℕ} (ξ : Fin (r + 1) → K) (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤)
    (Y : Fin N → Fin (r + 1) → K) (F : IntermediateField k E) (h_diff_80 : FiniteDimensional k F) :
    ∃ F' : IntermediateField k E, FiniteDimensional k F' ∧ F ≤ F' ∧
      ∀ q : MvPolynomial (Option (Fin N) × Fin (r + 1)) E, aeval (mem_and_valuation_lt_one_of_specialization ξ Y) q ≠ 0 →
        ∃ q₀ : MvPolynomial (Fin (r + 1)) E, aeval ξ q₀ ≠ 0 ∧
          ∀ x : Fin (r + 1) → E, (∀ l, x l ∈ F) → eval x q₀ ≠ 0 → (∀ q', aeval ξ q' = 0 → eval x q' = 0) →
            ∃ x' : Option (Fin N) × Fin (r + 1) → E, (∀ l, x' (none, l) = x l) ∧ (∀ i, x' i ∈ F') ∧
              is_specialization_over E (mem_and_valuation_lt_one_of_specialization ξ Y) x' ∧ (∀ i, mem_and_valuation_lt_one_of_specialization ξ Y i ≠ 0 → x' i ≠ 0) ∧ aeval x' q ≠ 0 := by
  classical
  set ζ := mem_and_valuation_lt_one_of_specialization ξ Y
  have h_loc_19293 : ∀ i, ∃ P Q : MvPolynomial (Fin (r + 1)) E, aeval ξ Q ≠ 0 ∧ ζ i * aeval ξ Q = aeval ξ P := by
    intro i
    have hmem : ζ i ∈ IntermediateField.adjoin E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
    obtain ⟨a, b, hab⟩ := (IntermediateField.mem_adjoin_range_iff E ξ (ζ i)).1 hmem
    by_cases hb : aeval ξ b = 0
    · exact ⟨0, 1, by simp, by simp [hab, hb]⟩
    · exact ⟨a, b, hb, by rw [hab, div_mul_cancel₀ _ hb]⟩
  choose P₀ Q₀ h_monic_37 hPQ using h_loc_19293
  set Q : MvPolynomial (Fin (r + 1)) E := ∏ i, Q₀ i with h_loc_22225
  set P : Option (Fin N) × Fin (r + 1) → MvPolynomial (Fin (r + 1)) E :=
    fun i => P₀ i * ∏ j ∈ Finset.univ.erase i, Q₀ j with h_loc_20177
  have hQ : aeval ξ Q ≠ 0 := by
    rw [h_loc_22225, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => h_monic_37 i
  have hPQ' : ∀ i, aeval ξ (P i) = ζ i * aeval ξ Q := by
    intro i
    simp only [h_loc_20177, h_loc_22225, map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => aeval ξ (Q₀ j)) (Finset.mem_univ i), ← mul_assoc, hPQ i]
  have h_le_3158 : (fun i => aeval ξ (P i) / aeval ξ Q) = ζ := by
    funext i
    rw [hPQ' i, mul_div_cancel_right₀ _ hQ]
  set S : Set E := (⋃ i, ((P i).coeffs : Set E)) ∪ (Q.coeffs : Set E)
  have h_finite_95 : S.Finite :=
    (Set.finite_iUnion fun i => (P i).coeffs.finite_toSet).union Q.coeffs.finite_toSet
  haveI : Finite S := h_finite_95.to_subtype
  haveI : FiniteDimensional k F := h_diff_80
  haveI : FiniteDimensional k (IntermediateField.adjoin k S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  refine ⟨F ⊔ IntermediateField.adjoin k S, inferInstance, le_sup_left, fun q hq => ?_⟩
  have h_mem_130 : ∀ x ∈ S, x ∈ F ⊔ IntermediateField.adjoin k S := fun x hx =>
    (le_sup_right : IntermediateField.adjoin k S ≤ F ⊔ IntermediateField.adjoin k S)
      (IntermediateField.subset_adjoin k S hx)
  have h_le_8165 : ∀ i, ∀ m ∈ (P i).support, (P i).coeff m ∈ F ⊔ IntermediateField.adjoin k S :=
    fun i m hm => h_mem_130 _ (Or.inl (Set.mem_iUnion.2 ⟨i, coeff_mem_coeffs m (mem_support_iff.1 hm)⟩))
  have h_mem_224 : ∀ m ∈ Q.support, Q.coeff m ∈ F ⊔ IntermediateField.adjoin k S :=
    fun m hm => h_mem_130 _ (Or.inr (coeff_mem_coeffs m (mem_support_iff.1 hm)))
  obtain ⟨M, q', hq'⟩ := exists_polynomial_on_principal_open P Q q
  set U := Finset.univ.filter fun i => ζ i ≠ 0
  refine ⟨q' * Q * ∏ i ∈ U, P i, ?_, fun x hxF hxq hrel => ?_⟩
  · rw [map_mul, map_mul, hq' K ξ hQ, h_le_3158, map_prod (aeval ξ) P U]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hQ) hq) hQ)
      (Finset.prod_ne_zero_iff.2 fun i hi => ?_)
    rw [hPQ' i]
    exact mul_ne_zero (Finset.mem_filter.1 hi).2 hQ
  · rw [map_mul, map_mul, map_prod (eval x) P U] at hxq
    have hxQ : eval x Q ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hxq)
    have h_loc_16496 : eval x q' ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hxq)
    have hxP : ∀ i ∈ U, eval x (P i) ≠ 0 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hxq)
    have wed_100 : ∀ l, x l ∈ F ⊔ IntermediateField.adjoin k S := fun l =>
      (le_sup_left : F ≤ F ⊔ IntermediateField.adjoin k S) (hxF l)
    have hspec : ∀ R : MvPolynomial (Option (Fin N) × Fin (r + 1)) E, aeval ζ R = 0 →
        aeval (fun i => eval x (P i) / eval x Q) R = 0 := by
      intro R hR
      obtain ⟨M', R', hR'⟩ := exists_polynomial_on_principal_open P Q R
      have h0 : aeval ξ R' = 0 := by rw [hR' K ξ hQ, h_le_3158, hR, mul_zero]
      have h2 := hR' E x hxQ
      change eval x R' = eval x Q ^ M' * aeval (fun i => eval x (P i) / eval x Q) R at h2
      rw [hrel R' h0] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ hxQ)
    refine ⟨fun i => eval x (P i) / eval x Q, fun l => ?_, fun i => ?_, hspec, fun i hi => ?_, ?_⟩
    · have h0 : aeval ξ (P (none, l) - X l * Q) = 0 := by
        rw [map_sub, map_mul (aeval ξ) (X l) Q, aeval_X, hPQ' (none, l)]
        exact sub_self _
      have h1 := hrel _ h0
      rw [map_sub, map_mul (eval x) (X l) Q, eval_X, sub_eq_zero] at h1
      show eval x (P (none, l)) / eval x Q = x l
      rw [h1, mul_div_cancel_right₀ _ hxQ]
    · exact div_mem (eval_mem (h_le_8165 i) wed_100) (eval_mem h_mem_224 wed_100)
    · exact div_ne_zero (hxP i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)) hxQ
    · have h := hq' E x hxQ
      change eval x q' = eval x Q ^ M * aeval (fun i => eval x (P i) / eval x Q) q at h
      intro h0
      exact h_loc_16496 (by rw [h, h0, mul_zero])

end Corollaries_1.LogCotangent_1.nonarchimedean_condition
