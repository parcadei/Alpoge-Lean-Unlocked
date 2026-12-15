module
public import P.ExistsSubstitutionDifference_M31310
public import P.DerivativePermutationIff_M23106

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

namespace WeightedGenerators

variable (P : WeightedGenerators g M)

private theorem mul_cast_mem_ideal {σ : Type*} {I : Ideal (MvPolynomial σ ℤ)} {a : ℕ} (b : ℕ)
    {x : MvPolynomial σ ℤ} (hx : C (a : ℤ) * x ∈ I) : C ((a * b : ℕ) : ℤ) * x ∈ I := by
  have h : C ((a * b : ℕ) : ℤ) * x = C (b : ℤ) * (C (a : ℤ) * x) := by
    rw [Nat.cast_mul, C_mul]
    ring
  rw [h]
  exact I.mul_mem_left _ hx

private theorem span_generator_relation {α : Type*} (F : α → rational_polynomial_subalgebra g M) {c : ℕ} (hc : 0 < c)
    (W : α → MvPolynomial P.sta_100 ℤ)
    (hW : ∀ f, aeval P.standard_monomial (W f) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (F f).1)
    {y : rational_polynomial_subalgebra g M} (hy : y ∈ (Ideal.span (Set.range F)).radical) {q : MvPolynomial P.sta_100 ℤ}
    (hq : aeval P.standard_monomial q = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) y.1) :
    ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * q ∈ (P.valuation_approximation_of_dedekind ⊔ Ideal.span (Set.range W)).radical := by
  obtain ⟨m, hm⟩ := hy
  obtain ⟨a, ha⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hm
  choose n G hn hG using fun i => P.exists_substitution_difference (a i).2
  set L : ℕ := ∏ i ∈ a.support, n i with h_loc_21268
  have hL : 0 < L := Finset.prod_pos fun i _ => hn i
  set H : α → MvPolynomial P.sta_100 ℤ := fun i => C ((L / n i : ℕ) : ℤ) * G i with h_arg_11003
  have hH : ∀ i ∈ a.support, aeval P.standard_monomial (H i) =
      L * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (a i).1 := by
    intro i hi
    have hdvd : n i ∣ L := Finset.dvd_prod_of_mem n hi
    simp only [h_arg_11003, map_mul, map_natCast, hG]
    rw [← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  let φ : rational_polynomial_subalgebra g M →+* relative_polynomial g :=
    (algebraMap (polynomial_index_space_1 g) (relative_polynomial g)).comp (rational_polynomial_subalgebra g M).val.toRingHom
  have hφ : ∀ z : rational_polynomial_subalgebra g M, φ z = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) z.1 := fun _ => rfl
  have hsum : φ (y ^ m) = ∑ i ∈ a.support, φ (a i) * φ (F i) := by
    rw [← ha, Finsupp.sum, map_sum]
    simp only [map_mul]
  set Q : MvPolynomial P.sta_100 ℤ :=
    C ((c * L : ℕ) : ℤ) * q ^ m - ∑ i ∈ a.support, H i * W i with h_loc_22225
  have hQ : Q ∈ P.valuation_approximation_of_dedekind := by
    change Q ∈ RingHom.ker _
    rw [RingHom.mem_ker]
    have e1 : aeval P.standard_monomial (∑ i ∈ a.support, H i * W i) =
        ∑ i ∈ a.support, (c * L : relative_polynomial g) * (φ (a i) * φ (F i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_mul, hH i hi, hW i, ← hφ, ← hφ]
      ring
    rw [h_loc_22225, map_sub, e1, ← Finset.mul_sum, ← hsum, map_mul, map_pow, hq, ← hφ, map_pow]
    simp only [map_mul, map_natCast, Nat.cast_mul]
    ring
  refine ⟨c * L, Nat.mul_pos hc hL, m + 1, ?_⟩
  have hmem : C ((c * L : ℕ) : ℤ) * q ^ m ∈ P.valuation_approximation_of_dedekind ⊔ Ideal.span (Set.range W) := by
    have h : C ((c * L : ℕ) : ℤ) * q ^ m = Q + ∑ i ∈ a.support, H i * W i := by
      rw [h_loc_22225, sub_add_cancel]
    rw [h]
    refine Ideal.add_mem _ (Ideal.mem_sup_left hQ) (Ideal.sum_mem _ fun i _ => ?_)
    exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
  have h : (C ((c * L : ℕ) : ℤ) * q) ^ (m + 1) =
      (C ((c * L : ℕ) : ℤ) ^ m * q) * (C ((c * L : ℕ) : ℤ) * q ^ m) := by
    ring
  rw [h]
  exact Ideal.mul_mem_left _ _ hmem

theorem frame_polynomial_relation (h_loc_1568 : rank_parameter_condition g M) {c : ℕ} (hc : 0 < c)
    (W : Frame g M → MvPolynomial P.sta_100 ℤ)
    (hW : ∀ f, aeval P.standard_monomial (W f) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (frame_index M f))
    (D : (Fin g → Der_100 g M) → MvPolynomial P.sta_100 ℤ)
    (hD : ∀ E, aeval P.standard_monomial (D E) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_index_polynomial M E))
    {r : ℕ} (ch : Fin r → MvPolynomial P.sta_100 ℤ)
    (hch : ∀ k, ∃ n : (Der_100 g 2 → Der_100 g M) → ℤ,
      (∀ σ, n σ ≠ 0 → derivation_index_compatibility σ) ∧
        aeval P.standard_monomial (ch k) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n)) :
    ∃ N : ℕ, 0 < N ∧ ∀ k,
      C (N : ℤ) * ch k ∈ (P.valuation_approximation_of_dedekind ⊔ Ideal.span (Set.range W)).radical ∧
        C (N : ℤ) * ch k ∈ (P.valuation_approximation_of_dedekind ⊔ Ideal.span (Set.range D)).radical := by
  classical
  choose n hn hnq using hch
  let y : Fin r → rational_polynomial_subalgebra g M := fun k => ∑ σ, (n k σ : rational_polynomial_subalgebra g M) * rank_reindex_matrix M σ
  have hy : ∀ k, aeval P.standard_monomial (ch k) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (y k).1 := by
    intro k
    rw [hnq k, polynomial_index_of_multiplicities]
    congr 1
    simp [y]
  have hmem : ∀ k (S : Set (rational_polynomial_subalgebra g M)),
      (∀ σ, derivation_index_compatibility σ → rank_reindex_matrix M σ ∈ (Ideal.span S).radical) →
        y k ∈ (Ideal.span S).radical := by
    intro k S hS
    refine Ideal.sum_mem _ fun σ _ => ?_
    by_cases h0 : n k σ = 0
    · simp [h0]
    · exact Ideal.mul_mem_left _ _ (hS σ (hn k σ h0))
  have h_le_2487 : ∀ k, ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * ch k ∈ (P.valuation_approximation_of_dedekind ⊔ Ideal.span (Set.range W)).radical :=
    fun k => P.span_generator_relation (fun f => ⟨frame_index M f, frame_index_mem_subalgebra M f⟩) hc W hW
      (hmem k _ fun σ hσ => (h_loc_1568.1 σ hσ).1) (hy k)
  have h_loc_18474 : ∀ k, ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * ch k ∈ (P.valuation_approximation_of_dedekind ⊔ Ideal.span (Set.range D)).radical :=
    fun k => P.span_generator_relation (fun E => ⟨rank_index_polynomial M E, rank_index_mem_subalgebra M E⟩) hc D hD
      (hmem k _ fun σ hσ => (h_loc_1568.1 σ hσ).2) (hy k)
  choose compatible_submonoid h_loc_12515 h_arg_13581 using h_le_2487
  choose polynomial_witness_bound h_loc_9999 h_arg_10750 using h_loc_18474
  refine ⟨∏ k, compatible_submonoid k * polynomial_witness_bound k, Finset.prod_pos fun k _ => Nat.mul_pos (h_loc_12515 k) (h_loc_9999 k), fun k => ?_⟩
  obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun k => compatible_submonoid k * polynomial_witness_bound k) (Finset.mem_univ k)
  constructor
  · have h := mul_cast_mem_ideal (polynomial_witness_bound k * e) (h_arg_13581 k)
    rwa [← mul_assoc, ← he] at h
  · have h := mul_cast_mem_ideal (compatible_submonoid k * e) (h_arg_10750 k)
    rwa [← mul_assoc, mul_comm (polynomial_witness_bound k), ← he] at h

end WeightedGenerators

end w_arith.AbelianHeights_1
