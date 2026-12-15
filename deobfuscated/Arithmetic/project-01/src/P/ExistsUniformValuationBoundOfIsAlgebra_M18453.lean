import Mathlib
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties_1.root_pairing_trichotomy_2
open MvPolynomial
variable {σ K L : Type} [Field K] [Field L] [Algebra K L] (p : L →ₗ[K] K)
def weighted_derivative_sequence (g : MvPolynomial σ L) : MvPolynomial σ K := ∑ α ∈ g.support, monomial α (p (g.coeff α))
theorem co (g : MvPolynomial σ L) (α : σ →₀ ℕ) : (weighted_derivative_sequence p g).coeff α = p (g.coeff α) := by
  classical
  simp only [weighted_derivative_sequence, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]
theorem exists_bounded_conjugate_cocharacter (M : MvPolynomial σ K) (g : MvPolynomial σ L) : weighted_derivative_sequence p (map (algebraMap K L) M * g) = M * weighted_derivative_sequence p g := by
  classical
  ext α
  simp only [co, coeff_mul, map_sum, coeff_map, ← Algebra.smul_def, map_smul, smul_eq_mul]
theorem exists_injective_matrix_extension {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ L) : weighted_derivative_sequence p (∑ i ∈ s, g i) = ∑ i ∈ s, weighted_derivative_sequence p (g i) := by
  ext α
  simp only [co, coeff_sum, map_sum]
variable {I : Ideal (MvPolynomial σ K)} {g : MvPolynomial σ L}
theorem pow_mul_mem_of_span_mul_le (h : g ∈ I.map (map (algebraMap K L))) : weighted_derivative_sequence p g ∈ I := by
  obtain ⟨n, c, x, rfl⟩ := Submodule.mem_span_set'.1 h
  rw [exists_injective_matrix_extension]
  refine I.sum_mem fun i _ => ?_
  obtain ⟨f, m, e⟩ := (x i).2
  rw [smul_eq_mul, mul_comm, ← e, exists_bounded_conjugate_cocharacter]
  exact I.mul_mem_right _ m
theorem adjoin_generator_comparison (h : ∀ p : L →ₗ[K] K, weighted_derivative_sequence p g ∈ I) : g ∈ I.map (map (algebraMap K L)) := by
  classical
  let b := Module.Basis.ofVectorSpace K L
  have e : g = ∑ i ∈ g.support.biUnion fun α => (b.repr (g.coeff α)).support, C (b i) * map (algebraMap K L) (weighted_derivative_sequence (b.coord i) g) := by
    ext α
    simp only [coeff_sum, coeff_C_mul, coeff_map, co, mul_comm (b _), ← Algebra.smul_def, Module.Basis.coord_apply]
    refine (b.linearCombination_repr _).symm.trans ((Finsupp.linearCombination_apply K _).trans
      (Finsupp.sum_of_support_subset (b.repr (g.coeff α)) ?_ (fun i a => a • b i) fun _ _ => zero_smul _ _))
    refine fun i m => Finset.mem_biUnion.2 ⟨α, mem_support_iff.2 fun z => ?_, m⟩
    simp [z] at m
  rw [e]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h _))
theorem exists_prime_le_of_derivative_det_not_mem {f : MvPolynomial σ K} (h : map (algebraMap K L) f ∈ I.map (map (algebraMap K L))) : f ∈ I := by
  obtain ⟨p, e⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero' L)
  refine Set.mem_of_eq_of_mem (MvPolynomial.ext _ _ fun α => ?_) (pow_mul_mem_of_span_mul_le p h)
  rw [co, coeff_map, Algebra.algebraMap_eq_smul_one, map_smul, e, smul_eq_mul, mul_one]
theorem exists_uniform_valuation_bound_of_is_algebraic (l : σ) (e : ℕ) : map (algebraMap K L) (X l ^ e) = X l ^ e := by rw [map_pow, map_X]
end ProjectiveVarieties_1.root_pairing_trichotomy_2
