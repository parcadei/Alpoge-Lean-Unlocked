module
public import P.PeriodRelationIdeal_M99757

public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

section

variable {σ ι : Type} (b : Module.Basis ι (algebraicClosure ℚ ℂ) ℂ)

private def polynomial_coordinate_operator (G : MvPolynomial σ ℂ) (i : ι) : MvPolynomial σ ℂ :=
  ∑ m ∈ G.support, monomial m ((b.repr (G.coeff m) i : algebraicClosure ℚ ℂ) : ℂ)

private theorem coeff_basis_component_1 (G : MvPolynomial σ ℂ) (i : ι) (m : σ →₀ ℕ) :
    (polynomial_coordinate_operator b G i).coeff m = ((b.repr (G.coeff m) i : algebraicClosure ℚ ℂ) : ℂ) := by
  classical
  simp only [polynomial_coordinate_operator, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · simp only [not_not] at h
    simp [h]

private theorem sum_basis_components_eq_polynomial [DecidableEq ι] (G : MvPolynomial σ ℂ) :
    ∑ i ∈ G.support.biUnion (fun m => (b.repr (G.coeff m)).support),
      b i • polynomial_coordinate_operator b G i = G := by
  classical
  ext m
  rw [coeff_sum]
  simp only [coeff_smul, coeff_basis_component_1, smul_eq_mul]
  have hsub : (b.repr (G.coeff m)).support ⊆
      G.support.biUnion (fun m => (b.repr (G.coeff m)).support) := by
    by_cases hm : m ∈ G.support
    · exact Finset.subset_biUnion_of_mem (fun m => (b.repr (G.coeff m)).support) hm
    · rw [notMem_support_iff.1 hm, map_zero, Finsupp.support_zero]
      exact Finset.empty_subset _
  conv_rhs => rw [← b.linearCombination_repr (G.coeff m)]
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset _ hsub (fun i a => a • b i) (fun _ _ => zero_smul _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, mul_comm]
  rfl

private theorem basis_component_mem_kernel {τ : Type}
    (Φ : MvPolynomial σ ℂ →ₗ[ℂ] (τ → ℂ)) (hΦ : ∀ m T, IsAlgebraic ℚ (Φ (monomial m 1) T))
    (G : MvPolynomial σ ℂ) (hG : Φ G = 0) (i : ι) : Φ (polynomial_coordinate_operator b G i) = 0 := by
  funext T
  have h_monic_17 : ∀ m c, Φ (monomial m c) T = c * Φ (monomial m 1) T := by
    intro m c
    rw [show monomial m c = c • monomial m (1 : ℂ) by rw [smul_monomial, smul_eq_mul, mul_one],
      map_smul, Pi.smul_apply, smul_eq_mul]
  let α : (σ →₀ ℕ) → algebraicClosure ℚ ℂ :=
    fun m => ⟨Φ (monomial m 1) T, mem_algebraicClosure_iff.2 (hΦ m T)⟩
  have h0 : ∑ m ∈ G.support, α m • G.coeff m = 0 := by
    have h := congr_fun hG T
    rw [G.as_sum, map_sum, Finset.sum_apply,
      Finset.sum_congr rfl fun m _ => h_monic_17 m (G.coeff m), Pi.zero_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Algebra.smul_def, mul_comm]
    rfl
  have h1 := congr_arg (b.coord i) h0
  rw [map_sum, map_zero] at h1
  simp only [map_smul, Module.Basis.coord_apply, smul_eq_mul] at h1
  have h2 := congr_arg (fun x : algebraicClosure ℚ ℂ => (x : ℂ)) h1
  push_cast at h2
  rw [polynomial_coordinate_operator, map_sum, Finset.sum_apply,
    Finset.sum_congr rfl fun m _ => h_monic_17 m _, Pi.zero_apply]
  rw [← h2]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_comm]

end

theorem polynomial_integral_continuity : continuous_integral_condition_14 := by
  classical
  intro hF g M hM G hG
  obtain ⟨L, -, Φ, -, hsum, halg, huniq⟩ := hF g M hM
  let b := Module.Basis.ofVectorSpace (algebraicClosure ℚ ℂ) ℂ
  have h_loc_23161 := huniq G hG
  rw [← sum_basis_components_eq_polynomial b G]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, ?_⟩)
  · intro τ hτ
    have h := hsum (polynomial_coordinate_operator b G i) τ hτ
    rw [basis_component_mem_kernel b Φ halg G h_loc_23161 i] at h
    simp only [Pi.zero_apply, zero_mul] at h
    exact h.unique hasSum_zero
  · intro m
    rw [coeff_basis_component_1]
    exact mem_algebraicClosure_iff.1 (SetLike.coe_mem _)

end w_arith.AbelianHeights_1
