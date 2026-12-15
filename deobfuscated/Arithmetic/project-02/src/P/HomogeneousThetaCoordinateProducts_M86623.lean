module
public import P.ExistsExponentialCountingParameters_M40309
public import P.Value_M53349

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.transformed_parameter_compatibility
open MvPolynomial
variable {r : ℕ} {ι' : Type} {F : Type} [Field F] [DecidableEq F]

abbrev polynomial_family_space (σ : ι' → MvPolynomial (Fin (r + 1)) F) : Type :=
  (i : ι') × ((σ i).support.filter fun α => (σ i).coeff α ≠ 1)

def weighted_pair_coefficient (σ : ι' → MvPolynomial (Fin (r + 1)) F) (s : polynomial_family_space σ) : F := (σ s.1).coeff s.2

def indexed_sum_kernel (σ : ι' → MvPolynomial (Fin (r + 1)) F) (i : ι') (α : Fin (r + 1) →₀ ℕ) : Option (polynomial_family_space σ × Fin 4) :=
  if h : α ∈ (σ i).support ∧ (σ i).coeff α ≠ 1 then some (⟨i, α, Finset.mem_filter.2 h⟩, 0) else none

variable [Fintype ι'] [DecidableEq ι']

def theta_coordinate_products (k : Type) [Field k] (σ : ι' → MvPolynomial (Fin (r + 1)) F) (p : Fin (r + 1) × ι') :
    MvPolynomial (Fin (dim (polynomial_family_space σ) r + 1)) k :=
  ∑ α ∈ (σ p.2).support, Y (p.1, indexed_sum_kernel σ p.2 α) * ∏ m, Y (m, none) ^ α m

variable {k : Type} [Field k]

theorem homogeneous_theta_coordinate_products {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hσ : Homogeneous_1 σ) :
    Homogeneous_1 (theta_coordinate_products k σ) := by
  rintro ⟨l, i⟩
  obtain ⟨e, he⟩ := hσ i
  refine ⟨1 + e, ?_⟩
  simp only [theta_coordinate_products, Y]
  refine IsHomogeneous.sum _ _ _ fun α hα => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ m, α m = e := by
    have := he (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  have := (isHomogeneous_X k (one_le_valuation_of_integral_ratios _ r (l, indexed_sum_kernel σ i α))).mul
    (IsHomogeneous.prod Finset.univ (fun m => (X (one_le_valuation_of_integral_ratios _ r (m, none)) : MvPolynomial _ k) ^ α m)
      (fun m => 1 * α m) fun m _ => (isHomogeneous_X _ _).pow _)
  simpa [exists_weighted_homogeneous_monic_relation] using this

theorem aeval_theta_coordinate_products_1 [Algebra k F] (σ : ι' → MvPolynomial (Fin (r + 1)) F) (z : Fin (r + 1) → F)
    (p : Fin (r + 1) × ι') : aeval (exists_homogeneous_tensor_poly z (weighted_pair_coefficient σ)) (theta_coordinate_products k σ p) = z p.1 * aeval z (σ p.2) := by
  have wed_100 : ∀ α ∈ (σ p.2).support, exi_110 (weighted_pair_coefficient σ) (indexed_sum_kernel σ p.2 α) = (σ p.2).coeff α := by
    intro α hα
    by_cases h1 : (σ p.2).coeff α = 1
    · simp [indexed_sum_kernel, h1, exi_110]
    · simp [indexed_sum_kernel, hα, h1, exi_110, weighted_pair_coefficient]
  have hnone : exi_110 (weighted_pair_coefficient σ) (none : column_condition (polynomial_family_space σ)) = 1 := rfl
  simp only [theta_coordinate_products, Y, map_sum, map_mul, map_prod, map_pow, aeval_X]
  simp only [exists_homogeneous_tensor_poly, Equiv.symm_apply_apply, hnone, mul_one]
  conv_rhs => rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [wed_100 α hα]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem normalized_chart_coordinates {K : Type} [Field K] [Algebra k K] [Algebra F K] (σ : ι' → MvPolynomial (Fin (r + 1)) F)
    (x : Fin (dim (polynomial_family_space σ) r + 1) → K) (o : Fin (r + 1)) (ho : x (one_le_valuation_of_integral_ratios _ r (o, none)) = 1)
    (hc : ∀ s, x (one_le_valuation_of_integral_ratios _ r (o, some (s, 0))) = algebraMap F K (weighted_pair_coefficient σ s))
    (hx : ∀ i, aeval x (theta_coordinate_products k σ (o, i)) = 0) (i : ι') :
    aeval (fun l => x (one_le_valuation_of_integral_ratios _ r (l, none))) (σ i) = 0 := by
  have wed_100 : ∀ α ∈ (σ i).support, x (one_le_valuation_of_integral_ratios _ r (o, indexed_sum_kernel σ i α)) = algebraMap F K ((σ i).coeff α) := by
    intro α hα
    by_cases h1 : (σ i).coeff α = 1
    · simp [indexed_sum_kernel, h1, ho]
    · simp [indexed_sum_kernel, hα, h1, hc, weighted_pair_coefficient]
  have h := hx i
  simp only [theta_coordinate_products, Y, map_sum, map_mul, map_prod, map_pow, aeval_X] at h
  rw [← h, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq']
  exact Finset.sum_congr rfl fun α hα => by rw [wed_100 α hα]

end Corollaries_1.LogCotangent_1.transformed_parameter_compatibility
