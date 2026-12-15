module
public import P.RowExponent_M23174

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.skolem_bound_condition

open MvPolynomial

variable {g s : ℕ} {κ : Type} (h : κ → MvPolynomial (Fin g) ℂ →ₗ[ℂ] ℂ) (c : Fin s → κ)

theorem transform_monomial (μ : Fin s × Fin g →₀ ℕ) (a : ℂ) :
    tensor_evaluation_functional h c (monomial μ a) = a * ∏ b, h (c b) (monomial (row_exponent μ b) 1) := by
  have e : monomial μ a = a • (basisMonomials (Fin s × Fin g) ℂ μ) := by
    simp only [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [e, tensor_evaluation_functional, map_smul, Module.Basis.constr_basis, smul_eq_mul]

theorem project_sum_map_domain (ν : Fin s → Fin g →₀ ℕ) (b : Fin s) :
    row_exponent (∑ b', Finsupp.mapDomain (fun j => (b', j)) (ν b')) b = ν b := by
  classical
  ext j
  simp only [row_exponent, Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_finset_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single b]
  · exact Finsupp.mapDomain_apply_of_injective (fun j₁ j₂ hj => (Prod.mk.inj hj).2) _ _
  · intro b' _ hb'
    exact Finsupp.mapDomain_notin_range _ _ (by
      rintro ⟨j', hj'⟩
      exact hb' (Prod.mk.inj hj').1)
  · simp

theorem eval_prod_rename_blocks (P : Fin s → MvPolynomial (Fin g) ℂ) :
    tensor_evaluation_functional h c (∏ b, rename (fun j => (b, j)) (P b)) = ∏ b, h (c b) (P b) := by
  classical
  have hP : ∀ b, P b = ∑ ν : (P b).support, C ((P b).coeff ν) * monomial ν.val 1 := fun b => by
    conv_lhs => rw [(P b).as_sum]
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun ν _ => by rw [C_mul_monomial, mul_one]
  have lhs : ∏ b, rename (fun j => (b, j)) (P b) = ∑ f : (b : Fin s) → (P b).support,
      C (∏ b, (P b).coeff (f b)) * monomial (∑ b, Finsupp.mapDomain (fun j => (b, j)) (f b).val) 1 := by
    conv_lhs => enter [2, b]; rw [hP b]
    simp only [map_sum, map_mul, rename_C, rename_monomial]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod, ← monomial_sum_one]
  have rhs : ∏ b, h (c b) (P b) = ∑ f : (b : Fin s) → (P b).support,
      ∏ b, ((P b).coeff (f b) * h (c b) (monomial (f b).val 1)) := by
    conv_lhs => enter [2, b]; rw [hP b]
    simp only [map_sum, C_mul', map_smul, smul_eq_mul]
    rw [Fintype.prod_sum]
  rw [lhs, rhs, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [C_mul_monomial, mul_one, transform_monomial, Finset.prod_mul_distrib]
  simp only [project_sum_map_domain]

theorem polynomial_product_criterion : tensor_evaluation_renamed_product := by
  intro g s D κ h c k ℓ
  have e : ∏ t, rename (fun j => (k t, j)) (ℓ t) = ∏ b, rename (fun j => (b, j)) (∏ t with k t = b, ℓ t) := by
    rw [← Finset.prod_fiberwise Finset.univ k (fun t => rename (fun j => (k t, j)) (ℓ t))]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun t ht => ?_
    rw [(Finset.mem_filter.mp ht).2]
  rw [e, eval_prod_rename_blocks]

end w_arith.AbelianHeights_1.GradedOperatorExpansion.skolem_bound_condition
