module
public import P.ExistsFiniteFiberOffExceptionalSet_M49581
public import P.PolynomialExpressionBoundMapOfMonomial_M22454
public import P.IsUnitOfSpecializedBlockMatrix_M20613
public import P.ResidueCongrMul_M85138
public import P.OnePointFactorNeZero_M86677
public import P.MapAddLeSup_M69789

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.weighted_atlas_transform Ari_102.weighted_atlas_transform.PolynomialMatrixAction Ari_102.weighted_atlas_transform.PolynomialMatrices_2 Ari_102.weighted_atlas_transform.PolynomialMatrices_1

variable {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ} (D : weighted_atlas_transform.Data_1 M k)

def multiset_polynomial (m : Multiset (Fin k)) : K[X] := (m.map fun v => matrix_row_polynomial (D.g v) 0).prod

def index_multiset : Multiset (Fin k) := Finset.univ.val.bind fun v => Multiset.replicate (2 * D.R v) v

def multiset_indexed_subspace (e : ℕ) (m : Multiset (Fin k)) (N : ℕ) : M.Sub (Fin N) :=
  (D.map_product_le_add_degree e (N + Multiset.card m)).exi_108 (rectangular_polynomial_matrix (multiset_polynomial D m) N (N + Multiset.card m))

theorem nat_degree_multiset_polynomial_le_card (m : Multiset (Fin k)) : (multiset_polynomial D m).natDegree ≤ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp [multiset_polynomial]
  | cons v m ih =>
    simp only [multiset_polynomial, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons] at ih ⊢
    exact (natDegree_mul_le).trans (by have := matrix_row_nat_degree_le_one (D.g v) 0; omega)

theorem multiset_indexed_subspace_zero (e : ℕ) : multiset_indexed_subspace D e 0 e = D.map_111 e := by
  simp only [multiset_indexed_subspace, multiset_polynomial, Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, Nat.add_zero,
    coefficient_matrix_one_diag, D.add_degree_diagonal]
  exact int_102.Sub.comap_valuation_eq_one_iff_3 _

theorem index_multiset_subspace_eq {e : ℕ} (he : e ≤ 2 * D.arithmetic_compatibility_of_three_comparisons + 1) : multiset_indexed_subspace D e (index_multiset D) e = D.map_product_le_add_degree_1 e e := by
  have hcard : Multiset.card (index_multiset D) = 2 * D.arithmetic_compatibility_of_three_comparisons := by
    rw [index_multiset, Multiset.card_bind, weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, Finset.mul_sum]
    show (Finset.univ.val.map fun v => Multiset.card (Multiset.replicate (2 * D.R v) v)).sum = ∑ v, 2 * D.R v
    simp only [Multiset.card_replicate]
    rfl
  have height_bound_prod : multiset_polynomial D (index_multiset D) = D.composite_factor_eq_mul := by
    simp [multiset_polynomial, index_multiset, Multiset.map_bind, Multiset.prod_bind, weighted_atlas_transform.Data_1.composite_factor_eq_mul,
      Finset.prod_eq_multiset_prod]
  simp only [multiset_indexed_subspace, height_bound_prod, weighted_atlas_transform.Data_1.map_product_le_add_degree_1, min_eq_left he]
  rw [hcard]

theorem map_linear_form_le_succ_1 {e e' : ℕ} (he : e ≤ e') (α β : K) :
    (D.map_product_le_add_degree e e').map (linear_form_mul_matrix α β e') ≤ D.map_product_le_add_degree e (e' + 1) := by
  rw [int_102.Sub.map_le_iff_le_comap_1, weighted_atlas_transform.Data_1.map_product_le_add_degree, weighted_atlas_transform.Data_1.map_product_le_add_degree]
  refine iSup_le fun i => ?_
  have hi := i.isLt
  rw [← int_102.Sub.map_le_iff_le_comap_1, int_102.Sub.ring_map_comp_compatible, affine_matrix_eq_coeff_matrix,
    polynomial_coefficient_matrix_mul _ (by rw [natDegree_X_pow]; omega)]
  have hsplit : (C α * X + C β) * X ^ (i : ℕ) = C α * X ^ ((i : ℕ) + 1) + C β * X ^ (i : ℕ) := by ring
  rw [hsplit, coefficient_matrix_add, coefficient_matrix_const_mul, coefficient_matrix_const_mul]
  refine (PolynomialMatrixMethods.map_add_le_sup _ _ _).trans (sup_le ?_ ?_)
  · exact (int_102.Sub.map_smul_le _ _ _).trans
      (le_iSup_of_le (⟨(i : ℕ) + 1, by omega⟩ : Fin (e' + 1 - e + 1)) le_rfl)
  · exact (int_102.Sub.map_smul_le _ _ _).trans
      (le_iSup_of_le (⟨(i : ℕ), by omega⟩ : Fin (e' + 1 - e + 1)) le_rfl)

theorem linear_form_coefficient_matrix_commute (F : K[X]) {N j : ℕ} (hF : F.natDegree ≤ j) (α β : K) :
    rectangular_polynomial_matrix F (N + 1) (N + j + 1) * linear_form_mul_matrix α β N = linear_form_mul_matrix α β (N + j) * rectangular_polynomial_matrix F N (N + j) := by
  have h1 := natDegree_linear_le (a := α) (b := β)
  rw [affine_matrix_eq_coeff_matrix, affine_matrix_eq_coeff_matrix, polynomial_coefficient_matrix_mul _ (by omega), polynomial_coefficient_matrix_mul _ (by omega), mul_comm F]

theorem indexed_subspace_linear_image (e : ℕ) (v : Fin k) (m : Multiset (Fin k)) (N : ℕ) :
    multiset_indexed_subspace D e (v ::ₘ m) N = (multiset_indexed_subspace D e m (N + 1)).exi_108 (linear_form_mul_matrix (D.g v 0 0) (D.g v 0 1) N) := by
  have h1 := natDegree_linear_le (a := D.g v 0 0) (b := D.g v 0 1)
  have exists_mvpolynomial_of_bivariate : matrix_row_polynomial (D.g v) 0 * (m.map fun w => matrix_row_polynomial (D.g w) 0).prod =
      (m.map fun w => matrix_row_polynomial (D.g w) 0).prod * (C (D.g v 0 0) * X + C (D.g v 0 1)) := by
    rw [mul_comm]; rfl
  simp only [multiset_indexed_subspace, multiset_polynomial, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
  rw [int_102.Sub.matrix_pullback_comp, affine_matrix_eq_coeff_matrix, polynomial_coefficient_matrix_mul _ (by omega), exists_mvpolynomial_of_bivariate, Multiset.card_cons,
    show N + (Multiset.card m + 1) = N + 1 + Multiset.card m by omega]

theorem map_linear_form_le_succ {e N : ℕ} {m : Multiset (Fin k)} (he : e ≤ N + Multiset.card m) (α β : K) :
    (multiset_indexed_subspace D e m N).map (linear_form_mul_matrix α β N) ≤ multiset_indexed_subspace D e m (N + 1) := by
  rw [int_102.Sub.map_le_iff_le_comap_1, multiset_indexed_subspace, multiset_indexed_subspace, int_102.Sub.matrix_pullback_comp,
    show N + 1 + Multiset.card m = N + Multiset.card m + 1 by omega,
    linear_form_coefficient_matrix_commute _ (nat_degree_multiset_polynomial_le_card D m), ← int_102.Sub.matrix_pullback_comp]
  exact int_102.Sub.monotone_setoid_comap _ (int_102.Sub.map_le_iff_le_comap_1.1 (map_linear_form_le_succ_1 D he α β))

theorem multiset_indexed_subspace_le_cons {e N : ℕ} {m : Multiset (Fin k)} (he : e ≤ N + Multiset.card m) (v : Fin k) :
    multiset_indexed_subspace D e m N ≤ multiset_indexed_subspace D e (v ::ₘ m) N := by
  rw [indexed_subspace_linear_image, ← int_102.Sub.map_le_iff_le_comap_1]
  exact map_linear_form_le_succ D he _ _

variable [Infinite K]

theorem product_degree_map_identity {α β : K} (h : D.uniform_polynomial_criterion (β, -α)) {e e' : ℕ} (he : e ≤ e') :
    (D.map_product_le_add_degree e (e' + 1)).exi_108 (linear_form_mul_matrix α β e') = D.map_product_le_add_degree e e' := by
  have hab : (α, β) ≠ 0 := by
    rintro h0
    have hα : α = 0 := congrArg Prod.fst h0
    have hβ : β = 0 := congrArg Prod.snd h0
    exact h.1 (by simp [hα, hβ])
  have hq : C α * X + C β ≠ 0 := by
    intro h0
    apply hab
    have h1 := congrArg (fun f => f.coeff 1) h0
    have h_loc_23187 := congrArg (fun f => f.coeff 0) h0
    simp at h1 h_loc_23187
    simp [h1, h_loc_23187]
  refine le_antisymm ?_ (int_102.Sub.map_le_iff_le_comap_1.1 (map_linear_form_le_succ_1 D he α β))
  have hC : (D.map_product_le_add_degree e (e' + 1)).exi_108 (linear_form_mul_matrix α β e') ≤ D.map_111 e' := by
    rw [← D.pullback_degree_filtration_eq h e']
    exact int_102.Sub.monotone_setoid_comap _ (D.product_degree_le_filtration (by omega))
  have is_unit_of_matrix_base_change : ((D.map_product_le_add_degree e (e' + 1)).exi_108 (linear_form_mul_matrix α β e')).map (linear_form_mul_matrix α β e') ≤
      (D.map_product_le_add_degree e e').map (linear_form_mul_matrix α β e') := by
    rw [← D.linear_form_image_stable hab he]
    exact le_inf (int_102.Sub.map_comap_le_1 _ _) (int_102.Sub.map_monomial_1 _ hC)
  have hinj : int_102.Sub.exi_108 (M := M.toint_102) (linear_form_mul_matrix α β e') ⊥ = ⊥ := by
    rw [affine_matrix_eq_coeff_matrix]
    exact polynomial_matrix_map_bound hq e' 1 natDegree_linear_le
  calc (D.map_product_le_add_degree e (e' + 1)).exi_108 (linear_form_mul_matrix α β e')
      ≤ ((D.map_product_le_add_degree e e').map (linear_form_mul_matrix α β e')).exi_108 (linear_form_mul_matrix α β e') := int_102.Sub.map_le_iff_le_comap_1.1 is_unit_of_matrix_base_change
    _ = D.map_product_le_add_degree e e' := by rw [int_102.Sub.inf_comap_map_eq_sup, hinj, sup_bot_eq]

theorem linear_form_map_eq_subspace {α β : K} (h : D.uniform_polynomial_criterion (β, -α)) {e N : ℕ} {m : Multiset (Fin k)}
    (he : e ≤ N + Multiset.card m) :
    (multiset_indexed_subspace D e m (N + 1)).exi_108 (linear_form_mul_matrix α β N) = multiset_indexed_subspace D e m N := by
  rw [multiset_indexed_subspace, multiset_indexed_subspace, int_102.Sub.matrix_pullback_comp,
    show N + 1 + Multiset.card m = N + Multiset.card m + 1 by omega,
    linear_form_coefficient_matrix_commute _ (nat_degree_multiset_polynomial_le_card D m), ← int_102.Sub.matrix_pullback_comp, product_degree_map_identity D h he]

end com_125
