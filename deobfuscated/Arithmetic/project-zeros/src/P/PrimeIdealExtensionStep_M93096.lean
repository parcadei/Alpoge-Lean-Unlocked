module
public import P.EvalMemComplexityFiltration_M64247
public import P.ProductNeZero_M45986
import P.MatrixVectorPerturbationExpansion_M59348

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace Ari_102
namespace weighted_atlas_transform
namespace PolynomialMatrices_2
open int_102.Sub Fin_101 PolynomialMatrixAction
variable {K : Type} [Field K] {M : Fin_101.{0} K}

variable {U : ℕ → M.Sub Unit}

def exists_unimodular_of_eval_independent (U : ℕ → M.Sub Unit) : Inv_100 M := fun e => deriv_eq_sum_of_weighted_sum fun j : Fin e => U j

theorem map_subspace_le (hU : Monotone U) {e e' : ℕ} {T : Matrix (Fin e') (Fin e) K}
    (hT : ∀ (i : Fin e') (j : Fin e), (i : ℕ) < j → T i j = 0) : (exists_unimodular_of_eval_independent U e).map T ≤ exists_unimodular_of_eval_independent U e' := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_coordinate_product_iff _ _).2 fun i => ?_
  rw [show (fun _ : Unit => arithmeticAction_1 M.W T x i) = ∑ j, T i j • fun _ : Unit => x j by funext; simp [arithmeticAction_1]]
  refine Submodule.sum_mem _ fun j _ => (lt_or_ge (i : ℕ) j).elim (fun h => by simp [hT i j h]) fun h => ?_
  exact Submodule.smul_mem _ _ (hU h ((mem_coordinate_product_iff _ x).1 hx j))

theorem map_trunc_le (hU : Monotone U) (q e : ℕ) : (exists_unimodular_of_eval_independent U e).map (trunc K q e) ≤ exists_unimodular_of_eval_independent U q := 
  map_subspace_le hU fun _ _ h => by simp [trunc, h.ne]

theorem degree_bound_of_monotone (hU : Monotone U) : (exists_unimodular_of_eval_independent U).divisor_degree_bound := fun _ _ _ =>
  map_subspace_le hU fun i j h => by simp [linear_form_mul_matrix, h.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem linear_form_succ_image (hU : Monotone U) (α : K) {β : K} (hβ : β ≠ 0) (e : ℕ) :
    (exists_unimodular_of_eval_independent U (e + 1)).exi_108 (linear_form_mul_matrix α β e) = exists_unimodular_of_eval_independent U e := by
  refine le_antisymm (fun x hx => ?_) (map_le_iff_le_comap_2.1 (degree_bound_of_monotone hU α β e))
  refine (weighted_sum_map_eq (T := .of fun i j : Fin e => linear_form_mul_matrix α β e i.castSucc j) (fun _ _ h => hU h)
    (fun i j h => by simp [linear_form_mul_matrix, Fin.val_ne_of_ne h.ne, show (i : ℕ) ≠ j + 1 by omega])
      fun i => by simp [linear_form_mul_matrix, hβ]).le <| (mem_coordinate_product_iff _ _).2 fun i => (mem_coordinate_product_iff _ _).1 hx i.castSucc

theorem truncation_image_of_top (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    exists_unimodular_of_eval_independent U e = (exists_unimodular_of_eval_independent U q).exi_108 (trunc K q e) := by
  refine le_antisymm (map_le_iff_le_comap_2.1 (map_trunc_le hU q e)) fun x hx => (mem_coordinate_product_iff _ _).2 fun j => ?_
  by_cases h : (j : ℕ) < q
  · simpa [binary_map_apply_eq_sum, trunc, Fin.val_inj] using (mem_coordinate_product_iff _ _).1 hx ⟨j, h⟩
  · simp [top_le_iff.1 (hq ▸ hU (not_lt.1 h))]

private theorem map_eq_pullback_inverse {n : ℕ} {F : Matrix (Fin n) (Fin n) K} (hF : IsUnit F.det) (A : M.Sub (Fin n)) :
    A.map F = A.exi_108 F⁻¹ := map_eq_comap_of_inverse_2 (F.mul_nonsing_inv hF) (F.nonsing_inv_mul hF) A

variable {g : Matrix (Fin 2) (Fin 2) K}

def prime_ideal_extension_step (g : Matrix (Fin 2) (Fin 2) K) (U : ℕ → M.Sub Unit) : Inv_100 M := fun e => (exists_unimodular_of_eval_independent U e).map (symmetric_power_matrix g e)

theorem rectangular_matrix_bound (hg : g.det ≠ 0) (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    prime_ideal_extension_step g U e = (exists_unimodular_of_eval_independent U q).exi_108 (induced_rectangular_matrix g q e) := by
  dsimp only [prime_ideal_extension_step]
  rw [map_eq_pullback_inverse (isUnit_iff_ne_zero.2 (det_symmetric_power_ne_zero hg e)), truncation_image_of_top hU hq e, matrix_pullback_comp]; rfl

theorem linear_form_change_basis_1 (hg : g.det ≠ 0) (α β : K) (e : ℕ) : linear_form_mul_matrix α β e * symmetric_power_matrix g e = symmetric_power_matrix g (e + 1) *
    linear_form_mul_matrix ((α * g 1 1 - β * g 1 0) / g.det) ((g 0 0 * β - g 0 1 * α) / g.det) e := by
  set a := (α * g 1 1 - β * g 1 0) / g.det
  set b := (g 0 0 * β - g 0 1 * α) / g.det
  have hL : C α * X + C β = matrix_row_polynomial g 0 * C a + matrix_row_polynomial g 1 * C b := by
    obtain ⟨h1, h2⟩ : a * g 0 0 + b * g 1 0 = α ∧ a * g 0 1 + b * g 1 1 = β := by
      constructor <;> (simp only [a, b]; field_simp; rw [Matrix.det_fin_two]; ring)
    rw [← h1, ← h2]
    simp only [matrix_row_polynomial, map_add, map_mul]
    ring
  ext i j
  rw [affine_matrix_eq_coeff_matrix, show symmetric_power_matrix g e = exists_independent_test_columns _ e from rfl, matrix_mul_test_columns _ (row_product_nat_degree_lt g)]
  have hm (k : Fin (e + 1)) : linear_form_mul_matrix a b e k j = (if k = j.succ then a else 0) + if k = j.castSucc then b else 0 := by
    simp [linear_form_mul_matrix, Fin.ext_iff]
  simp only [Matrix.mul_apply, hm, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, exists_independent_test_columns, symmetric_power_matrix]
  rw [← coeff_mul_C, ← coeff_mul_C, ← coeff_add, Fin.val_succ, Fin.val_castSucc,
    show e + 1 - 1 - (j + 1 : ℕ) = e - 1 - j by omega, show e + 1 - 1 - (j : ℕ) = e - 1 - j + 1 by omega, hL]
  ring_nf

theorem divisor_degree_bound_of_monotone (hg : g.det ≠ 0) (hU : Monotone U) : (prime_ideal_extension_step g U).divisor_degree_bound := fun α β e => by
  rw [prime_ideal_extension_step, prime_ideal_extension_step, ring_map_comp_compatible, linear_form_change_basis_1 hg, ← ring_map_comp_compatible]
  exact map_monomial_1 _ (degree_bound_of_monotone hU _ _ e)

theorem map_linear_form_matrix (hg : g.det ≠ 0) (hU : Monotone U) {α β : K} (h : g 0 0 * β - g 0 1 * α ≠ 0) (e : ℕ) :
    (prime_ideal_extension_step g U (e + 1)).exi_108 (linear_form_mul_matrix α β e) = prime_ideal_extension_step g U e := by
  have hu := fun n => isUnit_iff_ne_zero.2 (det_symmetric_power_ne_zero hg n)
  dsimp only [prime_ideal_extension_step]
  rw [map_eq_pullback_inverse (hu _), map_eq_pullback_inverse (hu _), matrix_pullback_comp,
    ← Matrix.mul_nonsing_inv_cancel_right _ (linear_form_mul_matrix α β e) (hu e), linear_form_change_basis_1 hg, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left _ _ (hu _), ← matrix_pullback_comp, linear_form_succ_image hU _ (div_ne_zero h hg)]

end PolynomialMatrices_2
end weighted_atlas_transform
end Ari_102
