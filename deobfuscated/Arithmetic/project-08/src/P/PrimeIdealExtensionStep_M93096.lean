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
  have sum : (fun _ : Unit => arithmeticAction_1 M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
    funext u
    simp [binary_map_apply_eq_sum]
  rw [sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases lt_or_ge (i : ℕ) j with h | h
  · rw [hT i j h, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hU h ((mem_coordinate_product_iff _ x).1 hx j))

theorem map_trunc_le (hU : Monotone U) (q e : ℕ) : (exists_unimodular_of_eval_independent U e).map (trunc K q e) ≤ exists_unimodular_of_eval_independent U q :=
  map_subspace_le hU fun _ _ h => ite_eq_right h.ne

theorem degree_bound_of_monotone (hU : Monotone U) : (exists_unimodular_of_eval_independent U).divisor_degree_bound := fun α β e =>
  map_subspace_le hU fun i j h => by simp [linear_form_mul_matrix, h.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem linear_form_succ_image (hU : Monotone U) (α : K) {β : K} (hβ : β ≠ 0) (e : ℕ) :
    (exists_unimodular_of_eval_independent U (e + 1)).exi_108 (linear_form_mul_matrix α β e) = exists_unimodular_of_eval_independent U e := by
  refine le_antisymm ?_ (map_le_iff_le_comap_2.1 (degree_bound_of_monotone hU α β e))
  refine (monotone_setoid_comap _ (map_le_iff_le_comap_2.1 (map_trunc_le hU e (e + 1)))).trans_eq ?_
  have entry : ∀ i j : Fin e, (trunc K e (e + 1) * linear_form_mul_matrix α β e) i j =
      (if (i : ℕ) = j + 1 then α else 0) + if (i : ℕ) = j then β else 0 := fun i j => by
    simp [linear_form_matrix_entry, trunc]
  rw [matrix_pullback_comp]
  refine weighted_sum_map_eq (fun _ _ h => hU h) (fun i j h => ?_) fun i => by simpa [entry] using hβ
  have h' : (i : ℕ) < j := h
  simp [entry, h'.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem truncation_image_of_top (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    exists_unimodular_of_eval_independent U e = (exists_unimodular_of_eval_independent U q).exi_108 (trunc K q e) := by
  refine le_antisymm (map_le_iff_le_comap_2.1 (map_trunc_le hU q e)) fun x hx => (mem_coordinate_product_iff _ x).2 fun j => ?_
  rcases lt_or_ge (j : ℕ) q with h | h
  · have coeff : arithmeticAction_1 M.W (trunc K q e) x ⟨j, h⟩ = x j := by simp [binary_map_apply_eq_sum, trunc, Fin.val_inj]
    simpa only [coeff] using (mem_coordinate_product_iff _ _).1 (mem_matrix_preimage_iff.1 hx)      ⟨j, h⟩
  · exact hU h (hq.ge (subfield_condition_top _))

variable {g : Matrix (Fin 2) (Fin 2) K}

def prime_ideal_extension_step (g : Matrix (Fin 2) (Fin 2) K) (U : ℕ → M.Sub Unit) : Inv_100 M := fun e => (exists_unimodular_of_eval_independent U e).map (symmetric_power_matrix g e)

theorem rectangular_matrix_bound (hg : g.det ≠ 0) (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    prime_ideal_extension_step g U e = (exists_unimodular_of_eval_independent U q).exi_108 (induced_rectangular_matrix g q e) := by
  have unit := (det_symmetric_power_ne_zero hg e).isUnit
  rw [prime_ideal_extension_step, map_eq_comap_of_inverse_2 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit),
    truncation_image_of_top hU hq e, matrix_pullback_comp, induced_rectangular_matrix]

theorem linear_form_change_basis_1 (hg : g.det ≠ 0) (α β : K) (e : ℕ) : linear_form_mul_matrix α β e * symmetric_power_matrix g e = symmetric_power_matrix g (e + 1) *
    linear_form_mul_matrix ((α * g 1 1 - β * g 1 0) / g.det) ((g 0 0 * β - g 0 1 * α) / g.det) e := by
  rw [MatrixPolynomials.linear_form_symmetric_power_action]
  congr 2 <;> field_simp <;> rw [Matrix.det_fin_two] <;> ring

theorem divisor_degree_bound_of_monotone (hg : g.det ≠ 0) (hU : Monotone U) : (prime_ideal_extension_step g U).divisor_degree_bound := fun α β e => by
  rw [prime_ideal_extension_step, prime_ideal_extension_step, ring_map_comp_compatible, linear_form_change_basis_1 hg, ← ring_map_comp_compatible]
  exact map_monomial_1 _ (degree_bound_of_monotone hU _ _ e)

theorem map_linear_form_matrix (hg : g.det ≠ 0) (hU : Monotone U) {α β : K} (h : g 0 0 * β - g 0 1 * α ≠ 0) (e : ℕ) :
    (prime_ideal_extension_step g U (e + 1)).exi_108 (linear_form_mul_matrix α β e) = prime_ideal_extension_step g U e := by
  rw [← map_inverse_image_of_det_ne_zero (det_symmetric_power_ne_zero hg e) (exi_108 _ _), matrix_pullback_comp, linear_form_change_basis_1 hg, ← matrix_pullback_comp, prime_ideal_extension_step,
    comap_map_of_det_ne_zero (det_symmetric_power_ne_zero hg _), linear_form_succ_image hU _ (div_ne_zero h hg), prime_ideal_extension_step]

end PolynomialMatrices_2
end weighted_atlas_transform
end Ari_102
