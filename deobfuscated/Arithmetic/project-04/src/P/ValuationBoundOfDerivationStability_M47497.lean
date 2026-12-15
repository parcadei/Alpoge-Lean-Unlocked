module

public import P.OnePointFactorNeZero_M86677
public import P.ExistsBoundedLocalIdealExpansion_M19127
import P.ExistsMarkedCurveFamily_M13905
import P.MatrixVectorPerturbationExpansion_M59348

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone
namespace weighted_atlas_transform
namespace PolynomialMatrix_10
open int_102 int_102.Sub
variable {K : Type} [Field K] {M : Fin_101.{0} K} {g g' : Matrix (Fin 2) (Fin 2) K} {X X' : ℕ → M.Sub Unit}

def valuation_bound_of_derivation_stability (g : Matrix (Fin 2) (Fin 2) K) (X : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (deriv_eq_sum_of_weighted_sum fun j : Fin e => X j).map (symmetric_power_matrix g e)

theorem map_symmetric_power_eq_inverse_image (hg : g.det ≠ 0) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (symmetric_power_matrix g e) = A.exi_108 (symmetric_power_matrix g⁻¹ e) :=
  map_eq_comap_of_inverse_2 (by rw [← symmetric_power_matrix_mul, Matrix.nonsing_inv_mul g hg.isUnit, symmetric_power_matrix_one])
    (by rw [← symmetric_power_matrix_mul, Matrix.mul_nonsing_inv g hg.isUnit, symmetric_power_matrix_one]) A

theorem valuation_bound_top_1 (hg : g.det ≠ 0) (hX : ∀ j, X j = ⊤) (e : ℕ) : valuation_bound_of_derivation_stability g X e = ⊤ := by
  simp only [valuation_bound_of_derivation_stability, hX, product_top_eq_top, map_symmetric_power_eq_inverse_image hg, matrix_comap_top]

private theorem symmetric_power_matrix_lower_triangular {u : Matrix (Fin 2) (Fin 2) K} (hu : u 0 1 = 0) {e : ℕ} {i j : Fin e} (h : i < j) :
    symmetric_power_matrix u e i j = 0 := by
  rw [symmetric_power_matrix, matrix_row_polynomial, hu, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    ite_eq_right (not_le.2 (show (i : ℕ) < j from h)), mul_zero]

private theorem derivation_stability_bound_mono (hg : g.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    valuation_bound_of_derivation_stability g' X e ≤ valuation_bound_of_derivation_stability g X e := by
  have eq : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit).symm
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 0) 1
    rw [Matrix.mul_apply] at this ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, this]
    simp
  rw [valuation_bound_of_derivation_stability, eq, symmetric_power_matrix_mul, ← Sub.ring_map_comp_compatible]
  exact Sub.map_monomial_1 _ (map_le_of_family_invariant (fun _ _ hij => hX hij) fun _ _ => symmetric_power_matrix_lower_triangular hu)

theorem derivation_bound_congr (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    valuation_bound_of_derivation_stability g' X e = valuation_bound_of_derivation_stability g X e := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 (congrFun (h.trans (zero_smul _ _))))
  exact le_antisymm (derivation_stability_bound_mono hg h hX e) (derivation_stability_bound_mono hg' (c := c⁻¹) (by rw [h, inv_smul_smul₀ hc]) hX e)

private theorem linear_form_action_cons_zero {e : ℕ} (y : Fin e → M.W) : arithmeticAction_1 M.W (linear_form_mul_matrix (1 : K) 0 e) y = Fin.cons 0 y := by
  funext i
  simp only [binary_map_apply_eq_sum, linear_form_mul_matrix, ite_self, add_zero]
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.val_inj]

private theorem linear_form_action_snoc_zero {e : ℕ} (y : Fin e → M.W) : arithmeticAction_1 M.W (linear_form_mul_matrix (0 : K) 1 e) y = Fin.snoc y 0 := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [binary_map_apply_eq_sum, linear_form_mul_matrix, fun j : Fin e => j.2.ne']
  · simp [binary_map_apply_eq_sum, linear_form_mul_matrix, Fin.val_inj]

private theorem map_linear_form_cons (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    (deriv_eq_sum_of_weighted_sum fun j : Fin (e + 1) => X' j) = (deriv_eq_sum_of_weighted_sum fun j : Fin e => X j).map (linear_form_mul_matrix 1 0 e) := by
  refine Sub.ext fun x => (mem_coordinate_product_iff _ x).trans (Fin.forall_fin_succ.trans ?_)
  simp only [Sub.variable_pow_eq_sum_iff_map, mem_coordinate_product_iff, linear_form_action_cons_zero, Fin.val_zero, Fin.val_succ, h₀, h]
  constructor
  · rintro ⟨hx₀, hx⟩
    have : x 0 = 0 := congrFun hx₀ ()
    exact ⟨Fin.tail x, hx, this ▸ Fin.cons_self_tail x⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩

private theorem map_linear_form_snoc (X : ℕ → M.Sub Unit) (e : ℕ) :
    (deriv_eq_sum_of_weighted_sum fun j : Fin (e + 1) => X j).exi_108 (linear_form_mul_matrix 0 1 e) = deriv_eq_sum_of_weighted_sum fun j : Fin e => X j := by
  refine Sub.ext fun y => ?_
  simp only [Sub.mem_matrix_preimage_iff, mem_coordinate_product_iff, linear_form_action_snoc_zero, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc]
  exact and_iff_left (Submodule.zero_mem _)

theorem valuation_map_linear_form_mul (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    valuation_bound_of_derivation_stability g X' (e + 1) = (valuation_bound_of_derivation_stability g X e).map (linear_form_mul_matrix (g 0 0) (g 0 1) e) := by
  rw [valuation_bound_of_derivation_stability, valuation_bound_of_derivation_stability, map_linear_form_cons h₀ h, Sub.ring_map_comp_compatible, Sub.ring_map_comp_compatible, MatrixPolynomials.linear_form_symmetric_power_action]
  simp

private theorem linear_form_change_basis (hg : g.det ≠ 0) (e : ℕ) :
    (valuation_bound_of_derivation_stability g X (e + 1)).exi_108 (linear_form_mul_matrix (g 1 0) (g 1 1) e) = valuation_bound_of_derivation_stability g X e := by
  have inv := fun j => congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at inv
  rw [valuation_bound_of_derivation_stability, valuation_bound_of_derivation_stability, map_symmetric_power_eq_inverse_image hg, map_symmetric_power_eq_inverse_image hg, matrix_pullback_comp, MatrixPolynomials.linear_form_symmetric_power_action, inv, inv,
    ← matrix_pullback_comp, ← map_linear_form_snoc X e]
  simp

theorem valuation_preimage_linear_form_mul (hg : g.det ≠ 0) {α β : K} (h : g 0 0 * β ≠ g 0 1 * α) (hX : Monotone X) (e : ℕ) :
    (valuation_bound_of_derivation_stability g X (e + 1)).exi_108 (linear_form_mul_matrix α β e) = valuation_bound_of_derivation_stability g X e := by
  have det : (!![g 0 0, g 0 1; α, β] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rwa [Matrix.det_fin_two_of, sub_ne_zero]
  have row : (!![g 0 0, g 0 1; α, β] : Matrix (Fin 2) (Fin 2) K) 0 = (1 : K) • g 0 := by
    funext i
    fin_cases i <;> simp
  rw [← derivation_bound_congr hg det row hX, ← derivation_bound_congr hg det row hX]
  exact linear_form_change_basis det e

end PolynomialMatrix_10
end weighted_atlas_transform
end Ari_102
