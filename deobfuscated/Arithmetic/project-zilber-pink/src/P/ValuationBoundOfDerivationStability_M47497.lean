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
    A.map (symmetric_power_matrix g e) = A.exi_108 (symmetric_power_matrix g⁻¹ e) := by
  refine int_102.Sub.map_eq_comap_of_inverse_2 ?_ ?_ A <;> simp [← symmetric_power_matrix_mul, hg, symmetric_power_matrix_one]

theorem valuation_bound_top_1 (hg : g.det ≠ 0) (hX : ∀ j, X j = ⊤) (e : ℕ) : valuation_bound_of_derivation_stability g X e = ⊤ := by
  simp only [valuation_bound_of_derivation_stability, hX, product_top_eq_top, map_symmetric_power_eq_inverse_image hg, int_102.Sub.matrix_comap_top]

private theorem symmetric_power_matrix_lower_triangular {u : Matrix (Fin 2) (Fin 2) K} (hu : u 0 1 = 0) {e : ℕ} {i j : Fin e} (h : i < j) :
    symmetric_power_matrix u e i j = 0 := by
  show (matrix_row_polynomial u 0 ^ (j : ℕ) * matrix_row_polynomial u 1 ^ (e - 1 - j)).coeff i = 0
  refine Polynomial.X_pow_dvd_iff.1 (dvd_mul_of_dvd_left ?_ _) i h
  simp [matrix_row_polynomial, hu, mul_pow]

private theorem derivation_stability_bound_mono (hg : g.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    valuation_bound_of_derivation_stability g' X e ≤ valuation_bound_of_derivation_stability g X e := by
  have hu := isUnit_iff_ne_zero.2 hg
  have hei_103 : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.mul_apply]
    simp_rw [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply,
      Matrix.mul_nonsing_inv _ hu]
    simp
  rw [valuation_bound_of_derivation_stability, valuation_bound_of_derivation_stability, ← Matrix.nonsing_inv_mul_cancel_right g g' hu, symmetric_power_matrix_mul, ← int_102.Sub.ring_map_comp_compatible]
  exact int_102.Sub.map_monomial_1 _ (map_le_of_family_invariant (fun a b hab => hX hab) fun i j hij => symmetric_power_matrix_lower_triangular hei_103 hij)

theorem derivation_bound_congr (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    valuation_bound_of_derivation_stability g' X e = valuation_bound_of_derivation_stability g X e := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 fun k => by simp [h])
  refine le_antisymm (derivation_stability_bound_mono hg h hX e) (derivation_stability_bound_mono hg' (c := c⁻¹) ?_ hX e)
  rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem linear_form_action_cons_zero {e : ℕ} (y : Fin e → M.W) : arithmeticAction_1 M.W (linear_form_mul_matrix (1 : K) 0 e) y = Fin.cons 0 y := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k <;> simp [binary_map_apply_eq_sum, linear_form_mul_matrix, Fin.val_inj]
  exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp_all

private theorem linear_form_action_snoc_zero {e : ℕ} (y : Fin e → M.W) : arithmeticAction_1 M.W (linear_form_mul_matrix (0 : K) 1 e) y = Fin.snoc y 0 := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k <;>
    simp [binary_map_apply_eq_sum, linear_form_mul_matrix, Fin.val_inj, fun i : Fin e => i.isLt.ne']

private theorem map_linear_form_cons (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    (deriv_eq_sum_of_weighted_sum fun j : Fin (e + 1) => X' j) = (deriv_eq_sum_of_weighted_sum fun j : Fin e => X j).map (linear_form_mul_matrix 1 0 e) := by
  ext x
  rw [int_102.Sub.variable_pow_eq_sum_iff_map, mem_coordinate_product_iff]
  simp_rw [linear_form_action_cons_zero]
  constructor
  · intro hx
    have h0 : x 0 = 0 := congrFun (by simpa [h₀] using hx 0) ()
    refine ⟨Fin.tail x, (mem_coordinate_product_iff _ _).2 fun j => by simpa [h, Fin.tail] using hx j.succ, ?_⟩
    rw [← h0, Fin.cons_self_tail]
  · rintro ⟨y, hy, rfl⟩ j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [h₀]
      rfl
    · simpa [h] using (mem_coordinate_product_iff _ _).1 hy j

private theorem map_linear_form_snoc (X : ℕ → M.Sub Unit) (e : ℕ) :
    (deriv_eq_sum_of_weighted_sum fun j : Fin (e + 1) => X j).exi_108 (linear_form_mul_matrix 0 1 e) = deriv_eq_sum_of_weighted_sum fun j : Fin e => X j := by
  ext y
  rw [int_102.Sub.mem_matrix_preimage_iff, linear_form_action_snoc_zero, mem_coordinate_product_iff, mem_coordinate_product_iff, Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, and_iff_left_iff_imp]
  exact fun _ => (X e).1.zero_mem

theorem valuation_map_linear_form_mul (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    valuation_bound_of_derivation_stability g X' (e + 1) = (valuation_bound_of_derivation_stability g X e).map (linear_form_mul_matrix (g 0 0) (g 0 1) e) := by
  simp [valuation_bound_of_derivation_stability, map_linear_form_cons h₀ h, int_102.Sub.ring_map_comp_compatible, MatrixPolynomials.linear_form_symmetric_power_action]

private theorem linear_form_change_basis (hg : g.det ≠ 0) (e : ℕ) :
    (valuation_bound_of_derivation_stability g X (e + 1)).exi_108 (linear_form_mul_matrix (g 1 0) (g 1 1) e) = valuation_bound_of_derivation_stability g X e := by
  have hu := isUnit_iff_ne_zero.2 hg
  have hm : symmetric_power_matrix g⁻¹ (e + 1) * linear_form_mul_matrix (g 1 0) (g 1 1) e = linear_form_mul_matrix (0 : K) 1 e * symmetric_power_matrix g⁻¹ e := by
    have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv g hu) 1)
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h1
    simp [MatrixPolynomials.linear_form_symmetric_power_action, h1]
  rw [valuation_bound_of_derivation_stability, valuation_bound_of_derivation_stability, map_symmetric_power_eq_inverse_image hg, map_symmetric_power_eq_inverse_image hg, int_102.Sub.matrix_pullback_comp, hm, ← int_102.Sub.matrix_pullback_comp, map_linear_form_snoc]

theorem valuation_preimage_linear_form_mul (hg : g.det ≠ 0) {α β : K} (h : g 0 0 * β ≠ g 0 1 * α) (hX : Monotone X) (e : ℕ) :
    (valuation_bound_of_derivation_stability g X (e + 1)).exi_108 (linear_form_mul_matrix α β e) = valuation_bound_of_derivation_stability g X e := by
  have hg₁ : (!![g 0 0, g 0 1; α, β]).det ≠ 0 := by rw [Matrix.det_fin_two_of]; exact sub_ne_zero.2 h
  have height_bihomogeneous_le : (!![g 0 0, g 0 1; α, β]) 0 = (1 : K) • g 0 := by ext k; fin_cases k <;> simp
  simpa [derivation_bound_congr hg hg₁ height_bihomogeneous_le hX] using linear_form_change_basis (X := X) hg₁ e

end PolynomialMatrix_10
end weighted_atlas_transform
end Ari_102
