module
public import P.PolynomialExpressionBoundMapOfMonomial_M22454
public import P.LinearFormMatrixEntry_M89775

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102
namespace weighted_atlas_transform
namespace MatrixPolynomials
open int_102.Sub Fin_101 PolynomialMatrixAction
variable {K : Type} [Field K] {M : Fin_101.{0} K}

section Directed
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Nonempty J]

theorem map_indexed_sup_1 (t : Matrix κ ι K) {A : J → M.Sub κ} (h : Directed (· ≤ ·) A) :
    exi_108 t (⨆ j, A j : M.Sub κ) = (⨆ j, (A j).exi_108 t : M.Sub ι) := by
  refine CompleteValuedLattice.map_directed_sup (f := fun B : M.Sub κ => (B.exi_108 t : M.Sub ι))
    (fun _ _ hxy => int_102.Sub.monotone_setoid_comap t hxy) (C := 1) (fun x y hxy => ?_) h
  have h₁ := ENNReal.toReal_mono (Fin_101.rel_ne_top_of_generic_fiberwise x y) (M.rel_comap_le t x y)
  rw [Fin_101.rel_to_real_eq_sub, Fin_101.rel_to_real_eq_sub] at h₁
  simp only [Con_101.rel, inf_eq_right.2 hxy, inf_eq_right.2 (int_102.Sub.monotone_setoid_comap t hxy)] at h₁
  linarith

theorem bound_i_sup_of_uniform_bound {A : J → M.Sub ι} (h : Directed (· ≤ ·) A) {c : ℝ} (hc : ∀ j, eta_100 (A j) ≤ c) :
    eta_100 (⨆ j, A j : M.Sub ι) ≤ c :=
  (CompleteValuedLattice.is_lub_val_directed_range h).2 (Set.forall_mem_range.2 hc)
end Directed

inductive LinearFactorProduct : K[X] → ℕ → Prop
  | one : LinearFactorProduct 1 0
  | cons {α β : K} (h : (α, β) ≠ 0) {q : K[X]} {m : ℕ} : LinearFactorProduct q m → LinearFactorProduct ((C α * X + C β) * q) (m + 1)

theorem LinearFactorProduct.minpoly_nat_degree_le_of_size {q : K[X]} {m : ℕ} (h : LinearFactorProduct q m) : q.natDegree ≤ m := by
  induction h with
  | one => simp
  | @cons α β _ q m _ ih => exact natDegree_mul_le.trans (by have := nat_degree_linear_factor_le_one α β; omega)

theorem LinearFactorProduct.mul {q q' : K[X]} {m m' : ℕ} (h : LinearFactorProduct q m) (h' : LinearFactorProduct q' m') : LinearFactorProduct (q * q') (m' + m) := by
  induction h with
  | one => simpa using h'
  | cons h₀ _ ih => rw [mul_assoc, ← Nat.add_assoc]; exact ih.cons h₀

theorem linear_factor_product_of_prod {m : ℕ} (l : Fin m → K × K) (hl : ∀ i, l i ≠ 0) :
    LinearFactorProduct (∏ i, (C (l i).1 * X + C (l i).2)) m := by
  induction m with
  | zero => simpa using (LinearFactorProduct.one : LinearFactorProduct (1 : K[X]) 0)
  | succ m ih => rw [Fin.prod_univ_succ]; exact LinearFactorProduct.cons (hl 0) (ih _ fun i => hl i.succ)

theorem LinearFactorProduct.finite_family_comparison {q : K[X]} {m : ℕ} (h : LinearFactorProduct q m) :
    ∃ l : Fin m → K × K, (∀ i, l i ≠ 0) ∧ q = ∏ i, (C (l i).1 * X + C (l i).2) := by
  induction h with
  | one => exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | @cons α β h₀ q m _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨Fin.cons (α, β) l, fun i => Fin.cases h₀ hl i, by simp [Fin.prod_univ_succ]⟩

section PrimeDistribution_3
variable {a : Inv_100 M}

abbrev polynomial_matrix_3 (K : Type) [Field K] := {x : K[X] × ℕ // LinearFactorProduct x.1 x.2}

instance : Nonempty (polynomial_matrix_3 K) := ⟨⟨(1, 0), LinearFactorProduct.one⟩⟩

def exists_marked_curve_family (a : Inv_100 M) (e : ℕ) (x : polynomial_matrix_3 K) : M.Sub (Fin e) := (a (e + x.1.2)).exi_108 (rectangular_polynomial_matrix x.1.1 e (e + x.1.2))

theorem transform_eq_supremum_family (a : Inv_100 M) (e : ℕ) : a.transform_siegel_family e = ⨆ x, exists_marked_curve_family a e x := by
  dsimp only [Inv_100.transform_siegel_family]
  refine le_antisymm (iSup_le fun m => iSup_le fun l => iSup_le fun hl => ?_) (iSup_le ?_)
  · exact le_iSup (exists_marked_curve_family a e) ⟨(_, m), linear_factor_product_of_prod l hl⟩
  · rintro ⟨⟨q, m⟩, hq⟩
    obtain ⟨l, hl, rfl⟩ := LinearFactorProduct.finite_family_comparison (q := q) (m := m) hq
    exact le_iSup_of_le m (le_iSup_of_le l (le_iSup_of_le hl le_rfl))

theorem coefficient_matrix_bound {q : K[X]} {m e e' : ℕ} (h : LinearFactorProduct q m) (he : e' = e + m) :
    (a e').exi_108 (rectangular_polynomial_matrix q e e') ≤ a.transform_siegel_family e := by
  subst he
  rw [transform_eq_supremum_family]
  exact le_iSup (exists_marked_curve_family a e) ⟨(q, m), h⟩

theorem le_transform_siegel_family (a : Inv_100 M) (e : ℕ) : a e ≤ a.transform_siegel_family e := by
  have h := coefficient_matrix_bound (a := a) (LinearFactorProduct.one (K := K)) (Nat.add_zero e).symm
  rwa [coefficient_matrix_one_diag, int_102.Sub.comap_valuation_eq_one_iff_3] at h

theorem coefficient_matrix_composition_le (h : a.divisor_degree_bound) {q q' : K[X]} {e e' e'' : ℕ} (hq : q.natDegree + e ≤ e')
    (hq' : q'.natDegree + e' ≤ e'') : (a e').exi_108 (rectangular_polynomial_matrix q e e') ≤ (a e'').exi_108 (rectangular_polynomial_matrix (q' * q) e e'') := by
  rw [← polynomial_coefficient_matrix_mul q' hq e'', ← int_102.Sub.matrix_pullback_comp]
  exact int_102.Sub.monotone_setoid_comap _ (int_102.Sub.map_le_iff_le_comap_2.1 (map_polynomial_le_of_map_variable_le h fun j hj => by omega))

theorem directed_marked_curve_family (h : a.divisor_degree_bound) (e : ℕ) : Directed (· ≤ ·) (exists_marked_curve_family a e) := by
  rintro ⟨⟨q, m⟩, hq⟩ ⟨⟨q', m'⟩, hq'⟩
  have : q.natDegree ≤ m := hq.minpoly_nat_degree_le_of_size
  have : q'.natDegree ≤ m' := hq'.minpoly_nat_degree_le_of_size
  refine ⟨⟨(q' * q, m + m'), hq'.mul hq⟩, ?_, ?_⟩ <;> dsimp only [exists_marked_curve_family]
  · exact coefficient_matrix_composition_le h (by omega) (by omega)
  · simp only [mul_comm q' q]
    exact coefficient_matrix_composition_le h (by omega) (by omega)

theorem transformed_family_saturated (h : a.divisor_degree_bound) : a.transform_siegel_family.IsSaturated_1 := by
  intro α β e h₀
  have hle : (C α * X + C β).natDegree + e ≤ e + 1 := by have := nat_degree_linear_factor_le_one α β; omega
  refine le_antisymm ?_ ?_
  · rw [transform_eq_supremum_family a (e + 1), map_indexed_sup_1 _ (directed_marked_curve_family h (e + 1))]
    refine iSup_le fun ⟨⟨q, m⟩, hq⟩ => ?_
    dsimp only [exists_marked_curve_family]
    rw [int_102.Sub.matrix_pullback_comp, affine_matrix_eq_coeff_matrix, polynomial_coefficient_matrix_mul (e := e) (e' := e + 1) q hle (e + 1 + m), mul_comm q]
    exact coefficient_matrix_bound (hq.cons h₀) (by omega)
  · rw [transform_eq_supremum_family a e]
    refine iSup_le fun ⟨⟨q, m⟩, hq⟩ => ?_
    have := hq.minpoly_nat_degree_le_of_size
    dsimp only [exists_marked_curve_family] at *
    refine le_trans ?_ (int_102.Sub.monotone_setoid_comap (linear_form_mul_matrix α β e) (coefficient_matrix_bound (e := e + 1) hq rfl))
    rw [int_102.Sub.matrix_pullback_comp, affine_matrix_eq_coeff_matrix, polynomial_coefficient_matrix_mul (e := e) (e' := e + 1) q hle (e + 1 + m), mul_comm q]
    exact coefficient_matrix_composition_le h (e' := e + m) (by omega) (by omega)

end PrimeDistribution_3

theorem weighted_tensor_sum_integral {J : Type} [Fintype J] (S : M.Sub Unit) : (deriv_eq_sum_of_weighted_sum fun _ : J => S) = S.pow J :=
  int_102.Sub.ext fun x => (mem_coordinate_product_iff _ x).trans int_102.Sub.aeval_mem_submodule_pow.symm

private theorem is_coprime_of_pair_ne_zero {α β : K} (h : (α, β) ≠ 0) : IsCoprime α β := by
  by_cases hα : α = 0
  · have hβ : β ≠ 0 := fun hβ => h (by rw [hα, hβ]; rfl)
    exact ⟨0, β⁻¹, by simp [hβ]⟩
  · exact ⟨α⁻¹, 0, by simp [hα]⟩

theorem saturated_constant_sum (S : M.Sub Unit) : Inv_100.IsSaturated_1 fun e => deriv_eq_sum_of_weighted_sum fun _ : Fin e => S := by
  intro α β e h₀
  show (deriv_eq_sum_of_weighted_sum fun _ : Fin (e + 1) => S).exi_108 (linear_form_mul_matrix α β e) = deriv_eq_sum_of_weighted_sum fun _ : Fin e => S
  rw [weighted_tensor_sum_integral, weighted_tensor_sum_integral]
  obtain ⟨s, hs⟩ := exists_left_inverse_linear_form_mul (is_coprime_of_pair_ne_zero h₀) e
  refine le_antisymm ?_ (int_102.Sub.map_le_iff_le_comap_2.1 (int_102.Sub.map_pow_le_pow_1 _ S))
  calc _ = ((S.pow (Fin (e + 1))).exi_108 (linear_form_mul_matrix α β e)).map (s * linear_form_mul_matrix α β e) := by
        rw [hs, int_102.Sub.map_one_1]
    _ ≤ (S.pow (Fin (e + 1))).map s := by
        rw [← int_102.Sub.ring_map_comp_compatible]; exact int_102.Sub.map_monomial_1 s (int_102.Sub.map_le_iff_le_comap_2.2 le_rfl)
    _ = S.pow (Fin e) := int_102.Sub.map_id_pow hs S

theorem linear_form_symmetric_power_action (g : Matrix (Fin 2) (Fin 2) K) (α β : K) (e : ℕ) :
    symmetric_power_matrix g (e + 1) * linear_form_mul_matrix α β e =
      linear_form_mul_matrix (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * symmetric_power_matrix g e := by
  ext r i
  rw [linear_form_matrix_entry, affine_matrix_eq_coeff_matrix,
    show symmetric_power_matrix g e = exists_independent_test_columns (fun j : Fin e => matrix_row_polynomial g 0 ^ (j : ℕ) * matrix_row_polynomial g 1 ^ (e - 1 - j)) e from rfl,
    matrix_mul_test_columns _ (row_product_nat_degree_lt g) (e + 1)]
  simp only [symmetric_power_matrix, exists_independent_test_columns, Fin.val_succ, Fin.val_castSucc]
  rw [← coeff_mul_C, ← coeff_mul_C, ← coeff_add]
  congr 2
  have hi := i.isLt
  obtain ⟨k, hk⟩ : ∃ k, e - 1 - (i : ℕ) = k := ⟨_, rfl⟩
  rw [show e + 1 - 1 - ((i : ℕ) + 1) = k by omega, show e + 1 - 1 - (i : ℕ) = k + 1 by omega, hk]
  simp only [matrix_row_polynomial, C_add, C_mul]
  ring

theorem symmetric_power_inverse_action (γ : GL (Fin 2) K) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (symmetric_power_matrix (γ : Matrix (Fin 2) (Fin 2) K) e) = A.exi_108 (symmetric_power_matrix (γ⁻¹ : GL (Fin 2) K) e) :=
  int_102.Sub.map_eq_comap_of_inverse_2 (by rw [← symmetric_power_matrix_mul, Units.inv_mul, symmetric_power_matrix_one])
    (by rw [← symmetric_power_matrix_mul, Units.mul_inv, symmetric_power_matrix_one]) A

private theorem measure_coordinate_estimate {g : Matrix (Fin 2) (Fin 2) K} (hd : g.det ≠ 0) {α β : K} (h : (α, β) ≠ 0) :
    (α * g 0 0 + β * g 1 0, α * g 0 1 + β * g 1 1) ≠ 0 := by
  rw [Matrix.det_fin_two] at hd
  rw [Ne, Prod.mk_eq_zero] at h ⊢
  rintro ⟨h₁, h₂⟩
  refine h ⟨(mul_eq_zero.1 ?_).resolve_right hd, (mul_eq_zero.1 ?_).resolve_right hd⟩
  · linear_combination g 1 1 * h₁ - g 1 0 * h₂
  · linear_combination g 0 0 * h₂ - g 0 1 * h₁

theorem symmetric_power_map_subspace (γ : GL (Fin 2) K) {a : Inv_100 M} (h : a.IsSaturated_1) :
    Inv_100.IsSaturated_1 fun e => (a e).exi_108 (symmetric_power_matrix (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  intro α β e h₀
  dsimp only
  rw [int_102.Sub.matrix_pullback_comp, linear_form_symmetric_power_action, ← int_102.Sub.matrix_pullback_comp,
    h _ _ _ (measure_coordinate_estimate (Matrix.isUnits_det_units γ).ne_zero h₀)]

theorem saturated_symmetric_power_map (γ : GL (Fin 2) K) {a : Inv_100 M} (h : a.IsSaturated_1) :
    Inv_100.IsSaturated_1 fun e => (a e).map (symmetric_power_matrix (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  simpa only [symmetric_power_inverse_action] using symmetric_power_map_subspace γ⁻¹ h

end MatrixPolynomials
end weighted_atlas_transform
end Ari_102
