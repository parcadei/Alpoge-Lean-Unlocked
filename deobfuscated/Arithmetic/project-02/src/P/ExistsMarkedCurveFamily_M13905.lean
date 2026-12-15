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
  refine CompleteValuedLattice.map_directed_sup (L := M.Sub κ) (L' := M.Sub ι) (f := exi_108 t) (fun _ _ => monotone_setoid_comap t)
    (C := 1) (fun x y hxy => ?_) h
  rw [one_mul, val_eq_ratio_multiplier, val_eq_ratio_multiplier, val_eq_ratio_multiplier, val_eq_ratio_multiplier, ← relative_rank_eq_sub hxy,
    ← relative_rank_eq_sub (monotone_setoid_comap t hxy)]
  exact ENNReal.toReal_mono (rel_ne_top_of_generic_fiberwise _ _) (M.rel_comap_le t x y)

theorem bound_i_sup_of_uniform_bound {A : J → M.Sub ι} (h : Directed (· ≤ ·) A) {c : ℝ} (hc : ∀ j, eta_100 (A j) ≤ c) :
    eta_100 (⨆ j, A j : M.Sub ι) ≤ c :=
  (CompleteValuedLattice.is_lub_val_directed_range (L := M.Sub ι) h).2 (Set.forall_mem_range.2 hc)
end Directed

inductive LinearFactorProduct : K[X] → ℕ → Prop
  | one : LinearFactorProduct 1 0
  | cons {α β : K} (h : (α, β) ≠ 0) {q : K[X]} {m : ℕ} : LinearFactorProduct q m → LinearFactorProduct ((C α * X + C β) * q) (m + 1)

theorem LinearFactorProduct.minpoly_nat_degree_le_of_size {q : K[X]} {m : ℕ} (h : LinearFactorProduct q m) : q.natDegree ≤ m := by
  induction h with
  | one => simp
  | cons _ _ ih => exact natDegree_mul_le.trans ((add_le_add (nat_degree_linear_factor_le_one _ _) ih).trans_eq (add_comm _ _))

theorem LinearFactorProduct.mul {q q' : K[X]} {m m' : ℕ} (h : LinearFactorProduct q m) (h' : LinearFactorProduct q' m') : LinearFactorProduct (q * q') (m' + m) := by
  induction h with
  | one => simpa using h'
  | cons h₀ _ ih => exact mul_assoc _ _ q' ▸ ih.cons h₀

theorem linear_factor_product_of_prod {m : ℕ} (l : Fin m → K × K) (hl : ∀ i, l i ≠ 0) :
    LinearFactorProduct (∏ i, (C (l i).1 * X + C (l i).2)) m := by
  induction m with
  | zero => simpa using LinearFactorProduct.one
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    exact (ih _ fun i => hl i.succ).cons (hl 0)

theorem LinearFactorProduct.finite_family_comparison {q : K[X]} {m : ℕ} (h : LinearFactorProduct q m) :
    ∃ l : Fin m → K × K, (∀ i, l i ≠ 0) ∧ q = ∏ i, (C (l i).1 * X + C (l i).2) := by
  induction h with
  | one => exact ⟨0, fun i => i.elim0, by simp⟩
  | @cons α β h₀ _ _ _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨Fin.cons (α, β) l, Fin.cases h₀ hl, by simp [Fin.prod_univ_succ]⟩

section PrimeDistribution_3
variable {a : Inv_100 M}

abbrev polynomial_matrix_3 (K : Type) [Field K] := {x : K[X] × ℕ // LinearFactorProduct x.1 x.2}

instance : Nonempty (polynomial_matrix_3 K) := ⟨⟨(1, 0), .one⟩⟩

def exists_marked_curve_family (a : Inv_100 M) (e : ℕ) (x : polynomial_matrix_3 K) : M.Sub (Fin e) := (a (e + x.1.2)).exi_108 (rectangular_polynomial_matrix x.1.1 e (e + x.1.2))

theorem transform_eq_supremum_family (a : Inv_100 M) (e : ℕ) : a.transform_siegel_family e = ⨆ x, exists_marked_curve_family a e x := by
  refine le_antisymm (iSup_le fun m => iSup₂_le fun l hl => le_iSup (exists_marked_curve_family a e) ⟨(_, m), linear_factor_product_of_prod l hl⟩)
    (iSup_le fun x => ?_)
  obtain ⟨l, hl, hx⟩ := x.2.finite_family_comparison
  exact le_iSup_of_le x.1.2 (le_iSup₂_of_le l hl (by rw [exists_marked_curve_family, hx]))

theorem coefficient_matrix_bound {q : K[X]} {m e e' : ℕ} (h : LinearFactorProduct q m) (he : e' = e + m) :
    (a e').exi_108 (rectangular_polynomial_matrix q e e') ≤ a.transform_siegel_family e := by
  subst he
  exact transform_eq_supremum_family a e ▸ le_iSup (exists_marked_curve_family a e) ⟨(q, m), h⟩

theorem le_transform_siegel_family (a : Inv_100 M) (e : ℕ) : a e ≤ a.transform_siegel_family e := by
  simpa [coefficient_matrix_one_diag] using coefficient_matrix_bound (a := a) (e := e) (e' := e) LinearFactorProduct.one rfl

theorem coefficient_matrix_composition_le (h : a.divisor_degree_bound) {q q' : K[X]} {e e' e'' : ℕ} (hq : q.natDegree + e ≤ e')
    (hq' : q'.natDegree + e' ≤ e'') : (a e').exi_108 (rectangular_polynomial_matrix q e e') ≤ (a e'').exi_108 (rectangular_polynomial_matrix (q' * q) e e'') := by
  rw [← polynomial_coefficient_matrix_mul q' hq, ← matrix_pullback_comp]
  exact monotone_setoid_comap _ (map_le_iff_le_comap_2.1 (map_polynomial_le_of_map_variable_le h fun j hj => by omega))

theorem directed_marked_curve_family (h : a.divisor_degree_bound) (e : ℕ) : Directed (· ≤ ·) (exists_marked_curve_family a e) := by
  rintro ⟨⟨q, m⟩, hq⟩ ⟨⟨q', m'⟩, hq'⟩
  have d := hq.minpoly_nat_degree_le_of_size
  have d' := hq'.minpoly_nat_degree_le_of_size
  refine ⟨⟨(q' * q, m + m'), hq'.mul hq⟩, coefficient_matrix_composition_le h ?_ ?_, ?_⟩
  · simp only at *
    omega
  · simp only at *
    omega
  · simp only [exists_marked_curve_family, mul_comm q' q] at *
    exact coefficient_matrix_composition_le h (by omega) (by omega)

theorem transformed_family_saturated (h : a.divisor_degree_bound) : a.transform_siegel_family.IsSaturated_1 := fun α β e h₀ => by
  have hl : (C α * X + C β).natDegree + e ≤ e + 1 := by
    have := nat_degree_linear_factor_le_one α β
    omega
  have lin : LinearFactorProduct (C α * X + C β) 1 := by simpa using LinearFactorProduct.one.cons h₀
  rw [transform_eq_supremum_family a (e + 1), map_indexed_sup_1 _ (directed_marked_curve_family h _)]
  simp only [exists_marked_curve_family, matrix_pullback_comp, affine_matrix_eq_coeff_matrix, polynomial_coefficient_matrix_mul _ hl]
  refine le_antisymm (iSup_le fun x => coefficient_matrix_bound (x.2.mul lin) (add_assoc _ _ _)) ?_
  rw [transform_eq_supremum_family]
  refine iSup_mono fun x => ?_
  have d := x.2.minpoly_nat_degree_le_of_size
  have := nat_degree_linear_factor_le_one α β
  rw [mul_comm x.1.1]
  exact coefficient_matrix_composition_le h (by omega) (by omega)

end PrimeDistribution_3

theorem weighted_tensor_sum_integral {J : Type} [Fintype J] (S : M.Sub Unit) : (deriv_eq_sum_of_weighted_sum fun _ : J => S) = S.pow J :=
  ext_apply_of_mem fun x => (mem_coordinate_product_iff _ x).trans aeval_mem_submodule_pow.symm

theorem saturated_constant_sum (S : M.Sub Unit) : Inv_100.IsSaturated_1 fun e => deriv_eq_sum_of_weighted_sum fun _ : Fin e => S := fun α β e h₀ => by
  simp only [weighted_tensor_sum_integral]
  refine le_antisymm ?_ (map_le_iff_le_comap_2.1 (map_pow_le_pow_1 _ S))
  obtain ⟨s, hs⟩ := exists_left_inverse_linear_form_mul
    ((Semifield.isCoprime_iff (m := α) (n := β)).2 (by simpa [imp_iff_not_or] using h₀)) e
  calc exi_108 (linear_form_mul_matrix α β e) (S.pow _) ≤ exi_108 (linear_form_mul_matrix α β e) (exi_108 s (S.pow _)) :=
        monotone_setoid_comap _ (map_le_iff_le_comap_2.1 (map_pow_le_pow_1 s S))
    _ = S.pow _ := by rw [matrix_pullback_comp, hs, int_102.Sub.comap_valuation_eq_one_iff_3]

theorem linear_form_symmetric_power_action (g : Matrix (Fin 2) (Fin 2) K) (α β : K) (e : ℕ) :
    symmetric_power_matrix g (e + 1) * linear_form_mul_matrix α β e =
      linear_form_mul_matrix (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * symmetric_power_matrix g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) = C α * matrix_row_polynomial g 0 + C β * matrix_row_polynomial g 1 := by
    simp only [matrix_row_polynomial, map_add, map_mul]
    ring
  rw [affine_matrix_eq_coeff_matrix (α * g 0 0 + β * g 1 0), hl]
  refine Eq.trans ?_ (matrix_mul_test_columns _ (row_product_nat_degree_lt g) (e + 1)).symm
  ext i j
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  simp only [linear_form_matrix_entry, symmetric_power_matrix, exists_independent_test_columns, Fin.val_succ, Fin.val_castSucc, h₁, h₂, ← coeff_mul_C, ← coeff_add]
  exact congrArg (coeff · i) (by ring)

theorem symmetric_power_inverse_action (γ : GL (Fin 2) K) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (symmetric_power_matrix (γ : Matrix (Fin 2) (Fin 2) K) e) = A.exi_108 (symmetric_power_matrix (γ⁻¹ : GL (Fin 2) K) e) :=
  map_eq_comap_of_inverse_2 (by rw [← symmetric_power_matrix_mul, Units.inv_mul, symmetric_power_matrix_one])
    (by rw [← symmetric_power_matrix_mul, Units.mul_inv, symmetric_power_matrix_one]) A

theorem symmetric_power_map_subspace (γ : GL (Fin 2) K) {a : Inv_100 M} (h : a.IsSaturated_1) :
    Inv_100.IsSaturated_1 fun e => (a e).exi_108 (symmetric_power_matrix (γ : Matrix (Fin 2) (Fin 2) K) e) := fun α β e h₀ => by
  rw [matrix_pullback_comp, linear_form_symmetric_power_action, ← matrix_pullback_comp, h]
  intro h₁
  have h₂ : Matrix.vecMul ![α, β] (γ : Matrix (Fin 2) (Fin 2) K) = 0 := by
    obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.1 h₁
    ext i
    fin_cases i <;> simpa [Matrix.vecMul, dotProduct]
  have h₃ := Matrix.eq_zero_of_vecMul_eq_zero γ.det_ne_zero h₂
  exact h₀ (Prod.ext (congrFun h₃ 0) (congrFun h₃ 1))

theorem saturated_symmetric_power_map (γ : GL (Fin 2) K) {a : Inv_100 M} (h : a.IsSaturated_1) :
    Inv_100.IsSaturated_1 fun e => (a e).map (symmetric_power_matrix (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  simpa only [symmetric_power_inverse_action] using symmetric_power_map_subspace γ⁻¹ h

end MatrixPolynomials
end weighted_atlas_transform
end Ari_102
