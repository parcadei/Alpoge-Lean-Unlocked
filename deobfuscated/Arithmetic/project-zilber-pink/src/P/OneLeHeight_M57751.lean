import P.HasAnalyticBound_M12227

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

variable {A : MaskedCoefficientBounds} {k : ℕ} (E : A.B.IntegralUnimodularTuple k)

private theorem lambda_generated_sublattice : A.B.toNormalizedMeasureAction.GeneratedSublattice (PrimeMatrixMethods.lam E.z E.R) := by
  rw [PrimeMatrixMethods.lam, deriv_eq_sum_of_weighted_sum, ← Finset.inf_univ_eq_iInf]
  exact int_102.GeneratedSublattice.ideal_condition_finset_inf _ fun i _ => ((E.fin i.1).2 _).comap _

private theorem abs_matrix_entry_le (v : Fin k) (i j : Fin 2) : |E.exists_factorial_unit_threshold_of_std v i j| ≤ E.H := by
  have le : (E.exists_factorial_unit_threshold_of_std v i j).natAbs ≤ valued_linear_size (E.exists_factorial_unit_threshold_of_std v) :=
    Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.exists_factorial_unit_threshold_of_std v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le.trans (E.bound v)

private theorem one_le_height_3 (hR : 1 ≤ E.arithmetic_compatibility_of_three_comparisons) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  have zero : E.exists_factorial_unit_threshold_of_std v = 0 := by
    ext i j
    simpa [h] using abs_matrix_entry_le E v i j
  simpa [zero] using E.one v

private theorem coefficient_matrix_size_bound (e : ℕ) : valued_linear_size (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e) ≤ (2 * E.H) ^ (e - 1) := by
  refine Finset.sup_le fun ⟨⟨v, i⟩, j⟩ _ => ?_
  have adj : ∀ a b, |(E.exists_factorial_unit_threshold_of_std v).adjugate a b| ≤ E.H := fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simpa using abs_matrix_entry_le E v _ _
  have int : |PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e ⟨v, i⟩ j| ≤ (2 * E.H) ^ (e - 1) := by
    rw [PrimeMatrixMethods.co, Matrix.mul_apply]
    by_cases h : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, h⟩ (fun a _ ha => by simp [trunc, Fin.val_ne_iff.2 ha.symm]) (by simp)]
      simpa [trunc] using PrimeMatrixMethods.abs_symmetric_power_matrix_le adj e _ j
    · rw [Finset.sum_eq_zero fun a _ => by simp [trunc, (a.2.trans_le (not_lt.1 h)).ne'], abs_zero]
      positivity
  zify
  simpa using int

theorem recursive_weight_bound_of_degree_formula (comap : analytic_bound_number_field_prime_condition) (lam : degree_eq_neg_sum) : number_field_prime_condition_8 := by
  intro A k E e s hR he
  have hH := one_le_height_3 E hR
  have hN : 1 ≤ (2 * E.H) ^ (e - 1) := Nat.one_le_pow _ _ (by omega)
  have law := comap A (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e) (PrimeMatrixMethods.lam E.z E.R) ((2 * E.H) ^ (e - 1)) s
    (lambda_generated_sublattice E) hN (coefficient_matrix_size_bound E e)
  rw [lam A E, ← PrimeMatrixMethods.degree_filtration_eq_matrix_image E.toData_1 E.cast E.one e, Fintype.card_fin, PrimeMatrixMethods.card_observable_filtration,
    ← weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons] at law
  have prime_degree_bounds_map_cast_int_matrix := A.dg.nonpos _ (int_102.GeneratedSublattice.map (cast_int_matrix A.F (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e)))
    (int_102.GeneratedSublattice.sum_index_submodule (int_102.GeneratedSublattice.top _) (lambda_generated_sublattice E)))
  have analytic_exp_bound := PrimeMatrixMethods.sum_log_bounds_le (e := e) (R := E.arithmetic_compatibility_of_three_comparisons) (H := E.H) (m := E.arithmetic_compatibility_of_three_comparisons) (by omega) le_rfl hR hH
  rw [PrimeMatrixMethods.height_margin_inequality, Real.log_pow] at analytic_exp_bound
  push_cast at law analytic_exp_bound
  rw [Real.log_pow] at law
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
