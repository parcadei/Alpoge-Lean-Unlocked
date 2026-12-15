import P.HasAnalyticBound_M56708

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace analytic_bound_number_field_prime_condition

variable (A : MaskedCoefficientBounds)

theorem equiv_matrix_mul_symm {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    reindexing_matrix A.F e * reindexing_matrix A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [reindexing_matrix, Ne.symm hk])
    (by simp)]
  simp [reindexing_matrix, Matrix.one_apply, eq_comm]

theorem map_top_reindex {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    (⊤ : A.M.Sub ι).map (reindexing_matrix A.F e) = ⊤ :=
  int_102.Sub.map_top_of_right_inverse (equiv_matrix_mul_symm A e)

theorem degree_top_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← map_top_reindex A e, A.dg.reindex e ⊤ (int_102.GeneratedSublattice.top ι)]

theorem degree_top_sum_unit (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← int_102.Sub.sum_index_top_top, A.dg.sum_index_submodule _ _ (int_102.GeneratedSublattice.top ι) (int_102.GeneratedSublattice.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.degree_top_1
  rw [unit, add_zero]

theorem degree_top_eq_zero (n : ℕ) : A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← degree_top_sum_unit, degree_top_equiv A (Equiv.emptySum (Fin 0) Unit)]
    exact A.degree_top_1
  | succ n ih =>
    rw [← degree_top_equiv A ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm),
      degree_top_sum_unit, ih]

theorem degree_top_1 (ι : Type) [Fintype ι] : A.dg.deg (⊤ : A.M.Sub ι) = 0 := by
  classical
  rw [degree_top_equiv A (Fintype.equivFin ι), degree_top_eq_zero]

theorem summable_log_prime_matrix_measure {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : A.M.Sub ι}
    (hS : A.B.toNormalizedMeasureAction.GeneratedSublattice S) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (A.B.local_matrix_error ℓ t S).toReal :=
  (ENNReal.summable_toReal (A.dg.summable t S hS)).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem nat_abs_coordinate_le {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {t : Matrix κ ι ℤ} {N : ℕ}
    (hN : 1 ≤ N) (ht : valued_linear_size t ≤ N) (k : κ) (j : ι ⊕ κ) : (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t k j).natAbs ≤ N := by
  rcases j with i | j
  · exact (Finset.le_sup (f := fun p : κ × ι => (t p.1 p.2).natAbs) (Finset.mem_univ (k, i))).trans ht
  · by_cases h : k = j
    · simpa [PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix, Matrix.one_apply, h] using hN
    · simp [PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix, h]

end analytic_bound_number_field_prime_condition

open analytic_bound_number_field_prime_condition in
theorem number_bound_of_volume_graph (volume : has_analytic_bound) (graph : matrix_map_degree_bound) : analytic_bound_number_field_prime_condition := by
  intro A ι κ _ _ _ _ t Λ N s hΛ hN ht
  have hS : A.B.toNormalizedMeasureAction.GeneratedSublattice ((⊤ : A.M.Sub ι).sum_index_submodule Λ) := int_102.GeneratedSublattice.sum_index_submodule (int_102.GeneratedSublattice.top ι) hΛ
  have compact_chart_density_gluing := volume A (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t) _ N hS (by omega) (nat_abs_coordinate_le hN ht)
  have cut := graph A t Λ hΛ
  have ker : ((⊤ : A.M.Sub ι).sum_index_submodule Λ) ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t)) ⊥ =
      PrimeMatrixMethods.lattice_product_comparison (cast_int_matrix A.F t) Λ := by
    rw [PrimeMatrixMethods.map_residue_lifts]
  have split : A.dg.deg ((⊤ : A.M.Sub ι).sum_index_submodule Λ) = A.dg.deg Λ := by
    rw [A.dg.sum_index_submodule _ _ (int_102.GeneratedSublattice.top ι) hΛ, degree_top_1, zero_add]
  have rank : Fin_101.eta_100 (((⊤ : A.M.Sub ι).sum_index_submodule Λ).map (cast_int_matrix A.F (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t))) ≤ Fintype.card κ :=
    (Fin_101.ratio_multiplier_mono le_top).trans_eq (by rw [Fin_101.rank_top_eq_card, A.paired_integrals_eq_diagonal, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N))
  have tau : ∑ ℓ ∈ s, Real.log ℓ * (A.B.local_matrix_error ℓ (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t) ((⊤ : A.M.Sub ι).sum_index_submodule Λ)).toReal ≤
      A.B.local_component_lifting (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t) ((⊤ : A.M.Sub ι).sum_index_submodule Λ) :=
    (summable_log_prime_matrix_measure A _ hS).sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have sizes : Fintype.card (ι ⊕ κ) + Fintype.card κ = Fintype.card ι + 2 * Fintype.card κ := by
    rw [Fintype.card_sum]; ring
  have mono : scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card κ) ≤ scaled_observable_preserves_invariant_tensors (Fintype.card ι + 2 * Fintype.card κ) := integral_bound_mono_1 (by omega)
  rw [ker, split, sizes] at compact_chart_density_gluing
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
