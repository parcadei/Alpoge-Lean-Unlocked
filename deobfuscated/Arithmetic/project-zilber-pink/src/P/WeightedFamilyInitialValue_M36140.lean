import P.IsNonzeroModPrime_M82881

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

private theorem weighted_family_initial_value {p o : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    siegel_uniformization_1 (fun ω b => binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) 0 b ω) := by
  have h := PrimeLocalAnalysis.siegel_uniformization_1.comp (uniformization_of_basis_images (ι := ι) (1 : fib_100 p o) 2)
    (PrimeLocalAnalysis.uniform_fibers_of_equiv (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [binary_residue_family, Equiv.arrowCongr, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq] <;> rfl

theorem prime_residue_identity_2 : prime_residue_bound_2 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ hX
  have height_linear_forms_le : ((X.energy_gap_le_perturbed_norm_sq 0).map hφ).up = S.G (recursive_weight_bound U) (o + 1) (o + 1) (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) := by
    show induced_element_map hφ (X.energy_gap_le_perturbed_norm_sq 0).up = _
    rw [X.base_change_linear_combination, zero_smul, add_zero]
    refine (hX _ (.inl (homogeneous_base_change_fg _ _))).trans ?_
    rw [S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg _ _), S.gluing_component_eq_comparison ok.pf weighted_integer_admissible le_rfl]
  rw [height_linear_forms_le]
  have hE : siegel_uniformization_1 fun ω (_ : Unit) => exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o) ω :=
    PrimeLocalAnalysis.siegel_uniformization_1.comp (uniformization_of_residue_condition weighted_integer_admissible) (PrimeLocalAnalysis.uniform_fibers_of_equiv (Equiv.funUnique Unit _).symm)
  have h_loc_8305 : (fun (α : Unit) ω => ∑ β, (((Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1) α β :
      ℤ) : ZMod (p ^ (o + 1))) * binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) 0 β ω) =
      fun _ => exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o) := by
    funext α ω
    simp [binary_residue_family]
  have hframe : IntegralDifferentialBasis (1 : Matrix Unit Unit (witt_vector_ring p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    simpa using congrFun h ()
  have positive_matrix_family_data := hξ.2.pull (A := Unit) (σ := Unit)
    (binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) 0)
    (Matrix.of fun _ b => if b then 0 else 1) 1 (Pi.single ((), Fin.last o) 1) (weighted_family_initial_value ι)
    (by rw [funext fun ω => funext fun α => congrFun (congrFun h_loc_8305 α) ω]; exact hE) hframe
  have height_bihomogeneous_le : (1 : Matrix Unit Unit (witt_vector_ring p)) * (Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1).map
      (Int.cast : ℤ → witt_vector_ring p) = residue_basis_matrix 0 := by
    ext _ b
    cases b <;> simp [residue_basis_matrix]
  have hbase : ξ (fun _ : Unit => exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (1 : Matrix Unit Unit (witt_vector_ring p)) (Pi.single ((), Fin.last o) 1) =
      S.G (recursive_weight_bound U) (o + 1) (o + 1) (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) := by
    refine (hξ.2.base _ _ hE).trans ?_
    rw [S.eval_single_eq_coordinate ok.pf hE, Fin.val_last]
  refine hbase.symm.trans ((congrArg (fun Z : Unit → characteristic_locus → ZMod (p ^ (o + 1)) =>
    ξ Z (1 : Matrix Unit Unit (witt_vector_ring p)) (Pi.single ((), Fin.last o) 1)) h_loc_8305.symm).trans (positive_matrix_family_data.trans ?_))
  exact congrArg (fun w : Matrix Unit Bool (witt_vector_ring p) =>
    ξ (binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) 0) w (Pi.single ((), Fin.last o) 1)) height_bihomogeneous_le

end w_arith.AllDegreesForm_1.ExactFibreBounds
