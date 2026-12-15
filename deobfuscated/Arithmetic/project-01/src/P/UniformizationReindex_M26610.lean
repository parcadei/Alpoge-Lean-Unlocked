import P.IsNonzeroModPrime_M82881

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

variable {p o : ℕ}

private theorem uniformization_reindex [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    siegel_uniformization_1 (fun ω b => binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) 0 b ω) := by
  have h := (uniformization_of_basis_images (ι := ι) (1 : fib_100 p o) 2).comp
    (PrimeLocalAnalysis.uniform_fibers_of_equiv (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [binary_residue_family, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq, Equiv.arrowCongr, finTwoEquiv]

private theorem binary_residue_family_eq (ι : ℕ ↪ ℕ) (z : ZMod (p ^ (o + 1))) :
    Function.update (fun k : Bool => exists_valuation_comparison_family ι (lie_preservation_equations k.toNat : weighted_polynomial_submodule_of_lattice_pairs p o)) false
      (exists_valuation_comparison_family ι (∑ k : Bool, (if k then z else 1) • lie_preservation_equations k.toNat : weighted_polynomial_submodule_of_lattice_pairs p o)) =
      binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) z := by
  funext b ω
  simp only [Fintype.sum_bool, exists_valuation_comparison_family, PrimeLocalAnalysis.form_add_period, PrimeLocalAnalysis.gram_form_smul]
  cases b <;> simp [binary_residue_family, add_comm]

private theorem gluing_pair_base_change (z : ZMod (p ^ (o + 1))) :
    homogeneous_gluing_base_change (lie_preservation_equations 0 + z • lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o) (o + 1) = map_aeval_eq_zero_of_ker_le (∑ k : Bool, (if k then z else 1) • lie_preservation_equations k.toNat : weighted_polynomial_submodule_of_lattice_pairs p o) := by
  simp [homogeneous_gluing_base_change, map_aeval_eq_zero_of_ker_le, add_comm]

theorem prime_modular_relation : modular_prime_condition_2 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ val
  refine ⟨uniformization_reindex ι, fun z => ?_⟩
  let i : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩
  obtain ⟨N, hN, up, exi_145⟩ := hξ.1.2 ι i false (fun k => if k then z else 1) rfl
  have hNX : N = (X.energy_gap_le_perturbed_norm_sq z).map hφ := by
    refine Sig_100.ext ?_ ?_
    · rw [up]
      change _ = induced_element_map hφ (X.energy_gap_le_perturbed_norm_sq z).up
      rw [EquivariantPrimeFamily.base_change_linear_combination, induced_element_map, val _ (.inl (homogeneous_base_change_fg _ _)), gluing_pair_base_change]
      rfl
    · rw [exi_145]
      change _ = induced_element_map hφ (X.energy_gap_le_perturbed_norm_sq z).exi_145
      rw [EquivariantPrimeFamily.energy_gap_descent_eq_zeta, induced_element_map, val _ (.inr (hyp_satisfies_condition _ _))]
      rfl
  rw [← hNX, ← binary_residue_family_eq ι z]
  exact hN

end w_arith.AllDegreesForm_1.ExactFibreBounds
