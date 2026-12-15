import P.AdmissiblePairOfWeightNonpos_M74285
import P.ObservableRelationPrimePowerZeroOne_M31879

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p}

private theorem uniform_independent_residue_digits {j : ℕ} {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) :
    siegel_uniformization_1 (admissible_ray_of_local_bounds p 0 ∘ L) ∧ siegel_uniformization_1 (reduce_prime_power p j ∘ L) ∧ Indep (admissible_ray_of_local_bounds p 0 ∘ L) (reduce_prime_power p j ∘ L) :=
  uniform_pair_iff.1 (PrimeAverages.uniform_comp_bijective hL (bijective_residue_digit_split j))

private theorem valuation_matrix_reduction_split {j : ℕ} {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) :
    witt_lift_matrix_condition W L = witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ witt_lift_matrix_condition W (reduce_prime_power p j ∘ L) := by
  rw [← (independent_sum_and_orthogonality (uniform_independent_residue_digits hL).2.2).1]
  exact valuation_matrix_eq_of_same_fibers (fun _ _ e => (bijective_residue_digit_split j).1 e) fun _ _ e => by simp only [exi_114, Function.comp, e]

private theorem valuation_matrix_diagonal {D : CommonMeasureFamily W} {η l : ℝ} (L : FiltrationBreakpoints D η l) :
    ∀ j (E : characteristic_locus → ZMod (p ^ j)), siegel_uniformization_1 E → compare_local_measure_profiles L j j E = witt_lift_matrix_condition W E
  | 0, E, _ => by
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    rw [show compare_local_measure_profiles L 0 0 = L.G 0 from rfl, L.zero]
    exact ((valuation_matrix_eq_of_same_fibers (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans (valuation_matrix_const ())).symm
  | j + 1, E, hE => by
    rw [valuation_matrix_reduction_split hE, ← valuation_matrix_diagonal L j _ (uniform_independent_residue_digits hE).2.1]
    rfl

theorem compare_local_measure_profiles_same_level : modular_vertex_condition := by
  intro p _ _ W _ j l η D L E hE
  exact valuation_matrix_diagonal L j E hE

end w_arith.E.PrimePowerResidues
