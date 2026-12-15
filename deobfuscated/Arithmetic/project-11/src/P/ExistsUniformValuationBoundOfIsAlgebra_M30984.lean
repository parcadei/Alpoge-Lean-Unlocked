module

public import P.EvalEqZeroOfMappedThetaVanishing_M28054
import P.ExistsBoundedReductionOfLocalBounds_M68072

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ) {ι : Type}

namespace EquivariantPrimeFamily
def exists_simultaneous_valuation_decomposition (D : ℕ) (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) : lattice_automorphism_subgroup (Ω.Sub Unit) := (𝔴.map fun l => X.recursive_weight_bound 0 l.1 D l.2).prod
def exists_uniform_valuation_bound_of_is_algebraic (D : ℕ) (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) : Ω.F := X.exists_simultaneous_valuation_decomposition D 𝔴 • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))
abbrev _root_.Ari_102.Pri_101.prime_power_coordinate_family (p m : ℕ) [Fact p.Prime] (ι : Type) := List (weighted_polynomial_submodule_of_lattice_pairs p m × (ι → padic_matrix_set_transform p))
def _root_.Ari_102.Pri_101.prime_power_coordinate_family.at (𝔴 : prime_power_coordinate_family p m ι) (i : ι) : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p) := 𝔴.map fun l => (l.1, l.2 i)
def invariant_eq_prod_one_sub_sq (𝔴 : prime_power_coordinate_family p m ι) (D : ℕ) (i : ι) : lattice_automorphism_subgroup (Ω.Sub Unit) := X.exists_simultaneous_valuation_decomposition D (𝔴.at i)
def bounded_comparison_of_total_degree (𝔴 : prime_power_coordinate_family p m ι) (D : ℕ) (i : ι) : Ω.F := X.exists_uniform_valuation_bound_of_is_algebraic D (𝔴.at i)
theorem invariant_mul (𝔴 h_arg_14494 : prime_power_coordinate_family p m ι) (D : ℕ) (i : ι) : X.invariant_eq_prod_one_sub_sq (𝔴 ++ h_arg_14494) D i = X.invariant_eq_prod_one_sub_sq 𝔴 D i * X.invariant_eq_prod_one_sub_sq h_arg_14494 D i := by
  simp [invariant_eq_prod_one_sub_sq, exists_simultaneous_valuation_decomposition, prime_power_coordinate_family.at]
theorem comparison_mul_eq_smul (𝔴 h_arg_14494 : prime_power_coordinate_family p m ι) (D : ℕ) (i : ι) : X.bounded_comparison_of_total_degree (𝔴 ++ h_arg_14494) D i = X.invariant_eq_prod_one_sub_sq 𝔴 D i • X.bounded_comparison_of_total_degree h_arg_14494 D i := by
  rw [bounded_comparison_of_total_degree, bounded_comparison_of_total_degree, exists_uniform_valuation_bound_of_is_algebraic, exists_uniform_valuation_bound_of_is_algebraic, ← mul_smul, ← invariant_eq_prod_one_sub_sq, ← invariant_eq_prod_one_sub_sq, invariant_mul]
theorem coordinate_chart_zero (D : ℕ) (i : ι) : X.bounded_comparison_of_total_degree ([] : prime_power_coordinate_family p m ι) D i = X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) := one_smul _ _

def _root_.Ari_102.Pri_101.prime_coordinates_of_list (p m : ℕ) [Fact p.Prime] (𝔞 : List (ℕ × (ι → padic_matrix_set_transform p))) : prime_power_coordinate_family p m ι := 𝔞.map fun l => (lie_preservation_equations l.1, l.2)
section
variable {𝔞 h_arg_5467 : List (ℕ × (ι → padic_matrix_set_transform p))} (nd : (𝔞.map Prod.fst).Nodup) (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0)
include nd h0
open Classical in
theorem conservation_equations_update : con_103 p (X.bounded_comparison_of_total_degree (prime_coordinates_of_list p m 𝔞)) fun D i =>
    unit_action_hom (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.padic_value_prime_zpow l.1).tor p D (Units.mk0 _ h)).prod •
      X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + (𝔞.map fun l => if l.2 i = 0 then 0 else lie_preservation_equations l.1).sum)) := by
  change con_103 p _ (PrimeSubmodule.rhs X 𝔞)
  induction 𝔞 with
  | nil => exact con_103.ideal_morphism_transport fun D i => by simp [prime_coordinates_of_list, coordinate_chart_zero, PrimeSubmodule.rhs, PrimeSubmodule.exists_intertwining_endomorphism, PrimeSubmodule.exi_110]
  | cons l 𝔞 ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    have ih := (ih nd.2 fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')).smul fun D i => X.recursive_weight_bound 0 (lie_preservation_equations l.1) D (l.2 i)
    have ha : ∀ l' ∈ 𝔞, l'.1 ≠ l.1 := fun l' hl' e => nd.1 (List.mem_map.2 ⟨l', hl', e⟩)
    refine (con_103.ideal_morphism_transport fun D i => ?_).trans (ih.trans (PrimeSubmodule.rhs_cons_comparison X h0 ha))
    simp [bounded_comparison_of_total_degree, exists_uniform_valuation_bound_of_is_algebraic, exists_simultaneous_valuation_decomposition, prime_coordinates_of_list, prime_power_coordinate_family.at, mul_smul]
theorem degree_comparison_perm (h : 𝔞.Perm h_arg_5467) : con_103 p (X.bounded_comparison_of_total_degree (prime_coordinates_of_list p m 𝔞)) (X.bounded_comparison_of_total_degree (prime_coordinates_of_list p m h_arg_5467)) :=
  (X.conservation_equations_update nd h0).trans ((con_103.ideal_morphism_transport (PrimeSubmodule.rhs_perm X h)).trans
    (X.conservation_equations_update ((h.map _).nodup_iff.1 nd) fun l hl => h0 l (h.mem_iff.2 hl)).symm)
theorem signed_level_degree_bound : signed_level_condition (X.padic_value_prime_zpow 0) p (X.bounded_comparison_of_total_degree (prime_coordinates_of_list p m 𝔞)) := (PrimeSubmodule.signed_level_rhs X h0).congruent_up_to_unit_transfer (X.conservation_equations_update nd h0).symm
end
end EquivariantPrimeFamily

end Ari_102.Pri_101
