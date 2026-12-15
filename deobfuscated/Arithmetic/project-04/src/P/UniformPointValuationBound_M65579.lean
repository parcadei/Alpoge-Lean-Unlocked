import P.ScaleDominates_M61470
import P.ComapTrivialOrDiscrete_M71183
import P.ExistsUniformValuationBoundOfIsAlgebra_M75534
set_option autoImplicit false

namespace UniformPoints_1.ValuationTheory_1.C
open UniformBounds_1

theorem uniform_point_valuation_bound (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (uniform_points_of_polynomial_bounds : UniformPoints_1.C.intermediate_field_valuation_condition_43) : UniformPoints_1.C.derivation_order_representation_spec := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E f _ F w wei_121
  have derivation_residue_set : ∀ O : ValuationSubring M, DualDerivationBasis k O → (∀ a, algebraMap K M a ∈ O) ∨ IsDiscreteValuationRing (O.comap (algebraMap K M)) := fun O d =>
    have _ := d.1
    UniformBounds_1.FieldReduction.com_108 (algebraMap K M) O
  refine ⟨fun g h O d n ϖ p => ?_, fun ι κ _ b g m m0 exi_122 _ hg O d j o => ?_⟩
  · have e : w ⌈/⌉ w = 1 := le_antisymm ((ceilDiv_le_iff_le_mul wei_121).2 (mul_one w).ge) (Nat.pos_of_ne_zero fun t => wei_121.not_ge ((ceilDiv_le_iff_le_mul wei_121).1 t.le))
    show EtaleSolution E O w (_ * ϖ ^ (w - w ⌈/⌉ w)) 1
    rw [e]
    exact ((addition_formula_derivatives f F exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition d (derivation_residue_set O d) wei_121 wei_121 (h _)).1 ϖ p).2 n
  · obtain ⟨a, c⟩ := addition_formula_derivatives f F exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition d (derivation_residue_set O d) m0 (μ := UniformPoints_1.C.combine_algebra_blocks D w b (O.comap (algebraMap K M))) (lt_max_of_lt_left one_pos)
      ((((uniform_points_of_polynomial_bounds k K f.fg σ z D f).1 _ m).1 _).1 (hg j) _)
    refine ⟨fun ϖ p => ?_, c ι b w wei_121 exi_122 (fun r tendsto_inv_pow_at_top_zero h => max_le tendsto_inv_pow_at_top_zero (Nat.sInf_le ⟨tendsto_inv_pow_at_top_zero, h⟩)) o⟩
    show EtaleSolution E O m (_ * ϖ ^ (m - m ⌈/⌉ 0)) 1
    rw [ceilDiv_zero]
    exact (a ϖ p).1
end UniformPoints_1.ValuationTheory_1.C
