import P.DerivationFrameBaseChange_M15410
import P.ValuationSmallCoordinateEstimate_M70858
import P.ExistsColumnChoiceForDetProduct_M76586
set_option autoImplicit false
open ValuedFieldExtensions_3.Val

theorem UniformBounds_1.RestrictedValuations.algebraic_descent_of_valuation_tests (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) : UniformBounds_1.valuation_extension_hypothesis_7 :=
  UniformBounds_1.RestrictedValuations.valued_extension_condition_5.derivation_valuation_estimate_1 exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd dvd_of_locally_bounded_ratio finite_bound_of_analytic_condition fun k L _ _ _ _ _ n m D y g tb du m0 h U o ne => by
    obtain ⟨γ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq g m0
    have v : ∀ O : ValuationSubring L, ValuedFieldExtensions_6.sup_coordinate_valuation O (fun _ : Fin 1 => 1) = 1 := fun O => (Finset.sup_const Finset.univ_nonempty _).trans (map_one _)
    obtain ⟨ζ, hz, l⟩ := ValuedFieldExtensions_3.is_adapted_valuation_tuple.valuation_small_coordinate_estimate k L n D y ⟨tb, du⟩ γ m 1 (fun _ => 1) m0 (fun O u a => ((map_pow _ _ _).symm.trans_lt (h O u a.2.1 a.2.2.1 a.2.2.2)).trans_eq
      ((mul_one _).symm.trans (congrArg₂ (fun a b => O.valuation a ^ m * b) (log_deriv_det_eq_scaled_det D u).symm (v O).symm))) U o ne
    have p : ∏ j, ζ j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hz j).1
    refine ⟨ζ, (euler_derivation_eq_inv_prod ⟨tb, du⟩ hz).trans_ne (inv_ne_zero p), ?_⟩
    rw [v, map_mul, mul_pow] at l
    rwa [euler_derivation_eq_inv_prod ⟨tb, du⟩ hz, map_pow, map_inv₀, inv_pow, ← one_div, lt_div_iff₀ (pow_pos (valuation_pos_of_ne_zero p) m)]
