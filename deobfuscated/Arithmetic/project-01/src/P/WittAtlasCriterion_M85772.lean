module
public import P.RelationTermWeight_M43982
public import P.EvalMonomialMemWeightFiltration_M48956

@[expose] public section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace witt_atlas_condition

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ)

def parameter_weight_filtration (m : ℕ) (ω : ι → ℝ) (lam : ℝ) : MultivariatePolynomial_2.Mri_100 (Pol_101 K dep) where
  F γ := (weight_filtration_1 p dep K ω (γ * lam / p ^ m)).toAddSubgroup
  one := by
    have h := pow_mem_weight_filtration_4 (p := p) (dep := dep) (K := K) (ω := ω) (Q := 0) (zero_mem (weight_filtration_1 p dep K ω 0)) 0
    simpa using h
  mul := fun {x y a b} ha hb => by
    have h := mul_mem_weight_filtration_add_2 (p := p) ha hb
    show a * b ∈ weight_filtration_1 p dep K ω (((x + y : ℤ) : ℝ) * lam / p ^ m)
    convert h using 2
    push_cast
    ring

def combine_selected_coordinates (u : RelationTerm dep) : MultivariatePolynomial_2.Mri_100 (Pol_101 K dep) where
  F _ :=
    { carrier := {P | u ∉ P.vars}
      add_mem' := fun {a b} ha hb h => by
        classical
        exact (Finset.mem_union.1 (vars_add_subset a b h)).elim ha hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa [vars_neg] using ha }
  one := by simp
  mul := fun {_ _ a b} ha hb h => by
    classical
    exact (Finset.mem_union.1 (vars_mul a b h)).elim ha hb

end witt_atlas_condition

theorem witt_atlas_criterion : witt_atlas_condition := by
  intro p _ K _ _ ι dep m y
  refine ⟨w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.witt_vector_shift (m + 1) y, ?_, ?_, ?_⟩
  · rw [w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.truncate_witt_shift_eq_teichmuller_pow]
    exact congrArg _ (map_pow _ _ _).symm
  · intro ω lam _ _ hy j hj
    have hI : MultivariatePolynomial_2.witt_coefficient_condition (witt_atlas_condition.parameter_weight_filtration p K dep m ω lam) 1 m y := fun i hi => by
      show y.coeff i ∈ weight_filtration_1 p dep K ω _
      convert hy i hi using 2
      push_cast
      ring
    have h := w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.witt_coeff_condition_shift (m + 1) hI j hj
    change _ ∈ weight_filtration_1 p dep K ω _ at h
    convert h using 2
    push_cast
    ring
  · intro u hu j hj
    exact w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.witt_coeff_condition_shift (Φ := witt_atlas_condition.combine_selected_coordinates K dep u) (m + 1) (D := y) (fun i hi => hu i hi) j hj

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition
