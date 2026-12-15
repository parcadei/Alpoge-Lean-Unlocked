module
public import P.MemIffSupportWeightLe_M28137
public import Q.ExistsBoundedDegreeRename_M62093
import P.HermitianPairingEqTwiceNormSq_M04901

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

theorem exists_mesh_with_sum_bound (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : Pol_101 K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ weight_filtration_1 p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ weight_filtration_submodule _ K (integer_witt_lift p K ω) 1 θ) → Q = 0 :=
  number_field_polynomial_property.eq_zero_of_grid_vanishing d n M

theorem linear_combination_of_unit_det (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : Pol_101 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ weight_filtration_1 p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
        Q ∈ weight_filtration_submodule dep K (integer_witt_lift p K fun l => eval ω (Ξ l)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ weight_filtration_submodule dep K (integer_witt_lift p K fun l => eval z (Ξ l)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ' := by
  obtain ⟨B, hB⟩ := number_field_polynomial_property.eq_zero_of_grid_vanishing d n M
  refine ⟨B, fun p _ h_loc_19980 K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn h_loc_23822 hθ hN hQ hω z =>
    eval_derivative_eq_zero.2 fun I hI => ?_⟩
  have hT : ∀ l, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T l ≤ (1 : ι → ℝ) l := fun l => by unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> norm_num
  have hR : D p K I Q ∈ weight_filtration_1 p dep K 1 N := mem_iff_support_weight_le.2 fun a ha => by
    have := mem_iff_support_weight_le.1 (derivative_mem_weight_filtration_2 I hQ) a ha
    linarith [degree_nonneg_of_effective (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) I]
  have h_mem_2484 : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
      D p K I Q ∈ weight_filtration_submodule dep K (integer_witt_lift p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => by
    refine eval_derivative_eq_zero.2 fun J blo_104 => ?_
    refine eval_derivative_eq_zero.1 (monomial_mem_weight_filtration I (hω ω h)) J ?_
    linarith [adjoint_bound_mono (p := p) hT J]
  have h0 := hB p h_loc_19980 K (e₀ * N) θ _ hθ hN (number_field_polynomial_property.eval_mem_degree_filtration hn h_loc_23822 hR)
    fun ω h => number_field_polynomial_property.eval_mem_witt_weight_filtration hn ω (h_mem_2484 ω h)
  rw [← number_field_polynomial_property.eval_subst_and_chain_rule hn z, h0, map_zero]

end Ari_102.Pri_101.PolynomialElimination_2
