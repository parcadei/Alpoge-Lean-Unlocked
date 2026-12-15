module

public import P.EtaleSolutionOfCoarsening_M95927
import P.EncardBoundedPolynomialPairsLe_M03916
import P.RationalFunctionsTakeValuesCompSpec_M32957
import P.FiltrationEstimateOfIndep_M96256

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v, Fintype (X₀ v)]

theorem extended_block_support_bound (F : Flat) [Nonempty V] {D : FiniteFamilyData B} {ε γ₀ G Φ : ℝ} (hD : D.Num_100 ε γ₀) (T : Inv_100 B Z W V X)
    (T₀ : Inv_100 B Z₀ W₀ V X₀) (h0 : T₀ ≠ 0) (y : V → double_block_equiv) (hG : Flat.half_support_integral (D.extend_block_coordinates y) ≤ G) (t : FiniteIndexData_1 D Z W)
    (hact : t.partial_assignment_value T ≠ 0)
    (hΦ : tensor_family_condition F.toMonotoneTensorFunctional (T.exists_bounded_integer_kernel_generators T₀) y D.node D.pos Φ fun b => witt_lift_binary_variable_weight (D.exists_finite_valuation_test b))
    (hs : ∀ i, G * Real.log (Fintype.card Z₀) ≤ t.etale_solution_of_coarsening i) :
    F.val (is_term_eval_section (T₀.siegel_node_weight D.node) (Sum.elim y D.pos)) + F.val (is_term_eval_section (t.partial_assignment_value T) (D.extend_block_coordinates y)) ≤
      Φ + ∑ b, t.prime_measure_scale_estimate b + (∑ b, witt_lift_binary_variable_weight (D.exists_finite_valuation_test b)) * Real.log (Fintype.card W₀) +
        (1 + Fintype.card B) * ε * Real.log (Fintype.card Z₀) + Fintype.card D.C * (G * Real.log 2) := by
  classical
  have steps : ∀ (H : Finset D.C) (s : B → Finset Z₀), FiniteSelections.configuration_weight t T T₀ s H ≠ 0 →
      F.val (is_term_eval_section (FiniteSelections.configuration_weight t T T₀ s H) (D.extend_block_coordinates y)) ≤
        Φ + (∑ b, witt_lift_binary_variable_weight (D.exists_finite_valuation_test b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.prime_measure_scale_estimate b +
          ∑ i ∈ H, (witt_lift_binary_variable_weight (D.pos '' {a | D.partial_map a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2) := by
    intro H
    induction H using Finset.induction_on with
    | empty => exact fun s h => by simpa using FiniteSelections.eval_section_le_sum t T T₀ s hD F y hΦ h
    | insert i H hi ih =>
      intro s h
      have : Nonempty Z₀ := ⟨(Function.ne_iff.1 h0).choose (D.output_map i)⟩
      have := FiniteSelections.valuation_configuration_insert t T T₀ s hD hi F y ih hG (hs i) h
      rw [sum_insert hi]
      linarith
  obtain ⟨hN, product_index_transfer⟩ := FiniteSelections.configuration_weight_univ_1 t T T₀ hD F y h0 hact
  have szp_100 := steps _ _ hN
  rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul] at szp_100
  linarith [mul_le_mul_of_nonneg_right hD.small (Real.log_natCast_nonneg (Fintype.card Z₀))]

end Ari_102.FiniteConfigurations
