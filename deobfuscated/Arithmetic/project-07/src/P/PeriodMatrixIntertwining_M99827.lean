module

public import P.AdmissibleHeightParameters_M54509

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w_arith.E.ArithmeticHypotheses
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 MetricCone Con_101

def represents_uniformized_map : Prop := ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : BoundedLatticePairs α),
  x.box_parametrization_principle (fun a => A.GeneratedSublattice (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ atom_count x * (4 + atom_count x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → ∀ V : α → (A.res P).M.Sub Unit,
      is_term_conditional_prod (A.red P (x.eval f)) (x.eval V) ≤ lattice_pair_atom_weight_sum (fun a => is_term_conditional_prod (A.red P (f a)) (V a)) x + atom_count x * η

theorem period_matrix_intertwining_2 (r2 : has_prescribed_valuation_weights_1) (dot_product_singleton_words : lie_word_functionals) : represents_uniformized_map := by
  intro A d α f D η x hx hη
  obtain ⟨B, hB, hP⟩ := dot_product_singleton_words A d α f D η x hx hη
  exact ⟨B, hB, fun P h_loc_24806 V => (r2 A d P α f V x (BoundedLatticePairs.box_parametrization_principle.mono (fun _ h => h.1) hx)).trans
    (add_le_add le_rfl (hP P h_loc_24806))⟩

end w_arith.E.ArithmeticHypotheses
