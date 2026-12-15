module

public import P.AdmissibleMultiIndex_M34581
public import P.MultidegreeRename_M55100

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
open NumberFieldPolynomials_2 w_arith.V.ValuationIntegralityCriterion

private theorem le_lift_of_le_iterate {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G b ≤ G' b := by
  have local_valuation_transfer_of_variable_family : id ≤ G := fun c =>
    (Nat.lt_pow_self (by omega : 1 < c + 2)).le.trans (hG.1.2 c) |>.trans' (by simp)
  calc G b ≤ G^[98] (G b) := Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 98 (G b)
    _ = G^[99] b := (Function.iterate_succ_apply G 98 b).symm
    _ ≤ G' b := hG.2 b

theorem arithmetic_polynomial_condition_holds_11 : degree_coeff_bounds_of_lift_local_solution := by
  intro the_104 G G' hG hN n σ ν B _ _ _ _ _ _ β ρ hcard h_loc_18716 F _ _ x v h0 dif_105 h_loc_16134 htan
  let S : System :=
    { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (h_loc_18716 i).1 }
  have hS : S.derivation_scalar_integrality (1 / (n + 1)) (G n) fun d => (G (n + d) : ℝ) :=
    the_104 S _ _ _ (by positivity) ((Nat.one_le_pow _ _ (by omega)).trans (hG.1.2 n))
      (fun _ => by positivity) fun lead hlead => hN S lead n hlead hcard h_loc_18716
  exact hS.mono (C' := fun d => (G' (n + d) : ℝ)) (le_lift_of_le_iterate hG n)
    (fun d => by exact_mod_cast le_lift_of_le_iterate hG (n + d)) F x v ⟨h0, dif_105, h_loc_16134, htan⟩

end w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
