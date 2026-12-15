module

public import P.SiegelScaleBounds_M04396
public import P.PadicCoefficientPrecompEquiv_M65327
public import P.LeCongrOnUniformizations_M08787
public import P.WeightedProductCoordinatewise_M37508

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueWeights.FiniteResidues_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

def swap_residue_indices (N : ℕ) (τ : Type) (q : ℕ) : (∀ _k : τ × Fin N, ZMod q) ≃ (Box fun _ : Fin N × τ => q) where
  toFun X p := X (p.2, p.1)
  invFun Y k := Y (k.2, k.1)
  left_inv _ := rfl
  right_inv _ := rfl

def invariant_siegel_power {w : FlatUltrafilterModel} (N : ℕ) {τ : Type} [Fintype τ] [DecidableEq τ] {q : ℕ} [NeZero q]
    (y : Inv_100 w (Box fun _ : τ => q)) : Inv_100 w (∀ _k : τ × Fin N, ZMod q) :=
  FiniteIndexData.exi_108 (swap_residue_indices N τ q) (FiniteIndexData.uniform_fibers_of_equiv (swap_residue_indices N τ q)) (reindex_siegel_family N y)

theorem siegel_box_scale_bound {w : FlatUltrafilterModel} {sc : RationalUltrascale} {N : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ] {q : ℕ} [NeZero q]
    {p : τ → ℕ → ℝ → ℝ≥0} {y : Inv_100 w (Box fun _ : Fin N × τ => q)} {lo U δ : ℝ}
    (h : prime_power_residue_family_condition.siegel_scale_bounds sc (fun k : Fin N × τ => p k.2) y lo U δ) :
    prime_power_residue_family_condition.siegel_scale_bounds sc (fun k : τ × Fin N => p k.1) (FiniteIndexData.exi_108 (swap_residue_indices N τ q) (FiniteIndexData.uniform_fibers_of_equiv _) y) lo U δ := by
  intro Q _ hQ h_le_6758 J
  have hi := h (fun k : Fin N × τ => Q (k.2, k.1)) (fun k => hQ (k.2, k.1)) (fun k => h_le_6758 (k.2, k.1))
    (fun k => J (k.2, k.1))
  have hcard : (Fintype.card (Fin N × τ) : ℝ) = Fintype.card (τ × Fin N) := by
    rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
  rw [hcard] at hi
  let f : (∀ k : τ × Fin N, ZMod (Q k)) ≃ (∀ k : Fin N × τ, ZMod (Q (k.2, k.1))) :=
    { toFun := fun a k => a (k.2, k.1)
      invFun := fun b k => b (k.2, k.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hl := FiniteResidueRings_1.invariant_family_action_compatibility (act := combine_residue_families_1) (act' := combine_residue_families_1) f (swap_residue_indices N τ q) (fun _ _ => rfl) hi
  refine FiniteResidueRings_1.comparison_congr_left (fun A hA => ?_) hl
  exact FiniteSubsets.weighted_product_coordinatewise (Equiv.prodComm τ (Fin N)) (fun k => (J k).toEquivariantApproximation.toInv_100) A hA

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueWeights.FiniteResidues_1
