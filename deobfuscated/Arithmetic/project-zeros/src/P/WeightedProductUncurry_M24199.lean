module

public import P.PadicCoefficientPrecompEquiv_M65327
public import P.WeightedProductEstimate_M97679
public import P.FinsetSumMem_M44888
public import P.UniformizationCoord_M01095

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

variable {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ}

theorem weighted_product_uncurry {Γ : Fin N × σ → Type} [∀ p, Fintype (Γ p)] (G : ∀ p, Inv_100 w (Γ p))
    (Z : characteristic_locus → ∀ p, Γ p) (int_109 : siegel_uniformization_1 Z) :
    (Inv_100.wei_100 G).Y Z = (Inv_100.wei_100 fun i : Fin N => Inv_100.wei_100 fun α : σ => G (i, α)).Y fun o i α => Z o (i, α) := by
  obtain ⟨hU, hI⟩ := (joint_iff_marginals_and_independence (E := fun p o => Z o p)).mp int_109
  obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar hI (x := fun p => (G p).Y fun o => Z o p)
    fun p => ⟨mem_polar_cone_of_eq_zero w.A.prod ((G p).mean _ (hU p)), (G p).fix _ (hU p)⟩
  show prime_power_fiber_scaling_finset_sum Finset.univ (fun p => (G p).Y fun o => Z o p) =
    prime_power_fiber_scaling_finset_sum Finset.univ fun i => prime_power_fiber_scaling_finset_sum Finset.univ fun α => (G (i, α)).Y fun o => Z o (i, α)
  have hswap := metric_cone_finite_family_bound hK (fun p => (G p).Y fun o => Z o p) hmem
    (Prod.swap : σ × Fin N → Fin N × σ) Finset.univ fun i _ j _ h => Prod.swap_injective h
  rw [Finset.image_univ_of_surjective Prod.swap_surjective] at hswap
  exact hswap.symm.trans (sum_character_prod_univ_right hK (fun k : σ × Fin N => (G k.swap).Y fun o => Z o k.swap)
    fun k => hmem _)

theorem sqrt_sum_const_sq_4 (N c : ℕ) {e : ℝ} (h0 : 0 ≤ e * Real.sqrt c) :
    Real.sqrt (∑ _i : Fin N, (e * Real.sqrt c) ^ 2) = e * Real.sqrt ((N * c : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq h0, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

theorem siegel_scale_bounds_prod {sc : RationalUltrascale} {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : Inv_100 w (Box q)}
    {lo U δ : ℝ} (hN1 : 1 ≤ N) (hA : prime_power_residue_family_condition.siegel_scale_bounds sc p y lo U δ) :
    prime_power_residue_family_condition.siegel_scale_bounds sc (fun r : Fin N × σ => p r.2) (reindex_siegel_family N y) lo U δ := by
  intro Q _ hQ h_le_6758 J
  have h_le_5228 : (Fintype.card (Fin N × σ) : ℝ) = ((N * Fintype.card σ : ℕ) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hi : ∀ i : Fin N, Le combine_residue_families_1 (Inv_100.wei_100 fun α => (J (i, α)).toEquivariantApproximation.toInv_100) y
      (δ * Real.sqrt (Fintype.card σ)) := fun i =>
    hA (fun α => Q (i, α)) (fun α => hQ (i, α)) (fun α => h_le_6758 (i, α)) fun α => J (i, α)
  have hpi := IndexEventMeasure.weighted_product_estimate_1 hi
  refine ⟨fun d => (Equiv.addRight fun r => ((d r).val : ZMod (Q r))).bijective, ?_⟩
  intro A X h_le_5470
  let e : ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) ≃
      ((∀ i : Fin N, ∀ α : σ, ZMod (Q (i, α))) × (Fin N → Box q)) :=
    { toFun := fun V => (fun i α => V.1 (i, α), fun i α => V.2 (i, α))
      invFun := fun W => (fun r => W.1 r.1 r.2, fun r => W.2 r.1 r.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) ≃
      (∀ i : Fin N, (∀ α : σ, ZMod (Q (i, α))) × Box q) :=
    { toFun := fun V i => (fun α => V.1 (i, α), fun α => V.2 (i, α))
      invFun := fun W => (fun r => (W r.1).1 r.2, fun r => (W r.1).2 r.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g : ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) ≃
      ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) :=
    { toFun := fun V => (V.1 + fun r => ((V.2 r).val : ZMod (Q r)), V.2)
      invFun := fun V => (V.1 - fun r => ((V.2 r).val : ZMod (Q r)), V.2)
      left_inv := fun V => Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun V => Prod.ext (sub_add_cancel _ _) rfl }
  have h_loc_504 : siegel_uniformization_1 A := siegel_uniformization_fst_of_prod_1 (E := A) (E' := X) h_le_5470
  have hact : siegel_uniformization_1 fun o => combine_residue_families_1 (A o) (X o) := siegel_uniformization_fst_of_prod_1 (E' := X) (siegel_uniformization_comp_equiv h_le_5470 g)
  have h_loc_9611 := ((joint_iff_marginals_and_independence (E := fun i o => ((fun α => A o (i, α)), fun α => X o (i, α)))).mp
    (siegel_uniformization_comp_equiv h_le_5470 e₂)).1 ⟨0, hN1⟩
  have h0 : 0 ≤ δ * Real.sqrt (Fintype.card σ) := dist_nonneg.trans ((hi ⟨0, hN1⟩).2 _ _ h_loc_9611)
  have key := hpi.2 (fun o i α => A o (i, α)) (fun o => box_slices N (X o)) (siegel_uniformization_comp_equiv h_le_5470 e)
  rw [weighted_product_uncurry _ A h_loc_504, weighted_product_uncurry _ (fun o => combine_residue_families_1 (A o) (X o)) hact]
  exact key.trans_eq ((sqrt_sum_const_sq_4 N _ h0).trans (by rw [h_le_5228]))

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate
