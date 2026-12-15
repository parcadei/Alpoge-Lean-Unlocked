module
public import P.SiegelScaleBounds_M04396
public import P.PadicCoefficientBound_M63279
public import P.WeightedProductSumInlApply_M48249
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteScaleEstimates

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

open Classical

variable {w : com_125.FlatUltrafilterModel}

private theorem bijective_combine_residues {τ : Type} {Q q : τ → ℕ} (d : ∀ i, ZMod (q i)) :
    Function.Bijective fun a : (∀ i, ZMod (Q i)) => combine_residue_families_1 a d := by
  refine ⟨fun a b hab => funext fun i => ?_, fun b => ⟨fun i => b i - ((d i).val : ZMod (Q i)), ?_⟩⟩
  · have := congrFun hab i
    simpa [combine_residue_families_1] using this
  · funext i
    simp [combine_residue_families_1]

theorem siegel_family_sum_modulus_bound {sc : RationalUltrascale} {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] {N : ℕ}
    {q : σ₁ ⊕ σ₀ → ℕ} [∀ α, NeZero (q α)] {p : σ₁ ⊕ σ₀ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}
    (y : Inv_100 w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1)))
    (h : prime_power_residue_family_condition.siegel_scale_bounds sc (fun k : (σ₁ ⊕ σ₀) × Fin N => p k.1) y lo U δ)
    {Q₀ : σ₀ → ℕ} [∀ j, NeZero (Q₀ j)] (h_monic_37 : ∀ j, (q (Sum.inr j) : ℝ) * sc.T ^ 10 ≤ Q₀ j)
    (h_loc_16388 : ∀ j, lo ≤ Real.log (Q₀ j) ∧ Real.log (Q₀ j) ≤ U) (J₀ : ∀ j, w.InvariantPairApproximation sc (Q₀ j) (p (Sum.inr j)))
    {Q : σ₁ × Fin N → ℕ} [∀ k, NeZero (Q k)] (hQ : ∀ k, (q (Sum.inl k.1) : ℝ) * sc.T ^ 10 ≤ Q k)
    (hQl : ∀ k, lo ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U) (J : ∀ k, w.InvariantPairApproximation sc (Q k) (p (Sum.inl k.1))) :
    Le CutOutInWeight_1.field_extension_and_tuple_algebraicity.combine_residue_blocks (Inv_100.wei_100 fun k => (J k).toEquivariantApproximation.toInv_100) y
      (δ * Real.sqrt (Fintype.card ((σ₁ ⊕ σ₀) × Fin N))) := by
  let ApproximateQuadraticForm : (σ₁ ⊕ σ₀) × Fin N → ℕ := fun k => Sum.elim (fun s => Q (s, k.2)) Q₀ k.1
  have hQf : ∀ k, NeZero (ApproximateQuadraticForm k) := fun k => by
    rcases k with ⟨s | j, i⟩
    · exact (inferInstance : NeZero (Q (s, i)))
    · exact (inferInstance : NeZero (Q₀ j))
  let lift_period_matrix : ∀ k, w.InvariantPairApproximation sc (ApproximateQuadraticForm k) (p k.1) := fun k =>
    Prod.rec (motive := fun k => w.InvariantPairApproximation sc (ApproximateQuadraticForm k) (p k.1))
      (fun s i => Sum.rec (motive := fun s => w.InvariantPairApproximation sc (ApproximateQuadraticForm (s, i)) (p s)) (fun s => J (s, i)) (fun j => J₀ j) s) k
  have h_loc_17988 : ∀ k, (q k.1 : ℝ) * sc.T ^ 10 ≤ ApproximateQuadraticForm k := by
    rintro ⟨s | j, i⟩
    · exact hQ (s, i)
    · exact h_monic_37 j
  have h_le_884 : ∀ k, lo ≤ Real.log (ApproximateQuadraticForm k) ∧ Real.log (ApproximateQuadraticForm k) ≤ U := by
    rintro ⟨s | j, i⟩
    · exact hQl (s, i)
    · exact h_loc_16388 j
  have h_loc_16413 := h ApproximateQuadraticForm h_loc_17988 h_le_884 lift_period_matrix
  let d : (σ₁ × Fin N) ⊕ (σ₀ × Fin N) ≃ (σ₁ ⊕ σ₀) × Fin N := (Equiv.sumProdDistrib σ₁ σ₀ (Fin N)).symm
  let e := (prime_power_residue_family_condition.split_residue_equiv d.symm ApproximateQuadraticForm).symm
  have h3 := family_le_reindex h_loc_16413 e
  have hfst : ∀ (pr : (∀ a, ZMod (ApproximateQuadraticForm (d (Sum.inl a)))) × (∀ b, ZMod (ApproximateQuadraticForm (d (Sum.inr b)))))
      (exists_continuous_polynomial_divided_difference : ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1)),
      (e.symm (combine_residue_families_1 (e pr) exists_continuous_polynomial_divided_difference)).1 = CutOutInWeight_1.field_extension_and_tuple_algebraicity.combine_residue_blocks (Q := Q) pr.1 exists_continuous_polynomial_divided_difference := by
    intro pr exists_continuous_polynomial_divided_difference
    funext a
    have h1 : e pr (d (Sum.inl a)) = pr.1 a :=
      congrArg (fun z => z.1 a) ((prime_power_residue_family_condition.split_residue_equiv d.symm ApproximateQuadraticForm).apply_symm_apply pr)
    show e pr (d (Sum.inl a)) + ((exists_continuous_polynomial_divided_difference (d (Sum.inl a))).val : ZMod (ApproximateQuadraticForm (d (Sum.inl a)))) = _
    rw [h1]
    rfl
  have h4 := invariant_product_action (h_loc_16278 := fun (B : ∀ a, ZMod (Q a)) (exists_continuous_polynomial_divided_difference : ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1)) =>
      CutOutInWeight_1.field_extension_and_tuple_algebraicity.combine_residue_blocks (Q := Q) B exists_continuous_polynomial_divided_difference)
    (fun exists_continuous_polynomial_divided_difference => bijective_combine_residues (fun a : σ₁ × Fin N => exists_continuous_polynomial_divided_difference (Sum.inl a.1, a.2))) hfst h3
  have hn : FiniteIndexData.SquareCornerBounds (push (exi_108 e (FiniteIndexData.uniform_fibers_of_equiv e) (Inv_100.wei_100 fun k => (lift_period_matrix k).toEquivariantApproximation.toInv_100)))
      (Inv_100.wei_100 fun k => (J k).toEquivariantApproximation.toInv_100) 0 := by
    intro X hX
    have h_loc_12400 : push (exi_108 e (FiniteIndexData.uniform_fibers_of_equiv e) (Inv_100.wei_100 fun k => (lift_period_matrix k).toEquivariantApproximation.toInv_100)) =
        ScaledFiltrationCompatibility.reindexed_siegel_family d (Inv_100.wei_100 fun k => (lift_period_matrix k).toEquivariantApproximation.toInv_100) := by
      unfold ScaledFiltrationCompatibility.reindexed_siegel_family
      congr 1
      exact ScaledFiltrationCompatibility.matrix_map_congr (ScaledFiltrationCompatibility.box_of_sum_equiv_apply d).symm _ _ _
    rw [h_loc_12400, ScaledFiltrationCompatibility.weighted_product_sum_inl_apply d (fun k => (lift_period_matrix k).toEquivariantApproximation.toInv_100) X hX]
    exact le_of_eq (dist_self _)
  have abv_100 := action_bound_of_square_error h4 hn
  exact family_le_mono abv_100 (le_of_eq (by ring))

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteScaleEstimates
