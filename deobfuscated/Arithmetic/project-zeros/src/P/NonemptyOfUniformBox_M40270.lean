module
public import P.ExistsIntegralAdjointSeparator_M34069
public import P.NumberFieldApproximationData_M04769
public import P.UltrascaleParameterBounds_M71440
public import P.LeCongrOnUniformizations_M08787

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open Classical

variable {w : com_125.FlatUltrafilterModel}

theorem nonempty_of_uniform_box {sc : RationalUltrascale} {h η : ℝ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] (e : σ' ≃ σ) {g : σ → ℤ → ℕ} {q : ℕ} [NeZero q] {D R o ε lo U δ : ℝ}
    (S : UniformModulusBoxApproximation w sc h η σ g q D R o ε lo U δ) :
    Nonempty (UniformModulusBoxApproximation w sc h η σ' (fun α => g (e α)) q D R o ε lo U δ) := by
  have hcard : Real.sqrt (Fintype.card σ') = Real.sqrt (Fintype.card σ) := by
    rw [Fintype.card_congr e]
  have hb : padic_coefficient_condition (FiniteResidueRings_1.box_reindex_equiv e q) := FiniteIndexData.uniform_fibers_of_equiv _
  refine ⟨⟨⟨fun α => S.st.ζ (e α), fun α => S.st.good (e α), exi_108 (FiniteResidueRings_1.box_reindex_equiv e q) hb S.st.y,
    cartier_image_reindex hb S.st.rat, ?_⟩, ?_⟩⟩
  · intro X hX
    have h2 : (Inv_100.wei_100 fun k : σ => (S.st.ζ (e (e.symm k))).toInv_100).Y (fun o => FiniteResidueRings_1.box_reindex_equiv e q (X o)) =
        (Inv_100.wei_100 fun i : σ' => (S.st.ζ (e i)).toInv_100).Y X :=
      FiniteSubsets.weighted_product_coordinatewise e (fun i => (S.st.ζ (e i)).toInv_100) X hX
    have h_loc_24996 : (fun k : σ => (S.st.ζ (e (e.symm k))).toInv_100) = fun k => (S.st.ζ k).toInv_100 := by
      funext k
      rw [e.apply_symm_apply]
    rw [h_loc_24996] at h2
    have h1 := S.st.mab_100 (fun o => FiniteResidueRings_1.box_reindex_equiv e q (X o)) (uniformization_comp_1 hb _ hX)
    rw [hcard]
    calc _ = dist (S.st.y.Y fun o => FiniteResidueRings_1.box_reindex_equiv e q (X o))
          ((Inv_100.wei_100 fun k : σ => (S.st.ζ k).toInv_100).Y fun o => FiniteResidueRings_1.box_reindex_equiv e q (X o)) := by
          rw [h2]
          try rfl
      _ ≤ _ := h1
  · intro Q' _ hQ exh_100 J'
    let J : ∀ k : σ, w.InvariantPairApproximation sc (Q' (e.symm k)) ((RootEnumerationCertificate.exists_refined_invariant_approximation (g k)).concatenate_intervals h η) := fun k =>
      cast (congrArg (fun u => w.InvariantPairApproximation sc (Q' (e.symm k)) ((RootEnumerationCertificate.exists_refined_invariant_approximation (g u)).concatenate_intervals h η)) (e.apply_symm_apply k))
        (J' (e.symm k))
    have hL := S.abv (fun k => Q' (e.symm k)) (fun k => hQ (e.symm k)) (fun k => exh_100 (e.symm k)) J
    have hL2 := FiniteResidueRings_1.invariant_family_action_compatibility (Equiv.piCongrLeft' (fun α => ZMod (Q' α)) e) (FiniteResidueRings_1.box_reindex_equiv e q)
      (act' := combine_residue_families_1) (fun _ _ => rfl) hL
    rw [← hcard] at hL2
    refine FiniteResidueRings_1.comparison_congr_left (fun A hA => ?_) hL2
    have h_loc_24996 : (fun k : σ => (J k).toEquivariantApproximation.toInv_100) = fun k => (J' (e.symm k)).toEquivariantApproximation.toInv_100 := by
      funext k
      exact FiniteResidueRings_1.invariant_approximation_cast_eq (a := fun u => RootEnumerationCertificate.exists_refined_invariant_approximation (g u)) (e.apply_symm_apply k) (J' (e.symm k))
    show (Inv_100.wei_100 fun k : σ => (J k).toEquivariantApproximation.toInv_100).Y
      (fun o => Equiv.piCongrLeft' (fun α => ZMod (Q' α)) e (A o)) = _
    rw [h_loc_24996]
    exact FiniteSubsets.weighted_product_coordinatewise e (fun i => (J' i).toEquivariantApproximation.toInv_100) A hA

def prod_fin_equiv {Φ Φ' : Type} (e : Φ' ≃ Φ) (r : ℕ) : Φ' × Fin (r + 1) ≃ Φ × Fin (r + 1) where
  toFun α := (e α.1, α.2)
  invFun α := (e.symm α.1, α.2)
  left_inv α := by simp
  right_inv α := by simp

theorem root_certificate_modulus_transfer {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ Φ' : Type} [Fintype Φ] [DecidableEq Φ] [Fintype Φ']
    [DecidableEq Φ'] (e : Φ' ≃ Φ) {q q₁ : ℕ} [NeZero q] [NeZero q₁] {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ em : ℝ} (I : RootScaleBounds w sc h η β r Φ q q₁ h_loc_23096 k₀ D R o ν lo U δ δ₁ S Λ em) :
    ∃ I' : RootScaleBounds w sc h η β r Φ' q q₁ (fun α => h_loc_23096 (e α.1, α.2)) k₀ D R o ν lo U δ δ₁ S Λ em,
      ∀ (ζ : ∀ α : Φ × Fin (r + 1), ResidueCellEstimate w sc q ((h_loc_23096 α).concatenate_intervals h η)) (e' : ℝ),
        SquareCornerBounds I.y (Inv_100.wei_100 fun α => (ζ α).toInv_100) e' →
          SquareCornerBounds I'.y (Inv_100.wei_100 fun α : Φ' × Fin (r + 1) => (ζ (e α.1, α.2)).toInv_100) e' := by
  have hcard : Real.sqrt (Fintype.card (Φ' × Fin (r + 1))) = Real.sqrt (Fintype.card (Φ × Fin (r + 1))) := by
    rw [Fintype.card_congr (prod_fin_equiv e r)]
  have hb : padic_coefficient_condition (FiniteResidueRings_1.box_reindex_equiv (prod_fin_equiv e r) q) := FiniteIndexData.uniform_fibers_of_equiv _
  refine ⟨⟨fun α j k => I.le_mul_successive_sub (e α.1, α.2) j k, fun α j k => I.bound_eq (e α.1, α.2) j k,
    fun α j k hk => I.index_compatibility (e α.1, α.2) j k hk, fun α j k hk => I.index_eq_1 (e α.1, α.2) j k hk,
    exi_108 (FiniteResidueRings_1.box_reindex_equiv (prod_fin_equiv e r) q) hb I.y, cartier_image_reindex hb I.rat, ?_, ?_, ?_, analytic_matrix_bounds_map_1 hb I.mod,
    I.family_eq⟩, ?_⟩
  · have h0 : 0 ≤ specialized_height_data I.y := by
      unfold specialized_height_data
      split_ifs
      · exact dist_nonneg
      · exact le_rfl
    unfold specialized_height_data
    split_ifs with hx
    · exact (siegel_value_eq_of_uniformization I.y _ (uniformization_comp_1 hb _ hx.choose_spec)).symm.le.trans I.exists_uniform_weight_power_bound
    · exact h0.trans I.exists_uniform_weight_power_bound
  · intro Q' _ hQ exh_100 J'
    let J : ∀ k : Φ × Fin (r + 1), w.InvariantPairApproximation sc (Q' ((prod_fin_equiv e r).symm k)) ((h_loc_23096 k).concatenate_intervals h η) := fun k =>
      cast (congrArg (fun u => w.InvariantPairApproximation sc (Q' ((prod_fin_equiv e r).symm k)) ((h_loc_23096 u).concatenate_intervals h η))
        ((prod_fin_equiv e r).apply_symm_apply k)) (J' ((prod_fin_equiv e r).symm k))
    have hL := I.abv (fun k => Q' ((prod_fin_equiv e r).symm k)) (fun k => hQ ((prod_fin_equiv e r).symm k))
      (fun k => exh_100 ((prod_fin_equiv e r).symm k)) J
    have hL2 := FiniteResidueRings_1.invariant_family_action_compatibility (Equiv.piCongrLeft' (fun α => ZMod (Q' α)) (prod_fin_equiv e r))
      (FiniteResidueRings_1.box_reindex_equiv (prod_fin_equiv e r) q) (act' := combine_residue_families_1) (fun _ _ => rfl) hL
    rw [← hcard] at hL2
    refine FiniteResidueRings_1.comparison_congr_left (fun A hA => ?_) hL2
    have h_loc_24996 : (fun k : Φ × Fin (r + 1) => (J k).toEquivariantApproximation.toInv_100) =
        fun k => (J' ((prod_fin_equiv e r).symm k)).toEquivariantApproximation.toInv_100 := by
      funext k
      exact FiniteResidueRings_1.invariant_approximation_cast_eq (a := h_loc_23096) ((prod_fin_equiv e r).apply_symm_apply k) (J' ((prod_fin_equiv e r).symm k))
    show (Inv_100.wei_100 fun k : Φ × Fin (r + 1) => (J k).toEquivariantApproximation.toInv_100).Y
      (fun o => Equiv.piCongrLeft' (fun α => ZMod (Q' α)) (prod_fin_equiv e r) (A o)) = _
    rw [h_loc_24996]
    exact FiniteSubsets.weighted_product_coordinatewise (prod_fin_equiv e r) (fun i => (J' i).toEquivariantApproximation.toInv_100) A hA
  · intro h_arg_11771 hG'
    have hU := I.upper (fun k => h_arg_11771 ((prod_fin_equiv e r).symm k)) (fun k => hG' ((prod_fin_equiv e r).symm k))
    have double_le_scaled_pow := FiniteResidueRings_1.invariant_family_action_compatibility (FiniteResidueRings_1.box_reindex_equiv (prod_fin_equiv e r) q) (FiniteResidueRings_1.box_reindex_equiv (prod_fin_equiv e r) q₁)
      (act' := combine_residue_families_1) (fun _ _ => rfl) hU
    rw [← hcard] at double_le_scaled_pow
    refine FiniteResidueRings_1.le_congr_on_uniformizations (fun X hX => ?_) double_le_scaled_pow
    exact FiniteSubsets.weighted_product_coordinatewise (prod_fin_equiv e r) (fun i => (h_arg_11771 i).toInv_100) X hX
  · intro ζ e' hN X hX
    have h2 : (Inv_100.wei_100 fun k => (ζ ((prod_fin_equiv e r) ((prod_fin_equiv e r).symm k))).toInv_100).Y
        (fun o => FiniteResidueRings_1.box_reindex_equiv (prod_fin_equiv e r) q (X o)) =
        (Inv_100.wei_100 fun i => (ζ (prod_fin_equiv e r i)).toInv_100).Y X :=
      FiniteSubsets.weighted_product_coordinatewise (prod_fin_equiv e r) (fun i => (ζ (prod_fin_equiv e r i)).toInv_100) X hX
    have h_loc_24996 : (fun k => (ζ ((prod_fin_equiv e r) ((prod_fin_equiv e r).symm k))).toInv_100) =
        fun k => (ζ k).toInv_100 := by
      funext k
      rw [(prod_fin_equiv e r).apply_symm_apply]
    rw [h_loc_24996] at h2
    have h1 := hN (fun o => FiniteResidueRings_1.box_reindex_equiv (prod_fin_equiv e r) q (X o)) (uniformization_comp_1 hb _ hX)
    calc _ = dist (I.y.Y fun o => FiniteResidueRings_1.box_reindex_equiv (prod_fin_equiv e r) q (X o))
          ((Inv_100.wei_100 fun k => (ζ k).toInv_100).Y fun o => FiniteResidueRings_1.box_reindex_equiv (prod_fin_equiv e r) q (X o)) := by
          rw [h2]
          try rfl
      _ ≤ _ := h1

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights

