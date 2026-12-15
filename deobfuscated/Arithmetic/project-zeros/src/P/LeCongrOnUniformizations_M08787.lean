module

public import P.UltrascaleParameterBounds_M71440
public import P.WeightedProductCoordinatewise_M37508
public import P.SeparatedScaleBounds_M23067
public import P.AnalyticMatrixBoundsMono_M00916
public import P.PadicCoefficientUncurry_M90552

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueRings_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.complex_period_condition ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

variable {w : com_125.FlatUltrafilterModel}

def swap_fin_factors (σ₀ : Type) (N r : ℕ) : (σ₀ × Fin N) × Fin (r + 1) ≃ (σ₀ × Fin (r + 1)) × Fin N where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun y := ((y.1.1, y.2), y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def box_reindex_equiv {σ σ' : Type} (d : σ' ≃ σ) (q : ℕ) : (Box fun _ : σ' => q) ≃ (Box fun _ : σ => q) :=
  Equiv.piCongrLeft' (fun _ : σ' => ZMod q) d

theorem valuation_matrix_comp_equiv {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] (f : Γ' ≃ Γ) (X : characteristic_locus → Γ') :
    witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => f (X o)) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction X := by
  have hk : Setoid.ker (fun o => f (X o)) = Setoid.ker X :=
    Setoid.ext fun a b => by
      show f (X a) = f (X b) ↔ X a = X b
      exact f.injective.eq_iff
  unfold witt_lift_matrix_condition
  rw [hk]

theorem invariant_family_action_compatibility {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {act : Γ → Δ → Γ} {act' : Γ' → Δ' → Γ'} (f : Γ' ≃ Γ) (g : Δ' ≃ Δ)
    (hc : ∀ a d, f (act' a d) = act (f a) (g d)) {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ : ℝ}
    (h : Le act ξ y δ) :
    Le act' (exi_108 f (FiniteIndexData.uniform_fibers_of_equiv f) ξ) (exi_108 g (FiniteIndexData.uniform_fibers_of_equiv g) y) δ := by
  refine ⟨fun d => ?_, fun A X h_le_5470 => ?_⟩
  · have hb := h.1 (g d)
    have heq : (fun a => act' a d) = f.symm ∘ (fun b => act b (g d)) ∘ f := by
      funext a
      simp only [Function.comp_apply, ← hc, Equiv.symm_apply_apply]
    rw [heq]
    exact f.symm.bijective.comp (hb.comp f.bijective)
  · have hU : siegel_uniformization_1 (fun o => (f (A o), g (X o))) := by
      have := uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv (f.prodCongr g)) _ h_le_5470
      simpa using this
    have h2 := h.2 (fun o => f (A o)) (fun o => g (X o)) hU
    show dist (ξ.Y (fun o => f (A o)) ⊞₂ y.Y (fun o => g (X o)))
      (ξ.Y (fun o => f (act' (A o) (X o))) ⊞₂ y.Y (fun o => g (X o))) ≤ δ
    simp only [hc]
    exact h2

theorem comparison_congr_left {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ coordinate_values : Inv_100 w Γ}
    {y : Inv_100 w Δ} {δ : ℝ} (hξ : ∀ A : characteristic_locus → Γ, siegel_uniformization_1 A → ξ.Y A = coordinate_values.Y A) (h : Le act ξ y δ) :
    Le act coordinate_values y δ := by
  refine ⟨h.1, fun A X h_le_5470 => ?_⟩
  have hA : siegel_uniformization_1 A := uniformization_comp_1 fst_satisfies_prime_condition _ h_le_5470
  have hA' : siegel_uniformization_1 (fun o => act (A o) (X o)) := uniformization_comp_1 (complex_period_condition.ModularDistribution_5.padic_coefficient_uncurry h.1) _ h_le_5470
  rw [← hξ A hA, ← hξ _ hA']
  exact h.2 A X h_le_5470

theorem le_congr_on_uniformizations {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : Inv_100 w Γ}
    {y y' : Inv_100 w Δ} {δ : ℝ} (hy : ∀ X : characteristic_locus → Δ, siegel_uniformization_1 X → y.Y X = y'.Y X) (h : Le act ξ y δ) :
    Le act ξ y' δ := by
  refine ⟨h.1, fun A X h_le_5470 => ?_⟩
  have hX : siegel_uniformization_1 X := uniformization_comp_1 snd_projection_condition _ h_le_5470
  rw [← hy X hX]
  exact h.2 A X h_le_5470

theorem invariant_approximation_cast_eq {σ : Type} {sc : RationalUltrascale} {h η : ℝ} {a : σ → RootEnumerationCertificate} {Q : ℕ} [NeZero Q] {t t' : σ}
    (ht : t' = t) (J : w.InvariantPairApproximation sc Q ((a t').concatenate_intervals h η)) :
    (cast (congrArg (fun u => w.InvariantPairApproximation sc Q ((a u).concatenate_intervals h η)) ht) J).toEquivariantApproximation.toInv_100 = J.toEquivariantApproximation.toInv_100 := by
  subst ht
  rfl

theorem residue_cell_cast_projection {σ : Type} {sc : RationalUltrascale} {h η : ℝ} {a : σ → RootEnumerationCertificate} {Q : ℕ} [NeZero Q] {t t' : σ}
    (ht : t' = t) (ζ : ResidueCellEstimate w sc Q ((a t').concatenate_intervals h η)) :
    (cast (congrArg (fun u => ResidueCellEstimate w sc Q ((a u).concatenate_intervals h η)) ht) ζ).toInv_100 = ζ.toInv_100 := by
  subst ht
  rfl

theorem residue_moment_bounds_cast_1 {σ : Type} {sc : RationalUltrascale} {h η : ℝ} {a : σ → RootEnumerationCertificate} {Q : ℕ} [NeZero Q] {t t' : σ}
    (ht : t' = t) (ζ : ResidueCellEstimate w sc Q ((a t').concatenate_intervals h η)) (hζ : prime_power_residue_family_condition.ResidueMomentBounds ζ) :
    prime_power_residue_family_condition.ResidueMomentBounds (cast (congrArg (fun u => ResidueCellEstimate w sc Q ((a u).concatenate_intervals h η)) ht) ζ) := by
  subst ht
  exact hζ

theorem residue_estimate_reindex {sc : RationalUltrascale} {h η : ℝ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] {q q₁ : ℕ} [NeZero q] [NeZero q₁] {a b : σ → RootEnumerationCertificate} {θ c : ℝ≥0}
    {D R o ν e lo U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ} (d : σ' ≃ σ)
    (s : RationalBoxApproximation_1 w sc h η σ q q₁ a b θ c D R o ν e lo U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em) :
    Nonempty (RationalBoxApproximation_1 w sc h η σ' q q₁ (fun α => a (d α)) (fun α => b (d α)) θ c D R o ν e lo U δ δ₁ WeightedIrreducibilityBounds h_arg_11968
      em) := by
  have hcard : Real.sqrt (Fintype.card σ') = Real.sqrt (Fintype.card σ) := by
    rw [Fintype.card_congr d]
  have hb : padic_coefficient_condition (box_reindex_equiv d q) := FiniteIndexData.uniform_fibers_of_equiv _
  refine ⟨⟨exi_108 (box_reindex_equiv d q) hb s.y, cartier_image_reindex hb s.rat, ?_, ?_, ?_, ?_, analytic_matrix_bounds_map_1 hb s.mod⟩⟩
  · have h0 : 0 ≤ specialized_height_data s.y := by
      unfold specialized_height_data
      split_ifs
      · exact dist_nonneg
      · exact le_rfl
    unfold specialized_height_data
    split_ifs with hx
    · exact (siegel_value_eq_of_uniformization s.y _ (uniformization_comp_1 hb _ hx.choose_spec)).symm.le.trans s.exists_uniform_weight_power_bound
    · exact h0.trans s.exists_uniform_weight_power_bound
  · obtain ⟨ζ, hG, hN⟩ := s.mab_100
    refine ⟨fun α => ζ (d α), fun α => hG (d α), fun X hX => ?_⟩
    have h_loc_24996 : (fun k : σ => (ζ (d (d.symm k))).toInv_100) = fun k => (ζ k).toInv_100 := by
      funext k
      rw [d.apply_symm_apply]
    have h2 : (Inv_100.wei_100 fun k : σ => (ζ (d (d.symm k))).toInv_100).Y (fun o => box_reindex_equiv d q (X o)) =
        (Inv_100.wei_100 fun i : σ' => (ζ (d i)).toInv_100).Y X :=
      FiniteSubsets.weighted_product_coordinatewise d (fun i => (ζ (d i)).toInv_100) X hX
    rw [h_loc_24996] at h2
    have h1 := hN (fun o => box_reindex_equiv d q (X o)) (uniformization_comp_1 hb _ hX)
    rw [hcard]
    calc _ = dist (s.y.Y fun o => box_reindex_equiv d q (X o))
          ((Inv_100.wei_100 fun k : σ => (ζ k).toInv_100).Y fun o => box_reindex_equiv d q (X o)) := by
          rw [h2]
          try rfl
      _ ≤ _ := h1
  · intro Q' _ hQ exh_100 J'
    let J : ∀ k : σ, w.InvariantPairApproximation sc (Q' (d.symm k)) ((a k).concatenate_intervals h η) := fun k =>
      cast (congrArg (fun u => w.InvariantPairApproximation sc (Q' (d.symm k)) ((a u).concatenate_intervals h η)) (d.apply_symm_apply k))
        (J' (d.symm k))
    have hL := s.abv (fun k => Q' (d.symm k)) (fun k => hQ (d.symm k)) (fun k => exh_100 (d.symm k)) J
    have hL2 := invariant_family_action_compatibility (Equiv.piCongrLeft' (fun α => ZMod (Q' α)) d) (box_reindex_equiv d q)
      (act' := combine_residue_families_1) (fun _ _ => rfl) hL
    rw [hcard]
    refine comparison_congr_left (fun A hA => ?_) hL2
    have h_loc_24996 : (fun k : σ => (J k).toEquivariantApproximation.toInv_100) = fun k => (J' (d.symm k)).toEquivariantApproximation.toInv_100 := by
      funext k
      exact invariant_approximation_cast_eq (a := a) (d.apply_symm_apply k) (J' (d.symm k))
    show (Inv_100.wei_100 fun k : σ => (J k).toEquivariantApproximation.toInv_100).Y
      (fun o => Equiv.piCongrLeft' (fun α => ZMod (Q' α)) d (A o)) = _
    rw [h_loc_24996]
    exact FiniteSubsets.weighted_product_coordinatewise d (fun i => (J' i).toEquivariantApproximation.toInv_100) A hA
  · intro h_arg_11771 hG'
    let ζ₁ : ∀ k : σ, ResidueCellEstimate w sc q₁ ((b k).concatenate_intervals h η) := fun k =>
      cast (congrArg (fun u => ResidueCellEstimate w sc q₁ ((b u).concatenate_intervals h η)) (d.apply_symm_apply k)) (h_arg_11771 (d.symm k))
    have hG : ∀ k, prime_power_residue_family_condition.ResidueMomentBounds (ζ₁ k) := fun k =>
      residue_moment_bounds_cast_1 (a := b) (d.apply_symm_apply k) (h_arg_11771 (d.symm k)) (hG' (d.symm k))
    have hU := s.upper ζ₁ hG
    have double_le_scaled_pow := invariant_family_action_compatibility (box_reindex_equiv d q) (box_reindex_equiv d q₁) (act' := combine_residue_families_1) (fun _ _ => rfl) hU
    rw [hcard]
    refine le_congr_on_uniformizations (fun X hX => ?_) double_le_scaled_pow
    have h_loc_24996 : (fun k : σ => (ζ₁ k).toInv_100) = fun k => (h_arg_11771 (d.symm k)).toInv_100 := by
      funext k
      exact residue_cell_cast_projection (a := b) (d.apply_symm_apply k) (h_arg_11771 (d.symm k))
    have h2 : (Inv_100.wei_100 fun k : σ => (h_arg_11771 (d.symm k)).toInv_100).Y (fun o => box_reindex_equiv d q₁ (X o)) =
        (Inv_100.wei_100 fun i : σ' => (h_arg_11771 i).toInv_100).Y X :=
      FiniteSubsets.weighted_product_coordinatewise d (fun i => (h_arg_11771 i).toInv_100) X hX
    show θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => box_reindex_equiv d q₁ (X o)) ⊞₂
        c • (Inv_100.wei_100 fun k : σ => (ζ₁ k).toInv_100).Y (fun o => box_reindex_equiv d q₁ (X o)) =
      θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X ⊞₂ c • (Inv_100.wei_100 fun α : σ' => (h_arg_11771 α).toInv_100).Y X
    rw [h_loc_24996, h2, valuation_matrix_comp_equiv]

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueRings_1
