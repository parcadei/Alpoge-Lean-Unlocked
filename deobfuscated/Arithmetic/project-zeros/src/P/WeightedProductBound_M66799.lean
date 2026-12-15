module

public import P.ExistsIntegralAdjointSeparator_M34069
public import P.SeparatedScaleHeightBound_M19922
public import P.WeightedProductUncurry_M24199
public import P.WeightedProductCoordinatewise_M67472
public import P.AnalyticBoundsWeightedProduct_M05874
public import P.SiegelUniformizationFstOfProd_M67785
public import P.WeightedProductEstimate_M97679
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.AnalyticMatrixBoundsMono_M00916
public import P.SeparatedScaleBounds_M23067
public import P.FinsetSumCharacterCongr_M50030

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

open Classical

variable {w : com_125.FlatUltrafilterModel}

namespace DisjointPrimeBlocks

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r N : ℕ}

def split (Φ : Type) (r N : ℕ) : Fin N × (Φ × Fin (r + 1)) ≃ (Φ × Fin N) × Fin (r + 1) where
  toFun p := ((p.2.1, p.1), p.2.2)
  invFun β := (β.1.2, (β.1.1, β.2))
  left_inv _ := rfl
  right_inv _ := rfl

def homogeneous_elimination_bound {Γ : (Φ × Fin N) × Fin (r + 1) → Type} :
    (∀ β, Γ β) ≃ ∀ (i : Fin N) (α : Φ × Fin (r + 1)), Γ ((α.1, i), α.2) where
  toFun X i α := X ((α.1, i), α.2)
  invFun Y β := Y β.1.2 (β.1.1, β.2)
  left_inv _ := rfl
  right_inv _ := rfl

def split_coordinate_pi_equiv {Γ : (Φ × Fin N) × Fin (r + 1) → Type} :
    (∀ β, Γ β) ≃ ∀ p : Fin N × (Φ × Fin (r + 1)), Γ (split Φ r N p) where
  toFun X p := X (split Φ r N p)
  invFun Y β := Y ((split Φ r N).symm β)
  left_inv _ := rfl
  right_inv _ := rfl

theorem weighted_product_split_coordinates {Γ : (Φ × Fin N) × Fin (r + 1) → Type} [∀ β, Fintype (Γ β)] (G : ∀ β, Inv_100 w (Γ β))
    (X : characteristic_locus → ∀ β, Γ β) (hX : siegel_uniformization_1 X) :
    (Inv_100.wei_100 G).Y X = (Inv_100.wei_100 fun i : Fin N => Inv_100.wei_100 fun α : Φ × Fin (r + 1) => G ((α.1, i), α.2)).Y
      fun o => homogeneous_elimination_bound (X o) := by
  rw [ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.weighted_product_coordinatewise (split Φ r N) G X hX]
  exact ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.weighted_product_uncurry (fun p => G (split Φ r N p)) _
    (uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv split_coordinate_pi_equiv) X hX)

theorem padic_coefficient_uncurry {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) : padic_coefficient_condition fun p : Γ × Δ => act p.1 p.2 := by
  intro c
  let e : {p : Γ × Δ // act p.1 p.2 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨((Equiv.ofBijective _ (hb d)).symm c, d),
        (Equiv.ofBijective _ (hb d)).apply_symm_apply c⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, hp⟩
        refine Subtype.ext (Prod.ext ?_ rfl)
        exact (Equiv.symm_apply_eq _).2 hp.symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem le_congr_on_uniformizations_1 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ coordinate_values : Inv_100 w Γ}
    {y y' : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ) (hξ : ∀ X, siegel_uniformization_1 X → coordinate_values.Y X = ξ.Y X)
    (hy : ∀ X, siegel_uniformization_1 X → y'.Y X = y.Y X) : Le act coordinate_values y' δ := by
  refine ⟨h.1, fun A X h_le_5470 => ?_⟩
  have hA : siegel_uniformization_1 A := uniformization_comp_1 fst_satisfies_prime_condition _ h_le_5470
  have hX : siegel_uniformization_1 X := uniformization_comp_1 snd_projection_condition _ h_le_5470
  have hB : siegel_uniformization_1 fun o => act (A o) (X o) := uniformization_comp_1 (padic_coefficient_uncurry h.1) _ h_le_5470
  rw [hξ A hA, hξ _ hB, hy X hX]
  exact h.2 A X h_le_5470

theorem specialized_height_nonneg_1 {Γ : Type} [Fintype Γ] (y : Inv_100 w Γ) : 0 ≤ specialized_height_data y := by
  unfold specialized_height_data
  split_ifs
  · exact dist_nonneg
  · exact le_rfl

theorem sqrt_sum_const_sq (N : ℕ) {e : ℝ} (he : 0 ≤ e) : Real.sqrt (∑ _i : Fin N, e ^ 2) = Real.sqrt N * e := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq he]

theorem cast_mul_card_prod_fin (Φ : Type) [Fintype Φ] (r N : ℕ) :
    ((N * Fintype.card (Φ × Fin (r + 1)) : ℕ) : ℝ) = Fintype.card ((Φ × Fin N) × Fin (r + 1)) := by
  push_cast [Fintype.card_prod, Fintype.card_fin]
  ring

end DisjointPrimeBlocks

open DisjointPrimeBlocks in
theorem RootScaleBounds.weighted_product_bound_2 {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ : ℕ} [NeZero q] [NeZero q₁] {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ} {S S₁ hle_112 : ℝ} (hr : SeparatedScaleBounds S S₁ hle_112) (N : ℕ) (hN1 : 1 ≤ N)
    (hR : R ≤ S₁) (hN₁ : (N : ℝ) ≤ S₁) (hD : N * D ≤ S / 10 ^ 9) (hN : R ^ 2 ≤ N) (h1 : 1 ≤ ν + o) (hδ : 0 ≤ δ) (hδ₁ : 0 ≤ δ₁)
    (I : RootScaleBounds w sc h η β r Φ q q₁ h_loc_23096 k₀ D R o ν lo U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em) :
    ∃ I' : RootScaleBounds w sc h η β r (Φ × Fin N) q q₁ (fun α => h_loc_23096 (α.1.1, α.2)) k₀
        (N * D + S₁ ^ 5 * Real.log S) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁)
        (Real.sqrt N * o + 1 / S₁) (Real.sqrt N * ν) lo U δ δ₁ WeightedIrreducibilityBounds (N * h_arg_11968)
        (N * em),
      ∀ (ζ : ∀ α : Φ × Fin (r + 1), ResidueCellEstimate w sc q ((h_loc_23096 α).concatenate_intervals h η)) (e' : ℝ), 0 ≤ e' →
        SquareCornerBounds I.y (Inv_100.wei_100 fun α => (ζ α).toInv_100) e' →
          SquareCornerBounds I'.y (Inv_100.wei_100 fun α : (Φ × Fin N) × Fin (r + 1) => (ζ (α.1.1, α.2)).toInv_100)
            (Real.sqrt N * e') := by
  have hbx := FiniteIndexData.uniform_fibers_of_equiv (homogeneous_elimination_bound (Φ := Φ) (r := r) (N := N) (Γ := fun _ => ZMod q))
  set y' : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : (Φ × Fin N) × Fin (r + 1) => q) :=
    exi_108 (homogeneous_elimination_bound (Φ := Φ) (r := r) (N := N) (Γ := fun _ => ZMod q)) hbx (Inv_100.wei_100 fun _ : Fin N => I.y)
    with hy'
  have hM : ∀ c : ℝ, 0 ≤ c → Real.sqrt (∑ _i : Fin N, (c * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) ^ 2) =
      c * Real.sqrt (Fintype.card ((Φ × Fin N) × Fin (r + 1))) := by
    intro c hc
    rw [ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.sqrt_sum_const_sq_4 N _ (mul_nonneg hc (Real.sqrt_nonneg _)), cast_mul_card_prod_fin]
  refine ⟨{
    le_mul_successive_sub := fun α j k => I.le_mul_successive_sub (α.1.1, α.2) j k
    bound_eq := fun α j k => I.bound_eq (α.1.1, α.2) j k
    index_compatibility := fun α j k hk => I.index_compatibility (α.1.1, α.2) j k hk
    index_eq_1 := fun α j k hk => I.index_eq_1 (α.1.1, α.2) j k hk
    y := y'
    rat := cartier_image_reindex hbx (FiniteIndexData.separated_scale_height_bound hr hR hN₁ hD I.rat I.exists_uniform_weight_power_bound hN h1)
    exists_uniform_weight_power_bound := ?_
    abv := ?_
    upper := ?_
    mod := analytic_matrix_bounds_map_1 hbx (ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteProbability_1.analytic_bounds_weighted_product fun _ => I.mod)
    family_eq := I.family_eq }, ?_⟩
  ·
    by_cases hX : ∃ X : characteristic_locus → ScaledFiltrationCompatibility.Box (fun _ : (Φ × Fin N) × Fin (r + 1) => q), siegel_uniformization_1 X
    · obtain ⟨X, hX⟩ := hX
      rw [siegel_value_eq_of_uniformization _ X hX]
      have int_109 : siegel_uniformization_1 fun o => homogeneous_elimination_bound (Γ := fun _ => ZMod q) (X o) := uniformization_comp_1 hbx X hX
      have h0 : SquareCornerBounds I.y (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q)) (specialized_height_data I.y) := by
        intro Z hZ'
        rw [siegel_value_eq_of_uniformization I.y Z hZ']
        exact le_of_eq rfl
      have h2 := SquareCornerBounds.wei_100 (F := fun _ : Fin N => I.y) (F' := fun _ => FiniteIndexData.exists_bounded_local_ideal_expansion) (e := fun _ => specialized_height_data I.y)
        (fun _ => h0) _ int_109
      have hz : (Inv_100.wei_100 fun _ : Fin N => (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q))).Y
          (fun o => homogeneous_elimination_bound (Γ := fun _ => ZMod q) (X o)) = 0 :=
        Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures.finset_sum_character_zero fun _ _ => rfl
      rw [hz, sqrt_sum_const_sq N (specialized_height_nonneg_1 I.y)] at h2
      calc isi_100 (y'.Y X) = dist ((Inv_100.wei_100 fun _ : Fin N => I.y).Y fun o => homogeneous_elimination_bound (Γ := fun _ => ZMod q) (X o)) 0 :=
            rfl
        _ ≤ Real.sqrt N * specialized_height_data I.y := h2
        _ ≤ Real.sqrt N * ν := mul_le_mul_of_nonneg_left I.exists_uniform_weight_power_bound (Real.sqrt_nonneg _)
    · rw [specialized_height_data, dif_neg hX]
      exact mul_nonneg (Real.sqrt_nonneg _) (le_trans (specialized_height_nonneg_1 I.y) I.exists_uniform_weight_power_bound)
  ·
    intro Q _ hQ hlo J
    have hi : ∀ i : Fin N, Le combine_residue_families_1 (Inv_100.wei_100 fun α : Φ × Fin (r + 1) => (J ((α.1, i), α.2)).toEquivariantApproximation.toInv_100) I.y
        (δ * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) := fun i =>
      I.abv (fun α => Q ((α.1, i), α.2)) (fun α => hQ _) (fun α => hlo _) (fun α => J ((α.1, i), α.2))
    have h2 := action_le_reindex (weighted_product_estimate_1 (act := fun _ => combine_residue_families_1) hi) hbx
    have h3 := family_le_reindex h2 (homogeneous_elimination_bound (Φ := Φ) (r := r) (N := N) (Γ := fun β => ZMod (Q β)))
    have h4 := le_congr_on_uniformizations_1 (act := combine_residue_families_1) (coordinate_values := Inv_100.wei_100 fun β => (J β).toEquivariantApproximation.toInv_100) (y' := y') h3
      (fun X hX => weighted_product_split_coordinates _ X hX) (fun _ _ => rfl)
    rw [hM δ hδ] at h4
    exact h4
  ·
    intro ζ₁ hG
    have hi : ∀ i : Fin N, Le combine_residue_families_1 I.y (Inv_100.wei_100 fun α : Φ × Fin (r + 1) => (ζ₁ ((α.1, i), α.2)).toInv_100)
        (δ₁ * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) := fun i =>
      I.upper (fun α => ζ₁ ((α.1, i), α.2)) fun α => hG _
    have h2 := family_le_reindex (weighted_product_estimate_1 (act := fun _ => combine_residue_families_1) hi) (homogeneous_elimination_bound (Φ := Φ) (r := r) (N := N)
      (Γ := fun _ => ZMod q))
    have h3 := action_le_reindex h2 (FiniteIndexData.uniform_fibers_of_equiv (homogeneous_elimination_bound (Φ := Φ) (r := r) (N := N) (Γ := fun _ => ZMod q₁)))
    have h4 := le_congr_on_uniformizations_1 (act := combine_residue_families_1) (coordinate_values := y') (y' := Inv_100.wei_100 fun β => (ζ₁ β).toInv_100) h3
      (fun _ _ => rfl) (fun X hX => weighted_product_split_coordinates _ X hX)
    rw [hM δ₁ hδ₁] at h4
    exact h4
  ·
    intro ζ e' he h_loc_25078 X hX
    have h2 := SquareCornerBounds.wei_100 (F := fun _ : Fin N => I.y) (F' := fun _ => Inv_100.wei_100 fun α => (ζ α).toInv_100) (e := fun _ => e')
      (fun _ => h_loc_25078)
    have h3 := SquareCornerBounds.exi_108 hbx h2 X hX
    rw [sqrt_sum_const_sq N he] at h3
    rw [weighted_product_split_coordinates _ X hX]
    exact h3

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition
