module

public import P.UltrascaleParameterBounds_M71440
public import P.SeparatedScaleBounds_M23067
public import P.SeparatedScaleHeightBound_M19922
public import P.UniformResidueTransform_M43915
public import P.PadicCoefficientBound_M63279
public import P.AnalyticBoundsWeightedProduct_M05874
public import P.WeightedProductUncurry_M24199
public import P.WeightedProductCoordinatewise_M67472
public import P.SiegelUniformizationFstOfProd_M67785
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.AnalyticMatrixBoundsMono_M00916
public import P.SqrtLogEstimate_M85182
public import P.FinsetSumCharacterCongr_M81169

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteScaleEstimates

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.CutOutInWeight_1.field_extension_and_tuple_algebraicity ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open Classical

variable {w : com_125.FlatUltrafilterModel}

def sum_coordinate_bounds (σ : Type) (q q₂ : ℕ) : σ ⊕ σ → ℕ := Sum.elim (fun _ => q₂) (fun _ => q)

instance sum_coordinate_bound_ne_zero {σ : Type} {q q₂ : ℕ} [NeZero q] [NeZero q₂] (α : σ ⊕ σ) : NeZero (sum_coordinate_bounds σ q q₂ α) := by
  cases α <;> simp only [sum_coordinate_bounds, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

def residue_array_equiv_box_pairs (σ : Type) (q q₂ N : ℕ) :
    (∀ k : (σ ⊕ σ) × Fin N, ZMod (sum_coordinate_bounds σ q q₂ k.1)) ≃
      (Fin N → (Box fun _ : σ => q) × (Box fun _ : σ => q₂)) where
  toFun X i := (fun α => X (Sum.inr α, i), fun α => X (Sum.inl α, i))
  invFun Y k := match k with
    | (Sum.inl α, i) => (Y i).2 α
    | (Sum.inr α, i) => (Y i).1 α
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv _ := rfl

def sum_coordinate_modulus (σ : Type) (eq eq₂ : ℕ) : σ ⊕ σ → ℕ := Sum.elim (fun _ => eq₂) (fun _ => eq)

theorem sum_coordinate_two_pow {σ : Type} (eq eq₂ : ℕ) (α : σ ⊕ σ) : sum_coordinate_bounds σ (2 ^ eq) (2 ^ eq₂) α = 2 ^ sum_coordinate_modulus σ eq eq₂ α := by
  cases α <;> rfl

def double_root_certificate {σ : Type} (a : σ → RootEnumerationCertificate) : σ ⊕ σ → RootEnumerationCertificate :=
  Sum.elim (fun α => root_certificate_sub_const (a α) (1 / 2)) fun α => rescale_root_certificate (a α) (1 / 2)

def double_root_weight {σ : Type} (h η : ℝ) (a : σ → RootEnumerationCertificate) : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := fun α => (double_root_certificate a α).concatenate_intervals h η

theorem concatenate_rescaled_certificates {σ : Type} (h η : ℝ) (a : σ → RootEnumerationCertificate) :
    double_root_weight h η a = Sum.elim (fun α => (root_certificate_sub_const (a α) (1 / 2)).concatenate_intervals h η) fun α => (rescale_root_certificate (a α) (1 / 2)).concatenate_intervals h η := by
  funext α
  cases α <;> rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q₂ : ℕ} [NeZero q] [NeZero q₂]

def reindex_siegel_family (N : ℕ) (y : Inv_100 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))) :
    Inv_100 w (∀ k : (σ ⊕ σ) × Fin N, ZMod (sum_coordinate_bounds σ q q₂ k.1)) :=
  exi_108 (residue_array_equiv_box_pairs σ q q₂ N) (FiniteIndexData.uniform_fibers_of_equiv _) (Inv_100.wei_100 fun _ : Fin N => y)

def sum_indexed_siegel_family (F₁ : σ → Inv_100 w (ZMod q)) (F₂ : σ → Inv_100 w (ZMod q₂)) (N : ℕ) :
    ∀ k : (σ ⊕ σ) × Fin N, Inv_100 w (ZMod (sum_coordinate_bounds σ q q₂ k.1))
  | (Sum.inl α, _) => F₂ α
  | (Sum.inr α, _) => F₁ α

def box_integer_coordinates (σ : Type) (q₃ N : ℕ) : (Box fun _ : σ × Fin N => q₃) → σ × Fin N → ℤ :=
  fun d k => ((d k).val : ℤ)

theorem sqrt_sum_const_mul_sqrt_sq (N : ℕ) {e : ℝ} (he : 0 ≤ e) : Real.sqrt (∑ _i : Fin N, e ^ 2) = Real.sqrt N * e := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq he]

def prod_fun_equiv {N : ℕ} (Γ Δ : Fin N → Type) : ((∀ i, Γ i) × ∀ i, Δ i) ≃ ∀ i, Γ i × Δ i where
  toFun p i := (p.1 i, p.2 i)
  invFun z := (fun i => (z i).1, fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem square_corner_bounds_product {N : ℕ} {Γ : Fin N → Type} [∀ i, Fintype (Γ i)] {F F' : ∀ i, Inv_100 w (Γ i)} {e : ℝ}
    (h : ∀ i, SquareCornerBounds (F i) (F' i) e) : SquareCornerBounds (Inv_100.wei_100 F) (Inv_100.wei_100 F') (Real.sqrt N * e) := by
  intro X hX
  have h2 := SquareCornerBounds.wei_100 h X hX
  by_cases he : 0 ≤ e
  · exact h2.trans_eq (sqrt_sum_const_mul_sqrt_sq N he)
  · rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simpa using h2
    · exfalso
      have hi := ((joint_iff_marginals_and_independence (E := fun i o => X o i)).mp hX).1 ⟨0, hN⟩
      have h3 := h ⟨0, hN⟩ _ hi
      exact he (le_trans dist_nonneg h3)

theorem siegel_family_product_bound {N : ℕ} {Γ Δ : Fin N → Type} [∀ i, Fintype (Γ i)] [∀ i, Fintype (Δ i)]
    {act : ∀ i, Γ i → Δ i → Γ i} {F : ∀ i, Inv_100 w (Γ i)} {G : ∀ i, Inv_100 w (Δ i)} {d c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, Le (act i) (F i) (G i) (d * Real.sqrt c)) :
    Le (fun a x i => act i (a i) (x i)) (Inv_100.wei_100 F) (Inv_100.wei_100 G) (d * Real.sqrt (c * N)) := by
  have hp := weighted_product_estimate_1 (act := act) h
  refine ⟨hp.1, fun A X h_le_5470 => ?_⟩
  have h2 := hp.2 A X h_le_5470
  by_cases h0 : 0 ≤ d * Real.sqrt c
  · refine h2.trans_eq ?_
    rw [sqrt_sum_const_mul_sqrt_sq N h0, Real.sqrt_mul hc]
    ring
  · rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simpa using h2
    · exfalso
      have int_109 : siegel_uniformization_1 fun o i => (A o i, X o i) :=
        FiniteIndexData.uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv (prod_fun_equiv Γ Δ)) _ h_le_5470
      have hi := ((joint_iff_marginals_and_independence (E := fun i o => (A o i, X o i))).mp int_109).1 ⟨0, hN⟩
      have h3 := (h ⟨0, hN⟩).2 (fun o => A o ⟨0, hN⟩) (fun o => X o ⟨0, hN⟩) hi
      exact h0 (le_trans dist_nonneg h3)

theorem padic_coefficient_condition_of_bijective {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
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

theorem siegel_le_congr_uniform {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ coordinate_values : Inv_100 w Γ}
    {y y' : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ) (hξ : ∀ X, siegel_uniformization_1 X → coordinate_values.Y X = ξ.Y X)
    (hy : ∀ X, siegel_uniformization_1 X → y'.Y X = y.Y X) : Le act coordinate_values y' δ := by
  refine ⟨h.1, fun A X h_le_5470 => ?_⟩
  have hA : siegel_uniformization_1 A := FiniteIndexData.uniformization_comp_1 FiniteIndexData.fst_satisfies_prime_condition _ h_le_5470
  have hX : siegel_uniformization_1 X := FiniteIndexData.uniformization_comp_1 FiniteIndexData.snd_projection_condition _ h_le_5470
  have hB : siegel_uniformization_1 fun o => act (A o) (X o) := FiniteIndexData.uniformization_comp_1 (padic_coefficient_condition_of_bijective h.1) _ h_le_5470
  rw [hξ A hA, hξ _ hB, hy X hX]
  exact h.2 A X h_le_5470

theorem siegel_le_congr_action {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : Inv_100 w Γ}
    {y : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ) (hact : ∀ a d, act a d = act' a d) : Le act' ξ y δ := by
  have h_loc_5482 : act = act' := funext fun a => funext fun d => hact a d
  subst h_loc_5482
  exact h

def swap_fin_sum (σ : Type) (N : ℕ) : Fin N × (σ ⊕ σ) ≃ (σ ⊕ σ) × Fin N where
  toFun p := (p.2.swap, p.1)
  invFun k := (k.2, k.1.swap)
  left_inv p := by
    rcases p with ⟨i, s⟩
    simp
  right_inv k := by
    rcases k with ⟨s, i⟩
    simp

def split_coordinate_pi_equiv {N : ℕ} {Γ : (σ ⊕ σ) × Fin N → Type} : (∀ k, Γ k) ≃ ∀ p, Γ (swap_fin_sum σ N p) where
  toFun X p := X (swap_fin_sum σ N p)
  invFun Y k := match k with
    | (Sum.inl α, i) => Y (i, Sum.inr α)
    | (Sum.inr α, i) => Y (i, Sum.inl α)
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv Y := by
    funext p
    rcases p with ⟨i, α | α⟩ <;> rfl

def pi_sum_swap_curry_equiv {N : ℕ} {Γ : (σ ⊕ σ) × Fin N → Type} : (∀ k, Γ k) ≃ ∀ (i : Fin N) (s : σ ⊕ σ), Γ (s.swap, i) where
  toFun X i s := X (s.swap, i)
  invFun Y k := match k with
    | (Sum.inl α, i) => Y i (Sum.inr α)
    | (Sum.inr α, i) => Y i (Sum.inl α)
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv Y := by
    funext i s
    cases s <;> rfl

theorem weighted_coordinate_product_bound {N : ℕ} {Γ : (σ ⊕ σ) × Fin N → Type} [∀ k, Fintype (Γ k)] (G : ∀ k, Inv_100 w (Γ k))
    (X : characteristic_locus → ∀ k, Γ k) (hX : siegel_uniformization_1 X) :
    (Inv_100.wei_100 G).Y X = (Inv_100.wei_100 fun i : Fin N => Inv_100.wei_100 fun s : σ ⊕ σ => G (s.swap, i)).Y
      fun o i s => X o (s.swap, i) := by
  have int_109 : siegel_uniformization_1 fun o p => X o (swap_fin_sum σ N p) :=
    FiniteIndexData.uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv (split_coordinate_pi_equiv (Γ := Γ))) X hX
  rw [ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.weighted_product_coordinatewise (swap_fin_sum σ N) G X hX]
  exact ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.weighted_product_uncurry (fun p => G (swap_fin_sum σ N p)) _ int_109

def pi_prod_comm_equiv {N : ℕ} {Γ : σ × Fin N → Type} : (∀ k, Γ k) ≃ ∀ p, Γ (Equiv.prodComm (Fin N) σ p) where
  toFun X p := X (Equiv.prodComm (Fin N) σ p)
  invFun Y k := Y (k.2, k.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem weighted_product_reindex {N : ℕ} {Γ : σ × Fin N → Type} [∀ k, Fintype (Γ k)] (G : ∀ k, Inv_100 w (Γ k))
    (X : characteristic_locus → ∀ k, Γ k) (hX : siegel_uniformization_1 X) :
    (Inv_100.wei_100 G).Y X = (Inv_100.wei_100 fun i : Fin N => Inv_100.wei_100 fun α : σ => G (α, i)).Y fun o i α => X o (α, i) := by
  have int_109 : siegel_uniformization_1 fun o p => X o (Equiv.prodComm (Fin N) σ p) :=
    FiniteIndexData.uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv (pi_prod_comm_equiv (Γ := Γ))) X hX
  rw [ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.weighted_product_coordinatewise (Equiv.prodComm (Fin N) σ) G X hX]
  exact ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.weighted_product_uncurry (fun p => G (Equiv.prodComm (Fin N) σ p)) _ int_109

def sum_coordinate_family_equiv (σ : Type) (q q₂ N : ℕ) :
    (∀ k : (σ ⊕ σ) × Fin N, ZMod (sum_coordinate_bounds σ q q₂ k.1)) ≃
      (Fin N → ∀ s : σ ⊕ σ, ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s)) where
  toFun X i s := match s with
    | Sum.inl α => X (Sum.inr α, i)
    | Sum.inr α => X (Sum.inl α, i)
  invFun Y k := match k with
    | (Sum.inl α, i) => Y i (Sum.inr α)
    | (Sum.inr α, i) => Y i (Sum.inl α)
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv Y := by
    funext i s
    cases s <;> rfl

def box_curry_equiv (σ : Type) (q₃ N : ℕ) : (Box fun _ : σ × Fin N => q₃) ≃ (Fin N → Box fun _ : σ => q₃) where
  toFun d i α := d (α, i)
  invFun e k := e k.2 k.1
  left_inv _ := rfl
  right_inv _ := rfl

def swapped_pair_approximation {sc : RationalUltrascale} {p₁ p₂ : σ → ℕ → ℝ → ℝ≥0} {N : ℕ} {Q : (σ ⊕ σ) × Fin N → ℕ} [∀ k, NeZero (Q k)]
    (J : ∀ k : (σ ⊕ σ) × Fin N, w.InvariantPairApproximation sc (Q k) (Sum.elim p₂ p₁ k.1)) (i : Fin N) :
    ∀ s : σ ⊕ σ, w.InvariantPairApproximation sc (Q (s.swap, i)) (Sum.elim p₁ p₂ s)
  | Sum.inl α => J (Sum.inr α, i)
  | Sum.inr α => J (Sum.inl α, i)

theorem cartier_image_repeat_bound {S S₁ hle_112 : ℝ} (hr : SeparatedScaleBounds S S₁ hle_112) {y : Inv_100 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))}
    {R D o ν : ℝ} {N : ℕ} (hR : R ≤ S₁) (hN₁ : (N : ℝ) ≤ S₁) (hD : N * D ≤ S / 10 ^ 9) (h : cartier_image_condition y R D o)
    (hν : specialized_height_data y ≤ ν) (hN : R ^ 2 ≤ N) (h1 : 1 ≤ ν + o) :
    cartier_image_condition (reindex_siegel_family N y) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁) (N * D + S₁ ^ 5 * Real.log S)
      (Real.sqrt N * o + 1 / S₁) :=
  cartier_image_reindex _ (separated_scale_height_bound hr hR hN₁ hD h hν hN h1)

theorem analytic_matrix_bounds_repeat {y : Inv_100 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))} {S Λ e : ℝ} (N : ℕ)
    (h : dist_le_of_observable_family_close y S Λ e) : dist_le_of_observable_family_close (reindex_siegel_family N y) S (N * Λ) (N * e) := by
  exact analytic_matrix_bounds_map_1 _ (ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteProbability_1.analytic_bounds_weighted_product fun _ => h)

theorem rational_box_error_bound {y : Inv_100 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))} (F₁ : σ → Inv_100 w (ZMod q))
    (F₂ : σ → Inv_100 w (ZMod q₂)) {e : ℝ} (N : ℕ) (h : SquareCornerBounds y (Inv_100.box (Inv_100.wei_100 F₁) (Inv_100.wei_100 F₂)) e) :
    SquareCornerBounds (reindex_siegel_family N y) (Inv_100.wei_100 (sum_indexed_siegel_family F₁ F₂ N)) (Real.sqrt N * e) := by
  intro X hX
  have h2 := SquareCornerBounds.exi_108 (FiniteIndexData.uniform_fibers_of_equiv (residue_array_equiv_box_pairs σ q q₂ N)) (square_corner_bounds_product fun _ : Fin N => h) X hX
  have key : (exi_108 (residue_array_equiv_box_pairs σ q q₂ N) (FiniteIndexData.uniform_fibers_of_equiv _)
      (Inv_100.wei_100 fun _ : Fin N => Inv_100.box (Inv_100.wei_100 F₁) (Inv_100.wei_100 F₂))).Y X = (Inv_100.wei_100 (sum_indexed_siegel_family F₁ F₂ N)).Y X := by
    rw [weighted_coordinate_product_bound (sum_indexed_siegel_family F₁ F₂ N) X hX]
    show prime_power_fiber_scaling_finset_sum Finset.univ (fun i => (Inv_100.box (Inv_100.wei_100 F₁) (Inv_100.wei_100 F₂)).Y fun o => residue_array_equiv_box_pairs σ q q₂ N (X o) i) =
      prime_power_fiber_scaling_finset_sum Finset.univ (fun i => (Inv_100.wei_100 fun s : σ ⊕ σ => sum_indexed_siegel_family F₁ F₂ N (s.swap, i)).Y
        fun o s => X o (s.swap, i))
    congr 1
    funext i
    have int_109 : siegel_uniformization_1 fun o => sum_coordinate_family_equiv σ q q₂ N (X o) i :=
      ((joint_iff_marginals_and_independence (E := fun i o => sum_coordinate_family_equiv σ q q₂ N (X o) i)).mp
        (FiniteIndexData.uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv (sum_coordinate_family_equiv σ q q₂ N)) X hX)).1 i
    have e0 := ExtendedRiemannHypothesis_1.ModularAverages.square_corner_bounds_paired_product (q := fun _ : σ => q) (q' := fun _ : σ => q₂) F₁ F₂ _ int_109
    calc (Inv_100.box (Inv_100.wei_100 F₁) (Inv_100.wei_100 F₂)).Y (fun o => residue_array_equiv_box_pairs σ q q₂ N (X o) i)
        = (Inv_100.wei_100 fun s => Sum.rec (motive := fun s => Inv_100 w (ZMod (Sum.elim (fun _ : σ => q)
            (fun _ : σ => q₂) s))) F₁ F₂ s).Y (fun o => sum_coordinate_family_equiv σ q q₂ N (X o) i) := dist_le_zero.mp e0
      _ = _ := by
        show prime_power_fiber_scaling_finset_sum Finset.univ _ = prime_power_fiber_scaling_finset_sum Finset.univ _
        congr 1
        funext s
        cases s <;> rfl
  rw [← key]
  exact h2

theorem pair_map_sum_equiv {sc : RationalUltrascale} {y : Inv_100 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))}
    {p₁ p₂ : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} (N : ℕ)
    (h : prime_power_residue_family_condition.siegel_scale_bounds sc (Sum.elim p₁ p₂)
      (exi_108 (Equiv.sumPiEquivProdPi fun s : σ ⊕ σ => ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s))
        (PrimeLocalAnalysis.uniform_fibers_of_equiv _) y) lo U δ) :
    prime_power_residue_family_condition.siegel_scale_bounds sc (fun k : (σ ⊕ σ) × Fin N => Sum.elim p₂ p₁ k.1) (reindex_siegel_family N y) lo U δ := by
  intro Q _ hQq hlo J
  have hi := fun i : Fin N => h (fun s => Q (s.swap, i)) (fun s => by
      cases s with
      | inl α => exact hQq (Sum.inr α, i)
      | inr α => exact hQq (Sum.inl α, i))
    (fun s => hlo _) (swapped_pair_approximation J i)
  have h2 := siegel_family_product_bound (Nat.cast_nonneg _) hi
  have h3 := action_le_reindex h2 (FiniteIndexData.uniform_fibers_of_equiv (sum_coordinate_family_equiv σ q q₂ N))
  have h4 := family_le_reindex h3 (pi_sum_swap_curry_equiv (Γ := fun k => ZMod (Q k)))
  have extended_function_family : (fun i : Fin N => Inv_100.wei_100 fun s : σ ⊕ σ => (J (s.swap, i)).toEquivariantApproximation.toInv_100) =
      fun i => Inv_100.wei_100 fun s => (swapped_pair_approximation J i s).toEquivariantApproximation.toInv_100 := by
    funext i
    exact congrArg Inv_100.wei_100 (funext fun s => by cases s <;> rfl)
  have h5 := siegel_le_congr_uniform (coordinate_values := Inv_100.wei_100 fun k => (J k).toEquivariantApproximation.toInv_100) (y' := reindex_siegel_family N y) h4
    (fun A hA => by
      rw [weighted_coordinate_product_bound _ A hA]
      exact congrArg (fun G : ∀ i : Fin N, Inv_100 w (∀ s : σ ⊕ σ, ZMod (Q (s.swap, i))) =>
        (Inv_100.wei_100 G).Y fun o i s => A o (s.swap, i)) extended_function_family)
    (fun _ _ => rfl)
  have hcard : ((Fintype.card ((σ ⊕ σ) × Fin N) : ℕ) : ℝ) = (Fintype.card (σ ⊕ σ) : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [hcard]
  refine siegel_le_congr_action h5 fun a x => ?_
  funext k
  rcases k with ⟨α | α, i⟩ <;> rfl

theorem exists_coordinate_certificates {sc : RationalUltrascale} {h η : ℝ} {q₃ : ℕ} [NeZero q₃] {b : σ → RootEnumerationCertificate} {c : ℝ≥0} {δ₁ : ℝ}
    {y : Inv_100 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))}
    (hU : ∀ ζ : ∀ α, ResidueCellEstimate w sc q₃ ((b α).concatenate_intervals h η), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
      Le split_box_pair y (Inv_100.smul c (Inv_100.wei_100 fun α => (ζ α).toInv_100)) (δ₁ * Real.sqrt (Fintype.card σ))) (N : ℕ) :
    ∀ ζ : ∀ k : σ × Fin N, ResidueCellEstimate w sc q₃ ((b k.1).concatenate_intervals h η), (∀ k, prime_power_residue_family_condition.ResidueMomentBounds (ζ k)) →
      Le (translate_residue_coordinates (shadow_coordinates (σ₀ := σ) (box_integer_coordinates σ q₃ N))) (reindex_siegel_family N y) (Inv_100.smul c (Inv_100.wei_100 fun k => (ζ k).toInv_100))
        (δ₁ * Real.sqrt (Fintype.card (σ × Fin N))) := by
  intro ζ hG
  have hi := fun i : Fin N => hU (fun α => ζ (α, i)) fun α => hG (α, i)
  have h2 := siegel_family_product_bound (Nat.cast_nonneg _) hi
  have h3 := action_le_reindex h2 (FiniteIndexData.uniform_fibers_of_equiv (box_curry_equiv σ q₃ N))
  have h4 := family_le_reindex h3 (residue_array_equiv_box_pairs σ q q₂ N)
  have h5 := siegel_le_congr_uniform (coordinate_values := reindex_siegel_family N y) (y' := Inv_100.smul c (Inv_100.wei_100 fun k => (ζ k).toInv_100)) h4
    (fun _ _ => rfl)
    (fun D hD => by
      show c • (Inv_100.wei_100 fun k => (ζ k).toInv_100).Y D =
        prime_power_fiber_scaling_finset_sum Finset.univ fun i => c • (Inv_100.wei_100 fun α => (ζ (α, i)).toInv_100).Y fun o => box_curry_equiv σ q₃ N (D o) i
      rw [weighted_product_reindex _ D hD]
      show c • prime_power_fiber_scaling_finset_sum Finset.univ (fun i => (Inv_100.wei_100 fun α => (ζ (α, i)).toInv_100).Y fun o α => D o (α, i)) = _
      rw [Ari_102.PrimeLocalAnalysis.PrimeAverages.smul_finset_sum_character]
      rfl)
  have hcard : ((Fintype.card (σ × Fin N) : ℕ) : ℝ) = (Fintype.card σ : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [hcard]
  refine siegel_le_congr_action h5 fun a x => ?_
  funext k
  rcases k with ⟨α | α, i⟩
  · exact congrArg (fun t => a (Sum.inl α, i) + t)
      (Int.cast_natCast (R := ZMod (sum_coordinate_bounds σ q q₂ (Sum.inl α, i).1)) (x (α, i)).val).symm
  · exact (add_zero (a (Sum.inr α, i))).symm.trans
      (congrArg (fun t => a (Sum.inr α, i) + t) (Int.cast_zero (R := ZMod (sum_coordinate_bounds σ q q₂ (Sum.inr α, i).1))).symm)

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteScaleEstimates

