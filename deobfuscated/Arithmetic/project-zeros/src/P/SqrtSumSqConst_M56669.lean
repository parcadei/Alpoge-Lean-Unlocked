module

public import P.SwapBoxFamily_M00198

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.ResidueWeights_3.ModularSubset

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

variable {w : com_125.FlatUltrafilterModel}

theorem le_reindex {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {act : Γ → Δ → Γ} {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (e : Γ' ≃ Γ) (f : Δ' ≃ Δ) {act' : Γ' → Δ' → Γ'} {coordinate_values : Inv_100 w Γ'} {y' : Inv_100 w Δ'}
    (hact : ∀ a d, e (act' a d) = act (e a) (f d))
    (hξ : ∀ A : characteristic_locus → Γ', siegel_uniformization_1 A → coordinate_values.Y A = ξ.Y fun o => e (A o))
    (hy : ∀ X : characteristic_locus → Δ', siegel_uniformization_1 X → y'.Y X = y.Y fun o => f (X o)) : Le act' coordinate_values y' δ := by
  have hbij : ∀ d, Function.Bijective fun a => act' a d := by
    intro d
    have h1 : (fun a => act' a d) = e.symm ∘ (fun b => act b (f d)) ∘ e := by
      funext a
      simp only [Function.comp_apply, ← hact, Equiv.symm_apply_apply]
    rw [h1]
    exact e.symm.bijective.comp ((h.1 (f d)).comp e.bijective)
  refine ⟨hbij, fun A X h_le_5470 => ?_⟩
  have double_le_scaled_pow : siegel_uniformization_1 fun o => (e (A o), f (X o)) :=
    ExtendedRiemannHypothesis_1.FiniteIndexData.uniformization_comp_1 (ExtendedRiemannHypothesis_1.FiniteIndexData.uniform_fibers_of_equiv (e.prodCongr f)) _ h_le_5470
  let g : Γ' × Δ' → Γ' × Δ' := fun p => (act' p.1 p.2, p.2)
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ hp
      simp only [g, Prod.mk.injEq] at hp
      obtain ⟨h1, rfl⟩ := hp
      rw [(hbij d).1 h1]
    · rintro ⟨b, d⟩
      obtain ⟨a, ha⟩ := (hbij d).2 b
      exact ⟨(a, d), by simp only [g, ha]⟩
  have hA : siegel_uniformization_1 A := siegel_uniformization_1.exists_level_three_translate (E := A) (E' := X) h_le_5470
  have hX : siegel_uniformization_1 X := siegel_uniformization_1.snd (E := A) (E' := X) h_le_5470
  have hg' : siegel_uniformization_1 fun o => (act' (A o) (X o), X o) :=
    ExtendedRiemannHypothesis_1.FiniteIndexData.uniformization_comp_1 (ExtendedRiemannHypothesis_1.FiniteIndexData.uniform_fibers_of_equiv (Equiv.ofBijective g hg)) _ h_le_5470
  have hA' : siegel_uniformization_1 fun o => act' (A o) (X o) := siegel_uniformization_1.exists_level_three_translate (E := fun o => act' (A o) (X o)) (E' := X) hg'
  rw [hξ A hA, hξ _ hA', hy X hX]
  have h_loc_24996 : (fun o => e (act' (A o) (X o))) = fun o => act (e (A o)) (f (X o)) := funext fun o => hact _ _
  rw [h_loc_24996]
  exact h.2 _ _ double_le_scaled_pow

theorem error_nonneg_of_le {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [Nonempty Γ] [Nonempty Δ] {act : Γ → Δ → Γ}
    {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ) : 0 ≤ δ := by
  obtain ⟨E, J, -, hE, -⟩ := finsupp_dual_coordinate_relation (Γ × Δ) ∅
  exact dist_nonneg.trans (h.2 (fun o => (E o).1) (fun o => (E o).2) hE)

theorem weighted_product_reorder {σ : Type} [Fintype σ] [DecidableEq σ] (N : ℕ) {Γ : σ × Fin N → Type}
    [∀ k, Fintype (Γ k)] (F : ∀ k, Inv_100 w (Γ k)) (X : characteristic_locus → ∀ k, Γ k) (hX : siegel_uniformization_1 X) :
    (Inv_100.wei_100 fun l : Fin N => Inv_100.wei_100 fun i : σ => F (i, l)).Y (fun o l i => X o (i, l)) = (Inv_100.wei_100 F).Y X := by
  obtain ⟨hU, hI⟩ := (joint_iff_marginals_and_independence (E := fun k ω => X ω k)).mp hX
  have hx : ∀ k : σ × Fin N, mem_polar_cone_1 ((F k).Y fun ω => X ω k) ∧ bou_100 (fun ω => X ω k) ((F k).Y fun ω => X ω k) :=
    fun k => ⟨mem_polar_cone_of_eq_zero w.A.prod ((F k).mean _ (hU k)), (F k).fix _ (hU k)⟩
  obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar hI hx
  have hp := hK.sum_character_prod_type hmem
  have hc := hK.character_sum_comm (s := Finset.univ) (t := Finset.univ)
    (u := fun (i : σ) (l : Fin N) => (F (i, l)).Y fun ω => X ω (i, l)) (fun i _ l _ => hmem (i, l))
  exact (hp.trans hc).symm

theorem sqrt_sum_sq_const (σ : Type) [Fintype σ] (N : ℕ) (δ : ℝ) :
    Real.sqrt (∑ _l : Fin N, (δ * Real.sqrt (Fintype.card σ)) ^ 2) =
      |δ| * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (N : ℝ) * (δ ^ 2 * (Fintype.card σ : ℝ)) = δ ^ 2 * ((Fintype.card σ * N : ℕ) : ℝ) by push_cast; ring]
  rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq_eq_abs]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.ResidueWeights_3.ModularSubset

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.ResidueWeights_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.ResidueConfigurations

variable {w : com_125.FlatUltrafilterModel}

theorem finite_residue_comparison_bound {sc : RationalUltrascale} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {θ : ℝ≥0} {K P : σ → RootEnumerationCertificate}
    {e ex e₃ : ℕ} {D R o ε S Λ em lo U δ δ₁ : ℝ}
    (subgroup_image_eq_orbit : RootBoxApproximation w sc h η σ θ K P e ex e₃ D R o ε S Λ em lo U δ δ₁) (N : ℕ) :
    (∀ (Q : σ × Fin N → ℕ) [∀ k, NeZero (Q k)], (∀ k, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ Q k) →
        (∀ k, lo ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U) → ∀ J : ∀ k, w.InvariantPairApproximation sc (Q k) (root_window_weight h η P k.1),
          Le field_extension_and_tuple_algebraicity.combine_residue_blocks (Inv_100.wei_100 fun k => (J k).toEquivariantApproximation.toInv_100)
            (invariant_siegel_power N (swap_box_family (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) subgroup_image_eq_orbit.st.y))
            (δ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ))) ∧
      ∀ ζ : ∀ k : σ × Fin N, ResidueCellEstimate w sc (2 ^ e₃) (root_window_weight h η P k.1), (∀ k, prime_power_residue_family_condition.ResidueMomentBounds (ζ k)) →
        Le (translate_residue_coordinates (field_extension_and_tuple_algebraicity.shadow_coordinates (σ₀ := σ) fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)))
          (invariant_siegel_power N (swap_box_family (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) subgroup_image_eq_orbit.st.y)) (Inv_100.wei_100 fun k => (ζ k).toInv_100)
          (δ₁ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) := by
  classical
  let f : (∀ k : (σ ⊕ σ) × Fin N, ZMod (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) k.1)) ≃
      (Fin N → Box (Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex))) :=
    { toFun := fun X l => box_sum_comm (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (fun s => X (s, l))
      invFun := fun Y k => (box_sum_comm (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)).symm (Y k.2) k.1
      left_inv := fun X => by funext k; simp only [Equiv.symm_apply_apply]
      right_inv := fun Y => by funext l; simp only [Equiv.apply_symm_apply] }
  have hbound : ∀ (δ' : ℝ), (N = 0 ∨ IsEmpty σ ∨ 0 ≤ δ') →
      Real.sqrt (∑ _l : Fin N, (δ' * Real.sqrt (Fintype.card σ)) ^ 2) ≤
        δ' * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
    intro δ' prime_measure_eq_3
    rw [ModularSubset.sqrt_sum_sq_const]
    rcases prime_measure_eq_3 with h0 | h0 | h0
    · subst h0; simp
    · simp [Fintype.card_eq_zero]
    · rw [abs_of_nonneg h0]
  have h_mem_2233 : ∀ (δ' : ℝ), (∀ l : Fin N, Nonempty σ → 0 ≤ δ' * Real.sqrt (Fintype.card σ)) →
      N = 0 ∨ IsEmpty σ ∨ 0 ≤ δ' := by
    intro δ' h
    by_cases hN : N = 0
    · exact Or.inl hN
    by_cases hσ : IsEmpty σ
    · exact Or.inr (Or.inl hσ)
    refine Or.inr (Or.inr ?_)
    have eva_108 : Nonempty σ := not_isEmpty_iff.mp hσ
    have h0 := h ⟨0, Nat.pos_of_ne_zero hN⟩ eva_108
    have hpos : 0 < Real.sqrt (Fintype.card σ) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
    by_contra hneg
    have hlt : δ' < 0 := lt_of_not_ge hneg
    nlinarith
  refine ⟨fun Q _ h_loc_3705 h_le_3344 J => ?_, fun ζ hζ => ?_⟩
  · have hl : ∀ l : Fin N, Le combine_split_residues (Inv_100.wei_100 fun i => (J (i, l)).toEquivariantApproximation.toInv_100) subgroup_image_eq_orbit.st.y
        (δ * Real.sqrt (Fintype.card σ)) := fun l =>
      subgroup_image_eq_orbit.local_derivation_defect_le (fun i => Q (i, l)) (fun i => h_loc_3705 (i, l)) (fun i => h_le_3344 (i, l)) (fun i => J (i, l))
    have hP := FiniteIndexData.weighted_product_estimate_1 hl
    let c : (∀ k : σ × Fin N, ZMod (Q k)) ≃ (∀ l : Fin N, ∀ i : σ, ZMod (Q (i, l))) :=
      { toFun := fun a l i => a (i, l)
        invFun := fun b k => b k.2 k.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hT := ModularSubset.le_reindex hP c f
      (act' := field_extension_and_tuple_algebraicity.combine_residue_blocks) (coordinate_values := Inv_100.wei_100 fun k => (J k).toEquivariantApproximation.toInv_100)
      (y' := invariant_siegel_power N (swap_box_family (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) subgroup_image_eq_orbit.st.y))
      (fun a d => rfl)
      (fun A hA => (ModularSubset.weighted_product_reorder N (fun k => (J k).toEquivariantApproximation.toInv_100) A hA).symm)
      (fun X _ => rfl)
    exact FiniteIndexData.family_le_mono hT (hbound δ (h_mem_2233 δ fun l _ => ModularSubset.error_nonneg_of_le (hl l)))
  · have hl : ∀ l : Fin N, Le translate_right_residues subgroup_image_eq_orbit.st.y (Inv_100.wei_100 fun i => (ζ (i, l)).toInv_100)
        (δ₁ * Real.sqrt (Fintype.card σ)) := fun l =>
      subgroup_image_eq_orbit.upper (fun i => ζ (i, l)) (fun i => hζ (i, l))
    have hP := FiniteIndexData.weighted_product_estimate_1 hl
    let c : (∀ k : σ × Fin N, ZMod (2 ^ e₃)) ≃ (∀ l : Fin N, ∀ i : σ, ZMod (2 ^ e₃)) :=
      { toFun := fun a l i => a (i, l)
        invFun := fun b k => b k.2 k.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hT := ModularSubset.le_reindex hP f c
      (act' := translate_residue_coordinates (field_extension_and_tuple_algebraicity.shadow_coordinates (σ₀ := σ) fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)))
      (coordinate_values := invariant_siegel_power N (swap_box_family (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) subgroup_image_eq_orbit.st.y))
      (y' := Inv_100.wei_100 fun k => (ζ k).toInv_100)
      (fun a d => by
        funext l s
        cases s with
        | inl i =>
          show a (Sum.inr i, l) + (((0 : ℤ)) : ZMod _) = a (Sum.inr i, l)
          rw [Int.cast_zero, add_zero]
        | inr i =>
          show a (Sum.inl i, l) + ((((d (i, l)).val : ℤ)) : ZMod _) = a (Sum.inl i, l) + ((d (i, l)).val : ZMod _)
          rw [Int.cast_natCast])
      (fun X _ => rfl)
      (fun X hX => (ModularSubset.weighted_product_reorder N (fun k => (ζ k).toInv_100) X hX).symm)
    exact FiniteIndexData.family_le_mono hT (hbound δ₁ (h_mem_2233 δ₁ fun l _ => ModularSubset.error_nonneg_of_le (hl l)))

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.ResidueWeights_3
