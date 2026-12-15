module
public import P.FiniteMeasureScaleBounds_M03453
public import P.ResidueModulusGrowthBound_M78812
public import P.SiegelUniformizationFstOfProd_M63204
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.ResidueDistribution_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

theorem comparison_congr_right {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : Inv_100 w Γ} {y y' : Inv_100 w Δ}
    {δ : ℝ} (h : Le act ξ y δ) (hy : y.Y = y'.Y) : Le act ξ y' δ :=
  ⟨h.1, fun A X h_le_5470 => by rw [← hy]; exact h.2 A X h_le_5470⟩

theorem residue_combination_sub_eq {σ : Type} {P q Q : ℕ} [NeZero q] [NeZero Q] (a : σ → ZMod P) (X : σ → ZMod q)
    (B : σ → ZMod Q) (h_loc_1783 : q ≤ Q) (h : ∀ α, (B α).val + (X α).val < Q) :
    (fun α => combine_residue_families_1 a (combine_residue_families_1 B X) α - (((B α).val : ℕ) : ZMod P)) = combine_residue_families_1 a X := by
  funext α
  have hX : (X α).val < Q := lt_of_lt_of_le (ZMod.val_lt (X α)) h_loc_1783
  have wed_100 : ((((X α).val : ℕ) : ZMod Q)).val = (X α).val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hX]
  have hsum : (B α + (((X α).val : ℕ) : ZMod Q)).val = (B α).val + (X α).val := by
    rw [ZMod.val_add_of_lt (by rw [wed_100]; exact h α), wed_100]
  simp only [combine_residue_families_1]
  rw [hsum]
  push_cast
  ring

theorem translated_fiber_transform {σ : Type} [Fintype σ] [DecidableEq σ] {q Q : ℕ} [NeZero q] [NeZero Q] :
    padic_coefficient_condition (fun V : (σ → ZMod q) × (σ → ZMod Q) => (combine_residue_families_1 V.2 V.1 : σ → ZMod Q)) := by
  intro c
  let e : {V : (σ → ZMod q) × (σ → ZMod Q) // combine_residue_families_1 V.2 V.1 = c} ≃ (σ → ZMod q) :=
    { toFun := fun V => V.1.1
      invFun := fun X => ⟨(X, fun α => c α - (((X α).val : ℕ) : ZMod Q)), by
        funext α
        simp [combine_residue_families_1]⟩
      left_inv := by
        rintro ⟨⟨X, B⟩, hV⟩
        subst hV
        exact Subtype.ext (Prod.ext rfl (funext fun α => by simp [combine_residue_families_1]))
      right_inv := fun X => rfl }
  have hc : Nat.card {V : (σ → ZMod q) × (σ → ZMod Q) // combine_residue_families_1 V.2 V.1 = c} = Fintype.card (σ → ZMod q) :=
    (Nat.card_congr e).trans Nat.card_eq_fintype_card
  rw [hc, Fintype.card_prod]

theorem card_coordinate_filter_mul_modulus {σ : Type} [Fintype σ] [DecidableEq σ] {Q : ℕ} [NeZero Q] (α : σ)
    (T : Finset (ZMod Q)) :
    (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card * Q = T.card * Fintype.card (σ → ZMod Q) := by
  have h_loc_4613 : (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T) =
      Fintype.piFinset (fun β => if β = α then T else Finset.univ) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hB β
      split_ifs with hβ
      · subst hβ
        exact hB
      · exact Finset.mem_univ _
    · intro hB
      simpa using hB α
  rw [h_loc_4613, Fintype.card_piFinset, Fintype.card_pi,
    Fintype.prod_eq_mul_prod_compl α, Fintype.prod_eq_mul_prod_compl α]
  have h1 : ∏ x ∈ ({α}ᶜ : Finset σ), (if x = α then T else Finset.univ).card =
      ∏ x ∈ ({α}ᶜ : Finset σ), Fintype.card (ZMod Q) := by
    refine Finset.prod_congr rfl fun β hβ => ?_
    have hβα : β ≠ α := by simpa using hβ
    simp [hβα]
  rw [h1]
  simp only [ZMod.card, eq_self_iff_true, ↓reduceIte]
  ring

theorem coordinate_extension_card_le {Q q : ℕ} [NeZero Q] (h_loc_1783 : q ≤ Q) :
    (Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val).card ≤ q := by
  calc (Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val).card
      = ((Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val).image ZMod.val).card :=
        (Finset.card_image_of_injective _ (ZMod.val_injective Q)).symm
    _ ≤ (Finset.Ico (Q - q) Q).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨b, hb, rfl⟩ := hx
        exact Finset.mem_Ico.2 ⟨hb, ZMod.val_lt b⟩
    _ = q := by
        rw [Nat.card_Ico]
        omega

theorem card_carry_pairs_le {σ : Type} [Fintype σ] [DecidableEq σ] {q Q : ℕ} [NeZero q] [NeZero Q] (h_loc_1783 : q ≤ Q) :
    (Finset.univ.filter fun V : (σ → ZMod q) × (σ → ZMod Q) => ∃ α, Q ≤ (V.2 α).val + (V.1 α).val).card * Q ≤
      Fintype.card σ * q * Fintype.card ((σ → ZMod q) × (σ → ZMod Q)) := by
  set T : Finset (ZMod Q) := Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val with hT
  have hsub : (Finset.univ.filter fun V : (σ → ZMod q) × (σ → ZMod Q) => ∃ α, Q ≤ (V.2 α).val + (V.1 α).val) ⊆
      Finset.univ.biUnion fun α => (Finset.univ : Finset (σ → ZMod q)) ×ˢ
        (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T) := by
    intro V hV
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV
    obtain ⟨α, hα⟩ := hV
    have hlt := ZMod.val_lt (V.1 α)
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter, hT]
    exact ⟨α, by omega⟩
  have hcard : (Finset.univ.filter fun V : (σ → ZMod q) × (σ → ZMod Q) => ∃ α, Q ≤ (V.2 α).val + (V.1 α).val).card ≤
      ∑ α : σ, Fintype.card (σ → ZMod q) * (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.card_product, Finset.card_univ]
  have key : ∀ α, (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card * Q ≤ q * Fintype.card (σ → ZMod Q) := by
    intro α
    rw [card_coordinate_filter_mul_modulus]
    exact Nat.mul_le_mul_right _ (coordinate_extension_card_le h_loc_1783)
  calc _ ≤ (∑ α : σ, Fintype.card (σ → ZMod q) * (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card) * Q :=
        Nat.mul_le_mul_right _ hcard
    _ = ∑ α : σ, Fintype.card (σ → ZMod q) * ((Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card * Q) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ => by ring
    _ ≤ ∑ _α : σ, Fintype.card (σ → ZMod q) * (q * Fintype.card (σ → ZMod Q)) :=
        Finset.sum_le_sum fun α _ => Nat.mul_le_mul_left _ (key α)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul]
        ring

open Classical in
theorem card_action_disagreement_le {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act act' : Γ → Δ → Γ) (reduction_of_canonical_height_hypotheses : Finset Δ)
    (h : ∀ a d, d ∉ reduction_of_canonical_height_hypotheses → act' a d = act a d) :
    (Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card ≤ Fintype.card Γ * reduction_of_canonical_height_hypotheses.card := by
  calc (Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card
      ≤ ((Finset.univ : Finset Γ) ×ˢ reduction_of_canonical_height_hypotheses).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_product, Finset.mem_univ, true_and]
        by_contra hd
        exact hp (h p.1 p.2 hd)
    _ = Fintype.card Γ * reduction_of_canonical_height_hypotheses.card := by rw [Finset.card_product, Finset.card_univ]

theorem neg_mul_error_bound_mono {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) : 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have hsplit : prime_power_residue_family_condition.neg_mul_error_bound sc 5 = sc.T ^ ((80 : ℝ) / 243) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by
    simp only [prime_power_residue_family_condition.neg_mul_error_bound]
    rw [← Real.rpow_add adj_101]
    congr 1
    norm_num
  have h2 : (2 : ℝ) ≤ sc.T ^ ((80 : ℝ) / 243) := by
    have ten_101 : (sc.T ^ ((80 : ℝ) / 243)) ^ (243 : ℕ) = sc.T ^ (80 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le, ← Real.rpow_natCast]
      norm_num
    have h_loc_15676 : (2 : ℝ) ^ (243 : ℕ) ≤ sc.T ^ (80 : ℕ) :=
      le_trans (le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 243)
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 243 ≤ 5000))) hT.1) (le_self_pow₀ pol_110 (by norm_num))
    rw [← ten_101] at h_loc_15676
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h_loc_15676
  have he : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by
    simp only [prime_power_residue_family_condition.neg_mul_error_bound]
    positivity
  rw [hsplit]
  nlinarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.ResidueDistribution_2

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

def finite_log_bound_6 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η Θ : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ} {σ : Type}
    [Fintype σ] [DecidableEq σ] {Q Q₂ q₂ : ℕ} [NeZero Q] [NeZero Q₂] [NeZero q₂] {g : σ → RootEnumerationCertificate}
    {ξ : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : σ => Q)} {δ δ' S Λ e : ℝ},
    ScaledFiltrationCompatibility.RationalMatrixAlgebraConditions c Θ sc h η (Fintype.card σ) → ScaledFiltrationCompatibility.finite_ball_condition w sc h η m k₀ k₁ lo U zc → (∀ α, (g α).AffineRelationSystem m k₀ k₁) →
    zc ≤ Real.log q₂ → (q₂ : ℝ) * sc.T ^ 10 ≤ Q₂ → lo ≤ Real.log Q₂ → Real.log Q₂ ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) → 0 ≤ e → 0 ≤ Λ →
    (∀ J : ∀ α, w.InvariantPairApproximation sc Q₂ ((g α).concatenate_intervals h η), Le combine_residue_families_1 ξ (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) δ) →
    Le (fun a d => combine_residue_families_1 a (-d)) ξ (Inv_100.differential_height_data_of_coordinates_2 1 : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : σ => Q₂)) δ' → dist_le_of_observable_family_close ξ S Λ e →
    ∀ ζ : ∀ α, ResidueCellEstimate w sc q₂ ((g α).concatenate_intervals h η), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
      Le combine_residue_families_1 ξ (Inv_100.wei_100 fun α => (ζ α).toInv_100)
        (δ + δ' + C * (e + Λ * com_125.int_to_lex_product (Fintype.card σ * sc.T ^ (-10 : ℝ)) S) +
          C * prime_power_residue_family_condition.neg_mul_error_bound sc 5 * Real.sqrt (Fintype.card σ))

theorem finite_log_bound_holds : finite_log_bound_6 := by
  refine ⟨0, 1, ?_⟩
  intro w sc h η Θ m k₀ k₁ lo U zc σ _ _ Q Q₂ q₂ _ _ _ g ξ δ δ' S Λ e h_le_4956 hSup hg _ h_loc_1783 hlo hLU hUT _ _ blo_104 hP
    hM ζ hζ
  have hT := h_le_4956.exists_small_power_specialization
  have hσ := h_le_4956.step_bound
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
  have h_loc_14279 : sc.T ^ (-10 : ℝ) = (sc.T ^ 10)⁻¹ := by
    rw [Real.rpow_neg adj_101.le]
    norm_cast
  have rat_norm_inv_two_le_one : q₂ ≤ Q₂ := by
    have hle : (q₂ : ℝ) ≤ Q₂ := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_1243) h_loc_1783
    exact_mod_cast hle
  have h_loc_21966 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := hLU.trans hUT
  let J : ∀ α, w.InvariantPairApproximation sc Q₂ ((g α).concatenate_intervals h η) := fun α =>
    Classical.choice ((hSup (g α) (hg α)).1 Q₂ hlo hLU)
  let R := product_siegel_family_1 1 (fun _ : σ => q₂) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)
  have hf : padic_coefficient_condition (fun V : (ScaledFiltrationCompatibility.Box fun _ : σ => q₂) × (ScaledFiltrationCompatibility.Box fun _ : σ => Q₂) =>
      (combine_residue_families_1 V.2 V.1 : ScaledFiltrationCompatibility.Box fun _ : σ => Q₂)) := ResidueDistribution_2.translated_fiber_transform
  have h1 := ResidueDistribution_2.comparison_congr_right (y' := R)
    (le_add_right_1 (action_le_reindex (blo_104 J) hf)
      (FiniteIndexData.exi_108 Prod.snd FiniteIndexData.snd_projection_condition (Inv_100.differential_height_data_of_coordinates_2 1 : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : σ => Q₂)))) rfl
  have h_loc_17884 : ∀ Z : characteristic_locus → ScaledFiltrationCompatibility.Box (fun _ : σ => Q₂),
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (Equiv.neg (ScaledFiltrationCompatibility.Box fun _ : σ => Q₂)) (Z o)) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z := by
    intro Z
    refine valuation_matrix_eq_of_same_fibers (fun o o' h_loc_22284 => ?_) (fun o o' h_loc_22284 => ?_)
    · rw [h_loc_22284]
    · exact (Equiv.neg (ScaledFiltrationCompatibility.Box fun _ : σ => Q₂)).injective h_loc_22284
  have h2 := ResidueDistribution_2.comparison_congr_right (y' := R)
    (le_add_right_1 (action_le_reindex (action_le_reindex hP (FiniteIndexData.uniform_fibers_of_equiv (Equiv.neg (ScaledFiltrationCompatibility.Box fun _ : σ => Q₂))))
      (FiniteIndexData.snd_projection_condition (Φ := ScaledFiltrationCompatibility.Box fun _ : σ => q₂)))
      (FiniteIndexData.exi_108 _ hf (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100))) (by
        funext V
        simp only [R, FiniteIndexData.add, Inv_100.combine_siegel_families, FiniteIndexData.exi_108, Inv_100.exi_108, Inv_100.differential_height_data_of_coordinates_2, product_siegel_family_1, h_loc_17884]
        exact MetricCone.binary_sum_comm _ _)
  let back : (ScaledFiltrationCompatibility.Box fun _ : σ => Q) → (ScaledFiltrationCompatibility.Box fun _ : σ => q₂) × (ScaledFiltrationCompatibility.Box fun _ : σ => Q₂) →
      ScaledFiltrationCompatibility.Box fun _ : σ => Q := fun a V α => a α - (((V.2 α).val : ℕ) : ZMod Q)
  have h2' := inverse_action_le (act' := back) h2
    (fun a V => by funext α; simp [back, combine_residue_families_1])
    (fun a V => by funext α; simp [back, combine_residue_families_1])
  have h3 := le_comp_add h1 h2'
  set reduction_of_canonical_height_hypotheses : Finset ((σ → ZMod q₂) × (σ → ZMod Q₂)) :=
    Finset.univ.filter fun V => ∃ α, Q₂ ≤ (V.2 α).val + (V.1 α).val with h_loc_9509
  have h_loc_18314 := ResidueDistribution_2.card_action_disagreement_le (Γ := ScaledFiltrationCompatibility.Box fun _ : σ => Q)
    (fun a V => back (combine_residue_families_1 a (combine_residue_families_1 V.2 V.1)) V) (fun a V => combine_residue_families_1 a V.1) reduction_of_canonical_height_hypotheses
    (fun a V hV => by
      simp only [h_loc_9509, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_le] at hV
      exact (ResidueDistribution_2.residue_combination_sub_eq a V.1 V.2 rat_norm_inv_two_le_one hV).symm)
  have hM' : (Fintype.card σ : ℝ) ≤ sc.T ^ 10 := by
    calc (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hσ
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
      _ ≤ sc.T ^ 10 := le_self_pow₀ pol_110 (by norm_num)
  have hτ1 : (Fintype.card σ : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 := by
    rw [h_loc_14279, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact hM'
  have h_loc_1740 := ResidueDistribution_2.card_carry_pairs_le (σ := σ) rat_norm_inv_two_le_one
  have h_ne_zero_368 : (0 : ℝ) < Q₂ := by exact_mod_cast NeZero.pos Q₂
  have h_loc_20234 : (q₂ : ℝ) ≤ sc.T ^ (-10 : ℝ) * Q₂ := by
    rw [h_loc_14279, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact h_loc_1783
  have h_le_5812 : (reduction_of_canonical_height_hypotheses.card : ℝ) ≤
      Fintype.card σ * sc.T ^ (-10 : ℝ) * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂)) := by
    have hw : (reduction_of_canonical_height_hypotheses.card : ℝ) * Q₂ ≤ Fintype.card σ * q₂ * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂)) := by
      exact_mod_cast h_loc_1740
    refine le_of_mul_le_mul_right (hw.trans ?_) h_ne_zero_368
    calc (Fintype.card σ : ℝ) * q₂ * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂))
        ≤ Fintype.card σ * (sc.T ^ (-10 : ℝ) * Q₂) * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂)) := by
          gcongr
      _ = _ := by ring
  have h4 := filtered_pair_density_bound h3 (act' := fun (a : ScaledFiltrationCompatibility.Box fun _ : σ => Q)
      (V : (ScaledFiltrationCompatibility.Box fun _ : σ => q₂) × (ScaledFiltrationCompatibility.Box fun _ : σ => Q₂)) => combine_residue_families_1 a V.1)
    (τ := (Fintype.card σ : ℝ) * sc.T ^ (-10 : ℝ))
    (fun V => ⟨fun a b hab => funext fun α => by simpa [combine_residue_families_1] using congrFun hab α,
      fun b => ⟨fun α => b α - (((V.1 α).val : ℕ) : ZMod Q), funext fun α => by simp [combine_residue_families_1]⟩⟩)
    (by positivity) hτ1 (by
      refine le_trans (Nat.cast_le.2 h_loc_18314) ?_
      rw [Nat.cast_mul]
      calc (Fintype.card (ScaledFiltrationCompatibility.Box fun _ : σ => Q) : ℝ) * reduction_of_canonical_height_hypotheses.card
          ≤ Fintype.card (ScaledFiltrationCompatibility.Box fun _ : σ => Q) *
              (Fintype.card σ * sc.T ^ (-10 : ℝ) * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂))) := by
            gcongr
        _ = _ := by ring) hM
  have h5 := le_push_of_le (h_loc_16278 := combine_residue_families_1) (fun a p => rfl) h4
  have abv_100 := le_of_square_corner_bounds h5 (prime_power_residue_family_condition.residue_modulus_growth_bound (qs := fun _ : σ => q₂) (Qs := fun _ : σ => Q₂)
    (as := fun α => (g α).concatenate_intervals h η) (fun _ => h_loc_1783) (fun _ => h_loc_21966) hT hσ J hζ)
  refine family_le_mono abv_100 ?_
  have hlo_101 := mul_le_mul_of_nonneg_right (ResidueDistribution_2.neg_mul_error_bound_mono hT)
    (Real.sqrt_nonneg (Fintype.card σ : ℝ))
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1
