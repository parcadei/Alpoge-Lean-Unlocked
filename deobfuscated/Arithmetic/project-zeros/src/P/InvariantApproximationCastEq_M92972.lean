module
public import P.NumberFieldApproximationData_M04769
public import P.CombineResidueCoordinatesBijective_M07971
public import P.SqrtLogEstimate_M72006
public import P.ResidueConditionMono_M52460
public import P.SiegelUniformizationFstOfProd_M67785
public import P.WeightedProductCoordinatewise_M67472
public import P.WeightedProductUncurry_M24199

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

theorem invariant_approximation_cast_eq {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {σ : Type} {P : σ → RootEnumerationCertificate} {FilteredSectionBounds : ℕ} [NeZero FilteredSectionBounds]
    {t t' : σ} (ht : t = t') (j : w.InvariantPairApproximation sc FilteredSectionBounds ((P t).concatenate_intervals h η)) :
    (cast (congrArg (fun u => w.InvariantPairApproximation sc FilteredSectionBounds ((P u).concatenate_intervals h η)) ht) j).toEquivariantApproximation.toInv_100 = j.toEquivariantApproximation.toInv_100 := by
  subst ht
  rfl

theorem rational_box_reindex {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {σ σ' : Type} [Fintype σ] [DecidableEq σ]
    [Fintype σ'] [DecidableEq σ'] {P : σ → RootEnumerationCertificate} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ} (d : σ' ≃ σ)
    (s : RationalBoxApproximation w sc h η P q D R o ε) :
    ∃ s' : RationalBoxApproximation w sc h η (fun a => P (d a)) (fun a => q (d a)) D R o ε,
      ∀ lo U δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η P) s.y lo U δ →
        prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η fun a => P (d a)) s'.y lo U δ := by
  have hcard : Fintype.card σ' = Fintype.card σ := Fintype.card_congr d
  let g : Box (fun a => q (d a)) ≃ Box q := Equiv.piCongrLeft (fun α => ZMod (q α)) d
  have hgd : ∀ X : Box (fun a => q (d a)), (fun a => g X (d a)) = X := fun X =>
    funext fun a => Equiv.piCongrLeft_apply_apply _ _ _ _
  have h_loc_15625 : ∀ (X : Box fun a => q (d a)) (α : σ), (g X α).val = (X (d.symm α)).val := by
    intro X α
    obtain ⟨a, rfl⟩ := d.surjective α
    have h1 : g X (d a) = X a := Equiv.piCongrLeft_apply_apply _ _ _ _
    rw [h1]
    have key : ∀ a' (ha : a' = a), (X a').val = (X a).val := by rintro _ rfl; rfl
    exact (key _ (d.symm_apply_apply a)).symm
  refine ⟨⟨fun a => s.ζ (d a), fun a => s.good (d a), FiniteIndexData.exi_108 g (FiniteIndexData.uniform_fibers_of_equiv g) s.y,
    FiniteIndexData.cartier_image_reindex (FiniteIndexData.uniform_fibers_of_equiv g) s.rat, ?_⟩, ?_⟩
  · intro X hX
    have int_109 : siegel_uniformization_1 fun o => g (X o) := FiniteIndexData.uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv g) X hX
    have h1 := s.mab_100 _ int_109
    have h2 := weighted_product_coordinatewise d (fun α => (s.ζ α).toInv_100) _ int_109
    have h3 : (fun o a => g (X o) (d a)) = X := funext fun o => hgd (X o)
    rw [h3] at h2
    show dist (s.y.Y fun o => g (X o)) ((Inv_100.wei_100 fun a => (s.ζ (d a)).toInv_100).Y X) ≤ _
    rw [← h2, hcard]
    exact h1
  · intro lo U δ hA Q' _ hQ' h_arg_4226 J'
    let J : ∀ α, w.InvariantPairApproximation sc (Q' (d.symm α)) ((P α).concatenate_intervals h η) := fun α =>
      cast (congrArg (fun t => w.InvariantPairApproximation sc (Q' (d.symm α)) ((P t).concatenate_intervals h η)) (d.apply_symm_apply α))
        (J' (d.symm α))
    have blo_104 : ∀ α, (J α).toEquivariantApproximation.toInv_100 = (J' (d.symm α)).toEquivariantApproximation.toInv_100 := fun α =>
      invariant_approximation_cast_eq (d.apply_symm_apply α) _
    have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' (d.symm α) := fun α => by
      have h1 := hQ' (d.symm α)
      simp only [Equiv.apply_symm_apply] at h1
      exact h1
    have hA' := hA (fun α => Q' (d.symm α)) hQ (fun α => h_arg_4226 (d.symm α)) J
    have h1 := action_le_reindex hA' (FiniteIndexData.uniform_fibers_of_equiv g)
    let complex_auxiliary_function_1 : (∀ a, ZMod (Q' a)) ≃ ∀ α, ZMod (Q' (d.symm α)) :=
      (Equiv.piCongrLeft (fun a => ZMod (Q' a)) d.symm).symm
    have h2 := family_le_reindex h1 complex_auxiliary_function_1
    have h_loc_19040 : SquareCornerBounds (FiniteIndexData.exi_108 complex_auxiliary_function_1 (FiniteIndexData.uniform_fibers_of_equiv complex_auxiliary_function_1) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100))
        (Inv_100.wei_100 fun a => (J' a).toEquivariantApproximation.toInv_100) 0 := by
      intro A h_loc_504
      have h4 := weighted_product_coordinatewise d.symm (fun a => (J' a).toEquivariantApproximation.toInv_100) A h_loc_504
      have hpi : (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) = Inv_100.wei_100 fun α => (J' (d.symm α)).toEquivariantApproximation.toInv_100 := by
        congr 1
        funext α
        exact blo_104 α
      show dist ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y fun o => complex_auxiliary_function_1 (A o)) _ ≤ 0
      rw [hpi, h4]
      exact le_of_eq (dist_eq_zero.mpr rfl)
    have h3 := action_bound_of_square_error h2 h_loc_19040
    rw [mul_zero, add_zero, ← hcard] at h3
    convert h3 using 1
    funext A X a
    obtain ⟨α, rfl⟩ := d.symm.surjective a
    show _ = (Equiv.piCongrLeft (fun a => ZMod (Q' a)) d.symm) (combine_residue_families_1 (complex_auxiliary_function_1 A) (g X)) (d.symm α)
    rw [Equiv.piCongrLeft_apply_apply]
    show A (d.symm α) + ((X (d.symm α)).val : ZMod (Q' (d.symm α))) =
      complex_auxiliary_function_1 A α + ((g X α).val : ZMod (Q' (d.symm α)))
    rw [h_loc_15625]
    rfl

theorem indexed_certificate_weight (η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) :
    0 ≤ ∑ α : Λ × Fin (m + 1), RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) * e α.2 * Real.log 2 := by
  apply Finset.sum_nonneg
  intro α _
  refine mul_nonneg (mul_nonneg ?_ (Nat.cast_nonneg _)) (Real.log_nonneg (by norm_num))
  unfold RootEnumerationCertificate.wt
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro k hk
  obtain ⟨matrix_comparison_of_local_data, val_151⟩ := Finset.mem_Ico.mp hk
  rcases le_or_gt η 0 with hη | hη
  · exfalso
    have hw : integer_scale η ≤ 0 := by
      unfold integer_scale
      apply Int.ceil_le.mpr
      push_cast
      exact div_nonpos_iff.mpr (Or.inl ⟨Real.log_nonneg (by norm_num), hη⟩)
    omega
  · apply mul_nonneg (NNReal.coe_nonneg _)
    rw [sub_nonneg]
    apply Real.exp_le_exp.mpr
    have : ((k : ℝ) + 1) * η = k * η + η := by ring
    linarith

theorem exists_residue_family_exponent : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {qs : ℕ} [NeZero qs]
    {D R o ε S S₁ hle_112 ν : ℝ} (e : ℕ → ℕ) (N : ℕ) {E ρ o' ε' : ℝ},
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.e ≤ (sc.T ^ c)⁻¹ → finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (indexed_root_certificate m f α).AffineRelationSystem m k₀ k₁) → 0 < h →
    zc ≤ Real.log qs → Real.log qs ≤ z → 1 ≤ z → zc ≤ lo →
    (∀ s ≤ m, zc ≤ e s * Real.log 2) → (∀ s ≤ m, (2 : ℝ) ^ e s * sc.T ^ 4 ≤ qs) →
    FiniteIndexData.SeparatedScaleBounds S S₁ hle_112 → 1 ≤ N →
    (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ S₁ → (N : ℝ) ≤ S₁ →
    R ≤ S₁ / 2 → R ^ 2 ≤ N → 10 * Real.sqrt N * (ν + o + 1) * Real.log S₁ ≤ S₁ / 2 →
    N * D + S₁ ^ 5 * Real.log S ≤ S / 10 ^ 10 → 1 ≤ ν + o →
    Real.log qs + 40 * Real.log sc.T ≤ U → lo + (c + 60) * Real.log sc.T ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    N * D + 3 * S₁ ^ 6 * Real.log S ≤ h * (N * Fintype.card (Λ × Fin (m + 1))) * E →
    10 * Real.sqrt N * (ν + o + 1) * Real.log S₁ +
        100 * Real.sqrt (N * Fintype.card (Λ × Fin (m + 1)) * z) * Real.log S₁ ≤
      ρ * Real.sqrt (N * Fintype.card (Λ × Fin (m + 1))) →
    Real.sqrt N * o + 1 / S₁ + 5 * hle_112 ≤ o' → ε + 2 * o₁ sc ≤ ε' →
    ∀ s : RationalBoxApproximation w sc h η (indexed_root_certificate m f) (fun _ => qs) D R o ε, specialized_height_data s.y ≤ ν →
      ∃ S' : ultrascale_encoding w sc h η m (Λ := Fin N × Λ) (fun α => f α.2) e E ρ o' ε',
        ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (indexed_count_weight h η m f) s.y lo U δ →
          prime_power_residue_family_condition.siegel_scale_bounds sc (indexed_count_weight h η m (Λ := Fin N × Λ) fun α => f α.2) S'.y lo (U - 20 * Real.log sc.T)
            (δ + 2 * o₁ sc) := by
  obtain ⟨c₁, hc₁⟩ := exists_uniform_modular_bound
  obtain ⟨c₂, hc₂⟩ := exists_ultrascale_exponent
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Λ _ _ _ f qs _ D R o ε S S₁ hle_112 ν e N E ρ o' ε' h_loc_22471 he hSup h_loc_852 hh bounded_integral_weighted_coeff
    hqz coordinate_height_bound_one h_loc_6987 h_le_5623 h_loc_5649 h_loc_2028 hN1 h_loc_6340 h_mem_621 h_le_7064 hRS h_mem_710 hR1 h_mem_2232 h_loc_14326 h_mem_2319 h_le_2395 hUT hDE hρ ho' hε' s h_le_951
  have hT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) h_loc_22471.1
  have adj_101 : 0 < sc.T := by linarith
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg hT
  have ho₁ : 0 ≤ o₁ sc := by
    unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_nonneg adj_101.le _
  have h_loc_12881 : (1 : ℝ) ≤ S₁ := by linarith [h_loc_2028.power_lower_bound]
  have h_le_6265 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [h_loc_2028.bound_refl])
  have hS0 : 0 ≤ S := by linarith [h_loc_2028.bound_refl]
  have polynomial_field_data : 0 ≤ S₁ ^ 5 * Real.log S := by positivity
  have h_loc_15806 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have first_period_eq : (0 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Nat.cast_nonneg _
  have h_le_3456 : sc.e ≤ (sc.T ^ c₁)⁻¹ :=
    he.trans (inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ hT (le_max_left _ _)))
  have h_loc_4803 : sc.e ≤ (sc.T ^ c₂)⁻¹ :=
    he.trans (inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ hT (le_max_right _ _)))
  have h_loc_5860 : 0 ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z := mul_nonneg first_period_eq (by linarith)
  have hcz : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) * z := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h_loc_15806) h_loc_5860]
  have h_loc_9999 : (N : ℝ) * D ≤ S / 10 ^ 10 := by linarith
  have hD : D ≤ S / 10 ^ 10 := by
    rcases le_or_gt 0 D with hD0 | hD0
    · nlinarith [mul_le_mul_of_nonneg_right h_loc_15806 hD0]
    · have : 0 ≤ S / 10 ^ 10 := by positivity
      linarith
  have h_loc_14919 : (c₁ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  have h_loc_6327 : (c₂ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
  have h_le_8318 : lo + (c₁ + 30) * Real.log sc.T ≤ U := by
    have := mul_le_mul_of_nonneg_right (show (c₁ : ℝ) + 30 ≤ (max c₁ c₂ : ℕ) + 60 by linarith) h_loc_3903
    linarith
  have h_le_2723 : lo + (c₂ + 30) * Real.log sc.T ≤ U := by
    have := mul_le_mul_of_nonneg_right (show (c₂ : ℝ) + 30 ≤ (max c₁ c₂ : ℕ) + 60 by linarith) h_loc_3903
    linarith
  have h_loc_19212 : Real.log qs + 30 * Real.log sc.T ≤ U := by linarith
  obtain ⟨s1, h_arg_9865, -⟩ := hc₁ (P := indexed_root_certificate m f) (q := fun _ => qs) N h_loc_22471 h_le_3456 hSup h_loc_852 (fun _ => bounded_integral_weighted_coeff)
    (fun _ => hqz) coordinate_height_bound_one (hcz.trans h_loc_6340) h_loc_2028 hRS (hcz.trans h_mem_621) hD (fun _ => h_loc_19212) h_le_8318 h_loc_6987 hUT hN1 h_le_7064 h_loc_9999
    h_mem_710 h_loc_14326 Fintype.card_pos s h_le_951
  have h_le_1152 : (Fintype.card (Fin N × (Λ × Fin (m + 1))) : ℝ) = (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h_loc_15091 : ∀ p : Fin N × (Λ × Fin (m + 1)), (indexed_exponent m e p.2 : ℝ) * sc.T ^ 4 ≤ ((fun _ => qs) p : ℕ) :=
    fun p => by
      simp only [indexed_exponent]
      push_cast
      exact h_loc_5649 _ (Nat.lt_succ_iff.mp p.2.2.isLt)
  have h_loc_14169 : ∀ p : Fin N × (Λ × Fin (m + 1)), zc ≤ Real.log (indexed_exponent m e p.2) := fun p => by
    simp only [indexed_exponent]
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    exact h_le_5623 _ (Nat.lt_succ_iff.mp p.2.2.isLt)
  have hpos : 0 < Fintype.card (Fin N × (Λ × Fin (m + 1))) :=
    Fintype.card_pos_iff.mpr ⟨(⟨0, hN1⟩, Classical.arbitrary Λ, 0)⟩
  obtain ⟨s2, -, h_mem_1777⟩ := hc₂ (q' := fun p : Fin N × (Λ × Fin (m + 1)) => indexed_exponent m e p.2) h_loc_22471 h_loc_4803 hSup
    (fun p => h_loc_852 p.2) (fun _ => bounded_integral_weighted_coeff) (fun _ => hqz) coordinate_height_bound_one (by rw [h_le_1152]; exact h_loc_6340) h_loc_2028 hR1
    (by rw [h_le_1152]; exact h_mem_621) h_mem_2232 (fun _ => h_loc_19212) h_le_2723 h_loc_6987 hUT h_loc_15091 h_loc_14169 hpos s1
  obtain ⟨mul_vec_eq_zero_of_det_ne_zero, h_arg_5011⟩ := rational_box_reindex (Equiv.prodAssoc (Fin N) Λ (Fin (m + 1))) s2
  have h_loc_16641 : (Fintype.card ((Fin N × Λ) × Fin (m + 1)) : ℝ) = (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h_le_210 : S₁ ^ 5 * Real.log S ≤ S₁ ^ 6 * Real.log S :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_loc_12881 (by norm_num)) h_le_6265
  have hsum := indexed_certificate_weight η m (fun α : Fin N × Λ => f α.2) e
  obtain ⟨determinant_product_equations_of_pos, h_le_1065⟩ := RationalBoxApproximation.mono (D' := weighted_count_estimate h η m (fun α : Fin N × Λ => f α.2) e E)
    (R' := ρ * Real.sqrt (Fintype.card ((Fin N × Λ) × Fin (m + 1)))) (o' := o') (ε' := ε')
    (by
      unfold weighted_count_estimate
      rw [h_loc_16641]
      have := mul_nonneg hh.le hsum
      linarith)
    (by
      rw [h_loc_16641, h_le_1152]
      exact hρ)
    ho' (by linarith) (show RationalBoxApproximation w sc h η (indexed_root_certificate m fun α : Fin N × Λ => f α.2) (indexed_exponent m e) _ _ _ _ from mul_vec_eq_zero_of_det_ne_zero)
  refine ⟨determinant_product_equations_of_pos, fun δ hA => ?_⟩
  have h1 : prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η fun p : Fin N × (Λ × Fin (m + 1)) => indexed_root_certificate m f p.2) s1.y lo U δ := by
    rw [h_arg_9865]
    exact siegel_scale_bounds_prod hN1 hA
  have h3 := h_arg_5011 lo (U - 10 * Real.log sc.T) (δ + o₁ sc) (h_mem_1777 δ h1)
  have h4 : prime_power_residue_family_condition.siegel_scale_bounds sc (indexed_count_weight h η m fun α : Fin N × Λ => f α.2) mul_vec_eq_zero_of_det_ne_zero.y lo (U - 10 * Real.log sc.T)
      (δ + o₁ sc) := h3
  rw [h_le_1065]
  exact residue_condition_mono (by linarith) (by linarith) h4

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate
