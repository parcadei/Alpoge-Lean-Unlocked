module

public import P.PadicCoefficientPrecompEquiv_M65327
public import P.SeparatedScaleBounds_M23067
public import P.SeparatedScaleHeightBound_M19922
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.SiegelUniformizationFstOfProd_M67785
public import P.FinsetSumCharacterCongr_M94857
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.PrimePowerLiftConditionReindex_M74183
public import P.ExistsColumnChoiceForDetProduct_M70893

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

private theorem weighted_product_uniformity {w : com_125.FlatUltrafilterModel} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {Γ : ι × κ → Type} [∀ p, Fintype (Γ p)] (F : ∀ p, Inv_100 w (Γ p))
    (X : characteristic_locus → ∀ p, Γ p) (hX : siegel_uniformization_1 X) :
    (Inv_100.wei_100 F).Y X = (Inv_100.wei_100 fun i => Inv_100.wei_100 fun a => F (i, a)).Y (fun o i a => X o (i, a)) := by
  obtain ⟨hU, hI⟩ := (joint_iff_marginals_and_independence (E := fun p ω => X ω p)).mp hX
  have hx : ∀ p, mem_polar_cone_1 ((F p).Y fun ω => X ω p) ∧ bou_100 (fun ω => X ω p) ((F p).Y fun ω => X ω p) :=
    fun p => ⟨mem_polar_cone_of_eq_zero w.A.prod ((F p).mean _ (hU p)), (F p).fix _ (hU p)⟩
  obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar hI hx
  exact hK.sum_character_prod_type hmem

private theorem combine_residue_coordinates_bijective {ι : Type} {Q q : ι → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => combine_residue_families_1 a d := by
  constructor
  · intro a b hab
    funext α
    have := congrFun hab α
    simpa [combine_residue_families_1] using this
  · intro b
    refine ⟨fun α => b α - ((d α).val : ZMod (Q α)), ?_⟩
    funext α
    simp [combine_residue_families_1]

private theorem sqrt_sum_constant_sq_le {N M : ℕ} {a b : ℝ} (ha : 0 ≤ a * Real.sqrt M) (hb : 0 ≤ b) :
    Real.sqrt (∑ _i : Fin N, (a * Real.sqrt M) ^ 2) ≤ (a + b) * Real.sqrt ((N * M : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq ha, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  have h1 := Real.sqrt_nonneg (N : ℝ)
  have h2 := Real.sqrt_nonneg (M : ℝ)
  nlinarith [mul_nonneg (mul_nonneg hb h1) h2]

theorem exists_uniform_modular_bound : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → RootEnumerationCertificate} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ hle_112 : ℝ}
    (N : ℕ) {ν : ℝ},
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.e ≤ (sc.T ^ c)⁻¹ → finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AffineRelationSystem m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FiniteIndexData.SeparatedScaleBounds S S₁ hle_112 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ N → (N : ℝ) ≤ S₁ → N * D ≤ S / 10 ^ 10 → R ^ 2 ≤ N → 1 ≤ ν + o → 1 ≤ Fintype.card σ →
    ∀ s : RationalBoxApproximation w sc h η P q D R o ε,
      specialized_height_data s.y ≤ ν →
      ∃ s' : RationalBoxApproximation w sc h η (fun p : Fin N × σ => P p.2) (fun p : Fin N × σ => q p.2)
          (N * D + S₁ ^ 5 * Real.log S) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁)
          (Real.sqrt N * o + 1 / S₁) (ε + o₁ sc),
        s'.y = reindex_siegel_family N s.y ∧ ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η P) s.y lo U δ →
          prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η fun p : Fin N × σ => P p.2) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ hle_112 N ν hT hce hSup hP bounded_integral_weighted_coeff hz coordinate_height_bound_one h_loc_5860 hr hRS
    h_arg_281 h_mem_2232 h_mem_2319 hlo h_arg_6417 hUT hN1 h_le_7064 h_loc_9999 h_mem_710 h_arg_3136 h_arg_1817 s hν
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.power_lower_bound
  have hS : (100 : ℝ) ≤ S := hr.bound_refl
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have ho₁ : 0 ≤ o₁ sc := Real.rpow_nonneg (by linarith) _
  have h_loc_22492 := separated_scale_height_bound hr (by linarith) h_le_7064 (by linarith) s.rat hν h_mem_710 h_arg_3136
  refine ⟨⟨fun p => s.ζ p.2, fun p => s.good p.2, reindex_siegel_family N s.y, cartier_image_reindex (box_slices_padic_condition N) h_loc_22492, ?_⟩,
    rfl, ?_⟩
  · intro X hX
    have h_loc_2855 := (SquareCornerBounds.wei_100 fun _ : Fin N => s.mab_100).exi_108 (box_slices_padic_condition N (q := q)) X hX
    have hε : 0 ≤ ε * Real.sqrt (Fintype.card σ) := by
      obtain ⟨E, -, -, hE, -⟩ := finsupp_dual_coordinate_relation (Box q) ∅
      exact le_trans dist_nonneg (s.mab_100 E hE)
    rw [weighted_product_uniformity (fun p : Fin N × σ => (s.ζ p.2).toInv_100) X hX]
    refine le_trans h_loc_2855 ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    exact sqrt_sum_constant_sq_le hε ho₁
  · intro δ hA Q _ hQq hQb J
    have h_mem_832 : ∀ i : Fin N, Le combine_residue_families_1 (Inv_100.wei_100 fun α => (J (i, α)).toEquivariantApproximation.toInv_100) s.y
        (δ * Real.sqrt (Fintype.card σ)) := fun i =>
      hA (fun α => Q (i, α)) (fun α => hQq (i, α))
        (fun α => ⟨(hQb (i, α)).1, (hQb (i, α)).2.trans (by linarith)⟩) (fun α => J (i, α))
    have hδ : 0 ≤ δ * Real.sqrt (Fintype.card σ) := by
      obtain ⟨E, -, -, hE, -⟩ := finsupp_dual_coordinate_relation ((∀ α, ZMod (Q ((⟨0, by omega⟩ : Fin N), α))) × Box q) ∅
      exact le_trans dist_nonneg ((h_mem_832 ⟨0, by omega⟩).2 (fun o => (E o).1) (fun o => (E o).2) hE)
    have h_loc_2855 := weighted_product_estimate_1 (act := fun i => @combine_residue_families_1 σ (fun α => Q (i, α)) q)
      (F := fun i => Inv_100.wei_100 fun α => (J (i, α)).toEquivariantApproximation.toInv_100) (G := fun _ => s.y)
      (δ := fun _ => δ * Real.sqrt (Fintype.card σ)) h_mem_832
    refine ⟨fun d => combine_residue_coordinates_bijective d, fun A X h_le_5470 => ?_⟩
    have hA' : siegel_uniformization_1 A := siegel_uniformization_fst_of_prod_1 (E := A) (E' := X) h_le_5470
    let sh : (∀ p : Fin N × σ, ZMod (Q p)) × (∀ p : Fin N × σ, ZMod (q p.2)) ≃
        (∀ p : Fin N × σ, ZMod (Q p)) × (∀ p : Fin N × σ, ZMod (q p.2)) :=
      { toFun := fun c => (combine_residue_families_1 c.1 c.2, c.2)
        invFun := fun c => (fun p => c.1 p - ((c.2 p).val : ZMod (Q p)), c.2)
        left_inv := fun c => by ext p <;> simp [combine_residue_families_1]
        right_inv := fun c => by ext p <;> simp [combine_residue_families_1] }
    have hB : siegel_uniformization_1 fun o => combine_residue_families_1 (A o) (X o) :=
      siegel_uniformization_fst_of_prod_1 (E := fun o => combine_residue_families_1 (A o) (X o)) (E' := X) (siegel_uniformization_comp_equiv h_le_5470 sh)
    let eventually_one_le_weighted_norm_sq : (∀ p : Fin N × σ, ZMod (Q p)) × (∀ p : Fin N × σ, ZMod (q p.2)) ≃
        (∀ i : Fin N, ∀ α, ZMod (Q (i, α))) × (Fin N → Box q) :=
      { toFun := fun c => (fun i α => c.1 (i, α), box_slices N c.2)
        invFun := fun c => (fun p => c.1 p.1 p.2, fun p => c.2 p.1 p.2)
        left_inv := fun c => rfl
        right_inv := fun c => rfl }
    have h_loc_16997 := siegel_uniformization_comp_equiv h_le_5470 eventually_one_le_weighted_norm_sq
    have hn := h_loc_2855.2 (fun o i α => A o (i, α)) (fun o => box_slices N (X o)) h_loc_16997
    rw [weighted_product_uniformity (fun p : Fin N × σ => (J p).toEquivariantApproximation.toInv_100) A hA',
      weighted_product_uniformity (fun p : Fin N × σ => (J p).toEquivariantApproximation.toInv_100) _ hB]
    refine le_trans hn ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    exact sqrt_sum_constant_sq_le hδ ho₁

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
