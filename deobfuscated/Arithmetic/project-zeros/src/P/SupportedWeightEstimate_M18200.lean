module

public import P.PairedCoordinateIndices_M32793
public import P.ExistsInjectiveResidueLift_M29092

@[expose] public section

noncomputable section

open MeasureTheory

namespace ExtendedRiemannHypothesis_1.ArithmeticDistributions

open ArithmeticExponential

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem supported_weight_estimate (E : BlowupSequenceOpenCover L) {a₀ : ℝ} (ha : 0 < a₀) {g : (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    {c : BlowupSequenceOpenCover.PolynomialListBounds L} {s : (L ≃ₐ[ℚ] L) → Finset ℝ}
    (hg0 : ∀ σ u, 0 ≤ g σ u) (hgn : ∀ σ u, g σ u ≤ n)
    (hsupp : ∀ σ u, g σ u ≠ 0 →
      E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.measure_scale_2 (E.preserves_product_and_polynomial - E.m₁))
    (hs : ∀ σ, (s σ).card ≤ J)
    (h_exists_118 : ∀ σ u u', (∀ v ∈ s σ, v < min u u' ∨ max u u' < v) → g σ u = g σ u')
    (hlo_168 : ∀ σ j, j < E.preserves_product_and_polynomial →
      (∀ v ∈ s σ, v < Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)) ∨ Real.log (a₀ / E.measure_scale_2 j) < v) →
      ∀ μ ∈ E.real_slice j, g σ (Real.log (a₀ / μ)) = c σ j)
    {k : ℕ} (hk : 1 ≤ k) (τ : L ≃ₐ[ℚ] L) :
    ∫ μ in Set.Ioi 0, g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.DifferentialGeneratingSystem ^ k * τ) (Real.log (a₀ / μ)) ≤
      ∑ j ∈ (Finset.range E.preserves_product_and_polynomial).filter (fun j => j + k * E.m₁ < E.preserves_product_and_polynomial),
          E.arithmetic_measure_constant * E.measure_scale_2 j * (c (E.DifferentialGeneratingSystem ^ k * τ) j : ℝ) * c τ (j + k * E.m₁) +
        4 * (n : ℝ) ^ 2 * (E.measure_scale_2 (E.preserves_product_and_polynomial - E.m₁) / (E.P : ℝ) ^ k) *
          ((J + 1) * E.arithmetic_measure_constant + 1 / ((E.N₁ : ℝ) - 1)) := by
  classical
  set F : L ≃ₐ[ℚ] L := E.DifferentialGeneratingSystem ^ k * τ with hF
  have hβ : 0 < E.g.β := E.g.beta_condition
  have hη : 0 < E.g.η := E.g.inv_sq_pos
  have hN2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.two_le_threshold
  have hN1 : 0 < (E.N₁ : ℝ) - 1 := by linarith
  have h_loc_11658 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.five_le_of_matrix_bound
  have h_loc_6280 : 0 < (E.P : ℝ) ^ k := pow_pos (by linarith) k
  have hlen : E.g.η ≤ E.arithmetic_measure_constant := by unfold BlowupSequenceOpenCover.arithmetic_measure_constant; nlinarith
  have h_loc_9304 : E.arithmetic_measure_constant ≤ E.N₁ * E.g.η := by unfold BlowupSequenceOpenCover.arithmetic_measure_constant; nlinarith
  have h_loc_842 : E.arithmetic_measure_constant ≤ 1 := by have := E.mul_eta_le; linarith
  have hlen0 : 0 < E.arithmetic_measure_constant := lt_of_lt_of_le hη hlen
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hei_109 := measure_scale_pos_1 E
  set f : ℝ → ℝ := fun μ => g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g F (Real.log (a₀ / μ)) with h_arg_5757
  have pairing_neg_left : ∀ μ, f μ ≤ (n : ℝ) ^ 2 := fun μ => by
    rw [sq]; exact mul_le_mul (hgn _ _) (hgn _ _) (hg0 _ _) form_nonneg_of_mem
  have hshift : ∀ μ, 0 < μ →
      Real.log (a₀ / μ) - k * Real.log E.P = Real.log (a₀ / ((E.P : ℝ) ^ k * μ)) := by
    intro μ hμ
    rw [Real.log_div ha.ne' hμ.ne', Real.log_div ha.ne' (mul_pos h_loc_6280 hμ).ne', Real.log_mul h_loc_6280.ne' hμ.ne',
      Real.log_pow]
    ring
  have hinv : ∀ x, 0 < x → a₀ * Real.exp (-Real.log (a₀ / x)) = x := by
    intro x hx
    rw [Real.exp_neg, Real.exp_log (div_pos ha hx)]
    field_simp
  have h_lt_525 : ∀ μ, 0 < μ → f μ ≠ 0 → E.g.β < μ ∧ (E.P : ℝ) ^ k * μ ≤ E.measure_scale_2 (E.preserves_product_and_polynomial - E.m₁) := by
    intro μ hμ eva_108
    have h1 : g τ (Real.log (a₀ / μ) - k * Real.log E.P) ≠ 0 := fun h => eva_108 (by simp only [h_arg_5757, h, zero_mul])
    have h2 : g F (Real.log (a₀ / μ)) ≠ 0 := fun h => eva_108 (by simp only [h_arg_5757, h, mul_zero])
    have s1 := (hsupp τ _ h1).2
    have s2 := (hsupp F _ h2).1
    rw [hshift μ hμ, hinv _ (by positivity)] at s1
    rw [hinv _ hμ] at s2
    exact ⟨s2, s1⟩
  have h_le_6016 : 0 ≤ 4 * (n : ℝ) ^ 2 * (E.measure_scale_2 (E.preserves_product_and_polynomial - E.m₁) / (E.P : ℝ) ^ k) *
      ((J + 1) * E.arithmetic_measure_constant + 1 / ((E.N₁ : ℝ) - 1)) :=
    mul_nonneg (mul_nonneg (by positivity) (div_nonneg (hei_109 _).le h_loc_6280.le))
      (add_nonneg (mul_nonneg (by positivity) hlen0.le) (one_div_nonneg.2 hN1.le))
  have h_le_4515 : 0 ≤ ∑ j ∈ (Finset.range E.preserves_product_and_polynomial).filter (fun j => j + k * E.m₁ < E.preserves_product_and_polynomial),
      E.arithmetic_measure_constant * E.measure_scale_2 j * (c F j : ℝ) * c τ (j + k * E.m₁) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg hlen0.le (hei_109 j).le) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have global_bound_of_local_estimates_1 : (k + 1) * E.m₁ = k * E.m₁ + E.m₁ := by ring
  have h_loc_15605 := E.first_index_le
  by_cases hM : (k + 1) * E.m₁ ≤ E.preserves_product_and_polynomial
  swap
  · have hz : ∀ μ ∈ Set.Ioi (0 : ℝ), f μ = 0 := by
      intro μ hμ
      by_contra eva_108
      obtain ⟨h1, h2⟩ := h_lt_525 μ hμ eva_108
      have hlt : E.preserves_product_and_polynomial - E.m₁ < 0 + k * E.m₁ := by
        rw [global_bound_of_local_estimates_1] at hM; rw [zero_add]
        generalize k * E.m₁ = t at hM ⊢
        omega
      have h3 := measure_scale_strict_mono E hlt
      rw [measure_scale_add_period_1, measure_scale_zero] at h3
      have := mul_lt_mul_of_pos_left h1 h_loc_6280
      linarith
    rw [setIntegral_eq_zero_of_forall_eq_zero hz]
    linarith

  set M := E.preserves_product_and_polynomial - (k + 1) * E.m₁ with h_arg_5284
  have hMk : M + k * E.m₁ = E.preserves_product_and_polynomial - E.m₁ := by
    have h := hM
    rw [global_bound_of_local_estimates_1] at h
    rw [h_arg_5284, global_bound_of_local_estimates_1]
    generalize k * E.m₁ = t at h ⊢
    omega
  have h_loc_7959 : M ≤ E.preserves_product_and_polynomial := Nat.sub_le _ _
  set X := E.measure_scale_2 M with hX
  have h_loc_24386 : 0 < X := hei_109 M
  have h_le_8345 : (E.P : ℝ) ^ k * X = E.measure_scale_2 (E.preserves_product_and_polynomial - E.m₁) := by rw [← hMk, measure_scale_add_period_1]
  have h_loc_13280 : E.measure_scale_2 (E.preserves_product_and_polynomial - E.m₁) / (E.P : ℝ) ^ k = X := by rw [← h_le_8345]; field_simp
  rw [h_loc_13280]
  set h_loc_18291 : (L ≃ₐ[ℚ] L) → ℕ → Prop := fun σ i => ∀ v ∈ s σ,
    v < Real.log (a₀ / (E.measure_scale_2 i * Real.exp E.arithmetic_measure_constant)) ∨ Real.log (a₀ / E.measure_scale_2 i) < v with h_arg_13966
  set G := (Finset.range M).filter (fun j => h_loc_18291 F j ∧ h_loc_18291 τ (j + k * E.m₁)) with hG
  set has_normalized_inverse_data := (Finset.range M).filter (fun j => ¬(h_loc_18291 F j ∧ h_loc_18291 τ (j + k * E.m₁))) with h_le_2249
  have h_loc_17870 : ∀ j, j < M → j < E.preserves_product_and_polynomial ∧ j + k * E.m₁ < E.preserves_product_and_polynomial := by
    intro j hj
    have := Nat.sub_le E.preserves_product_and_polynomial E.m₁
    have h2 := hMk
    generalize k * E.m₁ = t at h2 ⊢
    constructor <;> omega
  have h_loc_23716 : 1 < Real.exp E.arithmetic_measure_constant := by linarith [Real.add_one_le_exp E.arithmetic_measure_constant]
  have h_loc_19985 : (has_normalized_inverse_data.card : ℝ) ≤ 2 * J := by
    have hc : has_normalized_inverse_data.card ≤ J + J :=
      (exists_injective_residue_lift E ha (s F) (s τ) (k * E.m₁) M).trans (add_le_add (hs F) (hs τ))
    have : (has_normalized_inverse_data.card : ℝ) ≤ ((J + J : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at this; linarith
  have combine_polynomial_atlases : ∀ j ∈ G, (c F j : ℝ) ≤ n ∧ (c τ (j + k * E.m₁) : ℝ) ≤ n := by
    intro j hj
    obtain ⟨h_loc_12511, constantH_1, h_mem_1895⟩ := Finset.mem_filter.1 hj
    obtain ⟨hj1, hj2⟩ := h_loc_17870 j (Finset.mem_range.1 h_loc_12511)
    have hmem : ∀ i, E.measure_scale_2 i * Real.exp E.arithmetic_measure_constant ∈ E.real_slice i := fun i => by
      rw [real_slice_eq_ioc]
      exact ⟨by have := mul_lt_mul_of_pos_left h_loc_23716 (hei_109 i); linarith, le_rfl⟩
    exact ⟨by rw [← hlo_168 F j hj1 constantH_1 _ (hmem j)]; exact hgn _ _,
      by rw [← hlo_168 τ _ hj2 h_mem_1895 _ (hmem _)]; exact hgn _ _⟩

  have hind : ∀ a b C : ℝ, Integrable ((Set.Ioc a b).indicator (fun _ : ℝ => C)) := fun a b C =>
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have h_loc_6454 : ∀ a b C : ℝ, a ≤ b → ∫ x, (Set.Ioc a b).indicator (fun _ : ℝ => C) x = (b - a) * C :=
    fun a b C hab => by
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le hab, smul_eq_mul]
  have hpe : ∀ j, E.measure_scale_2 j ≤ E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant := fun j => by
    have := mul_le_mul_of_nonneg_left h_loc_23716.le (hei_109 j).le
    linarith
  have has_independent_restrictions : ∀ j, E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant ≤ E.measure_scale_2 (j + 1) := fun j => by
    rw [measure_scale_succ]
    have h3 : 1 ≤ Real.exp E.g.η := by linarith [Real.add_one_le_exp E.g.η]
    have := mul_le_mul_of_nonneg_left h3 (mul_pos (hei_109 j) (Real.exp_pos E.arithmetic_measure_constant)).le
    linarith
  set S1 : ℝ → ℝ := fun μ => ∑ j ∈ G, (Set.Ioc (E.measure_scale_2 j) (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)).indicator
    (fun _ => (c F j : ℝ) * c τ (j + k * E.m₁)) μ with hS1
  set paired_coordinate_locus_1 : ℝ → ℝ := fun μ => ∑ j ∈ has_normalized_inverse_data, (Set.Ioc (E.measure_scale_2 j) (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)).indicator
    (fun _ => (n : ℝ) ^ 2) μ with hS2
  set TypeARootRelations : ℝ → ℝ := fun μ => ∑ j ∈ Finset.range M,
    (Set.Ioc (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant) (E.measure_scale_2 (j + 1))).indicator (fun _ => (n : ℝ) ^ 2) μ with root_relations
  have h_le_5725 : ∀ μ, 0 ≤ S1 μ := fun μ => Finset.sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have h_loc_6700 : ∀ μ, 0 ≤ paired_coordinate_locus_1 μ := fun μ => Finset.sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have h_loc_23704 : ∀ μ, 0 ≤ TypeARootRelations μ := fun μ => Finset.sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have h_integrable_3 : Integrable S1 := integrable_finset_sum _ fun j _ => hind _ _ _
  have h_integrable_92 : Integrable paired_coordinate_locus_1 := integrable_finset_sum _ fun j _ => hind _ _ _
  have h_integrable_80 : Integrable TypeARootRelations := integrable_finset_sum _ fun j _ => hind _ _ _
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ μ, 0 < μ → f μ ≤ S1 μ + paired_coordinate_locus_1 μ + TypeARootRelations μ := by
    intro μ hμ
    by_cases eva_108 : f μ = 0
    · rw [eva_108]; linarith [h_le_5725 μ, h_loc_6700 μ, h_loc_23704 μ]
    obtain ⟨h_lt_641, h_arg_7555⟩ := h_lt_525 μ hμ eva_108
    have h_ne_zero_1117 : μ ≤ X := by
      rw [← h_le_8345] at h_arg_7555
      exact le_of_mul_le_mul_left h_arg_7555 h_loc_6280
    have first_period_eq : M ≠ 0 := by
      intro h0
      have : X = E.g.β := by rw [hX, h0, measure_scale_zero]
      linarith
    have hex : ∃ i, μ ≤ E.measure_scale_2 (i + 1) :=
      ⟨M - 1, by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero first_period_eq)]; exact h_ne_zero_1117⟩
    have hj1 : μ ≤ E.measure_scale_2 (Nat.find hex + 1) := Nat.find_spec hex
    have hj0 : E.measure_scale_2 (Nat.find hex) < μ := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
      · rw [h0, measure_scale_zero]; exact h_lt_641
      · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        rw [Nat.sub_add_cancel hpos] at this
        exact lt_of_not_ge this
    have h_loc_12511 : Nat.find hex < M := by
      have := Nat.find_min' hex (show μ ≤ E.measure_scale_2 (M - 1 + 1) by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero first_period_eq)]; exact h_ne_zero_1117)
      omega
    set j := Nat.find hex with h_loc_22285
    have h_mem_756 : j ∈ Finset.range M := Finset.mem_range.2 h_loc_12511
    by_cases combine_arithmetic_bounds : μ ≤ E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant
    · have hI : μ ∈ Set.Ioc (E.measure_scale_2 j) (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant) := ⟨hj0, combine_arithmetic_bounds⟩
      by_cases hgd : h_loc_18291 F j ∧ h_loc_18291 τ (j + k * E.m₁)
      · have h_loc_11162 : j ∈ G := Finset.mem_filter.2 ⟨h_mem_756, hgd⟩
        obtain ⟨h_arg_4956, h_arg_6356⟩ := h_loc_17870 j h_loc_12511
        have e1 : g F (Real.log (a₀ / μ)) = c F j :=
          hlo_168 F j h_arg_4956 hgd.1 μ (by rw [real_slice_eq_ioc]; exact hI)
        have hI' : (E.P : ℝ) ^ k * μ ∈ E.real_slice (j + k * E.m₁) := by
          rw [real_slice_eq_ioc, measure_scale_add_period_1]
          exact ⟨mul_lt_mul_of_pos_left hj0 h_loc_6280, by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left combine_arithmetic_bounds h_loc_6280.le⟩
        have e2 : g τ (Real.log (a₀ / μ) - k * Real.log E.P) = c τ (j + k * E.m₁) := by
          rw [hshift μ hμ]; exact hlo_168 τ _ h_arg_6356 hgd.2 _ hI'
        have hfμ : f μ = (c F j : ℝ) * c τ (j + k * E.m₁) := by
          simp only [h_arg_5757, e1, e2]; ring
        have hle : f μ ≤ S1 μ := by
          rw [hfμ, hS1]
          calc (c F j : ℝ) * c τ (j + k * E.m₁)
              = (Set.Ioc (E.measure_scale_2 j) (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)).indicator
                  (fun _ => (c F j : ℝ) * c τ (j + k * E.m₁)) μ := by rw [Set.indicator_of_mem hI]
            _ ≤ _ := Finset.single_le_sum (f := fun i => (Set.Ioc (E.measure_scale_2 i)
                  (E.measure_scale_2 i * Real.exp E.arithmetic_measure_constant)).indicator (fun _ => (c F i : ℝ) * c τ (i + k * E.m₁)) μ)
                (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _) h_loc_11162
        linarith [h_loc_6700 μ, h_loc_23704 μ]
      · have h_le_4432 : j ∈ has_normalized_inverse_data := Finset.mem_filter.2 ⟨h_mem_756, hgd⟩
        have hle : (n : ℝ) ^ 2 ≤ paired_coordinate_locus_1 μ := by
          rw [hS2]
          calc (n : ℝ) ^ 2 = (Set.Ioc (E.measure_scale_2 j) (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)).indicator
                  (fun _ => (n : ℝ) ^ 2) μ := by rw [Set.indicator_of_mem hI]
            _ ≤ _ := Finset.single_le_sum (f := fun i => (Set.Ioc (E.measure_scale_2 i)
                  (E.measure_scale_2 i * Real.exp E.arithmetic_measure_constant)).indicator (fun _ => (n : ℝ) ^ 2) μ)
                (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _) h_le_4432
        linarith [pairing_neg_left μ, h_le_5725 μ, h_loc_23704 μ]
    · have hlo_121 : μ ∈ Set.Ioc (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant) (E.measure_scale_2 (j + 1)) := ⟨lt_of_not_ge combine_arithmetic_bounds, hj1⟩
      have hle : (n : ℝ) ^ 2 ≤ TypeARootRelations μ := by
        rw [root_relations]
        calc (n : ℝ) ^ 2 = (Set.Ioc (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant) (E.measure_scale_2 (j + 1))).indicator
                (fun _ => (n : ℝ) ^ 2) μ := by rw [Set.indicator_of_mem hlo_121]
          _ ≤ _ := Finset.single_le_sum (f := fun i => (Set.Ioc (E.measure_scale_2 i * Real.exp E.arithmetic_measure_constant)
                (E.measure_scale_2 (i + 1))).indicator (fun _ => (n : ℝ) ^ 2) μ)
              (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _) h_mem_756
      linarith [pairing_neg_left μ, h_le_5725 μ, h_loc_6700 μ]

  have eq_zero_of_rat_mul_integral : ∀ μ, 0 ≤ f μ := fun μ => mul_nonneg (hg0 _ _) (hg0 _ _)
  have h_le_6181 : Integrable (fun μ => S1 μ + paired_coordinate_locus_1 μ + TypeARootRelations μ) := (h_integrable_3.add h_integrable_92).add h_integrable_80
  have rational_function_derivation_identity : ∫ μ in Set.Ioi 0, f μ ≤ ∫ μ in Set.Ioi 0, (S1 μ + paired_coordinate_locus_1 μ + TypeARootRelations μ) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => eq_zero_of_rat_mul_integral μ) h_le_6181.integrableOn
      (ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => exists_ad_nilpotent_eigenvector_of_row_pairings μ hμ)
  have rat_func_derivation_identity : ∫ μ in Set.Ioi 0, (S1 μ + paired_coordinate_locus_1 μ + TypeARootRelations μ) ≤ ∫ μ, (S1 μ + paired_coordinate_locus_1 μ + TypeARootRelations μ) :=
    setIntegral_le_integral h_le_6181
      (Filter.Eventually.of_forall fun μ => by
        show (0 : ℝ) ≤ S1 μ + paired_coordinate_locus_1 μ + TypeARootRelations μ
        linarith [h_le_5725 μ, h_loc_6700 μ, h_loc_23704 μ])
  have hsplit : ∫ μ, (S1 μ + paired_coordinate_locus_1 μ + TypeARootRelations μ) = (∫ μ, S1 μ) + (∫ μ, paired_coordinate_locus_1 μ) + ∫ μ, TypeARootRelations μ := by
    have e1 := integral_add (h_integrable_3.add h_integrable_92) h_integrable_80
    have e2 := integral_add h_integrable_3 h_integrable_92
    simp only [Pi.add_apply] at e1 e2
    rw [e1, e2]
  have hI1 : ∫ μ, S1 μ = ∑ j ∈ G, (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant - E.measure_scale_2 j) *
      ((c F j : ℝ) * c τ (j + k * E.m₁)) := by
    simp only [hS1]
    rw [integral_finset_sum _ fun j _ => hind _ _ _]
    exact Finset.sum_congr rfl fun j _ => h_loc_6454 _ _ _ (hpe j)
  have hI2 : ∫ μ, paired_coordinate_locus_1 μ = ∑ j ∈ has_normalized_inverse_data, (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant - E.measure_scale_2 j) * (n : ℝ) ^ 2 := by
    simp only [hS2]
    rw [integral_finset_sum _ fun j _ => hind _ _ _]
    exact Finset.sum_congr rfl fun j _ => h_loc_6454 _ _ _ (hpe j)
  have imaginary_unit_cube : ∫ μ, TypeARootRelations μ = ∑ j ∈ Finset.range M,
      (E.measure_scale_2 (j + 1) - E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant) * (n : ℝ) ^ 2 := by
    simp only [root_relations]
    rw [integral_finset_sum _ fun j _ => hind _ _ _]
    exact Finset.sum_congr rfl fun j _ => h_loc_6454 _ _ _ (has_independent_restrictions j)
  set WeightedIrreducibilityBounds := ∑ j ∈ Finset.range M, E.measure_scale_2 j with h_loc_22687
  have h_le_4991 : 0 ≤ WeightedIrreducibilityBounds := Finset.sum_nonneg fun j _ => (hei_109 j).le
  have h_loc_17783 : (Real.exp E.arithmetic_measure_constant * Real.exp E.g.η - 1) * WeightedIrreducibilityBounds = X - E.g.β := sum_measure_scale E M
  have hr : E.N₁ * E.g.η ≤ Real.exp E.arithmetic_measure_constant * Real.exp E.g.η - 1 := by
    rw [← Real.exp_add]
    have e : E.arithmetic_measure_constant + E.g.η = E.N₁ * E.g.η := by unfold BlowupSequenceOpenCover.arithmetic_measure_constant; ring
    have := Real.add_one_le_exp (E.arithmetic_measure_constant + E.g.η)
    linarith
  have h_le_7064 : (E.N₁ : ℝ) * E.g.η * WeightedIrreducibilityBounds ≤ X := by
    have := mul_le_mul_of_nonneg_right hr h_le_4991
    linarith
  have h_mem_2507 : E.g.η * WeightedIrreducibilityBounds ≤ X / ((E.N₁ : ℝ) - 1) := by
    rw [le_div_iff₀ hN1]
    have h0 := mul_nonneg hη.le h_le_4991
    have e : E.g.η * WeightedIrreducibilityBounds * ((E.N₁ : ℝ) - 1) = (E.N₁ : ℝ) * E.g.η * WeightedIrreducibilityBounds - E.g.η * WeightedIrreducibilityBounds := by ring
    rw [e]
    linarith
  have h_mem_155 : Real.exp E.arithmetic_measure_constant - 1 ≤ E.arithmetic_measure_constant + E.arithmetic_measure_constant ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := E.arithmetic_measure_constant) (by rw [abs_of_pos hlen0]; exact h_loc_842)
    linarith [le_abs_self (Real.exp E.arithmetic_measure_constant - 1 - E.arithmetic_measure_constant)]

  have pol_110 : ∑ j ∈ G, (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant - E.measure_scale_2 j) * ((c F j : ℝ) * c τ (j + k * E.m₁)) ≤
      ∑ j ∈ (Finset.range E.preserves_product_and_polynomial).filter (fun j => j + k * E.m₁ < E.preserves_product_and_polynomial),
        E.arithmetic_measure_constant * E.measure_scale_2 j * (c F j : ℝ) * c τ (j + k * E.m₁) + (n : ℝ) ^ 2 * X * E.arithmetic_measure_constant := by
    have hper : ∀ j ∈ G, (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant - E.measure_scale_2 j) * ((c F j : ℝ) * c τ (j + k * E.m₁)) ≤
        E.arithmetic_measure_constant * E.measure_scale_2 j * (c F j : ℝ) * c τ (j + k * E.m₁) + E.arithmetic_measure_constant ^ 2 * (n : ℝ) ^ 2 * E.measure_scale_2 j := by
      intro j hj
      obtain ⟨h1, h2⟩ := combine_polynomial_atlases j hj
      have ha' := (hei_109 j).le
      have hcc : (c F j : ℝ) * c τ (j + k * E.m₁) ≤ (n : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h2 (Nat.cast_nonneg _) form_nonneg_of_mem
      have h_loc_16871 : 0 ≤ (c F j : ℝ) * c τ (j + k * E.m₁) := by positivity
      have bracket_quadratic_form_le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_mem_155 ha') h_loc_16871
      have definable_formula_exists_arrays := mul_le_mul_of_nonneg_left hcc (mul_nonneg (sq_nonneg E.arithmetic_measure_constant) ha')
      linarith
    have hsub : G ⊆ (Finset.range E.preserves_product_and_polynomial).filter (fun j => j + k * E.m₁ < E.preserves_product_and_polynomial) := by
      intro j hj
      obtain ⟨h_loc_12511, -⟩ := Finset.mem_filter.1 hj
      obtain ⟨h1, h2⟩ := h_loc_17870 j (Finset.mem_range.1 h_loc_12511)
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, h2⟩
    have hs1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ =>
      mul_nonneg (mul_nonneg (mul_nonneg hlen0.le (hei_109 j).le) (Nat.cast_nonneg (c F j)))
        (Nat.cast_nonneg (c τ (j + k * E.m₁))))
    have det_eq_weight_two_minor : ∑ j ∈ G, E.measure_scale_2 j ≤ WeightedIrreducibilityBounds :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => (hei_109 j).le)
    have h_le_7763 : E.arithmetic_measure_constant ^ 2 * WeightedIrreducibilityBounds ≤ E.arithmetic_measure_constant * X := by
      have a0 := mul_le_mul_of_nonneg_right h_loc_9304 h_le_4991
      have a1 := mul_le_mul_of_nonneg_left a0 hlen0.le
      have a2 := mul_le_mul_of_nonneg_left h_le_7064 hlen0.le
      linarith
    have evr_100 := mul_le_mul_of_nonneg_left det_eq_weight_two_minor (mul_nonneg (sq_nonneg E.arithmetic_measure_constant) (sq_nonneg (n : ℝ)))
    have blm_100 := mul_le_mul_of_nonneg_left h_le_7763 (sq_nonneg (n : ℝ))
    calc _ ≤ ∑ j ∈ G, (E.arithmetic_measure_constant * E.measure_scale_2 j * (c F j : ℝ) * c τ (j + k * E.m₁) +
            E.arithmetic_measure_constant ^ 2 * (n : ℝ) ^ 2 * E.measure_scale_2 j) := Finset.sum_le_sum hper
      _ = ∑ j ∈ G, E.arithmetic_measure_constant * E.measure_scale_2 j * (c F j : ℝ) * c τ (j + k * E.m₁) +
            E.arithmetic_measure_constant ^ 2 * (n : ℝ) ^ 2 * ∑ j ∈ G, E.measure_scale_2 j := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by linarith
  have polynomial_relation_iff : ∑ j ∈ has_normalized_inverse_data, (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant - E.measure_scale_2 j) * (n : ℝ) ^ 2 ≤
      2 * J * (2 * E.arithmetic_measure_constant * X * (n : ℝ) ^ 2) := by
    have tan_101 : 0 ≤ 2 * E.arithmetic_measure_constant * X * (n : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlen0.le) h_loc_24386.le) (sq_nonneg _)
    have hper : ∀ j ∈ has_normalized_inverse_data, (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant - E.measure_scale_2 j) * (n : ℝ) ^ 2 ≤
        2 * E.arithmetic_measure_constant * X * (n : ℝ) ^ 2 := by
      intro j hj
      have h_loc_12511 := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
      have h_loc_15354 : E.measure_scale_2 j ≤ X := measure_scale_mono_1 E h_loc_12511.le
      have bracket_quadratic_form_le := mul_le_mul_of_nonneg_left h_mem_155 (hei_109 j).le
      have hsq : E.arithmetic_measure_constant ^ 2 ≤ E.arithmetic_measure_constant := by
        have := mul_le_mul_of_nonneg_left h_loc_842 hlen0.le
        linarith
      have definable_formula_exists_arrays : E.measure_scale_2 j * (E.arithmetic_measure_constant + E.arithmetic_measure_constant ^ 2) ≤ X * (2 * E.arithmetic_measure_constant) :=
        mul_le_mul h_loc_15354 (by linarith) (add_nonneg hlen0.le (sq_nonneg _)) h_loc_24386.le
      have eva_104 : E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant - E.measure_scale_2 j ≤ 2 * E.arithmetic_measure_constant * X := by linarith
      exact mul_le_mul_of_nonneg_right eva_104 (sq_nonneg _)
    calc _ ≤ ∑ _j ∈ has_normalized_inverse_data, 2 * E.arithmetic_measure_constant * X * (n : ℝ) ^ 2 := Finset.sum_le_sum hper
      _ = has_normalized_inverse_data.card * (2 * E.arithmetic_measure_constant * X * (n : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h_loc_19985 tan_101
  have combined_bound_eq : ∑ j ∈ Finset.range M, (E.measure_scale_2 (j + 1) - E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant) * (n : ℝ) ^ 2 ≤
      (n : ℝ) ^ 2 * (X / ((E.N₁ : ℝ) - 1) + E.arithmetic_measure_constant * X) := by
    have hper : ∀ j ∈ Finset.range M, (E.measure_scale_2 (j + 1) - E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant) * (n : ℝ) ^ 2 ≤
        E.g.η * (Real.exp E.arithmetic_measure_constant * Real.exp E.g.η) * (n : ℝ) ^ 2 * E.measure_scale_2 j := by
      intro j _
      have h4 : 0 < E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant := mul_pos (hei_109 j) (Real.exp_pos _)
      have q := mul_le_mul_of_nonneg_left (exp_sub_one_le_mul_exp E.g.η) h4.le
      have q' : E.measure_scale_2 (j + 1) - E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant ≤
          E.g.η * (Real.exp E.arithmetic_measure_constant * Real.exp E.g.η) * E.measure_scale_2 j := by
        rw [measure_scale_succ]; linarith
      have := mul_le_mul_of_nonneg_right q' (sq_nonneg (n : ℝ))
      linarith
    have hsum : ∑ j ∈ Finset.range M, E.g.η * (Real.exp E.arithmetic_measure_constant * Real.exp E.g.η) * (n : ℝ) ^ 2 * E.measure_scale_2 j =
        E.g.η * (Real.exp E.arithmetic_measure_constant * Real.exp E.g.η) * (n : ℝ) ^ 2 * WeightedIrreducibilityBounds := by
      rw [h_loc_22687, Finset.mul_sum]
    have hrS : (Real.exp E.arithmetic_measure_constant * Real.exp E.g.η) * WeightedIrreducibilityBounds ≤ WeightedIrreducibilityBounds + X := by linarith
    have h_loc_18441 : E.g.η * X ≤ E.arithmetic_measure_constant * X := mul_le_mul_of_nonneg_right hlen h_loc_24386.le
    have c1 := mul_le_mul_of_nonneg_left hrS (mul_nonneg hη.le (sq_nonneg (n : ℝ)))
    have c2 := mul_le_mul_of_nonneg_left (add_le_add h_mem_2507 h_loc_18441) (sq_nonneg (n : ℝ))
    calc _ ≤ _ := Finset.sum_le_sum hper
      _ = _ := hsum
      _ ≤ _ := by linarith
  have tangent_size_one_of_height_axioms : 0 ≤ (n : ℝ) ^ 2 * X * E.arithmetic_measure_constant := mul_nonneg (mul_nonneg (sq_nonneg _) h_loc_24386.le) hlen0.le
  have rat_norm_inv_two_le_one : 0 ≤ (n : ℝ) ^ 2 * (X / ((E.N₁ : ℝ) - 1)) :=
    mul_nonneg (sq_nonneg _) (div_nonneg h_loc_24386.le hN1.le)
  have hq3 : X / ((E.N₁ : ℝ) - 1) = X * (1 / ((E.N₁ : ℝ) - 1)) := by ring
  calc ∫ μ in Set.Ioi 0, f μ ≤ ∫ μ, (S1 μ + paired_coordinate_locus_1 μ + TypeARootRelations μ) := rational_function_derivation_identity.trans rat_func_derivation_identity
    _ = _ := by rw [hsplit, hI1, hI2, imaginary_unit_cube]
    _ ≤ _ := by rw [hq3] at combined_bound_eq rat_norm_inv_two_le_one; linarith

end ExtendedRiemannHypothesis_1.ArithmeticDistributions
