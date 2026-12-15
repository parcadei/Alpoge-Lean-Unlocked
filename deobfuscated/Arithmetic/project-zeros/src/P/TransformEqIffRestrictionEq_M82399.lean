module

public import P.Eval2PderivSumSmulMap_M00513
public import P.NegMulErrorBound_M48366
public import P.IntegerMatrixScaleEstimate_M68693
public import P.InvariantTranslationEstimate_M66102
public import P.ExistsPositivePairingFamily_M24057
public import P.MatrixFactorZero_M50049
public import P.FinsetSumMem_M44888

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

section h_arg_1980

private theorem restrict_initial_none_apply {Ψ : Type} {n : ℕ} (i : ℕ) (x : Ψ × Fin (n + 1) → ℤ)
    (p : Ψ × {l : Fin (n + 1) // (l : ℕ) ≤ i}) : restrict_initial_coordinates none i x p = x (p.1, Fin.rev p.2.1) := rfl

private theorem restrict_initial_some_apply {Ψ : Type} {n : ℕ} (a : ℤ) (i : ℕ) (x : Ψ × Fin (n + 1) → ℤ)
    (p : Ψ × {l : Fin (n + 1) // (l : ℕ) ≤ i}) :
    restrict_initial_coordinates (some a) i x p = exists_unique_power_series_lift a (fun l => x (p.1, l)) p.2.1 := rfl

private theorem valuation_matrix_congr_1 {Δ Δ' : Type} (X : characteristic_locus → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ γ γ', f γ = f γ' ↔ f' γ = f' γ') :
    witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => f (X o)) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => f' (X o)) :=
  valuation_matrix_eq_of_same_fibers (fun _ _ e => (h _ _).mpr e) (fun _ _ e => (h _ _).mp e)

private theorem power_series_lift_eq_zero_above {m : ℕ} (a : ℤ) (Z : Fin (r + 1) → ℤ) (hz : ∀ l : Fin (r + 1), m < (l : ℕ) → Z l = 0)
    (l : Fin (r + 1)) (hl : m < (l : ℕ)) : exists_unique_power_series_lift a Z l = 0 := by
  rw [PrimeMeasureTheory.binomial_translation_tail_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : (k : ℕ) < l
  · rw [Nat.choose_eq_zero_of_lt hk]; simp
  · rw [hz k (by omega)]; simp

private theorem lift_neg_lift (a : ℤ) (Z : Fin (r + 1) → ℤ) : exists_unique_power_series_lift (-a) (exists_unique_power_series_lift a Z) = Z := by
  unfold exists_unique_power_series_lift
  rw [Matrix.mulVec_mulVec, PrimeMeasureTheory.matrix_family_mul, neg_add_cancel, PrimeMeasureTheory.matrix_factor_zero, Matrix.one_mulVec]

private theorem power_series_lift_cast {m : ℕ} (hm : m ≤ r) (a : ℤ) (Z : Fin (r + 1) → ℤ)
    (hz : ∀ l : Fin (r + 1), m < (l : ℕ) → Z l = 0) (l' : Fin (m + 1)) :
    exists_unique_power_series_lift a (fun l => Z (Fin.castLE (Nat.succ_le_succ hm) l)) l' =
      exists_unique_power_series_lift a Z (Fin.castLE (Nat.succ_le_succ hm) l') := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℤ, ∀ k, g k =
      if h : k < r + 1 then ((k.choose (l' : ℕ) : ℤ) * a ^ (k - (l' : ℕ)) * Z ⟨k, h⟩) else 0 :=
    ⟨_, fun _ => rfl⟩
  simp only [PrimeMeasureTheory.binomial_translation_tail_sum]
  trans ∑ k : Fin (m + 1), g k
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (k : ℕ) < r + 1 := by have := k.2; omega
    rw [hg, dif_pos hk]; rfl
  trans ∑ k : Fin (r + 1), g k
  · rw [Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range g]
    apply Finset.sum_subset
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k hk hk'
      simp only [Finset.mem_range, not_lt] at hk hk'
      rw [hg, dif_pos hk, hz ⟨k, hk⟩ (by show m < k; omega), mul_zero]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [hg, dif_pos k.2]; rfl

variable {m : ℕ}

private theorem transform_eq_iff_restriction_eq (hm : m ≤ r) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    T γ = T γ' ↔ truncate_coordinates hm T γ = truncate_coordinates hm T γ' := by
  constructor
  · intro h; funext p; simp only [truncate_coordinates, h]
  · intro h
    funext ⟨φ, l⟩
    by_cases hlm : m < (l : ℕ)
    · rw [hz γ φ l hlm, hz γ' φ l hlm]
    · have := congrFun h (φ, ⟨l, by omega⟩)
      simp only [truncate_coordinates] at this
      have hl' : Fin.castLE (Nat.succ_le_succ hm) (⟨l, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
      rwa [hl'] at this

private theorem restriction_eq_zero {i : ℕ} (hi : i + m < r) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ : Γ) :
    restrict_initial_coordinates none i (T γ) = fun _ => 0 := by
  funext p
  rw [restrict_initial_none_apply]
  apply hz
  have := p.2.2
  rw [Fin.val_rev]; omega

private theorem shifted_restriction_eq_iff (hm : m ≤ r) {j : ℕ} (hj : j < m) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    restrict_initial_coordinates none (j + (r - m)) (T γ) = restrict_initial_coordinates none (j + (r - m)) (T γ') ↔
      ∀ φ (l : Fin (r + 1)), m - j ≤ (l : ℕ) → T γ (φ, l) = T γ' (φ, l) := by
  constructor
  · intro h φ l hl
    by_cases hlm : m < (l : ℕ)
    · rw [hz γ φ l hlm, hz γ' φ l hlm]
    · have hp : ((Fin.rev l : Fin (r + 1)) : ℕ) ≤ j + (r - m) := by rw [Fin.val_rev]; omega
      have := congrFun h (φ, ⟨Fin.rev l, hp⟩)
      simpa only [restrict_initial_none_apply, Fin.rev_rev] using this
  · intro h
    funext p
    rw [restrict_initial_none_apply, restrict_initial_none_apply]
    apply h
    have := p.2.2
    rw [Fin.val_rev]; omega

private theorem truncated_restriction_eq_iff (hm : m ≤ r) {j : ℕ} (hj : j < m) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    restrict_initial_coordinates none j (truncate_coordinates hm T γ) = restrict_initial_coordinates none j (truncate_coordinates hm T γ') ↔
      ∀ φ (l : Fin (r + 1)), m - j ≤ (l : ℕ) → T γ (φ, l) = T γ' (φ, l) := by
  constructor
  · intro h φ l hl
    by_cases hlm : m < (l : ℕ)
    · rw [hz γ φ l hlm, hz γ' φ l hlm]
    · have hp : ((Fin.rev (⟨l, by omega⟩ : Fin (m + 1)) : Fin (m + 1)) : ℕ) ≤ j := by
        rw [Fin.val_rev]; show m + 1 - ((l : ℕ) + 1) ≤ j; omega
      have := congrFun h (φ, ⟨Fin.rev ⟨l, by omega⟩, hp⟩)
      simp only [restrict_initial_none_apply, Fin.rev_rev, truncate_coordinates] at this
      have hl' : Fin.castLE (Nat.succ_le_succ hm) (⟨l, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
      rwa [hl'] at this
  · intro h
    funext p
    rw [restrict_initial_none_apply, restrict_initial_none_apply]
    simp only [truncate_coordinates]
    apply h
    have := p.2.2
    simp only [Fin.coe_castLE, Fin.val_rev]; omega

private theorem restriction_eq_iff_truncated (hm : m ≤ r) {i : ℕ} (hi : i < m) (a : ℤ) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    restrict_initial_coordinates (some a) i (T γ) = restrict_initial_coordinates (some a) i (T γ') ↔
      restrict_initial_coordinates (some a) i (truncate_coordinates hm T γ) = restrict_initial_coordinates (some a) i (truncate_coordinates hm T γ') := by
  have key : ∀ γ φ (l' : Fin (m + 1)), exists_unique_power_series_lift a (fun l => truncate_coordinates hm T γ (φ, l)) l' =
      exists_unique_power_series_lift a (fun l => T γ (φ, l)) (Fin.castLE (Nat.succ_le_succ hm) l') :=
    fun γ φ l' => power_series_lift_cast hm a (fun l => T γ (φ, l)) (fun l h => hz γ φ l h) l'
  constructor
  · intro h
    funext ⟨φ, ⟨l', hl'⟩⟩
    simp only [restrict_initial_some_apply]
    rw [key, key]
    have := congrFun h (φ, ⟨Fin.castLE (Nat.succ_le_succ hm) l', by simpa using hl'⟩)
    simpa only [restrict_initial_some_apply] using this
  · intro h
    funext ⟨φ, ⟨l, hl⟩⟩
    have := congrFun h (φ, ⟨⟨l, by omega⟩, hl⟩)
    simp only [restrict_initial_some_apply] at this ⊢
    rw [key, key] at this
    have hl' : Fin.castLE (Nat.succ_le_succ hm) (⟨l, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
    rwa [hl'] at this

private theorem restriction_eq_iff_eq {i : ℕ} (hi : m ≤ i) (a : ℤ) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    restrict_initial_coordinates (some a) i (T γ) = restrict_initial_coordinates (some a) i (T γ') ↔ T γ = T γ' := by
  constructor
  · intro h
    have ht : ∀ φ, exists_unique_power_series_lift a (fun l => T γ (φ, l)) = exists_unique_power_series_lift a (fun l => T γ' (φ, l)) := by
      intro φ; funext l
      by_cases hl : (l : ℕ) ≤ i
      · have := congrFun h (φ, ⟨l, hl⟩)
        simpa only [restrict_initial_some_apply] using this
      · rw [power_series_lift_eq_zero_above (m := m) a _ (fun l' h' => hz γ φ l' h') l (by omega),
          power_series_lift_eq_zero_above (m := m) a _ (fun l' h' => hz γ' φ l' h') l (by omega)]
    funext ⟨φ, l⟩
    have := congrFun (congrArg (exists_unique_power_series_lift (-a)) (ht φ)) l
    simpa only [lift_neg_lift] using this
  · intro h; rw [h]

private theorem exists_additive_family_of_coordinates (v : marked_geometric_fiber) (T : Γ → Φ × Fin (r + 1) → ℤ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    ∃ 𝒦 : Set w.A.M.F, AdditivePairingCone 𝒦 ∧
      (∀ i, i < r → witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => restrict_initial_coordinates v i (T (X o))) ∈ 𝒦) ∧
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => T (X o)) ∈ 𝒦 := by
  classical
  obtain ⟨g, hgd⟩ : ∃ g : ℕ → Γ → (Φ × Fin (r + 1) → ℤ) ⊕ (Φ × Fin (r + 1) → ℤ), ∀ i γ, g i γ =
      if i < r then Sum.inl (fun p => if (p.2 : ℕ) ≤ i then fiber_transform v (fun l => T γ (p.1, l)) p.2 else 0)
      else Sum.inr (T γ) := ⟨_, fun _ _ => rfl⟩
  have hg : ∀ i j, i ≤ j → ∀ a b, g j a = g j b → g i a = g i b := by
    intro i j hij a b h
    rw [hgd, hgd] at h
    rw [hgd, hgd]
    by_cases hj : j < r
    · have hi : i < r := by omega
      simp only [hj, hi, ↓reduceIte, Sum.inl.injEq] at h ⊢
      funext p
      by_cases hp : (p.2 : ℕ) ≤ i
      · have := congrFun h p
        simp only [hp, show (p.2 : ℕ) ≤ j by omega, ↓reduceIte] at this ⊢
        exact this
      · simp only [hp, ↓reduceIte]
    · simp only [hj, ↓reduceIte, Sum.inr.injEq] at h
      rw [h]
  obtain ⟨𝒦, h_loc_5357, hmem⟩ := FiniteMeasureIntegration.exists_positive_pairing_family (w := w) X hX g hg
  refine ⟨𝒦, h_loc_5357, fun i hi => ?_, ?_⟩
  · have e : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => restrict_initial_coordinates v i (T (X o))) =
        witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => g i (X o)) := by
      refine valuation_matrix_congr_1 (w := w) X (fun γ => restrict_initial_coordinates v i (T γ)) (fun γ => g i γ) fun γ γ' => ?_
      rw [hgd, hgd]
      simp only [hi, ↓reduceIte, Sum.inl.injEq]
      constructor
      · intro h; funext p
        by_cases hp : (p.2 : ℕ) ≤ i
        · simp only [hp, ↓reduceIte]; exact congrFun h (p.1, ⟨p.2, hp⟩)
        · simp only [hp, ↓reduceIte]
      · intro h; funext p
        have := congrFun h (p.1, p.2.1)
        simp only [p.2.2, ↓reduceIte] at this
        exact this
    rw [e]; exact hmem i
  · have e : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => T (X o)) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => g r (X o)) := by
      refine valuation_matrix_congr_1 (w := w) X (fun γ => T γ) (fun γ => g r γ) fun γ γ' => ?_
      rw [hgd, hgd]
      simp only [lt_irrefl, ↓reduceIte, Sum.inr.injEq]
    rw [e]; exact hmem r

end h_arg_1980

theorem residue_transform_of_small_coefficients {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : Inv_100 w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => residue_translate Z (T γ)) (eval2_pderiv_sum_smul_map q' v ρ₀ Y) (invariant_fiber_family r v ρ₀ T) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  exact ModularIntegral.integer_matrix_scale_estimate aev_102 v ρ₀ hρ Y T hT hq hΓ hnm

theorem invariant_family_shift_bound {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : Inv_100 w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => residue_translate Z (T γ)) (eval2_pderiv_sum_smul_map q' v ρ₀ Y) (invariant_siegel_family ((r : ℝ≥0) + ρ₀) T) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  exact CongruenceMeasure_2.invariant_translation_estimate aev_102 v ρ₀ hρ Y T hT hq hΓ hnm

theorem shifted_square_corner_bounds {m : ℕ} (hm : m ≤ r) (a : ℤ) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hinj : Function.Injective T) (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) :
    SquareCornerBounds (invariant_fiber_family (w := w) r (some a) ρ₀ T)
      (invariant_fiber_family m (some a) (((r - m : ℕ) : ℝ≥0) + ρ₀) (truncate_coordinates hm T)) 0 := by
  intro X hX
  obtain ⟨𝒦, h_loc_5357, h_mem_1970, h_loc_3566⟩ := exists_additive_family_of_coordinates (w := w) (some a) T X hX
  have hP : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => T (X o)) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => truncate_coordinates hm T (X o)) :=
    valuation_matrix_congr_1 (w := w) X _ _ (transform_eq_iff_restriction_eq hm T hz)
  have hsplit : Finset.range r = Finset.range m ∪ Finset.Ico m r := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hd : Disjoint (Finset.range m) (Finset.Ico m r) := by
    rw [Finset.disjoint_left]; intro k hk hk'
    simp only [Finset.mem_range, Finset.mem_Ico] at hk hk'; omega
  have hlo : prime_power_fiber_scaling_finset_sum (Finset.range m) (fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates (some a) i (T (X o))) =
      prime_power_fiber_scaling_finset_sum (Finset.range m)
        (fun j => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates (some a) j (truncate_coordinates hm T (X o))) := by
    refine Ari_102.PrimeLocalAnalysis.PrimeAverages.finset_sum_character_congr_1 fun j hj => ?_
    simp only [Finset.mem_range] at hj
    exact valuation_matrix_congr_1 (w := w) X _ _ (restriction_eq_iff_truncated hm hj a T hz)
  have hhi : prime_power_fiber_scaling_finset_sum (Finset.Ico m r) (fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates (some a) i (T (X o))) =
      ((r - m : ℕ) : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => T (X o)) := by
    rw [Ari_102.PrimeLocalAnalysis.PrimeAverages.finset_sum_character_congr_1
        (v := fun _ => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => T (X o))) fun i hi => ?_,
      Ari_102.PrimeLocalAnalysis.PrimeAverages.sum_character_const h_loc_5357 h_loc_3566, Nat.card_Ico]
    simp only [Finset.mem_Ico] at hi
    exact valuation_matrix_congr_1 (w := w) X _ _ (restriction_eq_iff_eq hi.1 a T hz)
  have h_loc_15133 : prime_power_fiber_scaling_finset_sum (Finset.range m)
      (fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates (some a) i (T (X o))) ∈ 𝒦 :=
    com_125.finset_sum_mem h_loc_5357 _ fun i hi => h_mem_1970 i (by simp only [Finset.mem_range] at hi; omega)
  simp only [invariant_fiber_family, marked_fiber_element, invariant_family_of_fiber, weighted_character]
  rw [hsplit, com_125.finset_sum_character_union h_loc_5357 hd fun i hi => h_mem_1970 i (by
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hi; omega), hhi,
    MetricCone.AdditivePairingCone.indep_pair_reassoc h_loc_5357 h_loc_15133 (h_loc_5357.smul _ _ h_loc_3566) (h_loc_5357.smul _ _ h_loc_3566), MetricCone.smul_add_smul_same, hlo, hP]
  exact (dist_self _).le

theorem square_corner_bounds_of_support {m : ℕ} (hm : m ≤ r) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hinj : Function.Injective T) (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) :
    SquareCornerBounds (invariant_fiber_family (w := w) r none ρ₀ T) (invariant_fiber_family m none ρ₀ (truncate_coordinates hm T)) 0 := by
  intro X hX
  obtain ⟨𝒦, h_loc_5357, h_mem_1970, -⟩ := exists_additive_family_of_coordinates (w := w) none T X hX
  have hP : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => T (X o)) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => truncate_coordinates hm T (X o)) :=
    valuation_matrix_congr_1 (w := w) X _ _ (transform_eq_iff_restriction_eq hm T hz)
  have hsplit : Finset.range r =
      Finset.range (r - m) ∪ (Finset.range m).map (addRightEmbedding (r - m)) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_map, addRightEmbedding_apply]
    constructor
    · intro hk
      by_cases hk' : k < r - m
      · exact Or.inl hk'
      · exact Or.inr ⟨k - (r - m), by omega, by omega⟩
    · rintro (hk | ⟨j, hj, rfl⟩) <;> omega
  have hd : Disjoint (Finset.range (r - m)) ((Finset.range m).map (addRightEmbedding (r - m))) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [Finset.mem_range, Finset.mem_map, addRightEmbedding_apply] at hk hk'
    obtain ⟨j, -, rfl⟩ := hk'
    omega
  have is_unit_of_matrix_base_change : prime_power_fiber_scaling_finset_sum ((Finset.range m).map (addRightEmbedding (r - m)))
      (fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates none i (T (X o))) =
      prime_power_fiber_scaling_finset_sum (Finset.range m) (fun j => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates none (j + (r - m)) (T (X o))) :=
    Ari_102.PrimeLocalAnalysis.PrimeAverages.sum_character_map h_loc_5357 (addRightEmbedding (r - m)) fun i hi => h_mem_1970 _ (by
      simp only [Finset.mem_range] at hi; simp only [addRightEmbedding_apply]; omega)
  have house_zero_2 : prime_power_fiber_scaling_finset_sum (Finset.range (r - m)) (fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates none i (T (X o))) = 0 :=
    Ari_102.PrimeLocalAnalysis.finset_sum_character_eq_zero fun i hi => by
      simp only [Finset.mem_range] at hi
      simp only [restriction_eq_zero (m := m) (i := i) (by omega) T hz]
      exact valuation_matrix_const _
  have hA : prime_power_fiber_scaling_finset_sum (Finset.range r) (fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates none i (T (X o))) =
      prime_power_fiber_scaling_finset_sum (Finset.range m) (fun j => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates none j (truncate_coordinates hm T (X o))) := by
    rw [hsplit, com_125.finset_sum_character_union h_loc_5357 hd fun i hi => h_mem_1970 i (by
        rw [← hsplit] at hi; simpa only [Finset.mem_range] using hi), house_zero_2, MetricCone.zero_box_add_1, is_unit_of_matrix_base_change]
    refine Ari_102.PrimeLocalAnalysis.PrimeAverages.finset_sum_character_congr_1 fun j hj => ?_
    simp only [Finset.mem_range] at hj
    exact valuation_matrix_congr_1 (w := w) X (fun γ => restrict_initial_coordinates none (j + (r - m)) (T γ))
      (fun γ => restrict_initial_coordinates none j (truncate_coordinates hm T γ))
      fun γ γ' => (shifted_restriction_eq_iff hm hj T hz γ γ').trans (truncated_restriction_eq_iff hm hj T hz γ γ').symm
  simp only [invariant_fiber_family, marked_fiber_element, invariant_family_of_fiber, weighted_character]
  rw [hA, hP]
  exact (dist_self _).le

end ExtendedRiemannHypothesis_1.complex_period_condition
