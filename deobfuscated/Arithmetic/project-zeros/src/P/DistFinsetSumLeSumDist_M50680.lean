module
public import P.ExistsNonnegUniformBound_M14122
public import P.CombineResidueCoordinatesBijective_M84438
public import P.SeparatedScaleBounds_M23067
public import P.SumCharacterMap_M52599
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.ExistsMaximalIdealOfValuation_M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.FiniteEntropy_1.ModularMeasureBounds_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.FiniteEntropy_1

def modular_log_condition : Prop :=
  ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {σ σ' σ'' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ) {P : σ → RootEnumerationCertificate} {q : ℕ} [NeZero q]
    {D R o ε : ℝ}, prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) → 0 ≤ ε →
    (∀ b j k, P (d (Sum.inr b)) j k = 0) →
    (∀ b, ∃ ζ : ResidueCellEstimate w sc q ((P (d (Sum.inr b))).concatenate_intervals h η), prime_power_residue_family_condition.ResidueMomentBounds ζ) →
    RationalBoxApproximation w sc h η (fun a => P (d (Sum.inl a))) (fun _ => q) D R o ε →
    Nonempty (RationalBoxApproximation w sc h η P (fun _ => q) D R o (ε + (Fintype.card σ'' : ℝ) / Real.sqrt sc.T))

theorem dist_finset_sum_le_sum_dist_3 {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type} (s : Finset ι)
    (u v : ι → X) : dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

theorem interval_comparison_self {P : RootEnumerationCertificate} (hP : ∀ j k, P j k = 0) (n : ℕ) (h η : ℝ) :
    profile_comparison n (P.concatenate_intervals h η) (P.concatenate_intervals h η) = 0 := by
  have hs : P.concatenate_intervals h η = fun _ _ => 0 := by
    funext j μ
    simp [RootEnumerationCertificate.concatenate_intervals, hP]
  simp [hs, profile_comparison]

theorem siegel_coordinate_norm_bound {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q : ℕ} [NeZero q] {P : RootEnumerationCertificate} {h η : ℝ}
    (hP : ∀ j k, P j k = 0) {ζ : ResidueCellEstimate w sc q (P.concatenate_intervals h η)} (hζ : prime_power_residue_family_condition.ResidueMomentBounds ζ) (X : characteristic_locus → ZMod q)
    (hX : siegel_uniformization_1 X) : isi_100 (ζ.Y X) ≤ 1 / Real.sqrt sc.T := by
  have h1 := hζ.norm_sq_eq_step_sum X hX
  rw [interval_comparison_self hP, sub_zero] at h1
  have h2 : isi_100 (ζ.Y X) ^ 2 ≤ 1 / sc.T := (le_abs_self _).trans h1
  calc isi_100 (ζ.Y X) ≤ |isi_100 (ζ.Y X)| := le_abs_self _
    _ ≤ Real.sqrt (1 / sc.T) := Real.abs_le_sqrt h2
    _ = 1 / Real.sqrt sc.T := by rw [one_div, Real.sqrt_inv, one_div]

theorem modular_log_condition_holds : modular_log_condition := by
  intro w sc h η σ σ' σ'' _ _ _ _ _ _ d P q _ D R o ε hT hq hε hP0 hcell st
  classical
  choose ζ₂ hζ₂ using hcell
  let C : σ → Type := fun α => ResidueCellEstimate w sc q ((P α).concatenate_intervals h η)
  let Z : ∀ s, C (d s) := fun s =>
    match s with
    | .inl a => st.ζ a
    | .inr b => ζ₂ b
  let ζ : ∀ α, C α := Equiv.piCongrLeft C d Z
  have hζ : ∀ s, ζ (d s) = Z s := fun s => Equiv.piCongrLeft_apply_apply C d Z s
  have good : ∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α) := by
    intro α
    obtain ⟨s, rfl⟩ := d.surjective α
    rw [hζ]
    cases s with
    | inl a => exact st.good a
    | inr b => exact hζ₂ b
  refine ⟨{ ζ := ζ, good := good, y := prime_power_residue_family_condition.invariant_siegel_family_reindex d.symm st.y, rat := cartier_image_reindex _ st.rat, mab_100 := ?_ }⟩
  intro X hX
  obtain ⟨h_loc_20584, h_loc_15161⟩ := (joint_iff_marginals_and_independence (E := fun α ω => X ω α)).1 hX
  let x : σ → w.A.M.F := fun α => (ζ α).Y (fun o => X o α)
  have hx : ∀ α, mem_polar_cone_1 (x α) ∧ bou_100 (fun o => X o α) (x α) :=
    fun α => ⟨mem_polar_cone_of_action_eq_zero ((ζ α).mean _ (h_loc_20584 α)), (ζ α).fix _ (h_loc_20584 α)⟩
  obtain ⟨K, hK, hxK, -⟩ := exists_pairing_cone_subset_polar h_loc_15161 hx
  let x0 : σ → w.A.M.F := fun α => Sum.elim (fun _ => x α) (fun _ => 0) (d.symm α)
  have h_loc_17272 : ∀ α ∈ Finset.univ, x0 α ∈ K := by
    intro α _
    simp only [x0]
    cases d.symm α with
    | inl _ => exact hxK α
    | inr _ => exact hK.zero
  have e1 : prime_power_fiber_scaling_finset_sum Finset.univ x0 = prime_power_fiber_scaling_finset_sum Finset.univ fun a : σ' => x (d (Sum.inl a)) := by
    refine hK.sum_character_congr h_loc_17272 (fun a _ => hxK _) fun z _ => ?_
    rw [← Equiv.sum_comp d, Fintype.sum_sum_type]
    simp [x0, bilinear_form_zero_right]
  let X' : characteristic_locus → Box fun _ : σ' => q := fun o => (prime_power_residue_family_condition.split_residue_equiv d.symm (fun _ => q) (X o)).1
  have hX' : siegel_uniformization_1 X' := uniformization_comp_1 (prime_power_residue_family_condition.split_residue_fst_condition d.symm) X hX
  have h_loc_19040 := st.mab_100 X' hX'
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (Inv_100.wei_100 fun a => (st.ζ a).toInv_100).Y X' = prime_power_fiber_scaling_finset_sum Finset.univ fun a : σ' => x (d (Sum.inl a)) := by
    show prime_power_fiber_scaling_finset_sum _ _ = _
    refine finset_sum_character_congr_1 fun a _ => ?_
    simp only [x, hζ]
    rfl
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have h_loc_18716 : ∀ b : σ'', dist (x0 (d (Sum.inr b))) (x (d (Sum.inr b))) ≤ 1 / Real.sqrt sc.T := by
    intro b
    have hb := siegel_coordinate_norm_bound (hP0 b) (good (d (Sum.inr b))) _ (h_loc_20584 (d (Sum.inr b)))
    simp only [x0, Equiv.symm_apply_apply, Sum.elim_inr]
    rw [dist_comm]
    exact hb
  have hsum : ∑ α, dist (x0 α) (x α) ≤ (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) := by
    rw [← Equiv.sum_comp d, Fintype.sum_sum_type]
    have hl : ∀ a : σ', dist (x0 (d (Sum.inl a))) (x (d (Sum.inl a))) = 0 := by
      intro a
      simp [x0]
    simp only [hl, Finset.sum_const_zero, zero_add]
    calc ∑ b : σ'', dist (x0 (d (Sum.inr b))) (x (d (Sum.inr b)))
        ≤ ∑ _b : σ'', 1 / Real.sqrt sc.T := Finset.sum_le_sum fun b _ => h_loc_18716 b
      _ = (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Fintype.card σ : ℝ) = Fintype.card σ' + Fintype.card σ'' := by
    rw [← Fintype.card_congr d, Fintype.card_sum]
    push_cast
    ring
  have h1 : ε * Real.sqrt (Fintype.card σ') ≤ ε * Real.sqrt (Fintype.card σ) := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hε
    rw [hcard]
    linarith [(Nat.cast_nonneg (Fintype.card σ'') : (0 : ℝ) ≤ _)]
  have h2 : (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) ≤
      (Fintype.card σ'' : ℝ) / Real.sqrt sc.T * Real.sqrt (Fintype.card σ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ'') with hb | hb
    · simp [hb]
    · have hn : 1 ≤ Real.sqrt (Fintype.card σ) := by
        rw [Real.one_le_sqrt, hcard]
        have : (1 : ℝ) ≤ Fintype.card σ'' := by exact_mod_cast hb
        linarith [(Nat.cast_nonneg (Fintype.card σ') : (0 : ℝ) ≤ _)]
      calc (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T)
          = (Fintype.card σ'' : ℝ) / Real.sqrt sc.T * 1 := by ring
        _ ≤ (Fintype.card σ'' : ℝ) / Real.sqrt sc.T * Real.sqrt (Fintype.card σ) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
  show dist (st.y.Y X') (prime_power_fiber_scaling_finset_sum Finset.univ x) ≤ _
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings] at h_loc_19040
  calc dist (st.y.Y X') (prime_power_fiber_scaling_finset_sum Finset.univ x)
      ≤ dist (st.y.Y X') (prime_power_fiber_scaling_finset_sum Finset.univ x0) + dist (prime_power_fiber_scaling_finset_sum Finset.univ x0) (prime_power_fiber_scaling_finset_sum Finset.univ x) :=
        dist_triangle _ _ _
    _ ≤ ε * Real.sqrt (Fintype.card σ') + (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) := by
        refine add_le_add ?_ ((dist_finset_sum_le_sum_dist_3 _ _ _).trans hsum)
        rw [e1]
        exact h_loc_19040
    _ ≤ (ε + (Fintype.card σ'' : ℝ) / Real.sqrt sc.T) * Real.sqrt (Fintype.card σ) := by
        rw [add_mul]
        exact add_le_add h1 h2

end ExtendedRiemannHypothesis_1.FiniteEntropy_1.ModularMeasureBounds_1
