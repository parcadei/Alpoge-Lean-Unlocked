module

public import P.ExistsAdditiveLpIsometry_M03889
public import P.WeightlessPointMassTransfer_M89696

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.PeriodMatrix

variable {I : Finset indexed_three_by_three_matrix} {x : configuration_space indexed_three_by_three_matrix} {j : ℕ}

theorem relation_bound_le_scaled_log_card (Y : RelationTerm indexed_three_by_three_matrix) : relation_term_bound Y I j ≤ 2 ^ j * Real.log (Fintype.card (HomogeneousAdditionLaw I)) := by
  have hc : (univ.image (CMFieldProperties_1.scaled_pair_sum (I := I) (j := j) Y)).card ≤ Fintype.card (HomogeneousAdditionLaw I) ^ 2 ^ j :=
    (card_image_le.trans_eq card_univ).trans ((Fintype.card_subtype_le _).trans_eq (by simp))
  have hl := Real.log_pow (Fintype.card (HomogeneousAdditionLaw I) : ℝ) (2 ^ j)
  push_cast at hl
  rw [relation_term_bound, ← hl]
  obtain h | h := Nat.eq_zero_or_pos (univ.image (CMFieldProperties_1.scaled_pair_sum (I := I) (j := j) Y)).card
  · rw [h, Nat.cast_zero, Real.log_zero]; exact_mod_cast Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hc)

private theorem fin_summation_by_parts {n : ℕ} (e : Fin (n + 1) → ℝ) (h0 : e 0 = 0) (L : Fin (n + 2) → ℝ)
    (hL : L (Fin.last _) = 0) : ∑ i, e i * (L i.castSucc - L i.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * L α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ (f := fun i => e i * L i.castSucc),
    Fin.sum_univ_castSucc (f := fun i => e i * L i.succ)]
  simp only [h0, zero_mul, zero_add, Fin.succ_last, hL, mul_zero, add_zero, Fin.succ_castSucc]

def derivation_frame_base_change {n : ℕ} (e : Fin n → ℝ) (N : Fin n → ℕ) (j : ℕ) (i : Fin n) : Moc_101 (Fin (N i)) :=
  valuation_transfer_of_weights (Fin (N i)) (fun α => if α ≤ i then e α * det_scaled_evaluations_eq_smul j else 0)
    (-(e i * det_scaled_evaluations_eq_smul j / 2 * Real.log (Fintype.card (Fin (N i)))))

theorem exists_indices_with_log_bound (hx : configuration_constraint I x) : ∃ (n : ℕ) (e : Fin n → ℝ), Monotone e ∧
    (∀ i, 0 ≤ e i) ∧ ∀ j, #I ≤ j →
    ∃ (N : Fin n → ℕ) (f : CMFieldProperties_1 I j ≃ ∀ i, Fin (N i)),
      (∀ i, Real.log (N i) ≤ 2 ^ j * Real.log (Fintype.card (HomogeneousAdditionLaw I))) ∧
      (configuration_valuation_transfer I j x).labelled_configuration_relation ((Moc_101.wei_100 (derivation_frame_base_change e N j)).exi_108 f) ∧
      (Moc_101.finite_family_of_curried_bounds _).labelled_configuration_relation ((Moc_101.wei_100 (derivation_frame_base_change 0 N j)).exi_108 f) := by
  obtain ⟨n, e, he, he0, hE⟩ := exists_additive_lp_isometry fun _ => pos_of_mem_uniform_witnesses (x := x)
  have hP : x.EventualResidueModel := ⟨I, hx.2⟩
  let Y : Fin (n + 2) → RelationTerm indexed_three_by_three_matrix := Fin.snoc (x ∘ e) ⊤
  have h_exists_169 : ∀ m : Fin (n + 1), Y m.castSucc = x (e m) := fun m => by simp [Y]
  have h_le_4947 : Monotone Y := fun a b hab => by
    induction b using Fin.lastCases with
    | last => simp [Y]
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_le.2 (Fin.castSucc_lt_last b))
      | cast a => rw [h_exists_169, h_exists_169]; exact hx.2.mono (he.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  have h_mem_1528 : Y 0 = ⊥ := by rw [← Fin.castSucc_zero, h_exists_169, he0, hx.1.2 0 le_rfl]
  refine ⟨n + 1, e, he.monotone, fun i => he0 ▸ he.monotone (Fin.zero_le i), fun j hj => ?_⟩
  obtain ⟨N, f, hN, hf⟩ := linear_independent_of_local_matrix hj Y h_le_4947 (h_mem_1528 ▸ bot_le) (by simp [Y])
  have h_loc_17765 : ∀ Z : RelationTerm indexed_three_by_three_matrix, 0 ≤ relation_term_bound Z I j := fun _ => Real.log_natCast_nonneg _
  refine ⟨N, f, fun i => ?_, weight_condition_of_fiber_comparison (configuration_weightless_point_mass I j x (exists_uniform_witnesses x))
    ((WeightlessPointMass.wei_100 fun i => weightless_point_mass_transfer _ _ _).exi_108 f) ?_ ?_ ?_, weight_condition_of_fiber_comparison (WeightlessPointMass.finite_family_of_curried_bounds _)
    ((WeightlessPointMass.wei_100 fun i => weightless_point_mass_transfer _ _ _).exi_108 f) (fun _ => Or.inl rfl)
    (fun _ β β' h => f.injective (funext fun i => h ⟨i, none⟩ rfl)) ?_⟩
  · rw [hN]; linarith [h_loc_17765 (Y i.succ), relation_bound_le_scaled_log_card (I := I) (j := j) (Y i.castSucc)]
  · rintro (_ | ⟨u, hu⟩)
    · exact Or.inl rfl
    obtain ⟨α, -, rfl⟩ := mem_image.1 (hE ▸ hu)
    exact Or.inr ⟨⟨α.succ, some α.succ⟩, by simp [Moc_101.exi_108, Moc_101.wei_100, derivation_frame_base_change, valuation_transfer_of_weights, configuration_valuation_transfer, configuration_transfer]⟩
  · rintro (_ | ⟨u, hu⟩) β β' h
    · exact f.injective (funext fun i => h ⟨i, none⟩ rfl)
    obtain ⟨α, -, rfl⟩ := mem_image.1 (hE ▸ hu)
    show CMFieldProperties_1.scaled_pair_sum _ β = CMFieldProperties_1.scaled_pair_sum _ β'
    rw [← h_exists_169]
    refine (hf _ β β').2 fun i hi => h ⟨i, some α.succ⟩ ?_
    simp [Moc_101.exi_108, Moc_101.wei_100, derivation_frame_base_change, valuation_transfer_of_weights, configuration_valuation_transfer, configuration_transfer, Fin.castSucc_le_castSucc_iff.1 hi]
  · have hs := fin_summation_by_parts e he0 (fun m => relation_term_bound (Y m) I j) (by simp [Y, relation_bound_top])
    simp only [h_exists_169] at hs
    show -configuration_statistic x I j ≤ ∑ i, -(e i * det_scaled_evaluations_eq_smul j / 2 * Real.log (Fintype.card (Fin (N i))))
    rw [configuration_statistic_eq_half hP e he he0 (hE ▸ configuration_level_of_eventual hP), ← hs, mul_sum, ← sum_neg_distrib]
    exact le_of_eq (sum_congr rfl fun i _ => by rw [Fintype.card_fin, hN, h_exists_169]; ring)
  · simp [Moc_101.exi_108, Moc_101.wei_100, derivation_frame_base_change, valuation_transfer_of_weights, Moc_101.finite_family_of_curried_bounds]

private theorem truncated_coefficient_mem_interval {n : ℕ} {e : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (j : ℕ)
    (i α : Fin n) : (if α ≤ i then e α * det_scaled_evaluations_eq_smul j else 0) ∈ Set.Icc 0 (e i * det_scaled_evaluations_eq_smul j) := by
  have hw := (coordinate_weight_pos_1 j).le
  split_ifs with h
  · exact ⟨mul_nonneg (h0 α) hw, mul_le_mul_of_nonneg_right (he h) hw⟩
  · exact ⟨le_rfl, mul_nonneg (h0 i) hw⟩

private theorem monotone_weight_comparison (F : Flat) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) {n : ℕ}
    {e e' : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (lie_bracket_eq_zero_of_ne : Monotone e')
    (h_loc_23187 : ∀ i, 0 ≤ e' i) {N : Fin n → ℕ} [Nonempty (∀ i, Fin (N i))] {C : ℝ}
    (hN : ∀ i, Real.log (N i) ≤ 2 ^ j * C) :
    (exi_114 s (Moc_101.wei_100 (derivation_frame_base_change e N j)) (Moc_101.wei_100 (derivation_frame_base_change e' N j))).ex F G ≤
      ∏ i, Real.exp ((e' i - e i) ^ 2 / (2 * s) * C / G) := by
  refine (weightless_point_mass_product F hs.le hG (fun i => weightless_point_mass_transfer _ _ _) fun i => weightless_point_mass_transfer _ _ _).trans
    (prod_le_prod₀ (fun i _ => FiniteVariableFamily.ex_nonneg _ _ _) fun i _ => ?_)
  have : Nonempty (Fin (N i)) := ⟨Classical.arbitrary (∀ i, Fin (N i)) i⟩
  have hw := (coordinate_weight_pos_1 j).le
  refine (bounded_weight_comparison F (mul_nonneg (h0 i) hw) (mul_nonneg (h_loc_23187 i) hw) (truncated_coefficient_mem_interval he h0 j i)
    (truncated_coefficient_mem_interval lie_bracket_eq_zero_of_ne h_loc_23187 j i) hs hG).trans ?_
  rw [Real.exp_le_exp, Fintype.card_fin]
  refine div_le_div_of_nonneg_right ?_ hG.le
  have hsq : (e' i * det_scaled_evaluations_eq_smul j - e i * det_scaled_evaluations_eq_smul j) ^ 2 = (e' i - e i) ^ 2 * (2 / 2 ^ j) := by
    rw [← sub_mul, mul_pow, coefficient_vector_sq]
  have hN' : Real.log (N i) / 2 ^ j ≤ C := by rw [div_le_iff₀ (by positivity)]; linarith [hN i]
  calc _ = (e' i - e i) ^ 2 / (2 * s) * (Real.log (N i) / 2 ^ j) := by
        rw [hsq]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN' (by positivity)

private theorem configuration_transfer_error_le (F : Flat) (hx : configuration_constraint I x) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) :
    ∃ B, ∀ j, #I ≤ j → (exi_114 s (Moc_101.finite_family_of_curried_bounds _) (configuration_valuation_transfer I j x)).ex F G ≤ B ∧
      (exi_114 s (configuration_valuation_transfer I j x) (Moc_101.finite_family_of_curried_bounds _)).ex F G ≤ B := by
  obtain ⟨n, e, he, h0, hfr⟩ := exists_indices_with_log_bound hx
  refine ⟨∏ i, Real.exp (e i ^ 2 / (2 * s) * Real.log (Fintype.card (HomogeneousAdditionLaw I)) / G),
    fun j hj => ?_⟩
  obtain ⟨N, f, hN, hp, hq⟩ := hfr j hj
  have : Nonempty (∀ i, Fin (N i)) := have := CMFieldProperties_1.nonempty_blowup_comparison hj; ⟨f (Classical.arbitrary _)⟩
  constructor
  · refine ((interpolate_congr hq hp).ex_le_exp_mul F hG).trans ((trace_extension_map_eq F f _ _).trans_le ?_)
    exact (monotone_weight_comparison F hs hG monotone_const (fun _ => le_rfl) he h0 hN).trans_eq (by simp)
  · refine ((interpolate_congr hp hq).ex_le_exp_mul F hG).trans ((trace_extension_map_eq F f _ _).trans_le ?_)
    exact (monotone_weight_comparison F hs hG he h0 monotone_const (fun _ => le_rfl) hN).trans_eq (by simp)

theorem configuration_transfer_bound (F : Flat) {x y : configuration_space indexed_three_by_three_matrix} (hx : configuration_constraint I x) (hy : configuration_constraint I y) {s : ℝ}
    (hs : 0 < s) : ∃ B, ∀ᶠ j in atTop, (exi_114 s (configuration_valuation_transfer I j y) (configuration_valuation_transfer I j x)).ex F s ≤ B := by
  obtain ⟨B, hB⟩ := configuration_transfer_error_le F hx (half_pos hs) hs
  obtain ⟨B', hB'⟩ := configuration_transfer_error_le F hy (half_pos hs) hs
  refine ⟨B * B', (eventually_ge_atTop #I).mono fun j hj => ?_⟩
  have h := trace_bound_shift_mul (s / 2) (s / 2) (configuration_valuation_transfer I j y) (configuration_valuation_transfer I j x)
  rw [add_halves] at h
  refine (h.ex_le_exp_mul F hs).trans ?_
  rw [FiniteVariableFamily.exp_mul_of_sq_mul_eq_zero, ex_shift_eq]
  exact mul_le_mul (hB j hj).1 (hB' j hj).2 (FiniteVariableFamily.ex_nonneg _ _ _)
    ((FiniteVariableFamily.ex_nonneg _ _ _).trans (hB j hj).1)

end Ari_102.FiniteConfigurations.PeriodMatrix
