module

public import P.ExistsAdditiveLpIsometry_M03889
public import P.WeightlessPointMassTransfer_M89696

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.PeriodMatrix

variable {I : Finset indexed_three_by_three_matrix} {x : configuration_space indexed_three_by_three_matrix} {j : ℕ}

theorem relation_term_nonneg (Y : RelationTerm indexed_three_by_three_matrix) : 0 ≤ relation_term_bound Y I j := Real.log_natCast_nonneg _

theorem relation_bound_le_scaled_log_card (Y : RelationTerm indexed_three_by_three_matrix) : relation_term_bound Y I j ≤ 2 ^ j * Real.log (Fintype.card (HomogeneousAdditionLaw I)) := by
  classical
  have h : #(univ.image (CMFieldProperties_1.scaled_pair_sum Y : CMFieldProperties_1 I j → AdmissibleSequenceBounds I j)) ≤ Fintype.card (HomogeneousAdditionLaw I) ^ 2 ^ j :=
    card_image_le.trans ((Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_fun, Fintype.card_fin]))
  have h' : Real.log ((Fintype.card (HomogeneousAdditionLaw I) ^ 2 ^ j : ℕ)) = 2 ^ j * Real.log (Fintype.card (HomogeneousAdditionLaw I)) := by
    push_cast
    rw [Real.log_pow]
    push_cast
    rfl
  rw [← h', relation_term_bound]
  rcases Nat.eq_zero_or_pos #(univ.image (CMFieldProperties_1.scaled_pair_sum Y : CMFieldProperties_1 I j → AdmissibleSequenceBounds I j)) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 h)

private theorem fin_summation_by_parts {n : ℕ} (e : Fin (n + 1) → ℝ) (h0 : e 0 = 0) (L : Fin (n + 2) → ℝ)
    (hL : L (Fin.last _) = 0) : ∑ i, e i * (L i.castSucc - L i.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * L α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, h0, zero_mul, zero_add, Fin.succ_last, hL, mul_zero, add_zero]
  rfl

def derivation_frame_base_change {n : ℕ} (e : Fin n → ℝ) (N : Fin n → ℕ) (j : ℕ) (i : Fin n) : Moc_101 (Fin (N i)) :=
  valuation_transfer_of_weights (Fin (N i)) (fun α => if α ≤ i then e α * det_scaled_evaluations_eq_smul j else 0)
    (-(e i * det_scaled_evaluations_eq_smul j / 2 * Real.log (Fintype.card (Fin (N i)))))

theorem exists_indices_with_log_bound (hx : configuration_constraint I x) : ∃ (n : ℕ) (e : Fin n → ℝ), Monotone e ∧ (∀ i, 0 ≤ e i) ∧ ∀ j, #I ≤ j →
    ∃ (N : Fin n → ℕ) (f : CMFieldProperties_1 I j ≃ ∀ i, Fin (N i)),
      (∀ i, Real.log (N i) ≤ 2 ^ j * Real.log (Fintype.card (HomogeneousAdditionLaw I))) ∧
      (configuration_valuation_transfer I j x).labelled_configuration_relation ((Moc_101.wei_100 (derivation_frame_base_change e N j)).exi_108 f) ∧ (Moc_101.finite_family_of_curried_bounds _).labelled_configuration_relation ((Moc_101.wei_100 (derivation_frame_base_change 0 N j)).exi_108 f) := by
  obtain ⟨n, e, he, h0, hE⟩ := exists_additive_lp_isometry fun e (he : e ∈ exists_uniform_witnesses x) => pos_of_mem_uniform_witnesses he
  refine ⟨n + 1, e, he.monotone, fun i => h0 ▸ he.monotone i.zero_le, fun j hj => ?_⟩
  let Y : Fin (n + 2) → RelationTerm indexed_three_by_three_matrix := Fin.snoc (fun α => x (e α)) ⊤
  have h_exists_169 : ∀ α, Y α.castSucc = x (e α) := Fin.snoc_castSucc _ _
  have h_le_928 : Y (Fin.last _) = ⊤ := Fin.snoc_last _ _
  have h_mem_1528 : Y 0 = ⊥ := (h_exists_169 0).trans (hx.1.2 _ h0.le)
  have hY : Monotone Y := fun a b hab => by
    induction b using Fin.lastCases with
    | last => exact h_le_928 ▸ le_top
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt b.castSucc_lt_last).ne
      rw [h_exists_169, h_exists_169]
      exact hx.2.mono (he.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  obtain ⟨N, f, hN, hf⟩ := linear_independent_of_local_matrix hj Y hY (h_mem_1528 ▸ bot_le) h_le_928
  have det : ∀ e', WeightlessPointMass ((Moc_101.wei_100 (derivation_frame_base_change e' N j)).exi_108 f) fun ω l => f ω l.1 := fun e' =>
    (WeightlessPointMass.wei_100 fun i => weightless_point_mass_transfer _ _ _).exi_108 f
  have word : ∀ {e' ω ω'}, (∀ l, ((Moc_101.wei_100 (derivation_frame_base_change e' N j)).exi_108 f).d l = 0 → f ω l.1 = f ω' l.1) → ω = ω' :=
    fun h => f.injective (funext fun i => h ⟨i, none⟩ rfl)
  have level : ∀ u : exists_uniform_witnesses x, ∃ α : Fin (n + 1), e α = u := fun u =>
    let ⟨α, _, hα⟩ := mem_image.1 (hE.symm ▸ u.2 : (u : ℝ) ∈ univ.image fun α : Fin n => e α.succ)
    ⟨_, hα⟩
  have place : ∀ (u : exists_uniform_witnesses x) (α i : Fin (n + 1)), e α = u → α ≤ i →
      ((Moc_101.wei_100 (derivation_frame_base_change e N j)).exi_108 f).d ⟨i, some α⟩ = (configuration_valuation_transfer I j x).d (some u) := fun u α i hα hi => by
    simp only [Moc_101.exi_108, Moc_101.wei_100, derivation_frame_base_change, valuation_transfer_of_weights, configuration_valuation_transfer, configuration_transfer, Option.elim, hi, ite_true, hα]
  refine ⟨N, f, fun i => ?_, weight_condition_of_fiber_comparison (configuration_weightless_point_mass _ _ _ _) (det e) ?_ ?_ (le_of_eq ?_),
    weight_condition_of_fiber_comparison (WeightlessPointMass.finite_family_of_curried_bounds _) (det 0) (fun _ => .inl rfl) (fun _ _ _ => word) (le_of_eq ?_)⟩
  · linarith [hN i, relation_bound_le_scaled_log_card (I := I) (j := j) (Y i.castSucc), relation_term_nonneg (I := I) (j := j) (Y i.succ)]
  · rintro (_ | u)
    · exact .inl rfl
    · obtain ⟨α, hα⟩ := level u
      exact .inr ⟨_, place u α α hα le_rfl⟩
  · rintro (_ | u) ω ω' h
    · exact word h
    · obtain ⟨α, hα⟩ := level u
      change ω.scaled_pair_sum (x u) = ω'.scaled_pair_sum (x u)
      rw [← hα, ← h_exists_169]
      exact (hf _ ω ω').2 fun i hi => h _ (place u α i hα (Fin.castSucc_le_castSucc_iff.1 hi))
  · change -configuration_statistic x I j = ∑ i, -(e i * det_scaled_evaluations_eq_smul j / 2 * Real.log (Fintype.card (Fin (N i))))
    rw [configuration_statistic_eq_half hx.1.1 e he h0 (hE.symm ▸ configuration_level_of_eventual hx.1.1)]
    simp only [← h_exists_169, Fintype.card_fin, hN]
    rw [← fin_summation_by_parts e h0 (fun i => relation_term_bound (Y i) I j) (by rw [h_le_928, relation_bound_top]), mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  · simp [Moc_101.finite_family_of_curried_bounds, Moc_101.exi_108, Moc_101.wei_100, derivation_frame_base_change, valuation_transfer_of_weights]

private theorem truncated_coefficient_mem_interval {n : ℕ} {e : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (j : ℕ) (i α : Fin n) :
    (if α ≤ i then e α * det_scaled_evaluations_eq_smul j else 0) ∈ Set.Icc 0 (e i * det_scaled_evaluations_eq_smul j) := by
  split_ifs with h
  · exact ⟨mul_nonneg (h0 α) (coordinate_weight_pos_1 j).le, mul_le_mul_of_nonneg_right (he h) (coordinate_weight_pos_1 j).le⟩
  · exact ⟨le_rfl, mul_nonneg (h0 i) (coordinate_weight_pos_1 j).le⟩

private theorem monotone_weight_comparison (F : Flat) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) {n : ℕ} {e e' : Fin n → ℝ}
    (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (lie_bracket_eq_zero_of_ne : Monotone e') (h_loc_23187 : ∀ i, 0 ≤ e' i) {N : Fin n → ℕ}
    [Nonempty (∀ i, Fin (N i))] {C : ℝ} (hN : ∀ i, Real.log (N i) ≤ 2 ^ j * C) :
    (exi_114 s (Moc_101.wei_100 (derivation_frame_base_change e N j)) (Moc_101.wei_100 (derivation_frame_base_change e' N j))).ex F G ≤
      ∏ i, Real.exp ((e' i - e i) ^ 2 / (2 * s) * C / G) := by
  refine (weightless_point_mass_product F hs.le hG (fun i => weightless_point_mass_transfer _ _ _) fun i => weightless_point_mass_transfer _ _ _).trans
    (prod_le_prod₀ (fun i _ => FiniteVariableFamily.ex_nonneg _ _ _) fun i _ => ?_)
  have : Nonempty (Fin (N i)) := Nonempty.map (fun f : ∀ i, Fin (N i) => f i) inferInstance
  refine (bounded_weight_comparison F (mul_nonneg (h0 i) (coordinate_weight_pos_1 j).le) (mul_nonneg (h_loc_23187 i) (coordinate_weight_pos_1 j).le)
    (truncated_coefficient_mem_interval he h0 j i) (truncated_coefficient_mem_interval lie_bracket_eq_zero_of_ne h_loc_23187 j i) hs hG).trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hG.le))
  rw [Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (hN i) (by positivity)).trans_eq ?_
  rw [← sub_mul, mul_pow, coefficient_vector_sq]
  field_simp
  ring

private theorem configuration_transfer_error_le (F : Flat) (hx : configuration_constraint I x) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) : ∃ B, ∀ j, #I ≤ j →
    (exi_114 s (Moc_101.finite_family_of_curried_bounds _) (configuration_valuation_transfer I j x)).ex F G ≤ B ∧ (exi_114 s (configuration_valuation_transfer I j x) (Moc_101.finite_family_of_curried_bounds _)).ex F G ≤ B := by
  obtain ⟨n, e, he, h0, h⟩ := exists_indices_with_log_bound hx
  refine ⟨∏ i, Real.exp (e i ^ 2 / (2 * s) * Real.log (Fintype.card (HomogeneousAdditionLaw I)) / G), fun j hj => ?_⟩
  obtain ⟨N, f, hN, h₁, h₂⟩ := h j hj
  have : Nonempty (∀ i, Fin (N i)) := (CMFieldProperties_1.nonempty_blowup_comparison hj).map f
  constructor
  · refine (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (interpolate_congr h₂ h₁) hG).trans ?_
    rw [trace_extension_map_eq]
    simpa using monotone_weight_comparison F hs hG (e := 0) monotone_const (fun _ => le_rfl) he h0 hN
  · refine (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (interpolate_congr h₁ h₂) hG).trans ?_
    rw [trace_extension_map_eq]
    simpa using monotone_weight_comparison F hs hG (e' := 0) he h0 monotone_const (fun _ => le_rfl) hN

theorem configuration_transfer_bound (F : Flat) {x y : configuration_space indexed_three_by_three_matrix} (hx : configuration_constraint I x) (hy : configuration_constraint I y) {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (exi_114 s (configuration_valuation_transfer I j y) (configuration_valuation_transfer I j x)).ex F s ≤ B := by
  obtain ⟨B, hB⟩ := configuration_transfer_error_le F hx (half_pos hs) hs
  obtain ⟨B', hB'⟩ := configuration_transfer_error_le F hy (half_pos hs) hs
  refine ⟨B * B', (eventually_ge_atTop #I).mono fun j hj => ?_⟩
  have h := FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (trace_bound_shift_mul (s / 2) (s / 2) (configuration_valuation_transfer I j y) (configuration_valuation_transfer I j x)) hs
  rw [add_halves, FiniteVariableFamily.exp_mul_of_sq_mul_eq_zero, ex_shift_eq] at h
  exact h.trans (mul_le_mul (hB j hj).1 (hB' j hj).2 (FiniteVariableFamily.ex_nonneg _ _ _) ((FiniteVariableFamily.ex_nonneg _ _ _).trans (hB j hj).1))

end Ari_102.FiniteConfigurations.PeriodMatrix
