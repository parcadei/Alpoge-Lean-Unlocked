module

public import P.ExistsUniformWitnesses_M41636
public import P.ScaledPairSumEqIff_M89896
public import P.PairedIntegralsEqDiagonal_M76592
public import P.ExistsBoundAfterMatrixMap_M53872

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace Ari_102.FiniteConfigurations.PeriodMatrix

variable {I I' : Finset indexed_three_by_three_matrix} {x x' : configuration_space indexed_three_by_three_matrix} {j : ℕ} {E E' : Finset ℝ}

private theorem configuration_level_erase (h : configuration_level_condition x E) (h' : configuration_level_condition x E') {e : ℝ} (he : e ∉ E') :
    configuration_level_condition x (E.erase e) := by
  refine ⟨fun u hu => h.1 u (mem_of_mem_erase hu), fun s t hs hst H => ?_⟩
  have hE : ∀ u ∈ E, u ≠ e → u < s ∨ t ≤ u := fun u hu eva_108 => H u (mem_erase.2 ⟨eva_108, hu⟩)
  by_cases combine_arithmetic_bounds : e < s ∨ t ≤ e
  · exact h.2 s t hs hst fun u hu => if hu' : u = e then hu' ▸ combine_arithmetic_bounds else hE u hu hu'
  obtain ⟨lie_weight_generator, het⟩ : s ≤ e ∧ e < t := by simpa [not_or] using combine_arithmetic_bounds
  obtain ⟨e', lie_bracket_eq_zero_of_ne, stable_subspace_of_commuting_span⟩ := exists_min_image ((insert t E').filter (e < ·)) id ⟨t, by simp [het]⟩
  have hee' : e < e' := (mem_filter.1 lie_bracket_eq_zero_of_ne).2
  have h_le_4284 : e' ≤ t := stable_subspace_of_commuting_span t (by simp [het])
  have h₁ : x s = x e := h.2 s e hs lie_weight_generator fun u hu =>
    if hu' : u = e then .inr hu'.ge else (hE u hu hu').imp_right (het.le.trans ·)
  have h₂ : x e = x e' := h'.2 e e' (hs.trans_le lie_weight_generator) hee'.le fun u hu =>
    (lt_or_gt_of_ne fun H : u = e => he (H ▸ hu)).imp_right fun H => stable_subspace_of_commuting_span u (by simp [hu, H])
  have h₃ : x e' = x t := h.2 e' t (hs.trans_le (lie_weight_generator.trans hee'.le)) h_le_4284 fun u hu =>
    if hu' : u = e then .inl (hu' ▸ hee') else (hE u hu hu').imp_left (·.trans_le (lie_weight_generator.trans hee'.le))
  exact h₁.trans (h₂.trans h₃)

open Classical in
private theorem configuration_level_filter_essential (E : Finset ℝ) (h : configuration_level_condition x E) :
    configuration_level_condition x (E.filter fun e => ∀ E', configuration_level_condition x E' → e ∈ E') := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases szp_100 : ∀ e ∈ E, ∀ E', configuration_level_condition x E' → e ∈ E'
    · rwa [filter_true_of_mem szp_100]
    push Not at szp_100
    obtain ⟨e, heE, E', hle_121, he⟩ := szp_100
    have := ih (E.erase e) (erase_ssubset heE) (configuration_level_erase h hle_121 he)
    rwa [filter_erase, erase_eq_of_notMem] at this
    exact fun H => he ((mem_filter.1 H).2 E' hle_121)

theorem configuration_level_uniform (h : configuration_level_condition x E) : configuration_level_condition x (exists_uniform_witnesses x) := by
  have h' : ∃ E, configuration_level_condition x E := ⟨E, h⟩
  rw [exists_uniform_witnesses, dite_eq_left h']
  exact configuration_level_filter_essential _ h'.choose_spec

theorem configuration_level_of_eventual (hx : x.EventualResidueModel) : configuration_level_condition x (exists_uniform_witnesses x) := configuration_level_uniform (exists_configuration_levels hx).choose_spec

theorem witnesses_subset_level (h : configuration_level_condition x E) : exists_uniform_witnesses x ⊆ E := by
  classical
  intro e he
  rw [exists_uniform_witnesses, dite_eq_left ⟨E, h⟩] at he
  exact (mem_filter.1 he).2 E h

theorem pos_of_mem_uniform_witnesses {e : ℝ} (he : e ∈ exists_uniform_witnesses x) : 0 < e := by
  by_cases h : ∃ E, configuration_level_condition x E
  · exact (configuration_level_uniform h.choose_spec).1 e he
  · simp [exists_uniform_witnesses, dite_eq_right h] at he

theorem configuration_eq_top {t : ℝ} (ht : 0 < t) : (configuration_space.exists_bounded_local_ideal_expansion : configuration_space indexed_three_by_three_matrix) t = ⊤ := by
  simp [configuration_space.exists_bounded_local_ideal_expansion, configuration_space.F, ht.not_ge]

theorem base_configuration_witnesses_empty : exists_uniform_witnesses configuration_space.exists_bounded_local_ideal_expansion = ∅ :=
  subset_empty.1 (witnesses_subset_level ⟨by simp, fun _ _ hs hst _ => by rw [configuration_eq_top hs, configuration_eq_top (hs.trans_le hst)]⟩)

theorem base_configuration_statistic_zero : configuration_statistic configuration_space.exists_bounded_local_ideal_expansion I j = 0 := by
  rw [configuration_statistic, setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun t ht => by
    simp only [configuration_eq_top ht, relation_bound_top]]
  simp

private theorem configuration_levels_scale (h : configuration_level_condition x E) {y : ℝ} (hy : 0 < y) :
    configuration_level_condition (x.eval_weighted_homogeneous_scale y) (E.image (y * ·)) := by
  refine ⟨fun u hu => ?_, fun s t hs hst H => ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hu
    exact mul_pos hy (h.1 e he)
  · refine h.2 _ _ (div_pos hs hy) (by gcongr) fun e he => ?_
    rw [lt_div_iff₀' hy, div_le_iff₀' hy]
    exact H _ (mem_image_of_mem _ he)

theorem mem_uniform_witnesses_scale_iff (hx : x.EventualResidueModel) {y : ℝ} (hy : 0 < y) {e : ℝ} : y * e ∈ exists_uniform_witnesses (x.eval_weighted_homogeneous_scale y) ↔ e ∈ exists_uniform_witnesses x := by
  have h₁ := configuration_levels_scale (configuration_level_of_eventual hx) hy
  have h₂ := configuration_levels_scale (configuration_level_uniform h₁) (inv_pos.2 hy)
  have hx' : (x.eval_weighted_homogeneous_scale y).eval_weighted_homogeneous_scale y⁻¹ = x := funext fun t => by
    rw [configuration_space.eval_weighted_homogeneous_scale, configuration_space.eval_weighted_homogeneous_scale, div_inv_eq_mul, mul_div_cancel_right₀ _ hy.ne']
  rw [hx'] at h₂
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e', lie_bracket_eq_zero_of_ne, h'⟩ := mem_image.1 (witnesses_subset_level h₁ h)
    exact mul_left_cancel₀ hy.ne' h' ▸ lie_bracket_eq_zero_of_ne
  · obtain ⟨e', lie_bracket_eq_zero_of_ne, rfl⟩ := mem_image.1 (witnesses_subset_level h₂ h)
    rwa [mul_inv_cancel_left₀ hy.ne']

theorem configuration_statistic_scale {y : ℝ} (hy : 0 < y) : configuration_statistic (x.eval_weighted_homogeneous_scale y) I j = y * configuration_statistic x I j := by
  have h := integral_comp_mul_right_Ioi (fun t => relation_term_bound (x t) I j) 0 (inv_pos.2 hy)
  simp only [zero_mul, inv_inv, smul_eq_mul] at h
  simp only [configuration_statistic, configuration_space.eval_weighted_homogeneous_scale, div_eq_mul_inv _ y, h]
  ring

theorem exists_additive_lp_isometry (hE : ∀ e ∈ E, 0 < e) : ∃ (n : ℕ) (e : Fin (n + 1) → ℝ), StrictMono e ∧ e 0 = 0 ∧
    univ.image (fun α : Fin n => e α.succ) = E := by
  refine ⟨#E, Fin.cons 0 (E.orderEmbOfFin rfl), ?_, rfl, ?_⟩
  · exact Fin.strictMono_cons.2 ⟨fun α => hE _ (E.orderEmbOfFin_mem rfl α), (E.orderEmbOfFin rfl).strictMono⟩
  · simp only [Fin.cons_succ]
    exact E.image_orderEmbOfFin_univ rfl

theorem coordinate_weight_pos_1 (j : ℕ) : 0 < det_scaled_evaluations_eq_smul j := by unfold det_scaled_evaluations_eq_smul; positivity

theorem coefficient_vector_sq (j : ℕ) : det_scaled_evaluations_eq_smul j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem tendsto_linear_coeff_mul_zero : Tendsto (fun j : ℕ => det_scaled_evaluations_eq_smul j * (j + 1)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two (α := ℝ))).comp (tendsto_add_atTop_nat 1)
  have h' := (h.const_mul 4).sqrt
  rw [mul_zero, Real.sqrt_zero] at h'
  refine h'.congr fun j => ?_
  rw [Real.sqrt_eq_iff_mul_self_eq (by simp only [Function.comp]; positivity) (by have := coordinate_weight_pos_1 j; positivity),
    ← sq, mul_pow, coefficient_vector_sq]
  simp only [Function.comp]
  push_cast
  field_simp
  ring

theorem tendsto_linear_coefficient_zero : Tendsto det_scaled_evaluations_eq_smul atTop (𝓝 0) :=
  squeeze_zero (fun j => (coordinate_weight_pos_1 j).le)
    (fun j => le_mul_of_one_le_right (coordinate_weight_pos_1 j).le (le_add_of_nonneg_left j.cast_nonneg)) tendsto_linear_coeff_mul_zero

theorem add_apply_of_pos {t : ℝ} (ht : 0 < t) : x.add x' t = x t ⊓ x' t := ite_eq_right ht.not_ge

theorem filtration_of_disjoint_union (hd : Disjoint I I') (hx : configuration_constraint I x) (hx' : configuration_constraint I' x') : ∃ C : ℝ, ∀ j, #(I ∪ I') ≤ j →
    |configuration_statistic (x.add x') (I ∪ I') j - (configuration_statistic x I j + configuration_statistic x' I' j)| ≤ C * (det_scaled_evaluations_eq_smul j * (j + 1)) := by
  obtain ⟨C, hC⟩ := relation_term_bound_add I I' hd
  have hp := (hx.add hx').1.1
  have hE : ∀ e ∈ exists_uniform_witnesses x ∪ exists_uniform_witnesses x' ∪ exists_uniform_witnesses (x.add x'), 0 < e := fun e he => by
    simp only [mem_union] at he
    rcases he with (he | he) | he <;> exact pos_of_mem_uniform_witnesses he
  obtain ⟨n, e, he, h0, h_loc_18923⟩ := exists_additive_lp_isometry hE
  refine ⟨(∑ α : Fin n, (e α.succ - e α.castSucc)) * C / 2, fun j hj => ?_⟩
  rw [configuration_statistic_eq_half hp e he h0 (h_loc_18923 ▸ (configuration_level_of_eventual hp).mono subset_union_right hE),
    configuration_statistic_eq_half hx.1.1 e he h0 (h_loc_18923 ▸ (configuration_level_of_eventual hx.1.1).mono (subset_union_left.trans subset_union_left) hE),
    configuration_statistic_eq_half hx'.1.1 e he h0
      (h_loc_18923 ▸ (configuration_level_of_eventual hx'.1.1).mono (subset_union_right.trans subset_union_left) hE),
    ← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib, abs_mul, abs_of_pos (half_pos (coordinate_weight_pos_1 j))]
  calc _ ≤ det_scaled_evaluations_eq_smul j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (C * (j + 1)) := by
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ => ?_))
          (half_pos (coordinate_weight_pos_1 j)).le
        have hα : 0 < e α.succ := h0 ▸ he α.succ_pos
        have exists_square_parameter_configuration : 0 ≤ e α.succ - e α.castSucc := sub_nonneg.2 (he α.castSucc_lt_succ).le
        obtain ⟨h₁, h₂⟩ := hC j hj _ _ (hx.2.pos _ hα) (hx'.2.pos _ hα)
        rw [← mul_add, ← mul_sub, abs_mul, abs_of_nonneg exists_square_parameter_configuration, add_apply_of_pos hα, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 h₁)]
        exact mul_le_mul_of_nonneg_left (by linarith) exists_square_parameter_configuration
    _ = _ := by rw [← sum_mul]; ring

theorem configuration_weightless_point_mass (I : Finset indexed_three_by_three_matrix) (j : ℕ) (x : configuration_space indexed_three_by_three_matrix) (E : Finset ℝ) :
    WeightlessPointMass (configuration_transfer I j x E) fun ω => Option.rec ω fun e => ω.scaled_pair_sum (x e) where
  one _ := by classical exact ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero _ _ h := by
    classical
    refine ite_eq_right fun H => h (funext ?_)
    rintro (_ | e)
    exacts [H.1, H.2 e]
  wt _ _ := rfl

theorem norm_pair_zero (a : ℝ) : ‖(!₂[a, 0] : double_block_equiv)‖ = |a| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem configuration_cover_le {R : ℝ} (hR : 0 ≤ R) (h : ∀ e ∈ E, |e| ≤ R) : (configuration_transfer I j x E).inv_product_pos_and_le_inv_mul_pow ≤ R * det_scaled_evaluations_eq_smul j := by
  refine Real.iSup_le ?_ (mul_nonneg hR (coordinate_weight_pos_1 j).le)
  rintro (_ | e)
  · exact norm_zero.trans_le (mul_nonneg hR (coordinate_weight_pos_1 j).le)
  · refine (norm_pair_zero _).trans_le ?_
    rw [abs_mul, abs_of_pos (coordinate_weight_pos_1 j)]
    exact mul_le_mul_of_nonneg_right (h e e.2) (coordinate_weight_pos_1 j).le

theorem valuation_cover_tendsto_zero (I : Finset indexed_three_by_three_matrix) (x : configuration_space indexed_three_by_three_matrix) :
    Tendsto (fun j => (configuration_valuation_transfer I j x).inv_product_pos_and_le_inv_mul_pow) atTop (𝓝 0) := by
  have h := tendsto_linear_coefficient_zero.const_mul (∑ e ∈ exists_uniform_witnesses x, |e|)
  rw [mul_zero] at h
  exact squeeze_zero (fun j => Moc_101.valuation_cover_nonneg _) (fun j => configuration_cover_le (sum_nonneg fun _ _ => abs_nonneg _)
    fun e he => single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he) h

private theorem integral_data_of_injective {e : Moc_101 (CMFieldProperties_1 I j)} {ψ} (he : WeightlessPointMass e ψ) (hd : ∀ l, e.d l = 0) (hw : e.wei_121 = 0)
    (l₀ : e.L) (h₀ : ∀ ω ω', ψ ω l₀ = ψ ω' l₀ → ω = ω') : e.Int_103 :=
  ⟨weight_condition_of_fiber_comparison he (WeightlessPointMass.finite_family_of_curried_bounds _) (fun l => .inl (hd l)) (fun l _ _ h => by rw [h () (hd l).symm]) hw.le,
    weight_condition_of_fiber_comparison (WeightlessPointMass.finite_family_of_curried_bounds _) he (fun _ => .inl rfl) (fun _ _ _ h => h₀ _ _ (h l₀ (hd l₀))) hw.ge⟩

theorem configuration_integral_poly_data : (configuration_valuation_transfer I j configuration_space.exists_bounded_local_ideal_expansion).Int_103 := by
  refine integral_data_of_injective (configuration_weightless_point_mass _ _ _ _) ?_ (neg_eq_zero.2 base_configuration_statistic_zero) none fun _ _ h => h
  rintro (_ | ⟨e, he⟩)
  · rfl
  · simp [base_configuration_witnesses_empty] at he

theorem valuation_transfer_equiv_transpose : (configuration_valuation_transfer I j x).flat_condition_transpose.Eqv (configuration_valuation_transfer I j x) := by
  have hd : ∀ l, (configuration_valuation_transfer I j x).flat_condition_transpose.d l = (configuration_valuation_transfer I j x).d l := by
    rintro (_ | e) <;> ext i <;> fin_cases i <;> simp [Moc_101.flat_condition_transpose, configuration_valuation_transfer, configuration_transfer, dual_block]
  exact ⟨weight_condition_of_fiber_comparison (configuration_weightless_point_mass _ _ _ _).flat_condition_transpose (configuration_weightless_point_mass _ _ _ _) (fun l => .inr ⟨l, (hd l).symm⟩)
      (fun l _ _ h => h l (hd l).symm) le_rfl,
    weight_condition_of_fiber_comparison (configuration_weightless_point_mass _ _ _ _) (configuration_weightless_point_mass _ _ _ _).flat_condition_transpose (fun l => .inr ⟨l, hd l⟩) (fun l _ _ h => h l (hd l)) le_rfl⟩

theorem valuation_transfer_scale_equiv (hx : x.EventualResidueModel) {y : ℝ} (hy : 0 ≤ y) : (configuration_valuation_transfer I j (configuration_condition_transform x y)).Eqv ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale y) := by
  rcases hy.eq_or_lt with rfl | hy
  · have h : ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale 0).Int_103 :=
      integral_data_of_injective ((configuration_weightless_point_mass _ _ _ _).eval_weighted_homogeneous_scale 0) (fun l => zero_smul ℝ _) (zero_mul _) none fun _ _ h => h
    rw [configuration_condition_transform, ite_eq_left le_rfl]
    exact ⟨configuration_integral_poly_data.1.trans h.2, h.1.trans configuration_integral_poly_data.2⟩
  rw [configuration_condition_transform, ite_eq_right hy.not_ge]
  have hw : (configuration_valuation_transfer I j (x.eval_weighted_homogeneous_scale y)).wei_121 = ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale y).wei_121 :=
    (congrArg Neg.neg (configuration_statistic_scale hy)).trans (mul_neg _ _).symm
  have hd : ∀ (e : exists_uniform_witnesses x) (e' : exists_uniform_witnesses (x.eval_weighted_homogeneous_scale y)), y * e = e' →
      ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale y).d (some e) = (configuration_valuation_transfer I j (x.eval_weighted_homogeneous_scale y)).d (some e') := fun e e' h => by
    ext i
    fin_cases i <;> simp [Moc_101.eval_weighted_homogeneous_scale, configuration_valuation_transfer, configuration_transfer, ← h, mul_assoc]
  have hx' : ∀ (e e' : ℝ), y * e = e' → x.eval_weighted_homogeneous_scale y e' = x e := fun e e' h => by
    rw [← h, configuration_space.eval_weighted_homogeneous_scale, mul_div_cancel_left₀ _ hy.ne']
  have h₀ : ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale y).d none = 0 := smul_zero y
  have down : ∀ e' : exists_uniform_witnesses (x.eval_weighted_homogeneous_scale y), ∃ e : exists_uniform_witnesses x, y * e = e' := fun e' =>
    have h : y * (e' / y) = e' := mul_div_cancel₀ _ hy.ne'
    ⟨⟨e' / y, (mem_uniform_witnesses_scale_iff hx hy).1 (h.symm ▸ e'.2)⟩, h⟩
  refine ⟨weight_condition_of_fiber_comparison (configuration_weightless_point_mass _ _ _ _) ((configuration_weightless_point_mass _ _ _ _).eval_weighted_homogeneous_scale y) ?_ ?_ hw.le,
    weight_condition_of_fiber_comparison ((configuration_weightless_point_mass _ _ _ _).eval_weighted_homogeneous_scale y) (configuration_weightless_point_mass _ _ _ _) ?_ ?_ hw.ge⟩
  · rintro (_ | e')
    · exact .inl rfl
    · exact .inr ⟨some _, hd _ _ (down e').choose_spec⟩
  · rintro (_ | e') ω ω' h
    · exact h none h₀
    · obtain ⟨e, he⟩ := down e'
      change ω.scaled_pair_sum (x.eval_weighted_homogeneous_scale y e') = ω'.scaled_pair_sum (x.eval_weighted_homogeneous_scale y e')
      rw [hx' _ _ he]
      exact h (some e) (hd _ _ he)
  · rintro (_ | e)
    · exact .inl h₀
    · exact .inr ⟨some ⟨_, (mem_uniform_witnesses_scale_iff hx hy).2 e.2⟩, (hd _ _ rfl).symm⟩
  · rintro (_ | e) ω ω' h
    · exact h none h₀.symm
    · change ω.scaled_pair_sum (x e) = ω'.scaled_pair_sum (x e)
      rw [← hx' e _ rfl]
      exact h (some ⟨_, (mem_uniform_witnesses_scale_iff hx hy).2 e.2⟩) (hd _ _ rfl).symm

end Ari_102.FiniteConfigurations.PeriodMatrix
