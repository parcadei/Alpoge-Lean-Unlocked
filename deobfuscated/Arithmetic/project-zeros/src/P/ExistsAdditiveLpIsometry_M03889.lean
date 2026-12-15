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
  refine ⟨fun f hf => h.1 f (mem_of_mem_erase hf), fun s t hs hst hE => ?_⟩
  by_cases hout : e < s ∨ t ≤ e
  · refine h.2 s t hs hst fun f hf => ?_
    by_cases hfe : f = e
    · exact hfe ▸ hout
    · exact hE f (mem_erase.2 ⟨hfe, hf⟩)
  push Not at hout
  obtain ⟨e', lie_bracket_eq_zero_of_ne, stable_subspace_of_commuting_span⟩ := ((insert t E').filter (e < ·)).exists_min_image id
    ⟨t, mem_filter.2 ⟨mem_insert_self _ _, hout.2⟩⟩
  obtain ⟨h_arg_11873, hee'⟩ := mem_filter.1 lie_bracket_eq_zero_of_ne
  have h_le_4284 : e' ≤ t := stable_subspace_of_commuting_span t (mem_filter.2 ⟨mem_insert_self _ _, hout.2⟩)
  have h1 : x s = x e := h.2 s e hs hout.1 fun f hf => by
    by_cases hfe : f = e
    · exact Or.inr hfe.ge
    · exact (hE f (mem_erase.2 ⟨hfe, hf⟩)).imp_right fun htf => hout.2.le.trans htf
  have h2 : x e = x e' := h'.2 e e' (hs.trans_le hout.1) hee'.le fun f hf => by
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hf he) with hfe | hfe
    · exact Or.inl hfe
    · exact Or.inr (stable_subspace_of_commuting_span f (mem_filter.2 ⟨mem_insert_of_mem hf, hfe⟩))
  have h3 : x e' = x t := h.2 e' t (hs.trans_le (hout.1.trans hee'.le)) h_le_4284 fun f hf => by
    by_cases hfe : f = e
    · exact Or.inl (hfe ▸ hee')
    · exact (hE f (mem_erase.2 ⟨hfe, hf⟩)).imp_left fun pairing_sub_left => pairing_sub_left.trans_le (hout.1.trans hee'.le)
  rw [h1, h2, h3]

open Classical in
private theorem configuration_level_filter_essential (E : Finset ℝ) (h : configuration_level_condition x E) :
    configuration_level_condition x (E.filter fun e => ∀ E', configuration_level_condition x E' → e ∈ E') := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases szp_100 : ∀ e ∈ E, ∀ E', configuration_level_condition x E' → e ∈ E'
    · rwa [filter_true_of_mem szp_100]
    push Not at szp_100
    obtain ⟨e, heE, E', hle_121, he⟩ := szp_100
    have := ih _ (erase_ssubset heE) (configuration_level_erase h hle_121 he)
    have eva_108 : e ∉ E.filter fun e => ∀ E', configuration_level_condition x E' → e ∈ E' :=
      fun hm => he ((mem_filter.1 hm).2 E' hle_121)
    rwa [filter_erase, erase_eq_of_notMem eva_108] at this

theorem configuration_level_uniform (h : configuration_level_condition x E) : configuration_level_condition x (exists_uniform_witnesses x) := by
  have hex : ∃ E, configuration_level_condition x E := ⟨E, h⟩
  rw [exists_uniform_witnesses, dite_eq_left_of_eq_true (eq_true hex)]
  exact configuration_level_filter_essential _ hex.choose_spec

theorem configuration_level_of_eventual (hx : x.EventualResidueModel) : configuration_level_condition x (exists_uniform_witnesses x) :=
  configuration_level_uniform (exists_configuration_levels hx).choose_spec

open Classical in
theorem witnesses_subset_level (h : configuration_level_condition x E) : exists_uniform_witnesses x ⊆ E := by
  intro e he
  rw [exists_uniform_witnesses, dite_eq_left_of_eq_true (eq_true ⟨E, h⟩)] at he
  exact (mem_filter.1 he).2 E h

open Classical in
theorem pos_of_mem_uniform_witnesses {e : ℝ} (he : e ∈ exists_uniform_witnesses x) : 0 < e := by
  rw [exists_uniform_witnesses] at he
  split_ifs at he with h
  · exact h.choose_spec.1 e (mem_filter.1 he).1
  · simp at he

theorem configuration_eq_top {t : ℝ} (ht : 0 < t) : (configuration_space.exists_bounded_local_ideal_expansion : configuration_space indexed_three_by_three_matrix) t = ⊤ := by
  simp [configuration_space.exists_bounded_local_ideal_expansion, configuration_space.F, not_le.2 ht]

theorem base_configuration_witnesses_empty : exists_uniform_witnesses configuration_space.exists_bounded_local_ideal_expansion = ∅ :=
  subset_empty.1 <| witnesses_subset_level ⟨by simp, fun s t hs hst _ => by
    rw [configuration_eq_top hs, configuration_eq_top (hs.trans_le hst)]⟩

theorem base_configuration_statistic_zero : configuration_statistic configuration_space.exists_bounded_local_ideal_expansion I j = 0 := by
  rw [configuration_statistic, setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by
    rw [configuration_eq_top ht, relation_bound_top]]
  simp

private theorem configuration_levels_scale (h : configuration_level_condition x E) {y : ℝ} (hy : 0 < y) :
    configuration_level_condition (x.eval_weighted_homogeneous_scale y) (E.image (y * ·)) := by
  refine ⟨by simpa using fun e he => mul_pos hy (h.1 e he), fun s t hs hst hE => ?_⟩
  refine h.2 (s / y) (t / y) (div_pos hs hy) (div_le_div_of_nonneg_right hst hy.le) fun e he => ?_
  rcases hE (y * e) (mem_image_of_mem _ he) with h' | h'
  · exact Or.inl ((lt_div_iff₀' hy).2 h')
  · exact Or.inr ((div_le_iff₀' hy).2 h')

theorem mem_uniform_witnesses_scale_iff (hx : x.EventualResidueModel) {y : ℝ} (hy : 0 < y) {e : ℝ} :
    y * e ∈ exists_uniform_witnesses (x.eval_weighted_homogeneous_scale y) ↔ e ∈ exists_uniform_witnesses x := by
  have hb := configuration_levels_scale (configuration_level_of_eventual hx) hy
  have hlo_120 : (x.eval_weighted_homogeneous_scale y).eval_weighted_homogeneous_scale y⁻¹ = x := by
    funext t
    simp only [configuration_space.eval_weighted_homogeneous_scale, div_inv_eq_mul, mul_div_assoc, div_self hy.ne', mul_one]
  constructor
  · intro he
    obtain ⟨f, hf, hfe⟩ := mem_image.1 (witnesses_subset_level hb he)
    rwa [mul_left_cancel₀ hy.ne' hfe] at hf
  · intro he
    have hb' := configuration_levels_scale (configuration_level_uniform hb) (inv_pos.2 hy)
    rw [hlo_120] at hb'
    obtain ⟨f, hf, hfe⟩ := mem_image.1 (witnesses_subset_level hb' he)
    rwa [← hfe, mul_inv_cancel_left₀ hy.ne']

theorem configuration_statistic_scale {y : ℝ} (hy : 0 < y) : configuration_statistic (x.eval_weighted_homogeneous_scale y) I j = y * configuration_statistic x I j := by
  have := integral_comp_mul_right_Ioi (fun t => relation_term_bound (x t) I j) 0 (inv_pos.2 hy)
  simp only [zero_mul, inv_inv, smul_eq_mul] at this
  simp only [configuration_statistic, configuration_space.eval_weighted_homogeneous_scale, div_eq_mul_inv, this]
  ring

theorem exists_additive_lp_isometry (hE : ∀ e ∈ E, 0 < e) : ∃ (n : ℕ) (e : Fin (n + 1) → ℝ),
    StrictMono e ∧ e 0 = 0 ∧ univ.image (fun α : Fin n => e α.succ) = E := by
  refine ⟨_, Fin.cons 0 (E.orderEmbOfFin rfl), Fin.strictMono_cons.2
    ⟨fun α => hE _ (orderEmbOfFin_mem _ _ _), (E.orderEmbOfFin rfl).strictMono⟩, rfl, ?_⟩
  simp [image_orderEmbOfFin_univ]

theorem coordinate_weight_pos_1 (j : ℕ) : 0 < det_scaled_evaluations_eq_smul j := Real.sqrt_pos.2 (by positivity)

theorem coefficient_vector_sq (j : ℕ) : det_scaled_evaluations_eq_smul j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem tendsto_linear_coeff_mul_zero : Tendsto (fun j : ℕ => det_scaled_evaluations_eq_smul j * (j + 1)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).comp
    (tendsto_add_atTop_nat 1)).const_mul 4
  rw [mul_zero] at h
  have h' := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h'
  refine h'.congr fun j => ?_
  simp only [Function.comp_apply]
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by have := coordinate_weight_pos_1 j; positivity), mul_pow, coefficient_vector_sq]
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem tendsto_linear_coefficient_zero : Tendsto det_scaled_evaluations_eq_smul atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_linear_coeff_mul_zero
    (fun j => (coordinate_weight_pos_1 j).le) fun j => le_mul_of_one_le_right (coordinate_weight_pos_1 j).le (by simp)

theorem add_apply_of_pos {t : ℝ} (ht : 0 < t) : x.add x' t = x t ⊓ x' t :=
  by simp [configuration_space.add, not_le.2 ht]

theorem filtration_of_disjoint_union (hd : Disjoint I I') (hx : configuration_constraint I x) (hx' : configuration_constraint I' x') : ∃ C : ℝ, ∀ j,
    #(I ∪ I') ≤ j → |configuration_statistic (x.add x') (I ∪ I') j - (configuration_statistic x I j + configuration_statistic x' I' j)| ≤
      C * (det_scaled_evaluations_eq_smul j * (j + 1)) := by
  obtain ⟨C, hC⟩ := relation_term_bound_add I I' hd
  have hp : (x.add x').EventualResidueModel := ⟨_, (hx.add hx').2⟩
  have hpos : ∀ e ∈ exists_uniform_witnesses x ∪ exists_uniform_witnesses x' ∪ exists_uniform_witnesses (x.add x'), 0 < e := by
    simp only [mem_union]
    rintro e ((h | h) | h) <;> exact pos_of_mem_uniform_witnesses h
  obtain ⟨n, e, hmono, h0, h_loc_2541⟩ := exists_additive_lp_isometry hpos
  have hb : ∀ z : configuration_space indexed_three_by_three_matrix, z.EventualResidueModel → exists_uniform_witnesses z ⊆ exists_uniform_witnesses x ∪ exists_uniform_witnesses x' ∪ exists_uniform_witnesses (x.add x') →
      configuration_level_condition z (univ.image fun α : Fin n => e α.succ) := fun z hz hs =>
    h_loc_2541 ▸ (configuration_level_of_eventual hz).mono hs hpos
  have hxp : x.EventualResidueModel := ⟨I, hx.2⟩
  have h_loc_19688 : x'.EventualResidueModel := ⟨I', hx'.2⟩
  refine ⟨(∑ α : Fin n, (e α.succ - e α.castSucc)) * C / 2, fun j hj => ?_⟩
  rw [configuration_statistic_eq_half hp e hmono h0 (hb _ hp (by intro; simp +contextual)),
    configuration_statistic_eq_half hxp e hmono h0 (hb _ hxp (by intro; simp +contextual)),
    configuration_statistic_eq_half h_loc_19688 e hmono h0 (hb _ h_loc_19688 (by intro; simp +contextual)),
    ← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib, abs_mul,
    abs_of_pos (by have := coordinate_weight_pos_1 j; positivity)]
  have exists_square_parameter_configuration : ∀ α : Fin n, 0 ≤ e α.succ - e α.castSucc := fun α =>
    sub_nonneg.2 (hmono.monotone (Fin.castSucc_le_succ α))
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ =>
    (?_ : _ ≤ (e α.succ - e α.castSucc) * (C * (j + 1)))))
      (by have := coordinate_weight_pos_1 j; positivity)).trans_eq (by rw [← sum_mul]; ring)
  have he0 : 0 < e α.succ := h0 ▸ hmono (Fin.succ_pos α)
  rw [← mul_add, ← mul_sub, abs_mul, abs_of_nonneg (exists_square_parameter_configuration α), add_apply_of_pos he0]
  obtain ⟨h1, h2⟩ := hC j hj _ _ (hx.2.pos _ he0) (hx'.2.pos _ he0)
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (exists_square_parameter_configuration α)

theorem configuration_weightless_point_mass (I : Finset indexed_three_by_three_matrix) (j : ℕ) (x : configuration_space indexed_three_by_three_matrix) (E : Finset ℝ) :
    WeightlessPointMass (configuration_transfer I j x E) fun ω => Option.rec ω fun e => ω.scaled_pair_sum (x e) := by
  refine ⟨fun ω => by simp [configuration_transfer], fun ω z hz => ?_, fun _ _ => rfl⟩
  simp only [configuration_transfer, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
  refine fun h1 h2 => hz (funext fun o => ?_)
  cases o with
  | none => exact h1
  | some e => exact h2 e

theorem norm_pair_zero (a : ℝ) : ‖(!₂[a, 0] : double_block_equiv)‖ = |a| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem configuration_cover_le {R : ℝ} (hR : 0 ≤ R) (h : ∀ e ∈ E, |e| ≤ R) :
    (configuration_transfer I j x E).inv_product_pos_and_le_inv_mul_pow ≤ R * det_scaled_evaluations_eq_smul j := by
  have hw := coordinate_weight_pos_1 j
  refine Real.iSup_le (fun l => ?_) (by positivity)
  rcases l with _ | ⟨e, he⟩
  · simp [configuration_transfer, mul_nonneg hR hw.le]
  · simp only [configuration_transfer, Option.elim_some, norm_pair_zero, abs_mul, abs_of_pos hw]
    exact mul_le_mul_of_nonneg_right (h e he) hw.le

theorem valuation_cover_tendsto_zero (I : Finset indexed_three_by_three_matrix) (x : configuration_space indexed_three_by_three_matrix) :
    Tendsto (fun j => (configuration_valuation_transfer I j x).inv_product_pos_and_le_inv_mul_pow) atTop (𝓝 0) := by
  have hR : 0 ≤ ∑ e ∈ exists_uniform_witnesses x, |e| := sum_nonneg fun _ _ => abs_nonneg _
  have h := tendsto_linear_coefficient_zero.const_mul (∑ e ∈ exists_uniform_witnesses x, |e|)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun j => Real.iSup_nonneg fun _ => norm_nonneg _) fun j => configuration_cover_le hR fun e he => ?_
  exact single_le_sum (f := fun e => |e|) (fun _ _ => abs_nonneg _) he

private theorem weightless_point_mass_scale {A : Type} {e : Moc_101 A} {ψ} (he : WeightlessPointMass e ψ) (t : ℝ) : WeightlessPointMass (e.eval_weighted_homogeneous_scale t) ψ :=
  ⟨he.one, he.zero, fun l z => by simp [Moc_101.eval_weighted_homogeneous_scale, he.wt l z]⟩

private theorem integral_data_of_injective {e : Moc_101 (CMFieldProperties_1 I j)} {ψ} (he : WeightlessPointMass e ψ) (hd : ∀ l, e.d l = 0)
    (hw : e.wei_121 = 0) (l₀ : e.L) (h₀ : ∀ ω ω', ψ ω l₀ = ψ ω' l₀ → ω = ω') : e.Int_103 :=
  ⟨weight_condition_of_fiber_comparison he (WeightlessPointMass.finite_family_of_curried_bounds _) (fun l => Or.inl (hd l))
      (fun l β β' h => by rw [h () (hd l).symm]) hw.le,
    weight_condition_of_fiber_comparison (WeightlessPointMass.finite_family_of_curried_bounds _) he (fun _ => Or.inl rfl)
      (fun _ β β' h => h₀ β β' (h l₀ (hd l₀))) hw.ge⟩

theorem configuration_integral_poly_data : (configuration_valuation_transfer I j configuration_space.exists_bounded_local_ideal_expansion).Int_103 := by
  refine integral_data_of_injective (configuration_weightless_point_mass I j _ _) (fun l => ?_) (by simp [configuration_valuation_transfer, configuration_transfer, base_configuration_statistic_zero]) none
    fun _ _ h => h
  rcases l with _ | ⟨e, he⟩
  · rfl
  · simp [base_configuration_witnesses_empty] at he

theorem valuation_transfer_equiv_transpose : (configuration_valuation_transfer I j x).flat_condition_transpose.Eqv (configuration_valuation_transfer I j x) := by
  have hd : ∀ l, dual_block ((configuration_valuation_transfer I j x).d l) = (configuration_valuation_transfer I j x).d l := by
    rintro (_ | e) <;> ext i <;> fin_cases i <;> simp [configuration_valuation_transfer, configuration_transfer, dual_block]
  have he := configuration_weightless_point_mass I j x (exists_uniform_witnesses x)
  have hf : WeightlessPointMass (configuration_valuation_transfer I j x).flat_condition_transpose fun ω => Option.rec ω fun e => ω.scaled_pair_sum (x e) :=
    ⟨he.one, he.zero, he.wt⟩
  exact ⟨weight_condition_of_fiber_comparison hf he (fun l => Or.inr ⟨l, (hd l).symm⟩) (fun l _ _ h => h l (hd l).symm) le_rfl,
    weight_condition_of_fiber_comparison he hf (fun l => Or.inr ⟨l, hd l⟩) (fun l _ _ h => h l (hd l)) le_rfl⟩

theorem valuation_transfer_scale_equiv (hx : x.EventualResidueModel) {y : ℝ} (hy : 0 ≤ y) :
    (configuration_valuation_transfer I j (configuration_condition_transform x y)).Eqv ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale y) := by
  have hs := weightless_point_mass_scale (configuration_weightless_point_mass I j x (exists_uniform_witnesses x)) y
  rcases hy.eq_or_lt with rfl | hy
  · have h0 : ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale 0).Int_103 :=
      integral_data_of_injective hs (fun _ => zero_smul _ _) (zero_mul _) none fun _ _ h => h
    rw [show configuration_condition_transform x 0 = configuration_space.exists_bounded_local_ideal_expansion by simp [configuration_condition_transform]]
    exact ⟨Relation.ReflTransGen.trans configuration_integral_poly_data.1 h0.2,
      Relation.ReflTransGen.trans h0.1 configuration_integral_poly_data.2⟩
  rw [show configuration_condition_transform x y = x.eval_weighted_homogeneous_scale y by simp [configuration_condition_transform, not_le.2 hy]]
  have hA := configuration_weightless_point_mass I j (x.eval_weighted_homogeneous_scale y) (exists_uniform_witnesses (x.eval_weighted_homogeneous_scale y))
  have hm : ∀ f ∈ exists_uniform_witnesses (x.eval_weighted_homogeneous_scale y), f / y ∈ exists_uniform_witnesses x := fun f hf =>
    (mem_uniform_witnesses_scale_iff hx hy).1 (by rwa [mul_div_cancel₀ _ hy.ne'])
  have hw : (configuration_valuation_transfer I j (x.eval_weighted_homogeneous_scale y)).wei_121 = ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale y).wei_121 := by
    simp [configuration_valuation_transfer, configuration_transfer, Moc_101.eval_weighted_homogeneous_scale, configuration_statistic_scale hy]
  refine ⟨weight_condition_of_fiber_comparison hA hs ?_ ?_ hw.le, weight_condition_of_fiber_comparison hs hA ?_ ?_ hw.ge⟩
  · rintro (_ | ⟨f, hf⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨some ⟨f / y, hm f hf⟩, ?_⟩
      ext i; fin_cases i <;> simp [configuration_valuation_transfer, configuration_transfer, Moc_101.eval_weighted_homogeneous_scale]; field_simp
  · rintro (_ | ⟨f, hf⟩) β β' h
    · exact h none (by simp [configuration_valuation_transfer, configuration_transfer, Moc_101.eval_weighted_homogeneous_scale])
    · have := h (some ⟨f / y, hm f hf⟩) (by
        ext i; fin_cases i <;> simp [configuration_valuation_transfer, configuration_transfer, Moc_101.eval_weighted_homogeneous_scale]; field_simp)
      exact this
  · rintro (_ | ⟨e, he⟩)
    · exact Or.inl (by simp [configuration_valuation_transfer, configuration_transfer, Moc_101.eval_weighted_homogeneous_scale])
    · refine Or.inr ⟨some ⟨y * e, (mem_uniform_witnesses_scale_iff hx hy).2 he⟩, ?_⟩
      ext i; fin_cases i <;> simp [configuration_valuation_transfer, configuration_transfer, Moc_101.eval_weighted_homogeneous_scale]; ring
  · rintro (_ | ⟨e, he⟩) β β' h
    · exact h none (by simp [configuration_valuation_transfer, configuration_transfer, Moc_101.eval_weighted_homogeneous_scale])
    · have := h (some ⟨y * e, (mem_uniform_witnesses_scale_iff hx hy).2 he⟩) (by
        ext i; fin_cases i <;> simp [configuration_valuation_transfer, configuration_transfer, Moc_101.eval_weighted_homogeneous_scale]; ring)
      simp only [configuration_space.eval_weighted_homogeneous_scale, mul_div_cancel_left₀ _ hy.ne'] at this
      exact this

end Ari_102.FiniteConfigurations.PeriodMatrix
