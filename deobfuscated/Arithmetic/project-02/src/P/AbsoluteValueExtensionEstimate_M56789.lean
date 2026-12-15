import P.IsDedekindOrder_M64888
import P.ScaledBallMeanLeIntegral_M14573
import P.WronskianBoundsOfGroupData_M96234

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.AbsoluteSumBound
open CategoryTheory Module NumberField IsDedekindDomain SmoothCurve_1 EffectiveForm_1

theorem comp₂ {f : ℕ × ℕ → ℝ} (h : SublatticeShiftAndTailConditions f) : ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ∀ p, f p ≤ A p :=
  let ⟨B, c, _, b⟩ := h
  ⟨fun p => B (p.1 + p.2), c.comp (Primrec.nat_add.to_comp.comp Computable.fst Computable.snd),
    fun p => (le_abs_self _).trans (size_le_iff_abs_le.1 (b p))⟩

theorem bounded_reciprocal_transform {α : Type} [Pol_100 α] {f : α → ℕ} (h : SublatticeShiftAndTailConditions f) : SublatticeShiftAndTailConditions fun a => exi_112 (1 / (f a + 1)) :=
  SublatticeShiftAndTailConditions.bounded_sum_weighted (.const (exi_112 1)) (by fun_prop) fun a => le_add_of_nonneg_left (f a).cast_nonneg

theorem exists_computable_majorant {f : ℕ × ℕ × eval_translated_entry → ℝ} (h : SublatticeShiftAndTailConditions f) :
    ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ g d n : ℕ, f (g, d, exi_112 (1 / (n + 1))) ≤ A (g, d, n) := by
  obtain ⟨B, c, -, b⟩ : SublatticeShiftAndTailConditions fun p : ℕ × ℕ × ℕ => f (p.1, p.2.1, exi_112 (1 / (p.2.2 + 1))) :=
    h.comp (.exi_114 (by fun_prop) (.exi_114 (by fun_prop) (bounded_reciprocal_transform (by fun_prop))))
  exact ⟨fun p => B (p.1 + (p.2.1 + p.2.2)), c.comp (Primrec.nat_add.to_comp.comp Computable.fst
    (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))),
    fun g d n => (le_abs_self _).trans (size_le_iff_abs_le.1 (b (g, d, n)))⟩

theorem exists_residue_degree_bound (f : finite_support_and_local_vanishing) (h : curve_degree_difference_discriminant_bound) : ∃ c : ℕ × ℕ × eval_translated_entry → ℝ, SublatticeShiftAndTailConditions c ∧ ∀ (g d : ℕ) (ε : ℝ),
    2 ≤ g → 0 < ε → ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F), finrank ℚ F ≤ d → C.prime_matrix_condition_of_siegel_geometry = g →
      residue_degree_eq_finrank_of_surjective C 2 - residue_degree_eq_finrank_of_surjective C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
        ∑ᶠ (l) (_ : filtration_data_of_injective_cast C l ≠ 0), (number_field_constant_2 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + c (g, d, exi_112 ε) := by
  obtain ⟨c, scaled_matrix_product_expansion, h⟩ := h
  have t : SublatticeShiftAndTailConditions fun p : ℕ × ℕ × eval_translated_entry => exi_112 (p.2.2.val / 2) :=
    SublatticeShiftAndTailConditions.bounded_sum_weighted (by fun_prop) (by fun_prop) fun _ => one_le_two
  refine ⟨fun p => c (p.1, p.2.1, 2, exi_112 (p.2.2.val / 2)),
    scaled_matrix_product_expansion.comp (.exi_114 (by fun_prop) (.exi_114 (by fun_prop) (.exi_114 (by fun_prop) t))), fun g d ε hg hε F _ _ C hd e => ?_⟩
  obtain ⟨A, rfl, hA⟩ := h g d 2 (ε / 2) hg le_rfl (half_pos hε)
  obtain ⟨f1, f2⟩ := f F C
  choose r hr hr' using fun l : HeightOneSpectrum (𝓞 F) => Real.lt_sInf_add_pos (Set.insert_nonempty
    (2 * C.prime_matrix_condition_of_siegel_geometry - 2 : ℝ) (weighted_product_le_of_bounds C.prime_matrix_condition_of_siegel_geometry '' {s | valuation_threshold_condition C (l.valuation F).valuationSubring s})) (half_pos hε)
  have h1 := hA F C f1.toFinset r hd e (fun l hl => (f2 l).1 (by simpa using hl)) fun l _ =>
    e ▸ (hr l).imp Eq.ge fun ⟨s, hs, t⟩ => ⟨s, hs, t.le⟩
  have h2 : ∑ l ∈ f1.toFinset, (r l + ε / 2) * Real.log (Ideal.absNorm l.asIdeal) ≤
      ∑ l ∈ f1.toFinset, (number_field_constant_2 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (by linarith [show r l < number_field_constant_2 C l + ε / 2 from hr' l]) (Real.log_natCast_nonneg _)
  have h3 : 0 ≤ ε * Real.log |(discr F : ℝ)| :=
    mul_nonneg hε.le (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  rw [← finsum_mem_eq_finite_toFinset_sum (fun l => (number_field_constant_2 C l + ε) * Real.log (Ideal.absNorm l.asIdeal)) f1] at h2
  push_cast at h1
  change _ ≤ _ + ∑ᶠ l ∈ {l | filtration_data_of_injective_cast C l ≠ 0}, _ + _
  linarith

theorem marked_fiber_genus_bounds {F : Type} [Field F] [NumberField F] (C : SmoothCurve_1 F) {g : ℕ} (hg : 2 ≤ g) (e : C.prime_matrix_condition_of_siegel_geometry = g)
    (l : HeightOneSpectrum (𝓞 F)) (hl : filtration_data_of_injective_cast C l ≠ 0) : (1 : ℝ) ≤ submodule_dimension_bound_of_span C l ∧ (submodule_dimension_bound_of_span C l : ℝ) ≤ 2 * g - 2 := by
  have : 1 ≤ submodule_dimension_bound_of_span C l ∧ submodule_dimension_bound_of_span C l + 2 ≤ 2 * g := by
    obtain t | ⟨ν, -, s⟩ := subgroup_growth_condition.weighted_minor_eq_det_mul_prod_or_zero C l
    · rw [submodule_dimension_bound_of_span, t, e, ENat.mul_top (by simp), min_eq_left le_top, ENat.toNat_coe]
      omega
    · have : ν ≠ 0 := fun z => hl (by rw [s, z, Nat.cast_zero])
      rw [show submodule_dimension_bound_of_span C l = min (2 * g - 2) (3 * ν) by
        rw [submodule_dimension_bound_of_span, s, e, ← ENat.toNat_coe (min _ _), Nat.mono_cast.map_min, Nat.cast_mul, Nat.cast_ofNat]]
      omega
  exact ⟨by exact_mod_cast this.1, le_sub_iff_add_le.2 (by exact_mod_cast this.2)⟩

theorem absolute_value_extension_estimate (f : finite_support_and_local_vanishing) (s : valuation_index_of_ramification_bound) (h : curve_degree_difference_discriminant_bound) (h' : curve_height_threshold_and_difference_bound) : ∃ c : ℕ × ℕ × eval_translated_entry → ℝ, SublatticeShiftAndTailConditions c ∧
    ∀ (g d : ℕ) (ε A : ℝ) (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F), 2 ≤ g → 0 < ε →
      c (g, d, exi_112 ε) ≤ A → finrank ℚ F ≤ d → C.prime_matrix_condition_of_siegel_geometry = g → MultiplicativeMajorantFamily C g ε A := by
  obtain ⟨c₁, t₁, h⟩ := exists_residue_degree_bound f h
  obtain ⟨c₂, t₂, h'⟩ := h'
  obtain ⟨u, local_condition_of_not_dvd, map_partial_sum⟩ : ∃ u : ℕ × ℕ × eval_translated_entry → eval_translated_entry, SublatticeShiftAndTailConditions u ∧ ∀ p, u p = exi_112 (p.2.2.val / 6) :=
    ⟨_, SublatticeShiftAndTailConditions.bounded_sum_weighted (by fun_prop) (by fun_prop) fun _ => by norm_num, fun _ => rfl⟩
  refine ⟨fun p => 5 * |c₁ (p.1, p.2.1, u p)| + |c₂ (p.1, p.2.1, u p)|, by fun_prop,
    fun g d ε A F _ _ C hg hε hA hd e => ?_⟩
  simp only [map_partial_sum] at hA
  have δ0 : 0 < ε / 6 := by positivity
  obtain ⟨f1, f2⟩ := f F C
  have h1 := h g d _ hg δ0 F C hd e
  obtain ⟨_, rfl, h'⟩ := h' g d _ hg δ0
  have h2 := (h' F C f1.toFinset _ hd e (fun l hl => (f2 l).1 (by simpa using hl)) rfl).1
  generalize c₁ _ = A₁ at hA h1
  generalize c₂ _ = A₂ at hA h2
  obtain ⟨c, aeval_tower_eq_eval_map, c0, curve_point_bound_of_auxiliary_bounds, c1⟩ := wit_100.finsum_over_fiber_eq_base_add_ite hg
  have fs (k : HeightOneSpectrum (𝓞 F) → ℝ) : ∑ᶠ (l) (_ : filtration_data_of_injective_cast C l ≠ 0), k l = ∑ l ∈ f1.toFinset, k l :=
    finsum_mem_eq_finite_toFinset_sum k f1
  have sp (a b : ℝ) : ∑ l ∈ f1.toFinset, (a * number_field_constant_2 C l + b) * Real.log (Ideal.absNorm l.asIdeal) =
      a * ∑ l ∈ f1.toFinset, number_field_constant_2 C l * Real.log (Ideal.absNorm l.asIdeal) +
        b * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) := by
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  have coordinate_neighborhood_of_valuation := fun b => by simpa only [one_mul] using sp 1 b
  have hT : ∑ l ∈ f1.toFinset, number_field_constant_2 C l * Real.log (Ideal.absNorm l.asIdeal) ≤
      (2 * g - 2) * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right ((subgroup_growth_condition.height_one_place_bound_2 F C l (e ▸ hg)).2.1.trans
      (marked_fiber_genus_bounds C hg e l (f1.mem_toFinset.1 hl)).2) (Real.log_natCast_nonneg _)
  have hC : ∑ l ∈ f1.toFinset, (number_field_constant_2 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) ≤
      (1 + ε) * ∑ᶠ l, submodule_dimension_bound_of_span C l * Real.log (Ideal.absNorm l.asIdeal) := by
    rw [finsum_eq_sum_of_support_subset (s := f1.toFinset) _ fun l hl => by
      simpa using fun z : filtration_data_of_injective_cast C l = 0 => left_ne_zero_of_mul hl (by simp [submodule_dimension_bound_of_span, z]), Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
    linarith [(subgroup_growth_condition.height_one_place_bound_2 F C l (e ▸ hg)).2.1,
      mul_le_mul_of_nonneg_left (marked_fiber_genus_bounds C hg e l (f1.mem_toFinset.1 hl)).1 hε.le]
  have hL : 0 ≤ ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD := wit_100.scaled_ball_mean_le_integral F
  have eL := mul_nonneg hε.le hL
  have lie_derivation_defects := mul_nonneg hε.le hD
  have a1 := le_abs_self A₁
  have a2 := le_abs_self A₂
  have a3 := abs_nonneg A₁
  have le_one_sub_inv_mul := abs_nonneg A₂
  rw [fs, coordinate_neighborhood_of_valuation] at h1
  rw [coordinate_neighborhood_of_valuation] at hC
  rw [aeval_tower_eq_eval_map] at h2
  have evr_100 := mul_le_mul_of_nonneg_left h1 c0.le
  have blm_100 := mul_le_mul_of_nonneg_right curve_point_bound_of_auxiliary_bounds eL
  have def_100 := mul_le_mul_of_nonneg_right curve_point_bound_of_auxiliary_bounds lie_derivation_defects
  have par_102 := (mul_le_mul_of_nonneg_left a1 c0.le).trans (mul_le_mul_of_nonneg_right curve_point_bound_of_auxiliary_bounds a3)
  have auxiliary_height_bound := congrArg (· * Real.log |(discr F : ℝ)|) c1
  have polynomial_matrix_data_1 := mul_le_mul_of_nonneg_left hT c0.le
  have ideal_polynomial_data := congrArg (· * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal)) c1
  refine ⟨by linarith, ?_, UniformTestBounds.le s (wit_100.mono h2 ?_), UniformTestBounds.le s (wit_100.mono h2 ?_)⟩
  · rw [fs, coordinate_neighborhood_of_valuation]
    linarith
  · rw [fs]
    linarith
  · rw [fs, aeval_tower_eq_eval_map, sp]
    linarith

theorem eventually_plane_integral_estimate (f : finite_support_and_local_vanishing) (s : valuation_index_of_ramification_bound) (h : curve_height_threshold_and_difference_bound) : computable_curve_residue_degree_bounds := by
  obtain ⟨c, t, h⟩ := h
  obtain ⟨A, isa_101, hA⟩ := exists_computable_majorant t
  refine ⟨A, isa_101, fun g d n F _ _ C e hg hd hC he => ?_⟩
  obtain ⟨f1, f2⟩ := f F C
  obtain ⟨_, rfl, h⟩ := h g d (1 / (n + 1)) hg (by positivity)
  obtain ⟨h1, h2⟩ := h F C f1.toFinset _ hd hC (fun l hl => (f2 l).1 (by simpa using hl)) rfl
  have fs (k : HeightOneSpectrum (𝓞 F) → ℝ) : ∑ᶠ (l) (_ : filtration_data_of_injective_cast C l ≠ 0), k l = ∑ l ∈ f1.toFinset, k l :=
    finsum_mem_eq_finite_toFinset_sum k f1
  rw [fs, div_eq_mul_one_div] at he
  have := hA g d n
  exact ⟨UniformTestBounds.le s (wit_100.mono h1 (by linarith)), by linarith⟩

theorem height_margin_inequality {g m : ℕ} (hg : 2 ≤ g) (hm : 3 * (2 * g + 1) < m ^ 2 * (g - 1)) :
    (1 / 4 : ℝ) ≤ (g - 1) * m - (2 * g + 1) * 3 / m := by
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => by simp [h] at hm)
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have := (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_of_lt hm)
  push_cast [Nat.cast_sub (by omega : 1 ≤ g)] at this
  rw [le_sub_comm, div_le_iff₀ m0]
  rcases le_total (m : ℝ) 4 with h | h
  · linarith
  · have h1 : 4 * (g - 1 : ℝ) - 1 / 4 ≤ (g - 1) * m - 1 / 4 := by nlinarith
    have h2 := mul_le_mul h1 h (by norm_num) (by linarith)
    linarith

theorem wronskian_bounds_of_group_data (f : finite_support_and_local_vanishing) {c : ℕ × ℕ × eval_translated_entry → ℝ} (t : SublatticeShiftAndTailConditions c)
    (h : ∀ (g d : ℕ) (ε A : ℝ) (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F), 2 ≤ g → 0 < ε →
      c (g, d, exi_112 ε) ≤ A → finrank ℚ F ≤ d → C.prime_matrix_condition_of_siegel_geometry = g → MultiplicativeMajorantFamily C g ε A) : computable_log_norm_sum_bound := by
  obtain ⟨u, local_condition_of_not_dvd, map_partial_sum⟩ : ∃ u : ℕ × ℕ → eval_translated_entry, SublatticeShiftAndTailConditions u ∧ ∀ p, u p = exi_112 (1 / ((8 * p.1 : ℕ) + 1)) :=
    ⟨_, bounded_reciprocal_transform (by fun_prop), fun _ => rfl⟩
  obtain ⟨A, isa_101, hA⟩ := comp₂ (f := fun p => (8 * p.1 + 1) * (4 * p.1 + 3 + |c (p.1, p.2, u p)|)) (by fun_prop)
  refine ⟨A, isa_101, fun g d m F _ _ C hg hd hC hm hν => ?_⟩
  have hA := hA (g, d)
  simp only [map_partial_sum] at hA
  obtain ⟨ε, h_loc_23634⟩ : ∃ ε : ℝ, ε = 1 / ((8 * g : ℕ) + 1) := ⟨_, rfl⟩
  rw [← h_loc_23634] at hA
  have ε0 : 0 < ε := by rw [h_loc_23634]; positivity
  have h_loc_22067 : ε * (8 * g + 1) = 1 := by rw [h_loc_23634]; push_cast; field_simp
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have g1 : (0 : ℝ) < g - 1 := by linarith
  have eta_pos := height_margin_inequality hg hm
  have mp : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at hm
  obtain ⟨κ, e, -, -, c1⟩ := wit_100.finsum_over_fiber_eq_base_add_ite hg
  have hk : ∀ l, filtration_data_of_injective_cast C l ≠ 0 → ∃ k : ℕ, valuation_ramification_bound C (l.valuation F).valuationSubring k ∧
      κ * number_field_constant_2 C l + ε + ε ≤ k := fun l hl => by
    obtain ⟨ν, h1, h2⟩ := UniformTestBounds.uniform_bound_of_projective_generators_1 mp (hν l hl)
    have denominator_ne_zero_and_spec : (1 : ℝ) ≤ ν := Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => hl
      (le_antisymm (iInf₂_le 0 (wit_100.scheme_bound_of_valuation_threshold (by simpa [h] using h1))) bot_le))
    have a1 := ((subgroup_growth_condition.height_one_place_bound_2 F C l (hC ▸ hg)).2.2 _ h1).trans (subgroup_growth_condition.weighted_product_bounds (hC ▸ hg) (by positivity)).2
    have a2 := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ 2 * g + 1 by positivity)
    have a3 := mul_le_mul_of_nonneg_left denominator_ne_zero_and_spec (le_trans (by norm_num) eta_pos)
    refine ⟨_, h2, le_of_mul_le_mul_left ?_ g1⟩
    simp only [div_eq_mul_inv _ (m : ℝ)] at a2 a3 eta_pos
    push_cast
    linarith [congrArg (· * number_field_constant_2 C l) c1]
  choose! k h1 h2 using hk
  obtain ⟨f1, -⟩ := f F C
  have fs (k : HeightOneSpectrum (𝓞 F) → ℝ) : ∑ᶠ (l) (_ : filtration_data_of_injective_cast C l ≠ 0), k l = ∑ l ∈ f1.toFinset, k l :=
    finsum_mem_eq_finite_toFinset_sum k f1
  have a1 := (h g d ε _ F C hg ε0 (le_abs_self _) hd hC).ideal_norm_of_number_field_data F C (𝟙 _) f1.toFinset k wit_100.self
    fun l hl => h1 l (f1.mem_toFinset.1 hl)
  rw [fs, e, finrank_self, Nat.cast_one, one_mul] at a1
  have a3 : ∑ l ∈ f1.toFinset, (κ * number_field_constant_2 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + ε * ∑ l ∈ f1.toFinset,
      Real.log (Ideal.absNorm l.asIdeal) ≤ ∑ l ∈ f1.toFinset, k l * Real.log (Ideal.absNorm l.asIdeal) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (h2 l (f1.mem_toFinset.1 hl)) (Real.log_natCast_nonneg _)
  have hD := wit_100.scaled_ball_mean_le_integral F
  have a0 := abs_nonneg (c (g, d, exi_112 ε))
  rw [fs]
  refine le_trans (le_of_mul_le_mul_left ?_ ε0) (mul_le_mul_of_nonneg_right hA (by linarith))
  rw [← mul_assoc, ← mul_assoc, h_loc_22067, one_mul]
  have le_one_sub_inv_mul := mul_le_mul_of_nonneg_right (show ε ≤ 1 by nlinarith) hD
  linarith [mul_nonneg a0 hD]

end w_arith.ValuedFieldExtensions_5.AbsoluteSumBound

namespace w_arith.EffectiveForm_1
open ValuedFieldExtensions_5 AbsoluteSumBound

theorem arithmetic_ideal_condition_holds_2 : arithmetic_ideal_condition_3 := fun f s h h' => by
  obtain ⟨c, t, b⟩ := AbsoluteSumBound.absolute_value_extension_estimate f s h h'
  obtain ⟨A, isa_101, hA⟩ := exists_computable_majorant t
  exact ⟨⟨A, isa_101, fun g d n F _ _ C hg hd e => b g d _ _ F C hg (by positivity) (hA g d n) hd e⟩, eventually_plane_integral_estimate f s h',
    wronskian_bounds_of_group_data f t b⟩

end w_arith.EffectiveForm_1
