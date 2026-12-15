import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2
open scoped NNReal Classical

namespace BoundedSpecialization

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem ratio_multiplier_antitone {x y : ℝ≥0} (hx : 0 < x) (h : x ≤ y) : eta_100 y ≤ eta_100 x := by
  unfold eta_100
  exact neg_le_neg (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h))

theorem mul_104 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : eta_100 (x ⊔ y) = min (eta_100 x) (eta_100 y) := by
  rcases le_total x y with hxy | hxy
  · rw [sup_eq_right.2 hxy, min_eq_right (ratio_multiplier_antitone hx hxy)]
  · rw [sup_eq_left.2 hxy, min_eq_left (ratio_multiplier_antitone hy hxy)]

theorem valuation_coe_pos_of_ne_zero (b : Valuation Ω ℝ≥0) {a : Ω} (ha : a ≠ 0) : 0 < b a :=
  pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ha)

theorem eventually_bounded_ratio_multiplier_2 (exi_136 : ValuationActionHypotheses L t) (A : Finset Ω) (hA : ∀ a ∈ A, a ≠ 0) :
    Isn_100 fun b : AbsoluteValueExtensionPoint L t => eta_100 (A.sup b.1) := by
  rcases A.eq_empty_or_nonempty with rfl | eva_108
  · have := (exi_136.product 1 one_ne_zero).1
    simpa [eta_100] using this
  induction eva_108 using Finset.Nonempty.cons_induction with
  | singleton a => simpa using (exi_136.product a (hA a (by simp))).1
  | cons a s ha hs ih =>
    have ih' := ih (fun x hx => hA x (by simp [hx]))
    have ha0 : a ≠ 0 := hA a (by simp)
    have e : (fun b : AbsoluteValueExtensionPoint L t => eta_100 ((Finset.cons a s ha).sup b.1)) =
        fun b => min (eta_100 (b.1 a)) (eta_100 (s.sup b.1)) := by
      funext b
      rw [Finset.sup_cons]
      obtain ⟨x, hx⟩ := hs
      exact mul_104 (valuation_coe_pos_of_ne_zero b.1 ha0)
        (lt_of_lt_of_le (valuation_coe_pos_of_ne_zero b.1 (hA x (by simp [hx]))) (Finset.le_sup (f := b.1) hx))
    rw [e]
    exact exi_136.map₂ min _ _ (by simp) (exi_136.product a ha0).1 ih'

theorem det_product_eq_sup_reductions {ι : Type} [Fintype ι] (s : ι → F) (P : Place_1 Ω F) (b : Valuation Ω ℝ≥0) :
    exists_column_choice_for_det_product s P b = ((Finset.univ.image fun i => P.val (s i / P.exists_bounded_homogeneous_reduction ^ low s P)).filter (· ≠ 0)).sup b := by
  unfold exists_column_choice_for_det_product
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    by_cases h0 : P.val (s i / P.exists_bounded_homogeneous_reduction ^ low s P) = 0
    · simp [h0]
    · exact Finset.le_sup (f := b) (by simp [h0])
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨hx, -⟩ := Finset.mem_filter.1 hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.le_sup (f := fun i => b (P.val (s i / P.exists_bounded_homogeneous_reduction ^ low s P))) (Finset.mem_univ i)

theorem nonsingular_bounded_ratio_multiplier_coordinates (exi_136 : ValuationActionHypotheses L t) {ι : Type} [Fintype ι] (s : ι → F) (P : Place_1 Ω F) :
    Isn_100 fun b : AbsoluteValueExtensionPoint L t => eta_100 (exists_column_choice_for_det_product s P b.1) := by
  have e : (fun b : AbsoluteValueExtensionPoint L t => eta_100 (exists_column_choice_for_det_product s P b.1)) = fun b : AbsoluteValueExtensionPoint L t =>
      eta_100 (((Finset.univ.image fun i => P.val (s i / P.exists_bounded_homogeneous_reduction ^ low s P)).filter (· ≠ 0)).sup b.1) :=
    funext fun b => by rw [det_product_eq_sup_reductions]
  rw [e]
  exact eventually_bounded_ratio_multiplier_2 exi_136 _ fun a ha => (Finset.mem_filter.1 ha).2


section Local

variable [IsCurveFunctionField Ω F] (hC : Bou_101) {y : Place_1 Ω F} {b : Valuation Ω ℝ≥0} {V : ValuationSubring F}

include hC

theorem regular_mul {a a' : F} (ha : y.finrank_le_sum_local_contributions 0 a) (ha' : y.finrank_le_sum_local_contributions 0 a') : y.finrank_le_sum_local_contributions 0 (a * a') := by
  simpa using y.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 ha ha'

theorem order_nonneg_pow {a : F} (ha : y.finrank_le_sum_local_contributions 0 a) (m : ℕ) : y.finrank_le_sum_local_contributions 0 (a ^ m) := by
  induction m with
  | zero => simpa using y.constant_regular_at_place hC.field_algebra_condition 1
  | succ m ih => rw [pow_succ]; exact regular_mul hC ih ha

theorem valuation_bound_of_curve_expansion {a : F} (ha : y.finrank_le_sum_local_contributions 0 a) (m : ℕ) : y.val (a ^ m) = y.val a ^ m := by
  induction m with
  | zero => simpa using y.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 1
  | succ m ih =>
    rw [pow_succ, y.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (order_nonneg_pow hC ha m) ha, ih, pow_succ]

theorem eval_denominator_ne_zero {u : F} (hu : u ≠ 0) (h : y.valuation_pow_degree_le_of_total_degree_le u = 0) : y.val u ≠ 0 := by
  intro h0
  have := y.sub_residue_mem_next hC.field_extension_condition_31 (show y.finrank_le_sum_local_contributions 0 u from (y.filtration_iff_le_valuation hu).2 h.ge)
  rw [h0, map_zero, sub_zero, y.filtration_iff_le_valuation hu, h] at this
  omega

theorem normalized_element_integral {a : F} (ha : a ≠ 0) :
    a / y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le a ≠ 0 ∧ y.valuation_pow_degree_le_of_total_degree_le (a / y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le a) = 0 ∧ y.finrank_le_sum_local_contributions 0 (a / y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le a) := by
  have hπ := y.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
  have eva_108 : a / y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le a ≠ 0 := div_ne_zero ha (zpow_ne_zero _ hπ)
  have ho : y.valuation_pow_degree_le_of_total_degree_le (a / y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le a) = 0 := by
    rw [y.ord_div hC.intermediate_field_polynomial_condition_holds_6 ha (zpow_ne_zero _ hπ), y.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 hπ, y.rec_101 hC.algebraic_extension_condition_3]
    ring
  exact ⟨eva_108, ho, (y.filtration_iff_le_valuation eva_108).2 ho.ge⟩

variable (hV : ∀ f, f ∈ V ↔ y.finrank_le_sum_local_contributions 0 f ∧ b (y.val f) ≤ 1)

include hV

theorem uniformizer_power_estimate {ι : Type} [Fintype ι] (s : ι → F) (i₀ : ι) (h₀ : s i₀ ≠ 0) (hmax : ∀ i, s i / s i₀ ∈ V) :
    low s y = y.valuation_pow_degree_le_of_total_degree_le (s i₀) ∧ exists_column_choice_for_det_product s y b = b (y.val (s i₀ / y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le (s i₀))) := by
  have hei_109 : low s y = y.valuation_pow_degree_le_of_total_degree_le (s i₀) := by
    apply IsLeast.csInf_eq
    refine ⟨⟨i₀, h₀, rfl⟩, ?_⟩
    rintro m ⟨i, hi, rfl⟩
    have h1 := ((hV _).1 (hmax i)).1
    rw [y.filtration_iff_le_valuation (div_ne_zero hi h₀), y.ord_div hC.intermediate_field_polynomial_condition_holds_6 hi h₀] at h1
    linarith
  refine ⟨hei_109, ?_⟩
  have hu := (normalized_element_integral (y := y) hC h₀).2.2
  unfold exists_column_choice_for_det_product
  rw [hei_109]
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    have e : s i / y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le (s i₀) = s i / s i₀ * (s i₀ / y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le (s i₀)) := by
      rw [div_mul_div_cancel₀ h₀]
    rw [e, y.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 ((hV _).1 (hmax i)).1 hu, map_mul]
    exact mul_le_of_le_one_left' ((hV _).1 (hmax i)).2
  · exact Finset.le_sup (f := fun i => b (y.val (s i / y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le (s i₀)))) (Finset.mem_univ i₀)

theorem valuation_product_comparison {a₁ a₂ a₃ : F} {c T : Ω} (m : ℕ) (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) (h₃ : a₃ ≠ 0) (hT : T ≠ 0)
    (h_loc_11950 : 3 * y.valuation_pow_degree_le_of_total_degree_le a₃ = 3 * y.valuation_pow_degree_le_of_total_degree_le a₁ + y.valuation_pow_degree_le_of_total_degree_le a₂)
    (hle : (V.valuation (algebraMap Ω F c) * V.valuation a₁) ^ 3 * V.valuation a₂ ≤
      V.valuation a₃ ^ 3 * V.valuation (algebraMap Ω F T) ^ m) :
    b c ^ 3 * b (y.val (a₁ / y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le a₁)) ^ 3 * b (y.val (a₂ / y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le a₂)) ≤
      b (y.val (a₃ / y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le a₃)) ^ 3 * b T ^ m := by
  have hπ := y.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
  obtain ⟨hu₁, -, hg₁⟩ := normalized_element_integral (y := y) hC h₁
  obtain ⟨hu₂, -, hg₂⟩ := normalized_element_integral (y := y) hC h₂
  obtain ⟨hu₃, -, hg₃⟩ := normalized_element_integral (y := y) hC h₃
  set u₁ := a₁ / y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le a₁
  set finite_index_system_data := a₂ / y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le a₂
  set u₃ := a₃ / y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le a₃
  have h_mem_1883 : algebraMap Ω F T ≠ 0 := by simpa using hT
  have hden : a₃ ^ 3 * algebraMap Ω F T ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ h₃) (pow_ne_zero _ h_mem_1883)
  have hR : algebraMap Ω F c ^ 3 * a₁ ^ 3 * a₂ / (a₃ ^ 3 * algebraMap Ω F T ^ m) ∈ V := by
    rw [← valuation_aeval_le_pow V hden]
    simpa [map_mul, map_pow, mul_pow] using hle
  obtain ⟨hlo_118, hRb⟩ := (hV _).1 hR
  have ten_101 : (y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le a₁) ^ 3 * y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le a₂ = (y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le a₃) ^ 3 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hπ]
    congr 1
    push_cast
    linarith
  have e₁ : a₁ = u₁ * y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le a₁ := by simp [u₁, div_mul_cancel₀ _ (zpow_ne_zero _ hπ)]
  have e₂ : a₂ = finite_index_system_data * y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le a₂ := by simp [finite_index_system_data, div_mul_cancel₀ _ (zpow_ne_zero _ hπ)]
  have e₃ : a₃ = u₃ * y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le a₃ := by simp [u₃, div_mul_cancel₀ _ (zpow_ne_zero _ hπ)]
  have local_valuation_transfer_of_variable_family : algebraMap Ω F c ^ 3 * a₁ ^ 3 * a₂ / (a₃ ^ 3 * algebraMap Ω F T ^ m) *
      (u₃ ^ 3 * algebraMap Ω F T ^ m) = algebraMap Ω F c ^ 3 * u₁ ^ 3 * finite_index_system_data := by
    rw [div_mul_eq_mul_div, div_eq_iff hden]
    rw [e₁, e₂, e₃]
    linear_combination (algebraMap Ω F c ^ 3 * u₁ ^ 3 * finite_index_system_data * u₃ ^ 3 * algebraMap Ω F T ^ m) * ten_101
  have hvm : ∀ {f f' : F}, y.finrank_le_sum_local_contributions 0 f → y.finrank_le_sum_local_contributions 0 f' → y.val (f * f') = y.val f * y.val f' :=
    fun hf hf' => y.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 hf hf'
  have hvc : ∀ z : Ω, y.val (algebraMap Ω F z) = z := y.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31
  have mem_bot_of_is_algebraic : ∀ z : Ω, y.finrank_le_sum_local_contributions 0 (algebraMap Ω F z) := fun z => y.constant_regular_at_place hC.field_algebra_condition z
  have wed_100 := congrArg (fun f => b (y.val f)) local_valuation_transfer_of_variable_family
  rw [hvm hlo_118 (regular_mul hC (order_nonneg_pow hC hg₃ 3) (order_nonneg_pow hC (mem_bot_of_is_algebraic T) m)),
    hvm (order_nonneg_pow hC hg₃ 3) (order_nonneg_pow hC (mem_bot_of_is_algebraic T) m), valuation_bound_of_curve_expansion hC hg₃, valuation_bound_of_curve_expansion hC (mem_bot_of_is_algebraic T), hvc,
    hvm (regular_mul hC (order_nonneg_pow hC (mem_bot_of_is_algebraic c) 3) (order_nonneg_pow hC hg₁ 3)) hg₂,
    hvm (order_nonneg_pow hC (mem_bot_of_is_algebraic c) 3) (order_nonneg_pow hC hg₁ 3), valuation_bound_of_curve_expansion hC (mem_bot_of_is_algebraic c), valuation_bound_of_curve_expansion hC hg₁, hvc] at wed_100
  simp only [map_mul, map_pow] at wed_100
  rw [← wed_100]
  exact mul_le_of_le_one_left' hRb

end Local

theorem ratio_multiplier_lower_bound {c x₁ x₂ x₃ T : ℝ≥0} (m : ℕ) (hc : 0 < c) (h₁ : 0 < x₁) (h₂ : 0 < x₂) (h₃ : 0 < x₃)
    (hT : 0 < T) (h : c ^ 3 * x₁ ^ 3 * x₂ ≤ x₃ ^ 3 * T ^ m) :
    eta_100 x₃ - eta_100 x₁ - eta_100 x₂ / 3 + m * eta_100 T / 3 ≤ eta_100 c := by
  have hc' : (0 : ℝ) < c := hc
  have h₁' : (0 : ℝ) < x₁ := h₁
  have h₂' : (0 : ℝ) < x₂ := h₂
  have h₃' : (0 : ℝ) < x₃ := h₃
  have hT' : (0 : ℝ) < T := hT
  have hl := Real.log_le_log (by positivity) (show ((c ^ 3 * x₁ ^ 3 * x₂ : ℝ≥0) : ℝ) ≤ (x₃ ^ 3 * T ^ m : ℝ≥0) by
    exact_mod_cast h)
  push_cast at hl
  rw [Real.log_mul (by positivity) h₂'.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hl
  unfold eta_100
  push_cast at hl
  linarith

theorem exists_nonzero_weighted_fiber {ι : Type} (V : ValuationSubring F) (A : Finset ι) (f : ι → F) (eva_108 : ∃ i ∈ A, f i ≠ 0) :
    ∃ i ∈ A, f i ≠ 0 ∧ A.sup (fun j => V.valuation (f j)) = V.valuation (f i) ∧ ∀ j ∈ A, f j / f i ∈ V := by
  obtain ⟨i₁, hi₁, hf₁⟩ := eva_108
  obtain ⟨i, hi, hmax⟩ := A.exists_max_image (fun j => V.valuation (f j)) ⟨i₁, hi₁⟩
  have h0 : f i ≠ 0 := by
    intro h0
    have := hmax i₁ hi₁
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hf₁ this
  exact ⟨i, hi, h0, le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun j => V.valuation (f j)) hi),
    fun j hj => (valuation_aeval_le_pow V h0).1 (hmax j hj)⟩

theorem valuation_product_factor_bound [IsCurveFunctionField Ω F] (hC : Bou_101) {y : Place_1 Ω F} {b : Valuation Ω ℝ≥0} {V : ValuationSubring F}
    (hV : ∀ f, f ∈ V ↔ y.finrank_le_sum_local_contributions 0 f ∧ b (y.val f) ≤ 1) {ι : Type} (A : Finset ι) (f : ι → F) {i : ι} (hi : i ∈ A)
    (h0 : f i ≠ 0) (height_ratio_le : ∀ j ∈ A, f j / f i ∈ V) :
    A.sup (fun j => y.R.valuation (f j)) = y.R.valuation (f i) :=
  le_antisymm (Finset.sup_le fun j hj => (valuation_aeval_le_pow y.R h0).2 ((hC.field_algebra_condition_4 Ω F y _).2 ((hV _).1 (height_ratio_le j hj)).1))
    (Finset.le_sup (f := fun j => y.R.valuation (f j)) hi)

end BoundedSpecialization

open BoundedSpecialization in
theorem valuation_restriction_condition_5 : valuation_restriction_condition_22 := by
  intro k transcendence_basis_specialization_step exists_linear_derivation_matrix L Ω F _ _ _ _ _ _ t h hg ρ r E η ξ hE n d hd y
  have hC := k.has_100
  have exi_136 := k.valuation_matrix_of_block_normal_form h
  obtain ⟨⟨hlo_200, -⟩, derivation_on_vacuum_solutions⟩ := exists_linear_derivation_matrix L Ω F t h hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := derivation_on_vacuum_solutions n d hd
  obtain ⟨pol_110, polynomial_relation_iff, -⟩ := transcendence_basis_specialization_step.discriminant_error_condition L Ω t h
  let φs : AbsoluteValueExtensionPoint L t → ℝ := fun b => eta_100 (exists_column_choice_for_det_product (fun i : d => i.1.s) y b.1)
  let h_loc_11220 : AbsoluteValueExtensionPoint L t → ℝ := fun b => eta_100 (exists_column_choice_for_det_product (fun i : d => i.1.g.2) y b.1)
  let h_loc_17602 : AbsoluteValueExtensionPoint L t → ℝ := fun b => eta_100 (exists_column_choice_for_det_product (fun q : E.l => q.1) y b.1)
  let h_mem_188 : AbsoluteValueExtensionPoint L t → ℝ := fun b => eta_100 (max 1 (b.1 t))
  have hs : Isn_100 φs := nonsingular_bounded_ratio_multiplier_coordinates exi_136 _ y
  have hgs : Isn_100 h_loc_11220 := nonsingular_bounded_ratio_multiplier_coordinates exi_136 _ y
  have hls : Isn_100 h_loc_17602 := nonsingular_bounded_ratio_multiplier_coordinates exi_136 _ y
  have hTs : Isn_100 h_mem_188 := pol_110
  have hTm : mul_volume_ball_le_lintegral_of_circle_average h_mem_188 = -1 := polynomial_relation_iff
  have h_loc_10767 : ∀ {φ ψ : AbsoluteValueExtensionPoint L t → ℝ}, Isn_100 φ → Isn_100 ψ → Isn_100 (φ + ψ) :=
    fun hφ hψ => exi_136.map₂ (· + ·) _ _ (by simp) hφ hψ
  have h_loc_10813 : ∀ (a : ℝ) {φ : AbsoluteValueExtensionPoint L t → ℝ}, Isn_100 φ → Isn_100 (a • φ) :=
    fun a φ hφ => exi_136.map₂ (fun x _ => a * x) φ φ (by simp) hφ hφ
  have h1 := h_loc_10813 (-1) hs
  have h2 := h_loc_10813 (-(1 / 3)) hls
  have h3 := h_loc_10813 ((E.k : ℝ) / 3) hTs
  have h12 := h_loc_10767 hgs h1
  have h_loc_14675 := h_loc_10767 h12 h2
  refine ⟨h_loc_11220 + (-1 : ℝ) • φs + (-(1 / 3) : ℝ) • h_loc_17602 + ((E.k : ℝ) / 3) • h_mem_188, h_loc_10767 h_loc_14675 h3, ?_, ?_⟩
  · have I := exi_136.valuation_extension_condition_77
    have eval_sum_smul_basis : affineHeight_1 L (fun i : d => i.1.s) t y = -mul_volume_ball_le_lintegral_of_circle_average φs := rfl
    have eg : affineHeight_1 L (fun i : d => i.1.g.2) t y = -mul_volume_ball_le_lintegral_of_circle_average h_loc_11220 := rfl
    have el : affineHeight_1 L (fun q : E.l => q.1) t y = -mul_volume_ball_le_lintegral_of_circle_average h_loc_17602 := rfl
    rw [I.add _ _ h_loc_14675 h3, I.add _ _ h12 h2, I.add _ _ hgs h1, I.smul _ _ hs, I.smul _ _ hls, I.smul _ _ hTs, hTm,
      eval_sum_smul_basis, eg, el]
    ring
  · intro b μ hμ
    obtain ⟨𝒜, h𝒜⟩ := transcendence_basis_specialization_step.atlas L Ω F t h E.X ∅
    obtain ⟨hVc, h_ne_zero_518, -⟩ := (transcendence_basis_specialization_step.rings L Ω F t h E.X b (𝒜.S b) (𝒜.M b) (h𝒜.model b)).1 y
    obtain ⟨c, hc, h_le_1868, hcle⟩ := hμ y (induced_valuation_subring y b.1) hVc
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs0
    obtain ⟨j₀, degree_budget⟩ := Function.ne_iff.1 hg0
    obtain ⟨q₀, hq₀⟩ := Function.ne_iff.1 hlo_200
    obtain ⟨i₁, hi₁, h₁, finite_family_of_valuation_bound, hd₁⟩ := exists_nonzero_weighted_fiber (induced_valuation_subring y b.1) d (fun i => i.s) ⟨i₀.1, i₀.2, hi₀⟩
    obtain ⟨i₃, hi₃, h₃, hsg, hd₃⟩ := exists_nonzero_weighted_fiber (induced_valuation_subring y b.1) d (fun i => i.g.2) ⟨j₀.1, j₀.2, degree_budget⟩
    obtain ⟨a₂, ha₂, h₂, exists_bounded_automorphy_factor_1, hd₂⟩ := exists_nonzero_weighted_fiber (induced_valuation_subring y b.1) E.l (fun q => q) ⟨q₀.1, q₀.2, hq₀⟩
    obtain ⟨-, locs⟩ := uniformizer_power_estimate hC hVc (fun i : d => i.1.s) ⟨i₁, hi₁⟩ h₁ (fun i => hd₁ i.1 i.2)
    obtain ⟨-, h_arg_9252⟩ := uniformizer_power_estimate hC hVc (fun i : d => i.1.g.2) ⟨i₃, hi₃⟩ h₃ (fun i => hd₃ i.1 i.2)
    obtain ⟨-, coordinate_lift_absolute_bound⟩ := uniformizer_power_estimate hC hVc (fun q : E.l => q.1) ⟨a₂, ha₂⟩ h₂ (fun q => hd₂ q.1 q.2)
    obtain ⟨e1, e2, -⟩ := hd.sec y.R y.coefficient_map_eq
    have r1 : exists_injective_matrix_extension d y.R = y.R.valuation i₁.s := valuation_product_factor_bound hC hVc d (fun i => i.s) hi₁ h₁ hd₁
    have add_le_mul_add_div : exists_combined_theta_data d y.R = y.R.valuation i₃.g.2 := valuation_product_factor_bound hC hVc d (fun i => i.g.2) hi₃ h₃ hd₃
    have r2 : E.l.sup y.R.valuation = y.R.valuation a₂ := valuation_product_factor_bound hC hVc E.l (fun q => q) ha₂ h₂ hd₂
    rw [r1, r2] at e1
    rw [add_le_mul_add_div, r2] at e2
    have h_loc_11950 : 3 * y.valuation_pow_degree_le_of_total_degree_le i₃.g.2 = 3 * y.valuation_pow_degree_le_of_total_degree_le i₁.s + y.valuation_pow_degree_le_of_total_degree_le a₂ := by
      have wed_100 : y.R.valuation (i₃.g.2 ^ 3) = y.R.valuation (i₁.s ^ 3 * a₂) := by
        rw [map_pow, map_mul, map_pow, e2, pow_succ, e1]
      have hA := (valuation_le_iff_order_bound hC y (mul_ne_zero (pow_ne_zero 3 h₁) h₂)).1 wed_100.le
      have hB := (valuation_le_iff_order_bound hC y (pow_ne_zero 3 h₃)).1 wed_100.ge
      rw [y.filtration_iff_le_valuation (pow_ne_zero 3 h₃)] at hA
      rw [y.filtration_iff_le_valuation (mul_ne_zero (pow_ne_zero 3 h₁) h₂)] at hB
      rw [hC.intermediate_field_polynomial_condition_holds_6 Ω F y _ _ (pow_ne_zero 3 h₁) h₂, y.valuation_exponent_pow hC.intermediate_field_polynomial_condition_holds_6 h₁, y.valuation_exponent_pow hC.intermediate_field_polynomial_condition_holds_6 h₃] at hA hB
      push_cast at hA hB
      omega
    have hlo_166 : ∃ T : Ω, T ≠ 0 ∧ exists_ring_maps_with_nilpotent_images t E (induced_valuation_subring y b.1) = (induced_valuation_subring y b.1).valuation (algebraMap Ω F T) ^ E.k ∧
        b.1 T = max 1 (b.1 t) := by
      unfold exists_ring_maps_with_nilpotent_images
      by_cases hbt : b.1 t ≤ 1
      · refine ⟨1, one_ne_zero, ?_, by rw [map_one, max_eq_left hbt]⟩
        rw [map_one, map_one, max_eq_left (((induced_valuation_subring y b.1).valuation_le_one_iff _).2 (h_ne_zero_518 t hbt))]
      · have exc_101 : t ≠ 0 := by
          rintro rfl
          simp at hbt
        have hnot : algebraMap Ω F t ∉ induced_valuation_subring y b.1 := fun hm => hbt (by
          simpa [y.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31] using ((hVc _).1 hm).2)
        refine ⟨t, exc_101, ?_, (max_eq_right (not_le.1 hbt).le).symm⟩
        rw [max_eq_right (le_of_lt (not_le.1 (mt ((induced_valuation_subring y b.1).valuation_le_one_iff _).1 hnot)))]
    obtain ⟨T, adj_101, hlo_166, h_loc_2699⟩ := hlo_166
    have h_loc_15586 : exists_injective_matrix_extension d (induced_valuation_subring y b.1) = (induced_valuation_subring y b.1).valuation i₁.s := finite_family_of_valuation_bound
    have h_surj_4 : exists_combined_theta_data d (induced_valuation_subring y b.1) = (induced_valuation_subring y b.1).valuation i₃.g.2 := hsg
    have hsl' : E.l.sup (induced_valuation_subring y b.1).valuation = (induced_valuation_subring y b.1).valuation a₂ := exists_bounded_automorphy_factor_1
    rw [h_loc_15586, h_surj_4, hsl', hlo_166] at hcle
    have hk := valuation_product_comparison hC hVc E.k h₁ h₂ h₃ adj_101 h_loc_11950 hcle
    have locs' : exists_column_choice_for_det_product (fun i : d => i.1.s) y b.1 = b.1 (y.val (i₁.s / y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le i₁.s)) := locs
    have h_loc_8985 : exists_column_choice_for_det_product (fun i : d => i.1.g.2) y b.1 = b.1 (y.val (i₃.g.2 / y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le i₃.g.2)) := h_arg_9252
    have h_loc_19558 : exists_column_choice_for_det_product (fun q : E.l => q.1) y b.1 = b.1 (y.val (a₂ / y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le a₂)) := coordinate_lift_absolute_bound
    have pos : ∀ {a : F}, a ≠ 0 → 0 < b.1 (y.val (a / y.exists_bounded_homogeneous_reduction ^ y.valuation_pow_degree_le_of_total_degree_le a)) := fun ha =>
      valuation_coe_pos_of_ne_zero b.1 (eval_denominator_ne_zero hC (normalized_element_integral (y := y) hC ha).1 (normalized_element_integral (y := y) hC ha).2.1)
    rw [h_loc_2699, ← locs', ← h_loc_8985, ← h_loc_19558] at hk
    have hfin := ratio_multiplier_lower_bound E.k (valuation_coe_pos_of_ne_zero b.1 hc) (locs' ▸ pos h₁) (h_loc_19558 ▸ pos h₂) (h_loc_8985 ▸ pos h₃)
      (lt_of_lt_of_le one_pos (le_max_left _ _)) hk
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, φs, h_loc_11220, h_loc_17602, h_mem_188]
    linarith

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
