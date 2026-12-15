import P.FieldPointFunctor_M11548
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

namespace indexed_configuration

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def shift (a : Derivation ℤ F F) (X : Frame Ω F) (θ : F) : Derivation ℤ F F :=
  a - θ • X.D.restrictScalars ℤ

theorem twisted_shift_apply (a : Derivation ℤ F F) (X : Frame Ω F) (θ f : F) :
    shift a X θ f = a f - θ * X.D f := by
  simp [shift]

def map_of_equiv_add_smul (X : Frame Ω F) (e : F) : Derivation ℤ F F := e • X.D.restrictScalars ℤ

theorem directional_deriv_eq_sum_pderiv (X : Frame Ω F) (e f : F) : map_of_equiv_add_smul X e f = e * X.D f := by
  simp [map_of_equiv_add_smul]

theorem valuation_map_base_field (X : Frame Ω F) (e : F) (c : Ω) : map_of_equiv_add_smul X e (algebraMap Ω F c) = 0 := by
  simp [directional_deriv_eq_sum_pderiv]

theorem shift_algebra_map (a : Derivation ℤ F F) (X : Frame Ω F) (θ : F) (c : Ω) :
    shift a X θ (algebraMap Ω F c) = a (algebraMap Ω F c) := by
  simp [twisted_shift_apply]

theorem shift_apply_eq_zero (a : Derivation ℤ F F) (X : Frame Ω F) {p : F} (hp : X.D p ≠ 0) :
    shift a X (a p / X.D p) p = 0 := by
  rw [twisted_shift_apply, div_mul_cancel₀ _ hp, sub_self]

theorem valuation_shift_bound {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F} (hl : CompatibleReductionLift d a) {b : Valuation Ω ℝ≥0}
    (hd : ∀ c, b (d c) ≤ b c) {w : Valuation F ℝ≥0} (hw : ∀ c, w (algebraMap Ω F c) = b c) (X : Frame Ω F)
    (θ : F) (c : Ω) : w (shift a X θ (algebraMap Ω F c)) ≤ b c := by
  rw [shift_algebra_map, hl c, hw]
  exact hd c

theorem valuation_scalar_action_le {b : Valuation Ω ℝ≥0} {w : Valuation F ℝ≥0} (X : Frame Ω F) (e : F) (c : Ω) :
    w (map_of_equiv_add_smul X e (algebraMap Ω F c)) ≤ b c := by
  rw [valuation_map_base_field, map_zero]
  exact zero_le

theorem derivation_bound_of_constant_product {b : Valuation Ω ℝ≥0} {w : Valuation F ℝ≥0} (hw : ∀ c, w (algebraMap Ω F c) = b c)
    {p q : F} {c : Ω} (hc0 : c ≠ 0) (hpq : p * q = algebraMap Ω F c) (δ : Derivation ℤ F F)
    (hc : w (δ (algebraMap Ω F c)) ≤ b c) (hp : w (δ p) ≤ w p) : w (δ q) ≤ w q := by
  have h0 : p * q ≠ 0 := by rw [hpq]; exact (map_ne_zero _).2 hc0
  have e : p * δ q = δ (algebraMap Ω F c) - q * δ p := by
    rw [← hpq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have h1 : w p * w (δ q) ≤ w p * w q := by
    rw [← map_mul, e]
    refine (Valuation.map_sub _ _ _).trans (max_le (hc.trans ?_) ?_)
    · rw [← hw, ← hpq, map_mul]
    · rw [map_mul, mul_comm (w p)]
      exact mul_le_mul_right hp _
  exact le_of_mul_le_mul_left h1 (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (left_ne_zero_of_mul h0)))

theorem ne_constant_of_order_one {K : Type} [Field K] [Algebra L K] [IsCurveFunctionField L K] (hC : Bou_101) (P : Place_1 L K) {g : K}
    (h : P.valuation_pow_degree_le_of_total_degree_le g = 1) (c : L) : g ≠ algebraMap L K c := by
  rintro rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, P.valuation_eq_exp_neg_order] at h
    exact absurd h (by norm_num)
  · rw [hC.field_algebra_condition L K P c hc] at h
    exact absurd h (by norm_num)

theorem local_section_scalar_formula {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} {b : Valuation Ω ℝ≥0} (hM : LocalSectionSlopeCondition b M) {β : S.monodromy_comparison_condition}
    (hn : β ∈ S.filtration_data_of_injective_cast) : ∃ c : Ω, M.par β ≠ 0 ∧ (M.par β)⁻¹ = M.par (S.adj_100 β) * algebraMap Ω F c := by
  obtain ⟨c, hc0, -, hpq⟩ := (hM.par β).2.2 hn
  have h0 : M.par β * M.par (S.adj_100 β) ≠ 0 := by rw [hpq]; exact (map_ne_zero _).2 hc0
  refine ⟨c⁻¹, left_ne_zero_of_mul h0, ?_⟩
  rw [map_inv₀, ← hpq, mul_inv, ← mul_assoc, mul_comm (M.par (S.adj_100 β)), mul_assoc,
    mul_inv_cancel₀ (right_ne_zero_of_mul h0), mul_one]

omit [Algebra L Ω] in
theorem derivation_ratio_eq_shift {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (X : Frame Ω F) (a : Derivation ℤ F F) (β : S.monodromy_comparison_condition)
    (hD : X.D (M.par β) ≠ 0) (θ : F) :
    (a (M.par β) / X.D (M.par β) - θ) / M.gen X β =
      shift a X θ (M.par β) / (if β ∈ S.filtration_data_of_injective_cast then M.par β else 1) := by
  rw [AnalyticLocalSection.gen, twisted_shift_apply, div_div_eq_mul_div, sub_mul, div_mul_cancel₀ _ hD]

variable [IsCurveFunctionField Ω F] {t : Ω}

theorem regular_at_place_of_interpolation (hC : Bou_101) (y : Place_1 Ω F) {z : F} (hz : y.valuation_pow_degree_le_of_total_degree_le z = 1) (δ : Derivation ℤ F F)
    (e : Derivation ℤ Ω Ω) (he : ∀ c, δ (algebraMap Ω F c) = algebraMap Ω F (e c)) (h : y.finrank_le_sum_local_contributions 0 (δ z))
    {o : F} (ho : y.finrank_le_sum_local_contributions 0 o) : y.finrank_le_sum_local_contributions 0 (δ o) := by
  have hk := (hC.field_finset_condition Ω F y z δ e hz he).1.2 ((hC.field_algebra_condition_4 Ω F y _).2 h)
  exact (hC.field_algebra_condition_4 Ω F y _).1 (hk o ((hC.field_algebra_condition_4 Ω F y o).2 ho))

theorem weight_bound_of_log_separation (k : NormalLevelSubgroup) (hB : TrivialPolynomialReduction L t) (X : Frame Ω F) (b : AbsoluteValueExtensionPoint L t) {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S}
    (hM : LocalSectionSlopeCondition b.1 M) (β : S.monodromy_comparison_condition) (δ : Derivation ℤ F F) (hc : ∀ c, M.v β.1 (δ (algebraMap Ω F c)) ≤ b.1 c)
    (hp : M.v β.1 (δ (M.par β)) ≤ 1) (g : F) : M.v β.1 (δ g) ≤ M.v β.1 g := by
  have hG := ((k.model.vertex L Ω F t hB X b S M hM β.1).1 (M.par β) (hM.par β).1.2.1
    (fun c => ne_constant_of_order_one k.has_100 β.2 (hM.par β).2.1 c)).1
  exact (k.pow_dvd_of_mem_sup_span L Ω F t hB b (M.v β.1) (M.par β) hG).2.1 δ hc hp g

theorem derivation_bound_on_constants (k : NormalLevelSubgroup) (hB : TrivialPolynomialReduction L t) (X : Frame Ω F) (b : AbsoluteValueExtensionPoint L t) {S : FiniteFieldFamily L}
    {M : AnalyticLocalSection Ω F S} (hM : LocalSectionSlopeCondition b.1 M) (β : S.monodromy_comparison_condition) (δ : Derivation ℤ F F)
    (hc : ∀ i c, M.v i (δ (algebraMap Ω F c)) ≤ b.1 c) (h1 : M.v β.1 (δ (M.par β)) ≤ 1)
    (h2 : β ∈ S.filtration_data_of_injective_cast → M.v (S.adj_100 β).1 (δ (M.par β)) ≤ M.v (S.adj_100 β).1 (M.par β)) {o : F}
    (ho : o ∈ M.Pol_101 β) : M.v β.1 (δ o) ≤ 1 ∧ M.v (S.adj_100 β).1 (δ o) ≤ 1 := by
  refine ⟨(weight_bound_of_log_separation k hB X b hM β δ (hc _) h1 o).trans ho.2.1, ?_⟩
  by_cases hn : β ∈ S.filtration_data_of_injective_cast
  · obtain ⟨c, hc0, -, hpq⟩ := (hM.par β).2.2 hn
    have hq : M.v (S.adj_100 β).1 (δ (M.par (S.adj_100 β))) ≤ 1 :=
      (derivation_bound_of_constant_product (hM.ext _) hc0 hpq δ (hc _ c) (h2 hn)).trans (hM.par (S.adj_100 β)).1.2.1
    exact (weight_bound_of_log_separation k hB X b hM (S.adj_100 β) δ (hc _) hq o).trans ho.2.2
  · have e : S.adj_100 β = β := S.not_mem_iff_fixed.1 hn
    rw [e]
    exact (weight_bound_of_log_separation k hB X b hM β δ (hc _) h1 o).trans ho.2.1

theorem local_parameter_order (k : NormalLevelSubgroup) (hB : TrivialPolynomialReduction L t) (X : Frame Ω F) (b : AbsoluteValueExtensionPoint L t) {S : FiniteFieldFamily L}
    {M : AnalyticLocalSection Ω F S} (hM : LocalSectionSlopeCondition b.1 M) (β : S.monodromy_comparison_condition) {x : Place_1 Ω F} (hx : M.Over x β) :
    x.valuation_pow_degree_le_of_total_degree_le (M.par β - algebraMap Ω F (x.val (M.par β))) = 1 :=
  ((k.model.coord L Ω F t hB X b S M hM β).1 x hx).2

theorem parameter_derivative_ne_zero (k : NormalLevelSubgroup) (hB : TrivialPolynomialReduction L t) (X : Frame Ω F) (b : AbsoluteValueExtensionPoint L t) {S : FiniteFieldFamily L}
    {M : AnalyticLocalSection Ω F S} (hM : LocalSectionSlopeCondition b.1 M) (β : S.monodromy_comparison_condition) : X.D (M.par β) ≠ 0 := by
  obtain ⟨x, hx⟩ := (k.relation_height_data hB X hM).exists_strip_exp_power β
  have h := X.deriv_ne_zero_of_order_one_1 k.has_100.field_algebra_condition k.has_100.continuous_polynomial_eq k.has_100.field_algebra_condition_10 x
    (local_parameter_order k hB X b hM β hx)
  simpa using h

theorem exists_shift_integral_at_sections (k : NormalLevelSubgroup) (hB : TrivialPolynomialReduction L t) (X : Frame Ω F) (b : AbsoluteValueExtensionPoint L t) {S : FiniteFieldFamily L}
    {M : AnalyticLocalSection Ω F S} (hM : LocalSectionSlopeCondition b.1 M) (a : Derivation ℤ F F) :
    ∃ f, ∀ i, M.v i (shift a X f (M.z i)) ≤ 1 := by
  have hz : ∀ i, X.D (M.z i) ≠ 0 := fun i => (k.model.vertex L Ω F t hB X b S M hM i).2.2
  have hw : ∀ i, M.v i (X.D (M.z i)) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hz i)
  have := S.pos
  let s : ℝ≥0 := Finset.univ.inf' Finset.univ_nonempty fun i => (M.v i (X.D (M.z i)))⁻¹
  have hs : 0 < s := (Finset.lt_inf'_iff _).2 fun i _ => inv_pos.2 (zero_lt_iff.2 (hw i))
  have hM' := k.relation_height_data hB X hM
  obtain ⟨f, hf⟩ := k.approx L Ω F b.1 (k.alg_closed_extension_of_trivial_reduction hB b) S.ι M.v hM.inj (fun i => ⟨hM.ext i, hM'.group i⟩)
    (fun i => a (M.z i) / X.D (M.z i)) s hs
  refine ⟨f, fun i => ?_⟩
  have e : shift a X f (M.z i) = X.D (M.z i) * (a (M.z i) / X.D (M.z i) - f) := by
    rw [twisted_shift_apply, mul_sub, mul_div_cancel₀ _ (hz i)]
    ring
  rw [e, map_mul, Valuation.map_sub_swap]
  calc M.v i (X.D (M.z i)) * M.v i (f - a (M.z i) / X.D (M.z i))
      ≤ M.v i (X.D (M.z i)) * s := mul_le_mul_right (hf i).le _
    _ ≤ M.v i (X.D (M.z i)) * (M.v i (X.D (M.z i)))⁻¹ :=
      mul_le_mul_right (Finset.inf'_le _ (Finset.mem_univ i)) _
    _ = 1 := mul_inv_cancel₀ (hw i)

end indexed_configuration

open indexed_configuration in
theorem valued_field_extension_bound : indexed_configuration_of_discriminant_error := by
  intro k _ L Ω F _ _ _ _ _ _ t hB X b S M hM d a hl hd
  have h_loc_20222 : ∀ θ i c, M.v i (shift a X θ (algebraMap Ω F c)) ≤ b.1 c :=
    fun θ i c => valuation_shift_bound hl hd (hM.ext i) X θ c
  have dependent_of_height_axioms : ∀ e i c, M.v i (map_of_equiv_add_smul X e (algebraMap Ω F c)) ≤ b.1 c := fun e i c => valuation_scalar_action_le X e c
  have hD : ∀ β, X.D (M.par β) ≠ 0 := parameter_derivative_ne_zero k hB X b hM
  refine ⟨?_, fun β => ⟨?_, ?_⟩⟩
  · obtain ⟨f, hf⟩ := exists_shift_integral_at_sections k hB X b hM a
    have key : ∀ i g, M.v i (shift a X f g) ≤ M.v i g := fun i g =>
      (k.pow_dvd_of_mem_sup_span L Ω F t hB b (M.v i) (M.z i) (k.model.vertex L Ω F t hB X b S M hM i).2.1).2.1 _
        (h_loc_20222 f i) (hf i) g
    refine ⟨f, fun β => ?_⟩
    rw [derivation_ratio_eq_shift M X a β (hD β)]
    have fin : ∀ i, M.v i (M.par β) ≤ 1 →
        M.v i (shift a X f (M.par β) / (if β ∈ S.filtration_data_of_injective_cast then M.par β else 1)) ≤ 1 := by
      intro i hi
      split_ifs with hn
      · obtain ⟨c, hp0, -⟩ := local_section_scalar_formula hM hn
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hp0))).2 (key i _)
      · rw [div_one]
        exact (key i _).trans hi
    exact ⟨fin _ (hM.par β).1.2.1, fin _ (hM.par β).1.2.2⟩
  · intro y hy
    have hz : y.valuation_pow_degree_le_of_total_degree_le y.exists_bounded_homogeneous_reduction = 1 := y.rec_101 k.has_100.algebraic_extension_condition_3
    have hDz : X.D y.exists_bounded_homogeneous_reduction ≠ 0 :=
      X.deriv_ne_zero_of_order_one_1 k.has_100.field_algebra_condition k.has_100.continuous_polynomial_eq k.has_100.field_algebra_condition_10 y hz
    have hk : y.finrank_le_sum_local_contributions 0 (shift a X (a y.exists_bounded_homogeneous_reduction / X.D y.exists_bounded_homogeneous_reduction) (M.par β)) :=
      regular_at_place_of_interpolation k.has_100 y hz _ d (fun c => by rw [shift_algebra_map, hl])
        (by rw [shift_apply_eq_zero a X hDz]; exact y.local_contribution_bound_zero 0) ((hM.par β).1.1 y hy)
    rw [← neg_sub, neg_div, derivation_ratio_eq_shift M X a β (hD β)]
    apply y.local_bound_neg k.has_100.intermediate_field_polynomial_condition_holds_6
    split_ifs with hn
    · obtain ⟨c, -, hinv⟩ := local_section_scalar_formula hM hn
      have hq : y.finrank_le_sum_local_contributions 0 (M.par (S.adj_100 β)) := (hM.par (S.adj_100 β)).1.1 y (M.over_transform_iff.2 hy)
      rw [div_eq_mul_inv, hinv]
      simpa only [add_zero] using
        y.place_bound_const_mul k.has_100.intermediate_field_polynomial_condition_holds_6 hk (y.place_bound_const_mul k.has_100.intermediate_field_polynomial_condition_holds_6 hq (y.constant_regular_at_place k.has_100.field_algebra_condition c))
    · rwa [div_one]
  · intro o ho
    have h_loc_6066 := hD β
    have mat_106 : ∀ (δ : Derivation ℤ F F) (e : Derivation ℤ Ω Ω),
        (∀ c, δ (algebraMap Ω F c) = algebraMap Ω F (e c)) →
        (∀ x, M.Over x β → x.finrank_le_sum_local_contributions 0 (δ (M.par β))) → ∀ x, M.Over x β → x.finrank_le_sum_local_contributions 0 (δ o) := by
      intro δ e he h x hx
      refine regular_at_place_of_interpolation k.has_100 x (local_parameter_order k hB X b hM β hx) δ e he ?_ (ho.1 x hx)
      rw [map_sub, he]
      exact x.local_bound_sub k.has_100.intermediate_field_polynomial_condition_holds_6 k.has_100.to_add_valuation_1 (h x hx) (x.constant_regular_at_place k.has_100.field_algebra_condition _)
    have hg : map_of_equiv_add_smul X (M.gen X β) (M.par β) = if β ∈ S.filtration_data_of_injective_cast then M.par β else 1 := by
      rw [directional_deriv_eq_sum_pderiv, AnalyticLocalSection.gen, div_mul_cancel₀ _ h_loc_6066]
    rw [← twisted_shift_apply, ← directional_deriv_eq_sum_pderiv]
    refine ⟨⟨mat_106 _ d (fun c => by rw [shift_algebra_map, hl])
        (fun x _ => by rw [shift_apply_eq_zero a X h_loc_6066]; exact x.local_contribution_bound_zero 0),
      derivation_bound_on_constants k hB X b hM β _ (h_loc_20222 _) (by rw [shift_apply_eq_zero a X h_loc_6066, map_zero]; exact zero_le_one)
        (fun _ => by rw [shift_apply_eq_zero a X h_loc_6066, map_zero]; exact zero_le) ho⟩,
      ⟨mat_106 _ 0 (fun c => by rw [valuation_map_base_field]; simp) (fun x hx => ?_),
      derivation_bound_on_constants k hB X b hM β _ (dependent_of_height_axioms _) ?_ (fun hn => by rw [hg]; simp [hn]) ho⟩⟩
    · rw [hg]
      split_ifs
      · exact (hM.par β).1.1 x hx
      · simpa using x.constant_regular_at_place k.has_100.field_algebra_condition (1 : Ω)
    · rw [hg]
      split_ifs
      · exact (hM.par β).1.2.1
      · simp

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
