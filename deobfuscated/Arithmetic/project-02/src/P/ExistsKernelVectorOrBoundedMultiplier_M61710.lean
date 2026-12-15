import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_compatibility_condition_holds

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
  {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S}

theorem over_adjoint_iff (x : Place_1 Ω F) (β : S.monodromy_comparison_condition) : M.Over x (S.adj_100 β) ↔ M.Over x β := by
  unfold AnalyticLocalSection.Over
  rw [S.pointwise_refl_eq_1]
  exact or_comm

theorem atlas_invariant_under_adjoint (β : S.monodromy_comparison_condition) : M.Pol_101 (S.adj_100 β) = M.Pol_101 β := by
  ext a
  simp only [AnalyticLocalSection.Pol_101, Set.mem_ofPred_eq, over_adjoint_iff, S.pointwise_refl_eq_1]
  tauto

theorem exists_finsupp_finite_place_exponents (k : NormalLevelSubgroup) (i : S.ι) : Nonempty (Place_1 L (S.K i)) := by
  have := k.has_100.algebraic_field_condition_1 L (S.K i)
  infer_instance

theorem valuation_eq_one_of_close_to_nonzero_scalar {w : Valuation F ℝ≥0} {a : F} (ha : a ≠ 0) (h1 : w a ≤ 1) (h2 : w a⁻¹ ≤ 1) :
    w a = 1 := by
  rw [map_inv₀] at h2
  have eva_108 : w a ≠ 0 := (Valuation.ne_zero_iff w).mpr ha
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = w a * (w a)⁻¹ := (mul_inv_cancel₀ eva_108).symm
    _ ≤ w a * 1 := by gcongr
    _ = w a := mul_one _

theorem combined_theta_relation_vanishes (k : NormalLevelSubgroup) {β : S.monodromy_comparison_condition} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.Pol_101 β) (h2 : a⁻¹ ∈ M.Pol_101 β)
    (x : Place_1 Ω F) (hx : M.Over x β) : x.valuation_pow_degree_le_of_total_degree_le a = 0 := by
  have e1 := h1.1 x hx
  have e2 := h2.1 x hx
  rw [x.filtration_iff_le_valuation ha] at e1
  rw [x.filtration_iff_le_valuation (inv_ne_zero ha), x.valuation_exponent_inv_3 k.has_100.intermediate_field_polynomial_condition_holds_6 ha] at e2
  omega

theorem factor_eq_mul_ratio {G : S.monodromy_comparison_condition → F} (hG : CompatibleLocalFactors M G) (β : S.monodromy_comparison_condition) :
    G (S.adj_100 β) / G β ≠ 0 ∧ G (S.adj_100 β) / G β ∈ M.Pol_101 β ∧ (G (S.adj_100 β) / G β)⁻¹ ∈ M.Pol_101 β ∧
      G (S.adj_100 β) = G β * (G (S.adj_100 β) / G β) := by
  refine ⟨div_ne_zero (hG.ne _) (hG.ne _), hG.adj_100 β, ?_, (mul_div_cancel₀ _ (hG.ne β)).symm⟩
  have h := hG.adj_100 (S.adj_100 β)
  rw [S.pointwise_refl_eq_1, atlas_invariant_under_adjoint] at h
  rwa [inv_div]

theorem order_specialization_eq (k : NormalLevelSubgroup) {G : S.monodromy_comparison_condition → F} (hG : CompatibleLocalFactors M G) {x : Place_1 Ω F} {β : S.monodromy_comparison_condition}
    (hx : M.Over x β) : x.valuation_pow_degree_le_of_total_degree_le (G (M.sp x)) = x.valuation_pow_degree_le_of_total_degree_le (G β) := by
  rcases hx with h | h
  · rw [h]
  · obtain ⟨hu0, hu1, hu2, hu⟩ := factor_eq_mul_ratio hG β
    rw [h, hu, k.has_100.intermediate_field_polynomial_condition_holds_6 Ω F x _ _ (hG.ne β) hu0,
      combined_theta_relation_vanishes k hu0 hu1 hu2 x (Or.inr h), add_zero]

theorem height_ratio_eq_neg_exponent {G : S.monodromy_comparison_condition → F} (hG : CompatibleLocalFactors M G) (x : Place_1 Ω F) :
    height_ratio_le M G x = -x.valuation_pow_degree_le_of_total_degree_le (G (M.sp x)) := by
  unfold height_ratio_le
  rw [CartierDivisor.divisor_of_function_apply]
  exact hG.fin.subset fun y hy => by simpa using hy

theorem coordinate_weight_eq_local_factor {G : S.monodromy_comparison_condition → F} (hG : CompatibleLocalFactors M G) (i : S.ι) (P : Place_1 L (S.K i)) :
    coordinate_value_sup M G i = M.v i (G ⟨i, P⟩) := by
  have h : (fun P' => M.v i (G ⟨i, P'⟩)) = fun _ => M.v i (G ⟨i, P⟩) :=
    funext fun P' => hG.size i P' P
  have : Nonempty (Place_1 L (S.K i)) := ⟨P⟩
  show iSup _ = _
  rw [h, ciSup_const]

theorem coordinate_weight_eq_valuation {G : S.monodromy_comparison_condition → F} (hG : CompatibleLocalFactors M G) (β : S.monodromy_comparison_condition) : coordinate_value_sup M G β.1 = M.v β.1 (G β) :=
  coordinate_weight_eq_local_factor hG β.1 β.2

theorem valuation_specialization_eq {G : S.monodromy_comparison_condition → F} (hG : CompatibleLocalFactors M G) (β : S.monodromy_comparison_condition) :
    coordinate_value_sup M G (S.adj_100 β).1 = M.v (S.adj_100 β).1 (G β) := by
  obtain ⟨hu0, hu1, hu2, hu⟩ := factor_eq_mul_ratio hG β
  rw [coordinate_weight_eq_valuation hG (S.adj_100 β), hu, map_mul, valuation_eq_one_of_close_to_nonzero_scalar hu0 hu1.2.2 hu2.2.2, mul_one]

theorem coordinate_weight_ne_zero (k : NormalLevelSubgroup) {G : S.monodromy_comparison_condition → F} (hG : CompatibleLocalFactors M G) (i : S.ι) : coordinate_value_sup M G i ≠ 0 := by
  obtain ⟨P⟩ := exists_finsupp_finite_place_exponents k (S := S) i
  rw [coordinate_weight_eq_local_factor hG i P]
  exact (Valuation.ne_zero_iff _).mpr (hG.ne _)

theorem specialization_ne_of_nonzero (k : NormalLevelSubgroup) {t : Ω} (ht : TrivialPolynomialReduction L t) {b : AbsoluteValueExtensionPoint L t} (hM : LocalSectionSlopeCondition b.1 M)
    {G : S.monodromy_comparison_condition → F} (hG : CompatibleLocalFactors M G) {β : S.monodromy_comparison_condition} (hβ : β ∉ S.filtration_data_of_injective_cast)
    (hs : ∀ x : Place_1 Ω F, x.valuation_pow_degree_le_of_total_degree_le (G (M.sp x)) ≠ 0 → M.sp x ≠ β) : M.height_estimate_of_quartic_duplication Ω β (G β) = 0 := by
  have h := k.finsum_over_fiber_eq_base_add_ite ht hM β (hG.ne β)
  rw [if_neg hβ, add_zero] at h
  rw [← h]
  have h_loc_8599 : S.adj_100 β = β := by
    by_contra eva_108
    exact hβ (by simp [FiniteFieldFamily.filtration_data_of_injective_cast, eva_108])
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  rw [finsum_eq_if]
  split_ifs with hx
  swap
  · rfl
  have hx' : M.sp x = β := by
    rcases hx with h' | h'
    · exact h'
    · rwa [h_loc_8599] at h'
  by_contra eva_108
  exact hs x (by rwa [hx']) hx'

theorem finite_place_fiber {T : Set S.monodromy_comparison_condition} (hT : T.Finite) (i : S.ι) :
    {P : Place_1 L (S.K i) | (⟨i, P⟩ : S.monodromy_comparison_condition) ∈ T}.Finite :=
  Set.Finite.of_finite_image (f := fun P => (⟨i, P⟩ : S.monodromy_comparison_condition))
    (hT.subset (by rintro _ ⟨P, hP, rfl⟩; exact hP)) (fun P _ Q _ h => by simpa using h)

theorem coordinate_divisor_eq_neg_height (k : NormalLevelSubgroup) {t : Ω} (ht : TrivialPolynomialReduction L t) {b : AbsoluteValueExtensionPoint L t} (hM : LocalSectionSlopeCondition b.1 M)
    {G : S.monodromy_comparison_condition → F} (hG : CompatibleLocalFactors M G) (i : S.ι) (P : Place_1 L (S.K i)) :
    coordinate_divisor M G i P = -M.height_estimate_of_quartic_duplication Ω ⟨i, P⟩ (G ⟨i, P⟩) := by
  unfold coordinate_divisor
  rw [CartierDivisor.divisor_of_function_apply]
  refine ((finite_place_fiber S.filtration_data_of_injective_cast.finite_toSet i).union (finite_place_fiber (hG.fin.image M.sp) i)).subset
    fun Q hQ => ?_
  simp only [Function.mem_support, ne_eq, neg_eq_zero] at hQ
  by_contra hno
  simp only [Set.mem_union, Finset.mem_coe, Set.mem_image, Set.mem_ofPred_eq,
    not_or, not_exists, not_and] at hno
  exact hQ (specialization_ne_of_nonzero k ht hM hG hno.1 fun x hx commuting_matrix_polynomial_relation => hno.2 x hx commuting_matrix_polynomial_relation)

theorem coordinate_divisor_eq_neg_height_1 (k : NormalLevelSubgroup) {t : Ω} (ht : TrivialPolynomialReduction L t) {b : AbsoluteValueExtensionPoint L t} (hM : LocalSectionSlopeCondition b.1 M)
    {G : S.monodromy_comparison_condition → F} (hG : CompatibleLocalFactors M G) (β : S.monodromy_comparison_condition) : coordinate_divisor M G β.1 β.2 = -M.height_estimate_of_quartic_duplication Ω β (G β) :=
  coordinate_divisor_eq_neg_height k ht hM hG β.1 β.2

theorem atlas_height_term_eq_zero (k : NormalLevelSubgroup) {t : Ω} (ht : TrivialPolynomialReduction L t) {b : AbsoluteValueExtensionPoint L t} (X : Frame Ω F)
    (hM : LocalSectionSlopeCondition b.1 M) (hR : ValuationRingParametrization) {γ : S.monodromy_comparison_condition} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.Pol_101 γ)
    (h2 : a⁻¹ ∈ M.Pol_101 γ) : M.height_estimate_of_quartic_duplication Ω γ a = 0 := by
  have hV := k.normal_level_of_local_section ht hM
  have wed_100 : M.v γ.1 a = 1 := valuation_eq_one_of_close_to_nonzero_scalar ha h1.2.1 h2.2.1
  have hr := (hR L Ω F t ht X b S M hM).2 γ
  have g1 := ((hr.1 a).mp (hr.2.2.2 a h1).1).2
  have g2 := ((hr.1 a⁻¹).mp (hr.2.2.2 a⁻¹ h2).1).2
  have h_loc_10644 : M.red γ.1 a ≠ 0 := fun h0 => by
    have h3 := (hM.ad_mul_vec_eq_zero_map γ.1 a h1.2.1).mp h0
    rw [wed_100] at h3
    exact lt_irrefl _ h3
  rw [hV.inv γ.1 a wed_100] at g2
  rw [hV.eq_dehomogenization_of_homogeneous_iff γ a 1 (by rw [one_smul]; exact wed_100), one_smul]
  rw [γ.2.filtration_iff_le_valuation h_loc_10644] at g1
  rw [γ.2.filtration_iff_le_valuation (inv_ne_zero h_loc_10644), γ.2.valuation_exponent_inv_3 k.has_100.intermediate_field_polynomial_condition_holds_6 h_loc_10644] at g2
  omega

theorem mem_section_iff_norm_le_one (k : NormalLevelSubgroup) {G : S.monodromy_comparison_condition → F} (hG : CompatibleLocalFactors M G) (φ : F) :
    φ ∈ valuation_admissible_set M G ↔ φ ∈ galois_double_theta_translate Ω (height_ratio_le M G) ∧ valuation_norm M G φ ≤ 1 := by
  have hn : valuation_norm M G φ ≤ 1 ↔ ∀ i, M.v i φ ≤ coordinate_value_sup M G i := by
    unfold valuation_norm
    rw [Finset.sup_le_iff]
    simp only [Finset.mem_univ, true_imp_iff]
    exact forall_congr' fun i => div_le_one₀ (pos_iff_ne_zero.mpr (coordinate_weight_ne_zero k hG i))
  have hq : ∀ (i : S.ι) (g : F), g ≠ 0 → (M.v i (φ / g) ≤ 1 ↔ M.v i φ ≤ M.v i g) :=
    fun i g hg => by
      rw [map_div₀]
      exact div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hg))
  have ho : ∀ (x : Place_1 Ω F) (g : F), g ≠ 0 → (x.finrank_le_sum_local_contributions 0 (φ / g) ↔ x.finrank_le_sum_local_contributions (x.valuation_pow_degree_le_of_total_degree_le g) φ) :=
    fun x g hg => by
      by_cases h0 : φ = 0
      · subst h0
        simp [Place_1.finrank_le_sum_local_contributions]
      · rw [x.filtration_iff_le_valuation (div_ne_zero h0 hg), x.filtration_iff_le_valuation h0, x.ord_div k.has_100.intermediate_field_polynomial_condition_holds_6 h0 hg]
        omega
  rw [k.has_100.algebraic_extension_condition_1 Ω F, hn]
  constructor
  · intro h
    refine ⟨fun x => ?_, fun i => ?_⟩
    · rw [height_ratio_eq_neg_exponent hG, neg_neg]
      exact (ho x _ (hG.ne _)).mp ((h (M.sp x)).1 x (Or.inl rfl))
    · obtain ⟨P⟩ := exists_finsupp_finite_place_exponents k (S := S) i
      rw [coordinate_weight_eq_local_factor hG i P]
      exact (hq i _ (hG.ne _)).mp (h ⟨i, P⟩).2.1
  · rintro ⟨h1, h2⟩ β
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · have h3 := h1 x
      rw [height_ratio_eq_neg_exponent hG, neg_neg, order_specialization_eq k hG hx] at h3
      exact (ho x _ (hG.ne _)).mpr h3
    · exact (hq _ _ (hG.ne _)).mpr (coordinate_weight_eq_valuation hG β ▸ h2 β.1)
    · exact (hq _ _ (hG.ne _)).mpr (valuation_specialization_eq hG β ▸ h2 (S.adj_100 β).1)

theorem exists_kernel_vector_or_bounded_multiplier {X : Frame Ω F} {b : Valuation Ω ℝ≥0} (k : NormalLevelSubgroup) (hMod : IntegralProjectiveFamily X b M)
    {G : S.monodromy_comparison_condition → F} (hG : CompatibleLocalFactors M G) (W : Submodule Ω F) (hW : Module.Finite Ω W) :
    PeriodPairCorrespondence b (valuation_norm M G) W := by
  have hc : ∀ i, ∃ c : Ω, coordinate_value_sup M G i = b c := fun i => by
    obtain ⟨P⟩ := exists_finsupp_finite_place_exponents k (S := S) i
    rw [coordinate_weight_eq_local_factor hG i P]
    exact hMod.group i _
  choose c hc using hc
  have hc0 : ∀ i, c i ≠ 0 := fun i h => coordinate_weight_ne_zero k hG i (by rw [hc i, h, map_zero])
  let s : S.ι → F := fun i => algebraMap Ω F (c i)⁻¹
  have hs : s ≠ 0 := fun h => by
    have h3 := congrFun h S.pos.some
    simp [s, hc0] at h3
  convert hMod.dim s W hs hW using 1
  funext q
  unfold valuation_norm
  congr 1
  funext i
  simp only [s, map_mul, hMod.ext, map_inv₀, hc i, div_eq_mul_inv]

end valuation_compatibility_condition_holds

theorem valuation_compatibility_condition_holds : valuation_compatibility_condition_16 := by
  intro k hR L Ω F _ _ _ _ _ _ t ht X b S M hM G hG
  have hV := k.normal_level_of_local_section ht hM
  refine ⟨fun x β hx => ?_, fun β => ?_, fun i => valuation_compatibility_condition_holds.coordinate_weight_ne_zero k hG i,
    fun φ => valuation_compatibility_condition_holds.mem_section_iff_norm_le_one k hG φ, fun c φ => ?_,
    fun W hW => valuation_compatibility_condition_holds.exists_kernel_vector_or_bounded_multiplier k (k.relation_height_data ht X hM) hG W hW⟩
  · rw [valuation_compatibility_condition_holds.height_ratio_eq_neg_exponent hG, valuation_compatibility_condition_holds.order_specialization_eq k hG hx]
  · obtain ⟨hu0, hu1, hu2, hu⟩ := valuation_compatibility_condition_holds.factor_eq_mul_ratio hG β
    refine ⟨valuation_compatibility_condition_holds.coordinate_divisor_eq_neg_height_1 k ht hM hG β, ?_, valuation_compatibility_condition_holds.coordinate_weight_eq_valuation hG β, valuation_compatibility_condition_holds.valuation_specialization_eq hG β⟩
    have h_lt_1125 : G (S.adj_100 β) / G β ∈ M.Pol_101 (S.adj_100 β) := by rw [valuation_compatibility_condition_holds.atlas_invariant_under_adjoint]; exact hu1
    have h_mem_1207 : (G (S.adj_100 β) / G β)⁻¹ ∈ M.Pol_101 (S.adj_100 β) := by rw [valuation_compatibility_condition_holds.atlas_invariant_under_adjoint]; exact hu2
    rw [valuation_compatibility_condition_holds.coordinate_divisor_eq_neg_height_1 k ht hM hG (S.adj_100 β), hu, hV.translate_arithmetic_action _ _ _ (hG.ne β) hu0,
      valuation_compatibility_condition_holds.atlas_height_term_eq_zero k ht X hM hR hu0 h_lt_1125 h_mem_1207, add_zero]
  · unfold valuation_norm
    rw [NNReal.mul_finset_sup]
    congr 1
    funext i
    rw [hV.smul, mul_div_assoc]

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound
