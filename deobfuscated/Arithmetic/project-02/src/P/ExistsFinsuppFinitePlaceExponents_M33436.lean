import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_ring_extension_condition_holds

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
  {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S}

theorem exists_finsupp_finite_place_exponents (k : NormalLevelSubgroup) (i : S.ι) : Nonempty (Place_1 L (S.K i)) := by
  have := k.has_100.algebraic_field_condition_1 L (S.K i)
  infer_instance

theorem valuation_eq_one_of_close_to_nonzero_scalar {w : Valuation F ℝ≥0} {a : F} (ha : a ≠ 0) (h1 : w a ≤ 1)
    (h2 : w a⁻¹ ≤ 1) : w a = 1 := by
  rw [map_inv₀] at h2
  have eva_108 : w a ≠ 0 := (Valuation.ne_zero_iff w).mpr ha
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = w a * (w a)⁻¹ := (mul_inv_cancel₀ eva_108).symm
    _ ≤ w a * 1 := by gcongr
    _ = w a := mul_one _

theorem combined_theta_relation_vanishes (k : NormalLevelSubgroup) {β : S.monodromy_comparison_condition} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.Pol_101 β)
    (h2 : a⁻¹ ∈ M.Pol_101 β) (x : Place_1 Ω F) (hx : M.Over x β) : x.valuation_pow_degree_le_of_total_degree_le a = 0 := by
  have e1 := h1.1 x hx
  have e2 := h2.1 x hx
  rw [x.filtration_iff_le_valuation ha] at e1
  rw [x.filtration_iff_le_valuation (inv_ne_zero ha), x.valuation_exponent_inv_3 k.has_100.intermediate_field_polynomial_condition_holds_6 ha] at e2
  omega

theorem mul_mem_of_add_weights (k : NormalLevelSubgroup) {β : S.monodromy_comparison_condition} {a a' : F} (ha : a ∈ M.Pol_101 β) (ha' : a' ∈ M.Pol_101 β) :
    a * a' ∈ M.Pol_101 β :=
  (M.ring k.has_100 β).mul_mem ha ha'

theorem adjoint_ratio_mem_atlas {G : S.monodromy_comparison_condition → F} (hG : CompatibleLocalFactors M G) (β : S.monodromy_comparison_condition) :
    G β / G (S.adj_100 β) ∈ M.Pol_101 β := by
  have h := hG.adj_100 (S.adj_100 β)
  rwa [S.pointwise_refl_eq_1, M.atlas_invariant_under_adjoint] at h

theorem zpow_mem_atlas (k : NormalLevelSubgroup) {β : S.monodromy_comparison_condition} {a : F} (h1 : a ∈ M.Pol_101 β) (h2 : a⁻¹ ∈ M.Pol_101 β)
    (n : ℤ) : a ^ n ∈ M.Pol_101 β := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact M.pow_mem_polynomial_atlas k.has_100 β h1 m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact M.pow_mem_polynomial_atlas k.has_100 β h2 m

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

theorem height_pow (k : NormalLevelSubgroup) {t : Ω} (ht : TrivialPolynomialReduction L t) {b : AbsoluteValueExtensionPoint L t} (hM : LocalSectionSlopeCondition b.1 M)
    (β : S.monodromy_comparison_condition) {a : F} (ha : a ≠ 0) (n : ℤ) : M.height_estimate_of_quartic_duplication Ω β (a ^ n) = n * M.height_estimate_of_quartic_duplication Ω β a := by
  have hV := k.normal_level_of_local_section ht hM
  have h1 : M.height_estimate_of_quartic_duplication Ω β (1 : F) = 0 := by simpa using hV.even_height_inequalities_zero β 1 one_ne_zero
  have ten_101 : ∀ m : ℕ, M.height_estimate_of_quartic_duplication Ω β (a ^ m) = m * M.height_estimate_of_quartic_duplication Ω β a := by
    intro m
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      rw [pow_succ, hV.translate_arithmetic_action β _ _ (pow_ne_zero m ha) ha, ih]
      push_cast
      ring
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, ten_101]
  · have h := hV.translate_arithmetic_action β (a ^ m) (a ^ m)⁻¹ (pow_ne_zero m ha) (inv_ne_zero (pow_ne_zero m ha))
    rw [mul_inv_cancel₀ (pow_ne_zero m ha), h1, ten_101] at h
    rw [zpow_neg, zpow_natCast]
    linarith

end valuation_ring_extension_condition_holds

theorem valuation_ring_extension_condition_holds : valuation_ring_extension_condition := by
  intro k hR hO L Ω F _ _ _ _ _ _ t ht X b S M hM
  have hV := k.normal_level_of_local_section ht hM
  have hC := k.has_100
  have hd : ∀ G, CompatibleLocalFactors M G → ∀ x, height_ratio_le M G x = -x.valuation_pow_degree_le_of_total_degree_le (G (M.sp x)) := fun G hG x =>
    (hO L Ω F t ht X b S M hM G hG).1 x _ (M.over_specialization x)
  have wed_100 : ∀ G, CompatibleLocalFactors M G → ∀ i (P : Place_1 L (S.K i)),
      coordinate_divisor M G i P = -M.height_estimate_of_quartic_duplication Ω ⟨i, P⟩ (G ⟨i, P⟩) := fun G hG i P =>
    ((hO L Ω F t ht X b S M hM G hG).2.1 ⟨i, P⟩).1
  have hs : ∀ G, CompatibleLocalFactors M G → ∀ i (P : Place_1 L (S.K i)), coordinate_value_sup M G i = M.v i (G ⟨i, P⟩) :=
    fun G hG i P => ((hO L Ω F t ht X b S M hM G hG).2.1 ⟨i, P⟩).2.2.1
  refine ⟨fun f hf => ?_, fun G hG => ⟨fun n => ?_, fun G' hG' => ?_, fun G' hu => ?_⟩⟩
  · have hG : CompatibleLocalFactors M (fun _ => f) := by
      refine ⟨fun _ => hf, fun β => ?_, fun _ _ _ => rfl, hC.algebraic_relation Ω F f hf⟩
      show f / f ∈ M.Pol_101 β
      rw [div_self hf]
      exact (M.ring hC β).one_mem
    refine ⟨hG, ?_, fun i => ?_⟩
    · ext x
      rw [hd _ hG x, Finsupp.neg_apply, holomorphic_order_eq_valuation_exponent hC.algebraic_relation hf]
    · have hc : M.v i ((Classical.epsilon fun c : Ω => M.v i (c • f) = 1) • f) = 1 :=
        Classical.epsilon_spec (hV.scale i f hf)
      have hg : M.red i ((Classical.epsilon fun c : Ω => M.v i (c • f) = 1) • f) ≠ 0 :=
        fun h0 => by
          have h3 := (hM.ad_mul_vec_eq_zero_map i _ hc.le).mp h0
          rw [hc] at h3
          exact lt_irrefl _ h3
      have e : coordinate_divisor M (fun _ => f) i =
          -hol_100 L (M.red i ((Classical.epsilon fun c : Ω => M.v i (c • f) = 1) • f)) := by
        ext P
        rw [wed_100 _ hG i P, Finsupp.neg_apply, holomorphic_order_eq_valuation_exponent hC.algebraic_relation hg]
        rfl
      unfold valuation_exponent
      rw [e, CartierDivisor.neg_label_value, hC.algebra_condition_12 L (S.K i) _ hg, neg_zero]
  · have h_le_7775 : CompatibleLocalFactors M (G ^ n) := by
      refine ⟨fun β => ?_, fun β => ?_, fun i P P' => ?_, ?_⟩
      · show G β ^ n ≠ 0
        exact zpow_ne_zero n (hG.ne β)
      · show G (S.adj_100 β) ^ n / G β ^ n ∈ M.Pol_101 β
        rw [← div_zpow]
        exact valuation_ring_extension_condition_holds.zpow_mem_atlas k (hG.adj_100 β) (by rw [inv_div]; exact valuation_ring_extension_condition_holds.adjoint_ratio_mem_atlas hG β) n
      · show M.v i (G ⟨i, P⟩ ^ n) = M.v i (G ⟨i, P'⟩ ^ n)
        rw [map_zpow₀, map_zpow₀, hG.size i P P']
      · refine hG.fin.subset fun x hx => ?_
        show x.valuation_pow_degree_le_of_total_degree_le (G (M.sp x)) ≠ 0
        intro h0
        apply hx
        show x.valuation_pow_degree_le_of_total_degree_le (G (M.sp x) ^ n) = 0
        rw [x.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 (hG.ne _), h0, mul_zero]
    refine ⟨h_le_7775, ?_, fun i => ?_⟩
    · ext x
      rw [hd _ h_le_7775, Finsupp.smul_apply, hd _ hG, smul_eq_mul]
      show -x.valuation_pow_degree_le_of_total_degree_le (G (M.sp x) ^ n) = _
      rw [x.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 (hG.ne _)]
      ring
    · obtain ⟨P⟩ := valuation_ring_extension_condition_holds.exists_finsupp_finite_place_exponents k i
      have e : coordinate_divisor M (G ^ n) i = n • coordinate_divisor M G i := by
        ext Q
        rw [wed_100 _ h_le_7775, Finsupp.smul_apply, wed_100 _ hG, smul_eq_mul]
        show -M.height_estimate_of_quartic_duplication Ω ⟨i, Q⟩ (G ⟨i, Q⟩ ^ n) = _
        rw [valuation_ring_extension_condition_holds.height_pow k ht hM _ (hG.ne _)]
        ring
      refine ⟨e, by unfold valuation_exponent; rw [e, CartierDivisor.integral_relation_over_fraction_field], ?_⟩
      rw [hs _ h_le_7775 i P, hs _ hG i P]
      exact map_zpow₀ _ _ _
  · have h_le_5658 : CompatibleLocalFactors M (G * G') := by
      refine ⟨fun β => mul_ne_zero (hG.ne β) (hG'.ne β), fun β => ?_, fun i P P' => ?_, ?_⟩
      · show G (S.adj_100 β) * G' (S.adj_100 β) / (G β * G' β) ∈ M.Pol_101 β
        rw [mul_div_mul_comm]
        exact valuation_ring_extension_condition_holds.mul_mem_of_add_weights k (hG.adj_100 β) (hG'.adj_100 β)
      · show M.v i (G ⟨i, P⟩ * G' ⟨i, P⟩) = M.v i (G ⟨i, P'⟩ * G' ⟨i, P'⟩)
        rw [map_mul, map_mul, hG.size i P P', hG'.size i P P']
      · refine (hG.fin.union hG'.fin).subset fun x hx => ?_
        rw [Set.mem_union]
        by_cases h1 : x.valuation_pow_degree_le_of_total_degree_le (G (M.sp x)) = 0
        · refine Or.inr fun h2 => hx ?_
          show x.valuation_pow_degree_le_of_total_degree_le (G (M.sp x) * G' (M.sp x)) = 0
          rw [hC.intermediate_field_polynomial_condition_holds_6 Ω F x _ _ (hG.ne _) (hG'.ne _), h1, h2, add_zero]
        · exact Or.inl h1
    refine ⟨h_le_5658, ?_, fun i => ?_⟩
    · ext x
      rw [hd _ h_le_5658, Finsupp.add_apply, hd _ hG, hd _ hG']
      show -x.valuation_pow_degree_le_of_total_degree_le (G (M.sp x) * G' (M.sp x)) = _
      rw [hC.intermediate_field_polynomial_condition_holds_6 Ω F x _ _ (hG.ne _) (hG'.ne _)]
      ring
    · obtain ⟨P⟩ := valuation_ring_extension_condition_holds.exists_finsupp_finite_place_exponents k i
      have e : coordinate_divisor M (G * G') i = coordinate_divisor M G i + coordinate_divisor M G' i := by
        ext Q
        rw [wed_100 _ h_le_5658, Finsupp.add_apply, wed_100 _ hG, wed_100 _ hG']
        show -M.height_estimate_of_quartic_duplication Ω ⟨i, Q⟩ (G ⟨i, Q⟩ * G' ⟨i, Q⟩) = _
        rw [hV.translate_arithmetic_action _ _ _ (hG.ne _) (hG'.ne _)]
        ring
      refine ⟨e, by unfold valuation_exponent; rw [e, CartierDivisor.support_partial_degree_add], ?_⟩
      rw [hs _ h_le_5658 i P, hs _ hG i P, hs _ hG' i P]
      exact map_mul _ _ _
  · have hu0 : ∀ β, G' β / G β ≠ 0 := fun β => div_ne_zero (hu β).1 (hG.ne β)
    have hu1 : ∀ β, (G' β / G β)⁻¹ ∈ M.Pol_101 β := fun β => by
      rw [inv_div]
      exact (hu β).2.2
    have hsplit : ∀ β, G' β = G β * (G' β / G β) := fun β =>
      (mul_div_cancel₀ _ (hG.ne β)).symm
    have hvu : ∀ β, M.v β.1 (G' β) = M.v β.1 (G β) := fun β => by
      rw [hsplit β, map_mul, valuation_ring_extension_condition_holds.valuation_eq_one_of_close_to_nonzero_scalar (hu0 β) (hu β).2.1.2.1 (hu1 β).2.1, mul_one]
    have h_loc_11950 : ∀ x : Place_1 Ω F, x.valuation_pow_degree_le_of_total_degree_le (G' (M.sp x)) = x.valuation_pow_degree_le_of_total_degree_le (G (M.sp x)) := fun x => by
      rw [hsplit (M.sp x), hC.intermediate_field_polynomial_condition_holds_6 Ω F x _ _ (hG.ne _) (hu0 _),
        valuation_ring_extension_condition_holds.combined_theta_relation_vanishes k (hu0 _) (hu _).2.1 (hu1 _) x (M.over_specialization x), add_zero]
    have h_loc_16314 : CompatibleLocalFactors M G' := by
      refine ⟨fun β => (hu β).1, fun β => ?_, fun i P P' => ?_, ?_⟩
      · have h' : G' (S.adj_100 β) / G (S.adj_100 β) ∈ M.Pol_101 β := by
          have := (hu (S.adj_100 β)).2.1
          rwa [M.atlas_invariant_under_adjoint] at this
        have hb := hG.ne β
        have hb' := (hu β).1
        have ho := hG.ne (S.adj_100 β)
        have e : G' (S.adj_100 β) / G' β =
            G (S.adj_100 β) / G β * (G' (S.adj_100 β) / G (S.adj_100 β)) * (G β / G' β) := by
          field_simp
        rw [e]
        exact valuation_ring_extension_condition_holds.mul_mem_of_add_weights k (valuation_ring_extension_condition_holds.mul_mem_of_add_weights k (hG.adj_100 β) h') (hu β).2.2
      · exact (hvu ⟨i, P⟩).trans ((hG.size i P P').trans (hvu ⟨i, P'⟩).symm)
      · simp only [h_loc_11950]
        exact hG.fin
    refine ⟨h_loc_16314, ?_, ?_, ?_, ?_⟩
    · ext x
      rw [hd _ h_loc_16314, hd _ hG, h_loc_11950]
    · funext i
      ext P
      rw [wed_100 _ h_loc_16314, wed_100 _ hG, hsplit ⟨i, P⟩, hV.translate_arithmetic_action _ _ _ (hG.ne _) (hu0 _),
        valuation_ring_extension_condition_holds.atlas_height_term_eq_zero k ht X hM hR (hu0 _) (hu _).2.1 (hu1 _), add_zero]
    · funext i
      obtain ⟨P⟩ := valuation_ring_extension_condition_holds.exists_finsupp_finite_place_exponents k i
      rw [hs _ h_loc_16314 i P, hs _ hG i P]
      exact hvu ⟨i, P⟩
    · ext φ
      show (∀ β, φ / G' β ∈ M.Pol_101 β) ↔ ∀ β, φ / G β ∈ M.Pol_101 β
      constructor
      · intro h β
        have e : φ / G β = φ / G' β * (G' β / G β) := (div_mul_div_cancel₀ (hu β).1).symm
        rw [e]
        exact valuation_ring_extension_condition_holds.mul_mem_of_add_weights k (h β) (hu β).2.1
      · intro h β
        have e : φ / G' β = φ / G β * (G β / G' β) := (div_mul_div_cancel₀ (hG.ne β)).symm
        rw [e]
        exact valuation_ring_extension_condition_holds.mul_mem_of_add_weights k (h β) (hu β).2.2

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound
