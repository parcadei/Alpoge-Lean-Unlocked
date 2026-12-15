import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_of_projective_relations

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem valuation_ratio_mono {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : eta_100 x ≤ eta_100 y ↔ y ≤ x := by
  unfold eta_100
  rw [neg_le_neg_iff, Real.log_le_log_iff (by exact_mod_cast hy) (by exact_mod_cast hx)]
  exact NNReal.coe_le_coe

theorem eq_of_ratio_multiplier_eq {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) (h : eta_100 x = eta_100 y) : x = y :=
  le_antisymm ((valuation_ratio_mono hy hx).1 h.ge) ((valuation_ratio_mono hx hy).1 h.le)

theorem log_weight_max_one {x : ℝ≥0} (hx : 0 < x) : eta_100 (max 1 x) = min 0 (eta_100 x) := by
  rcases le_total 1 x with h | h
  · rw [max_eq_right h, min_eq_right]
    simpa [multiplier_one] using (valuation_ratio_mono hx one_pos).2 h
  · rw [max_eq_left h, multiplier_one, min_eq_left]
    simpa [multiplier_one] using (valuation_ratio_mono one_pos hx).2 h

theorem coordinate_dichotomy_congr {N : IterateUpperBound L t} {b b' : AbsoluteValueExtensionPoint L t} (h : AbsoluteValueExtensionPoint.SamePowerClasses N b b') :
    b.exists_adjoin_coeffs_of_valuation_cover N = b'.exists_adjoin_coeffs_of_valuation_cover N := by
  unfold AbsoluteValueExtensionPoint.exists_adjoin_coeffs_of_valuation_cover
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact e⟩
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact e⟩

theorem coordinate_mem_span (N : IterateUpperBound L t) : t ∈ N.1 :=
  N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩

theorem span_bound_le_sup (N : IterateUpperBound L t) (b : Valuation Ω ℝ≥0) (hb : ∀ c : L, b (algebraMap L Ω c) ≤ 1)
    (S : Finset N.1) {f : N.1} (hf : f ∈ Submodule.span L (S : Set N.1)) :
    b f ≤ S.sup fun a => b a := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact Finset.le_sup (f := fun a : N.1 => b a) hx
  | zero => simp
  | add x y _ _ hx hy =>
    calc b ((x + y : N.1) : Ω) = b ((x : Ω) + y) := rfl
      _ ≤ max (b x) (b y) := b.map_add _ _
      _ ≤ _ := max_le hx hy
  | smul c x _ hx =>
    calc b ((c • x : N.1) : Ω) = b (algebraMap L Ω c * x) := by
          rw [← Algebra.smul_def]; rfl
      _ = b (algebraMap L Ω c) * b x := b.map_mul _ _
      _ ≤ 1 * b x := mul_le_mul_of_nonneg_right (hb c) zero_le
      _ = b x := one_mul _
      _ ≤ _ := hx


theorem box_parametrization_span_top (_h : TrivialPolynomialReduction L t) :
    IntermediateField.adjoin L {(⟨t, coordinate_mem_span IterateUpperBound.box_parametrization_bot⟩ : (IterateUpperBound.box_parametrization_bot : IterateUpperBound L t).1)} = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : (y : Ω) ∈ (⊥ : IntermediateField L⟮t⟯ Ω) := y.2
  rw [IntermediateField.mem_bot] at hy
  obtain ⟨x, hx⟩ := hy
  let ι : (IterateUpperBound.box_parametrization_bot : IterateUpperBound L t).1 →ₐ[L] Ω :=
    { toRingHom := (IterateUpperBound.box_parametrization_bot : IterateUpperBound L t).1.val.toRingHom, commutes' := fun _ => rfl }
  have is_unit_of_matrix_base_change := IntermediateField.adjoin_map L
    {(⟨t, coordinate_mem_span IterateUpperBound.box_parametrization_bot⟩ : (IterateUpperBound.box_parametrization_bot : IterateUpperBound L t).1)} ι
  rw [Set.image_singleton] at is_unit_of_matrix_base_change
  have hx' : (y : Ω) ∈ IntermediateField.adjoin L {ι ⟨t, coordinate_mem_span IterateUpperBound.box_parametrization_bot⟩} := by
    rw [← hx]
    change (x : Ω) ∈ IntermediateField.adjoin L {t}
    exact x.2
  rw [← is_unit_of_matrix_base_change, IntermediateField.mem_map] at hx'
  obtain ⟨z, hz, hzy⟩ := hx'
  have : z = y := Subtype.ext (show (z : Ω) = y from hzy)
  exact this ▸ hz

theorem exists_prime_over_discriminant_divisor (exists_map_of_projective_relations : NormalLevelSubgroup) (h : TrivialPolynomialReduction L t) :
    Isn_100 (fun b : AbsoluteValueExtensionPoint L t => eta_100 (max 1 (b.1 t))) ∧
      mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L t => eta_100 (max 1 (b.1 t))) = -1 := by
  have signed_level_action_growth_bounds := exists_map_of_projective_relations.valuation_matrix_of_block_normal_form h
  have intermediate_field_matrix_condition_8 := exists_map_of_projective_relations.has_100
  obtain ⟨hc, π, -, -, hlg, hψ, -⟩ := signed_level_action_growth_bounds.exists_finsupp_finite_place_exponents IterateUpperBound.box_parametrization_bot
  let _ := hc
  have ht : t ≠ 0 := fun e => h.trans (e ▸ isAlgebraic_zero)
  set t0 : (IterateUpperBound.box_parametrization_bot : IterateUpperBound L t).1 := ⟨t, coordinate_mem_span _⟩ with h_arg_3395
  have exc_101 : t0 ≠ 0 := fun e => ht (congrArg Subtype.val e)
  have hnc : ∀ c : L, t0 ≠ algebraMap L (IterateUpperBound.box_parametrization_bot : IterateUpperBound L t).1 c := by
    intro c e
    have e' : t = algebraMap L Ω c := congrArg Subtype.val e
    exact h.trans (e' ▸ isAlgebraic_algebraMap c)
  let ψ : Place_1 L (IterateUpperBound.box_parametrization_bot : IterateUpperBound L t).1 →₀ ℝ :=
    (hol_100 L t0).mapRange (fun n : ℤ => ((min 0 n : ℤ) : ℝ)) (by simp)
  have key : (fun b : AbsoluteValueExtensionPoint L t => eta_100 (max 1 (b.1 t))) =
      fun b => ψ (π b) * b.exists_adjoin_coeffs_of_valuation_cover IterateUpperBound.box_parametrization_bot := by
    funext b
    have hu := (signed_level_action_growth_bounds.eventually_norm_sub_fderiv_le_second_variable IterateUpperBound.box_parametrization_bot b).1
    have hpos : 0 < b.1 t := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ht)
    have e1 : eta_100 (b.1 t) = (π b).valuation_pow_degree_le_of_total_degree_le t0 * b.exists_adjoin_coeffs_of_valuation_cover IterateUpperBound.box_parametrization_bot := hlg b t0
    rw [log_weight_max_one hpos, e1]
    simp only [ψ, Finsupp.mapRange_apply, holomorphic_order_eq_valuation_exponent intermediate_field_matrix_condition_8.algebraic_relation exc_101, Int.cast_min, Int.cast_zero]
    rw [min_mul_of_nonneg _ _ hu.le, zero_mul]
  rw [key]
  refine ⟨(hψ ψ).1, ?_⟩
  rw [(hψ ψ).2]
  have hbot : finrank L⟮t⟯ (IterateUpperBound.box_parametrization_bot : IterateUpperBound L t).1 = 1 := IntermediateField.finrank_bot
  have hpd := (intermediate_field_matrix_condition_8.divisor_degree_1 L _ t0 hnc).2
  rw [IntermediateField.finrank_eq_one_iff_eq_top.mpr (box_parametrization_span_top h)] at hpd
  have hsum : ψ.sum (fun _ x => x) = -(((hol_100 L t0).divisor_degree_1 : ℤ) : ℝ) := by
    rw [Finsupp.sum_mapRange_index (by simp)]
    unfold CartierDivisor.divisor_degree_1
    simp only [Finsupp.sum, Int.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    have : min 0 ((hol_100 L t0) P) = -max 0 (-(hol_100 L t0) P) := by omega
    rw [this]
    push_cast
    ring
  rw [hsum, hpd, hbot]
  norm_num


theorem eventually_exists_finite_sup (exists_map_of_projective_relations : NormalLevelSubgroup) (h : TrivialPolynomialReduction L t) (φ : AbsoluteValueExtensionPoint L t → ℝ≥0)
    (hφ : ∀ b : AbsoluteValueExtensionPoint L t, ∃ c, c ≠ 0 ∧ φ b = b.1 c) (hS : Isn_100 fun b => eta_100 (φ b)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset Ω, ∀ b : AbsoluteValueExtensionPoint L t,
      A.sup b.1 = φ b * max 1 (b.1 t) ^ k := by
  have signed_level_action_growth_bounds := exists_map_of_projective_relations.valuation_matrix_of_block_normal_form h
  have intermediate_field_matrix_condition_8 := exists_map_of_projective_relations.has_100
  obtain ⟨⟨is_compatible_lie_extension, lie_103⟩, a0, ha0, h_ne_zero_861⟩ := hS
  replace lie_103 : ∀ b b', AbsoluteValueExtensionPoint.SamePowerClasses is_compatible_lie_extension b b' → eta_100 (φ b) = eta_100 (φ b') := lie_103
  replace h_ne_zero_861 : ∀ b : AbsoluteValueExtensionPoint L t, b.1 a0 = 1 → eta_100 (φ b) = 0 := h_ne_zero_861
  obtain ⟨s0, hs0⟩ := signed_level_action_growth_bounds.finite is_compatible_lie_extension (fun b => eta_100 (φ b) = 0) ⟨a0, ha0, h_ne_zero_861⟩
  choose c hc0 hc using hφ
  obtain ⟨N, h_le_2119, h_mem_1729, h_arg_12958⟩ := signed_level_action_growth_bounds.level is_compatible_lie_extension (s0.image c)
  have _ := h.closed
  have _ := h.alg
  have _ : Normal L⟮t⟯ Ω := Normal.mk fun x => IsAlgClosed.splits _
  have _ := h_arg_12958
  have hnorm : ∀ σ : N.1 →ₐ[L⟮t⟯] Ω, σ.fieldRange ≤ N.1 :=
    IntermediateField.normal_iff_forall_fieldRange_le.mp inferInstance
  have h_lt_707 : ∀ b, 0 < φ b := fun b => by
    rw [hc b]; exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hc0 b))
  have hint : ∀ b : AbsoluteValueExtensionPoint L t, ∃ n : ℤ, eta_100 (φ b) = n * b.exists_adjoin_coeffs_of_valuation_cover N := by
    intro b
    rcases hs0 b with h0 | ⟨b', hb', h_loc_19963⟩
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨γ, hγ⟩ := signed_level_action_growth_bounds.conj is_compatible_lie_extension b b' h_loc_19963
      have hc' : c b' ∈ N.1 := h_mem_1729 _ (Finset.mem_image_of_mem c hb')
      let σ : N.1 →ₐ[L⟮t⟯] Ω := ((γ.restrictScalars L⟮t⟯).toAlgHom).comp N.1.val
      have hmem : γ (c b') ∈ N.1 := hnorm σ (AlgHom.mem_fieldRange.2 ⟨⟨c b', hc'⟩, rfl⟩)
      obtain ⟨n, hn⟩ := (signed_level_action_growth_bounds.eventually_norm_sub_fderiv_le_second_variable N b).2.2 _ hmem
      refine ⟨n, ?_⟩
      rw [lie_103 b b' h_loc_19963, hc b', hγ (c b'), hn]
  obtain ⟨h_le_1258, π, hπ, h_loc_2130, hlg, -, -⟩ := signed_level_action_growth_bounds.exists_finsupp_finite_place_exponents N
  let _ := h_le_1258
  have ht : t ≠ 0 := fun e => h.trans (e ▸ isAlgebraic_zero)
  set is_term_binary_nat : N.1 := ⟨t, coordinate_mem_span N⟩ with h_arg_6621
  have h_loc_4764 : is_term_binary_nat ≠ 0 := fun e => ht (congrArg Subtype.val e)
  have hnc : ∀ c : L, is_term_binary_nat ≠ algebraMap L N.1 c := by
    intro c e
    have e' : t = algebraMap L Ω c := congrArg Subtype.val e
    exact h.trans (e' ▸ isAlgebraic_algebraMap c)
  obtain ⟨hfin, hpd⟩ := intermediate_field_matrix_condition_8.divisor_degree_1 L N.1 is_term_binary_nat hnc
  have hp1 : 1 ≤ (finrank (IntermediateField.adjoin L {is_term_binary_nat}) N.1 : ℤ) := by
    have := Module.finrank_pos (R := IntermediateField.adjoin L {is_term_binary_nat}) (M := N.1)
    omega
  let Pinf : CartierDivisor L N.1 := (hol_100 L is_term_binary_nat).mapRange (fun n => max 0 (-n)) (by simp)
  have hPdeg : Pinf.finrank_adjoin_le_card_of_galois_labels = finrank (IntermediateField.adjoin L {is_term_binary_nat}) N.1 := by
    rw [← hpd]
    unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels CartierDivisor.divisor_degree_1
    rw [Finsupp.sum_mapRange_index (by simp)]
  have h_loc_2047 : ∀ P, Pinf P = max 0 (-(P.valuation_pow_degree_le_of_total_degree_le is_term_binary_nat)) := fun P => by
    simp [Pinf, holomorphic_order_eq_valuation_exponent intermediate_field_matrix_condition_8.algebraic_relation h_loc_4764]
  choose transform_root_certificate h_le_4639 using hπ
  choose prime_measure_cutoff h_le_6114 using fun P => hint (transform_root_certificate P)
  obtain ⟨s, hs⟩ := signed_level_action_growth_bounds.finite N (fun b => eta_100 (φ b) = 0) ⟨a0, ha0, h_ne_zero_861⟩
  have hsupp : (Function.support fun P => -prime_measure_cutoff P).Finite := by
    refine (s.image π).finite_toSet.subset ?_
    intro P hP
    simp only [Function.mem_support, ne_eq, neg_eq_zero] at hP
    rcases hs (transform_root_certificate P) with h0 | ⟨b', hb', eval2_smul_of_is_homogeneous⟩
    · exfalso
      have e := h_le_6114 P
      rw [h0] at e
      rcases mul_eq_zero.1 e.symm with e2 | e2
      · exact hP (by exact_mod_cast e2)
      · exact (signed_level_action_growth_bounds.eventually_norm_sub_fderiv_le_second_variable N (transform_root_certificate P)).1.ne' e2
    · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨b', hb', by rw [← (h_loc_2130 _ _).2 eval2_smul_of_is_homogeneous, h_le_4639]⟩)
  let inverse_matrix_relations : CartierDivisor L N.1 := CartierDivisor.witt_vector_of_family fun P => -prime_measure_cutoff P
  have h_loc_1940 : ∀ P, inverse_matrix_relations P = -prime_measure_cutoff P := CartierDivisor.divisor_of_function_apply _ hsupp
  have com_102 : ∀ b, eta_100 (φ b) = prime_measure_cutoff (π b) * b.exists_adjoin_coeffs_of_valuation_cover N := by
    intro b
    have eval2_smul_of_is_homogeneous : AbsoluteValueExtensionPoint.SamePowerClasses N (transform_root_certificate (π b)) b := (h_loc_2130 _ _).1 (h_le_4639 _)
    rw [← coordinate_dichotomy_congr eval2_smul_of_is_homogeneous, ← h_le_6114, lie_103 _ _ fun a ha => eval2_smul_of_is_homogeneous a (h_le_2119 ha)]
  refine ⟨(2 * (prime_matrix_condition_of_siegel_geometry L N.1 : ℤ) - inverse_matrix_relations.finrank_adjoin_le_card_of_galois_labels).toNat, fun k hk => ?_⟩
  let D : CartierDivisor L N.1 := inverse_matrix_relations + (k : ℤ) • Pinf
  have exists_weighted_homogeneous_monic_relation : 2 * (prime_matrix_condition_of_siegel_geometry L N.1 : ℤ) ≤ D.finrank_adjoin_le_card_of_galois_labels := by
    have e : D.finrank_adjoin_le_card_of_galois_labels = inverse_matrix_relations.finrank_adjoin_le_card_of_galois_labels + k * Pinf.finrank_adjoin_le_card_of_galois_labels := by
      rw [CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field]
    have h1 := Int.self_le_toNat (2 * (prime_matrix_condition_of_siegel_geometry L N.1 : ℤ) - inverse_matrix_relations.finrank_adjoin_le_card_of_galois_labels)
    have h2 : ((2 * (prime_matrix_condition_of_siegel_geometry L N.1 : ℤ) - inverse_matrix_relations.finrank_adjoin_le_card_of_galois_labels).toNat : ℤ) ≤ k := by exact_mod_cast hk
    rw [e, hPdeg]
    nlinarith
  have hD : ∀ b, eta_100 (φ b * max 1 (b.1 t) ^ k) = -(D (π b)) * b.exists_adjoin_coeffs_of_valuation_cover N := by
    intro b
    have hu := (signed_level_action_growth_bounds.eventually_norm_sub_fderiv_le_second_variable N b).1
    have hpos : 0 < b.1 t := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ht)
    have e1 : eta_100 (b.1 t) = (π b).valuation_pow_degree_le_of_total_degree_le is_term_binary_nat * b.exists_adjoin_coeffs_of_valuation_cover N := hlg b is_term_binary_nat
    rw [val_131 (h_lt_707 b).ne' (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne',
      matrix_bounds_of_pow, log_weight_max_one hpos, e1, com_102 b]
    simp only [D, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      h_loc_1940, h_loc_2047]
    rcases le_total 0 ((π b).valuation_pow_degree_le_of_total_degree_le is_term_binary_nat) with ho | ho
    · rw [min_eq_left (mul_nonneg (by exact_mod_cast ho) hu.le), max_eq_left (by omega)]
      push_cast
      ring
    · rw [min_eq_right (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ho) hu.le),
        max_eq_right (by omega)]
      push_cast
      ring
  have _ := intermediate_field_matrix_condition_8.field_algebra_condition_18 L N.1 D
  obtain ⟨S, h_arg_14177⟩ := (Submodule.fg_iff_finiteDimensional (galois_double_theta_translate L D)).2 inferInstance
  refine ⟨S.image fun x : N.1 => (x : Ω), fun b => ?_⟩
  have hbc : ∀ c : L, b.1 (algebraMap L Ω c) ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (b.2.1 c hc).le
  have hT : 0 < φ b * max 1 (b.1 t) ^ k :=
    mul_pos (h_lt_707 b) (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _)
  have hu := (signed_level_action_growth_bounds.eventually_norm_sub_fderiv_le_second_variable N b).1
  rw [Finset.sup_image]
  apply le_antisymm
  · refine Finset.sup_le fun a ha => ?_
    have h_ne_zero_72 : a ∈ galois_double_theta_translate L D := h_arg_14177 ▸ Submodule.subset_span ha
    show b.1 (a : Ω) ≤ _
    by_cases hz : a = 0
    · simp [hz]
    · have has_independent_restrictions := ((intermediate_field_matrix_condition_8.algebraic_extension_condition_1 L N.1 D a).1 h_ne_zero_72 (π b)).resolve_left hz
      have h_lt_942 : 0 < b.1 a :=
        pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 fun e => hz (Subtype.ext e))
      refine (valuation_ratio_mono hT h_lt_942).1 ?_
      rw [hD b, hlg b a]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast has_independent_restrictions) hu.le
  · have hnb := intermediate_field_matrix_condition_8.finsupp_condition L N.1 D (π b) exists_weighted_homogeneous_monic_relation
    have hle : galois_double_theta_translate L (D - Finsupp.single (π b) 1) ≤ galois_double_theta_translate L D := theta_translate_mono intermediate_field_matrix_condition_8.algebraic_extension_condition_1 fun Q => by
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
      split_ifs <;> omega
    have hnot : ¬ galois_double_theta_translate L D ≤ galois_double_theta_translate L (D - Finsupp.single (π b) 1) := fun h' => by
      rw [le_antisymm hle h'] at hnb
      omega
    obtain ⟨f, h_loc_4093, pairing_neg_left⟩ := SetLike.not_le_iff_exists.1 hnot
    have bracket_cartan_lowering : f ∈ Submodule.span L (S : Set N.1) := h_arg_14177 ▸ h_loc_4093
    rw [intermediate_field_matrix_condition_8.algebraic_extension_condition_1] at h_loc_4093 pairing_neg_left
    push Not at pairing_neg_left
    obtain ⟨Q, hQ⟩ := pairing_neg_left
    have hQP : Q = π b := by
      by_contra eva_108
      apply hQ
      have e : (D - Finsupp.single (π b) 1 : CartierDivisor L N.1) Q = D Q := by
        simp [Ne.symm eva_108]
      rw [e]
      exact h_loc_4093 Q
    rw [hQP] at hQ
    have e : (D - Finsupp.single (π b) 1 : CartierDivisor L N.1) (π b) = D (π b) - 1 := by simp
    rw [e] at hQ
    unfold Place_1.finrank_le_sum_local_contributions at hQ
    push Not at hQ
    obtain ⟨eq_zero_of_rat_mul_integral, hflt⟩ := hQ
    have hfge : -(D (π b)) ≤ (π b).valuation_pow_degree_le_of_total_degree_le f := (h_loc_4093 (π b)).resolve_left eq_zero_of_rat_mul_integral
    have h_lt_40 : (π b).valuation_pow_degree_le_of_total_degree_le f = -(D (π b)) := by omega
    have h_loc_15643 : 0 < b.1 f :=
      pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 fun e => eq_zero_of_rat_mul_integral (Subtype.ext e))
    have hbf : b.1 f = φ b * max 1 (b.1 t) ^ k :=
      eq_of_ratio_multiplier_eq h_loc_15643 hT (by rw [hlg b f, hD b, h_lt_40]; push_cast; ring)
    rw [← hbf]
    exact span_bound_le_sup N b.1 hbc S bracket_cartan_lowering

end valuation_of_projective_relations

theorem valuation_of_projective_relations : valuation_uniformizer_condition := by
  intro exists_map_of_projective_relations L Ω _ _ _ t h
  obtain ⟨h1, h2⟩ := valuation_of_projective_relations.exists_prime_over_discriminant_divisor exists_map_of_projective_relations h
  exact ⟨h1, h2, fun φ hφ hS => valuation_of_projective_relations.eventually_exists_finite_sup exists_map_of_projective_relations h φ hφ hS⟩

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound
