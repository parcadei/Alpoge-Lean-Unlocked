import P.RationalAdjointSpan_M74189
import P.ExistsAdjoinLift_M16830
import P.ValuationExponentMul_M62274

noncomputable section
namespace w_arith.EffectiveForm_1
open IntermediateFieldIndependence_2 ValuationIntegrality_6
open scoped NNReal Classical IntermediateField

theorem intermediate_field_abs_valuation : extension_bound_condition_1 := by
  intro intermediate_field_matrix_condition_8 scale_dominates_family h_arg_10672 L Ω _ _ _ τ hB r x h_loc_9472 hlt
  have signed_level_action_growth_bounds := scale_dominates_family.mean L Ω τ hB
  haveI := hB.char
  haveI : CharZero Ω := (RingHom.charZero_iff (algebraMap L Ω).injective).1 hB.char
  obtain ⟨N, -, h_loc_6434, -⟩ := signed_level_action_growth_bounds.level iterate_upper_bound ((Finset.range (2 * r)).image x)
  have hmem : ∀ i, i < 2 * r → x i ∈ N.1 := fun i hi =>
    h_loc_6434 _ (Finset.mem_image_of_mem x (Finset.mem_range.2 hi))
  have h_le_6668 : τ ∈ N.1 := N.1.algebraMap_mem ⟨τ, IntermediateField.mem_adjoin_simple_self L τ⟩
  obtain ⟨h_loc_11649, π, -, -, h_loc_11950, h_loc_21451, -⟩ := signed_level_action_growth_bounds.exists_finsupp_finite_place_exponents N
  haveI := h_loc_11649
  obtain ⟨finite_sequence_average, hsN⟩ : ∃ finite_sequence_average : Fin r → N.1, ∀ i, (finite_sequence_average i : Ω) = x (2 * (i : ℕ)) :=
    ⟨fun i => ⟨x (2 * (i : ℕ)), hmem _ (by have := i.2; omega)⟩, fun i => rfl⟩
  obtain ⟨is_term_binary_nat, h_loc_4764⟩ : ∃ is_term_binary_nat : Fin r → N.1, ∀ i, (is_term_binary_nat i : Ω) = x (2 * (i : ℕ) + 1) :=
    ⟨fun i => ⟨x (2 * (i : ℕ) + 1), hmem _ (by have := i.2; omega)⟩, fun i => rfl⟩
  obtain ⟨h_loc_14903, h_arg_10149⟩ : ∃ h_loc_14903 : N.1, (h_loc_14903 : Ω) = τ := ⟨⟨τ, h_le_6668⟩, rfl⟩
  have h_le_4907 : τ ≠ 0 := fun h => hB.trans (by rw [h]; exact isAlgebraic_zero)
  have h_ne_zero_1286 : h_loc_14903 ≠ 0 := fun h => h_le_4907 (by rw [← h_arg_10149, h]; rfl)
  have hs : ∃ i, finite_sequence_average i ≠ 0 := by
    obtain ⟨i, hi, hx⟩ := h_loc_9472.1
    refine ⟨⟨i, hi⟩, fun h0 => hx ?_⟩
    have := hsN ⟨i, hi⟩
    rw [h0] at this
    exact this.symm
  have ht : ∃ i, is_term_binary_nat i ≠ 0 := by
    obtain ⟨i, hi, hx⟩ := h_loc_9472.2
    refine ⟨⟨i, hi⟩, fun h0 => hx ?_⟩
    have := h_loc_4764 ⟨i, hi⟩
    rw [h0] at this
    exact this.symm
  obtain ⟨LieDirectSumDecomposition, hDs⟩ : ∃ D : CartierDivisor L N.1, ∀ P, D P = place_vector_order finite_sequence_average hs P :=
    ⟨Finsupp.ofSupportFinite _ (interpolation_support_finite (k := L) intermediate_field_matrix_condition_8 finite_sequence_average hs), fun P => rfl⟩
  obtain ⟨IsHypersurfacePresentation, h_loc_9617⟩ : ∃ D : CartierDivisor L N.1, ∀ P, D P = place_vector_order is_term_binary_nat ht P :=
    ⟨Finsupp.ofSupportFinite _ (interpolation_support_finite (k := L) intermediate_field_matrix_condition_8 is_term_binary_nat ht), fun P => rfl⟩
  have hpτ : (Function.support fun P : Place_1 L N.1 => max 0 (-P.valuation_pow_degree_le_of_total_degree_le h_loc_14903)).Finite :=
    (intermediate_field_matrix_condition_8.algebraic_relation L N.1 h_loc_14903 h_ne_zero_1286).subset fun P hP h0 => hP (by simp [h0])
  obtain ⟨h_arg_7259, h_loc_6642⟩ : ∃ D : CartierDivisor L N.1, ∀ P, D P = max 0 (-P.valuation_pow_degree_le_of_total_degree_le h_loc_14903) :=
    ⟨Finsupp.ofSupportFinite _ hpτ, fun P => rfl⟩
  have hfr : (0 : ℝ) < Module.finrank L⟮τ⟯ N.1 := by
    haveI := N.2
    exact_mod_cast Module.finrank_pos
  have hlm : ∀ (a : Fin r → N.1) (h : ∃ i, a i ≠ 0) (D : CartierDivisor L N.1), (∀ P, D P = place_vector_order a h P) →
      period_embedding_of_projective_criterion L τ (fun i => (a i : Ω)) = (D.finrank_adjoin_le_card_of_galois_labels : ℝ) / Module.finrank L⟮τ⟯ N.1 := by
    intro a h D hD
    obtain ⟨ψ, hψ, hψs⟩ := exists_real_finsupp_preserving_sum D
    have e : (fun b : AbsoluteValueExtensionPoint L τ => Real.log (⨆ i, (b.1 (a i : Ω) : ℝ))) = fun b => ψ (π b) * b.exists_adjoin_coeffs_of_valuation_cover N :=
      funext fun b => by rw [hψ, hD]; exact local_log_bound_of_nonzero_family signed_level_action_growth_bounds N π h_loc_11950 a h b
    show mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L τ => Real.log (⨆ i, (b.1 (a i : Ω) : ℝ))) = _
    rw [e, (h_loc_21451 ψ).2, hψs]
    rfl
  have eval_sum_smul_basis : (fun i : Fin r => x (2 * (i : ℕ))) = fun i => (finite_sequence_average i : Ω) := funext fun i => (hsN i).symm
  have exists_unique_adic_variable_lift : (fun i : Fin r => x (2 * (i : ℕ) + 1)) = fun i => (is_term_binary_nat i : Ω) := funext fun i => (h_loc_4764 i).symm
  rw [eval_sum_smul_basis, exists_unique_adic_variable_lift, hlm finite_sequence_average hs LieDirectSumDecomposition hDs, hlm is_term_binary_nat ht IsHypersurfacePresentation h_loc_9617] at hlt
  have exists_weighted_homogeneous_monic_relation : LieDirectSumDecomposition.finrank_adjoin_le_card_of_galois_labels < IsHypersurfacePresentation.finrank_adjoin_le_card_of_galois_labels := by
    have := (div_lt_div_iff_of_pos_right hfr).1 hlt
    exact_mod_cast this
  obtain ⟨n, hn1, hn'⟩ : ∃ n : ℕ, 1 ≤ n ∧ h_arg_7259.finrank_adjoin_le_card_of_galois_labels + 2 * (prime_matrix_condition_of_siegel_geometry L N.1 : ℤ) + 3 ≤ (n : ℤ) :=
    ⟨(h_arg_7259.finrank_adjoin_le_card_of_galois_labels + 2 * (prime_matrix_condition_of_siegel_geometry L N.1 : ℤ) + 2).toNat + 1, by omega, by
      have := Int.self_le_toNat (h_arg_7259.finrank_adjoin_le_card_of_galois_labels + 2 * (prime_matrix_condition_of_siegel_geometry L N.1 : ℤ) + 2); push_cast; linarith⟩
  obtain ⟨E, hE⟩ : ∃ E : CartierDivisor L N.1, ∀ P, E P = n * IsHypersurfacePresentation P - n * LieDirectSumDecomposition P - h_arg_7259 P :=
    ⟨n • IsHypersurfacePresentation - n • LieDirectSumDecomposition - h_arg_7259, fun P => by simp⟩
  have h_le_6634 : E.finrank_adjoin_le_card_of_galois_labels = n * IsHypersurfacePresentation.finrank_adjoin_le_card_of_galois_labels - n * LieDirectSumDecomposition.finrank_adjoin_le_card_of_galois_labels - h_arg_7259.finrank_adjoin_le_card_of_galois_labels := by
    unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
    have hsub : ∀ D ∈ [E, IsHypersurfacePresentation, LieDirectSumDecomposition, h_arg_7259], D.support ⊆ LieDirectSumDecomposition.support ∪ IsHypersurfacePresentation.support ∪ h_arg_7259.support ∪ E.support := by
      intro D hD P hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl | rfl | rfl <;> simp [hP]
    rw [weight_eq_support_sum_1 E (hsub E (by simp)), weight_eq_support_sum_1 IsHypersurfacePresentation (hsub IsHypersurfacePresentation (by simp)), weight_eq_support_sum_1 LieDirectSumDecomposition (hsub LieDirectSumDecomposition (by simp)),
      weight_eq_support_sum_1 h_arg_7259 (hsub h_arg_7259 (by simp))]
    simp only [hE, Finset.sum_sub_distrib, Finset.mul_sum]
  have h_loc_664 : 2 * (prime_matrix_condition_of_siegel_geometry L N.1 : ℤ) + 3 ≤ E.finrank_adjoin_le_card_of_galois_labels := by
    rw [h_le_6634]
    have h1 : LieDirectSumDecomposition.finrank_adjoin_le_card_of_galois_labels + 1 ≤ IsHypersurfacePresentation.finrank_adjoin_le_card_of_galois_labels := exists_weighted_homogeneous_monic_relation
    nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℤ) ≤ n) (sub_nonneg.2 h1)]
  have h_le_986 := intermediate_field_matrix_condition_8.field_algebra_condition_16 L N.1 E (by linarith)
  have eva_108 : galois_double_theta_translate L E ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at h_le_986
    push_cast at h_le_986
    linarith
  obtain ⟨f, h_mem_99, eq_zero_of_rat_mul_integral⟩ := Submodule.exists_mem_ne_zero_of_ne_bot eva_108
  have hfo := (intermediate_field_matrix_condition_8.algebraic_extension_condition_1 L N.1 E f).1 h_mem_99
  have hint : ∀ (l i : Fin r) (e : ℕ), e ≤ 1 → x (2 * (l : ℕ) + 1) ≠ 0 →
      IsIntegral (Subring.closure (Set.range (algebraMap L Ω) ∪
        Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * (l : ℕ) + 1)))
        ((f : Ω) * x (2 * (i : ℕ)) ^ n * τ ^ e / x (2 * (l : ℕ) + 1) ^ n) := by
    intro l i e he core_of_structural_hypotheses
    have htl' : is_term_binary_nat l ≠ 0 := fun h0 => core_of_structural_hypotheses (by rw [← h_loc_4764 l, h0]; rfl)
    rw [← mem_integralClosure_iff, ← Subalgebra.mem_toSubring, ← iInf_valuationSubring_superset,
      Subring.mem_iInf]
    rintro ⟨V, hV⟩
    have hy : algebraMap N.1 Ω (f * finite_sequence_average i ^ n * h_loc_14903 ^ e / is_term_binary_nat l ^ n) =
        (f : Ω) * x (2 * (i : ℕ)) ^ n * τ ^ e / x (2 * (l : ℕ) + 1) ^ n := by
      rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow]
      show (f : Ω) * (finite_sequence_average i : Ω) ^ n * (h_loc_14903 : Ω) ^ e / (is_term_binary_nat l : Ω) ^ n = _
      rw [hsN i, h_loc_4764 l, h_arg_10149]
    rw [← hy]
    show algebraMap N.1 Ω (f * finite_sequence_average i ^ n * h_loc_14903 ^ e / is_term_binary_nat l ^ n) ∈ V
    rw [← ValuationSubring.mem_comap]
    by_cases hW : V.comap (algebraMap N.1 Ω) = ⊤
    · rw [hW]
      exact ValuationSubring.mem_top _
    have hk : ∀ c : L, algebraMap L N.1 c ∈ V.comap (algebraMap N.1 Ω) := fun c => by
      rw [ValuationSubring.mem_comap]
      have e : algebraMap N.1 Ω (algebraMap L N.1 c) = algebraMap L Ω c := rfl
      rw [e]
      exact hV (Or.inl ⟨c, rfl⟩)
    let P : Place_1 L N.1 := ⟨V.comap (algebraMap N.1 Ω), hk, hW⟩
    show f * finite_sequence_average i ^ n * h_loc_14903 ^ e / is_term_binary_nat l ^ n ∈ P.R
    rw [intermediate_field_matrix_condition_8.field_algebra_condition_4 L N.1 P]
    unfold Place_1.finrank_le_sum_local_contributions
    by_cases hsi : finite_sequence_average i = 0
    · left
      rw [hsi, zero_pow (by omega), mul_zero, zero_mul, zero_div]
    right
    have log_height_rat_cast_le_1 : ∀ j, is_term_binary_nat j ≠ 0 → P.valuation_pow_degree_le_of_total_degree_le (is_term_binary_nat l) ≤ P.valuation_pow_degree_le_of_total_degree_le (is_term_binary_nat j) := by
      intro j hj
      have h_loc_3608 : is_term_binary_nat j / is_term_binary_nat l ∈ P.R := by
        show is_term_binary_nat j / is_term_binary_nat l ∈ V.comap (algebraMap N.1 Ω)
        rw [ValuationSubring.mem_comap, map_div₀]
        have := hV (Or.inr ⟨j, rfl⟩)
        beta_reduce at this
        show (is_term_binary_nat j : Ω) / (is_term_binary_nat l : Ω) ∈ V
        rw [h_loc_4764 j, h_loc_4764 l]
        exact this
      have has_independent_restrictions := (intermediate_field_matrix_condition_8.field_algebra_condition_4 L N.1 P _).1 h_loc_3608
      unfold Place_1.finrank_le_sum_local_contributions at has_independent_restrictions
      rcases has_independent_restrictions with h0 | h0
      · exact absurd h0 (div_ne_zero hj htl')
      · rw [ord_div intermediate_field_matrix_condition_8 P hj htl'] at h0
        linarith
    have pairing_sub_left : f * finite_sequence_average i ^ n ≠ 0 := mul_ne_zero eq_zero_of_rat_mul_integral (pow_ne_zero _ hsi)
    have hnum : f * finite_sequence_average i ^ n * h_loc_14903 ^ e ≠ 0 := mul_ne_zero pairing_sub_left (pow_ne_zero _ h_ne_zero_1286)
    rw [ord_div intermediate_field_matrix_condition_8 P hnum (pow_ne_zero _ htl'), valuation_exponent_mul intermediate_field_matrix_condition_8 P pairing_sub_left (pow_ne_zero _ h_ne_zero_1286),
      valuation_exponent_mul intermediate_field_matrix_condition_8 P eq_zero_of_rat_mul_integral (pow_ne_zero _ hsi), valuation_exponent_pow intermediate_field_matrix_condition_8 P hsi, valuation_exponent_pow intermediate_field_matrix_condition_8 P h_ne_zero_1286, valuation_exponent_pow intermediate_field_matrix_condition_8 P htl']
    have h1 := hfo P
    unfold Place_1.finrank_le_sum_local_contributions at h1
    rcases h1 with h1 | h1
    · exact absurd h1 eq_zero_of_rat_mul_integral
    rw [hE, hDs, h_loc_9617, h_loc_6642] at h1
    have h2 := neg_valuation_le_pole_bound finite_sequence_average hs P hsi
    have h3 : place_vector_order is_term_binary_nat ht P ≤ -P.valuation_pow_degree_le_of_total_degree_le (is_term_binary_nat l) := pole_bound_le is_term_binary_nat ht P fun j hj => by
      have := log_height_rat_cast_le_1 j hj
      linarith
    have h4 : 0 ≤ max 0 (-P.valuation_pow_degree_le_of_total_degree_le h_loc_14903) + (e : ℤ) * P.valuation_pow_degree_le_of_total_degree_le h_loc_14903 := by
      have hm1 := le_max_left (0 : ℤ) (-P.valuation_pow_degree_le_of_total_degree_le h_loc_14903)
      have par_101 := le_max_right (0 : ℤ) (-P.valuation_pow_degree_le_of_total_degree_le h_loc_14903)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 he with rfl | rfl
      · push_cast; linarith
      · push_cast; linarith
    have h5 : (0 : ℤ) ≤ n * (place_vector_order finite_sequence_average hs P + P.valuation_pow_degree_le_of_total_degree_le (finite_sequence_average i)) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have abv_100 : (0 : ℤ) ≤ n * (-P.valuation_pow_degree_le_of_total_degree_le (is_term_binary_nat l) - place_vector_order is_term_binary_nat ht P) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith
  have hG : ∀ T : Fin r × Fin r × Fin 2, ∃ G : List L, x (2 * (T.1 : ℕ) + 1) ≠ 0 →
      IsIntegral (Subring.closure ((algebraMap L Ω) '' {a | a ∈ G} ∪
        Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * (T.1 : ℕ) + 1)))
        ((f : Ω) * x (2 * (T.2.1 : ℕ)) ^ n * τ ^ (T.2.2 : ℕ) / x (2 * (T.1 : ℕ) + 1) ^ n) := by
    intro T
    by_cases core_of_structural_hypotheses : x (2 * (T.1 : ℕ) + 1) = 0
    · exact ⟨[], fun h => absurd core_of_structural_hypotheses h⟩
    · obtain ⟨G, hG⟩ := integral_closure_finite_image _ (hint T.1 T.2.1 T.2.2 (by have := T.2.2.2; omega) core_of_structural_hypotheses)
      exact ⟨G, fun _ => hG⟩
  choose G h_ne_zero_631 using hG
  obtain ⟨h_loc_25027, h_loc_20468⟩ : ∃ h_loc_25027 : List L, ∀ T, ∀ a ∈ G T, a ∈ h_loc_25027 :=
    ⟨(Finset.univ : Finset (Fin r × Fin r × Fin 2)).toList.flatMap G, fun T a ha =>
      List.mem_flatMap.2 ⟨T, Finset.mem_toList.2 (Finset.mem_univ _), ha⟩⟩
  have nonvanishing_on_closed_ball_of_frequently : ∀ l : ℕ, Subring.closure ((algebraMap L Ω) '' {a | a ∈ h_loc_25027} ∪
      Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * l + 1)) ≤
      (Algebra.adjoin ℚ (Set.range fun u => if u % 2 = 0 then (fun i => algebraMap L Ω (h_loc_25027.getD i 0)) (u / 2)
        else mat_100 r x u / x (2 * l + 1))).toSubring := by
    intro l
    rw [Subring.closure_le]
    rintro w (⟨a, ha, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨k, hk, hka⟩ := List.getElem_of_mem ha
      refine Algebra.subset_adjoin ⟨2 * k, ?_⟩
      have h1 : (2 * k) % 2 = 0 := by omega
      have h2 : 2 * k / 2 = k := by omega
      simp [h1, h2, List.getElem?_eq_getElem hk, hka]
    · refine Algebra.subset_adjoin ⟨2 * (j : ℕ) + 1, ?_⟩
      have h1 : (2 * (j : ℕ) + 1) % 2 = 1 := by omega
      have h2 : 2 * (j : ℕ) + 1 < 2 * r := by have := j.2; omega
      simp [h1, mat_100, h2]
  have h_loc_16015 : ∀ T : Fin r × Fin r × Fin 2, ∃ M : ℕ, x (2 * (T.1 : ℕ) + 1) ≠ 0 →
      ValuationOperatorBounds M ((f : Ω) * x (2 * (T.2.1 : ℕ)) ^ n * τ ^ (T.2.2 : ℕ) / x (2 * (T.1 : ℕ) + 1) ^ n)
        (fun u => if u % 2 = 0 then (fun i => algebraMap L Ω (h_loc_25027.getD i 0)) (u / 2)
          else mat_100 r x u / x (2 * (T.1 : ℕ) + 1)) := by
    intro T
    by_cases core_of_structural_hypotheses : x (2 * (T.1 : ℕ) + 1) = 0
    · exact ⟨0, fun h => absurd core_of_structural_hypotheses h⟩
    have h2 := integral_of_algebra_map_range_subset (R₂ := Algebra.adjoin ℚ (Set.range fun u => if u % 2 = 0 then
        (fun i => algebraMap L Ω (h_loc_25027.getD i 0)) (u / 2) else mat_100 r x u / x (2 * (T.1 : ℕ) + 1)))
      Subtype.val_injective (fun a => ⟨⟨a.1, nonvanishing_on_closed_ball_of_frequently _ (closure_image_union_mono _ (h_loc_20468 T) a.2)⟩, rfl⟩) (h_ne_zero_631 T core_of_structural_hypotheses)
    obtain ⟨M, hM⟩ := (h_arg_10672.ex _ _).1 h2
    exact ⟨M, fun _ => hM⟩
  choose M hM using h_loc_16015
  refine ⟨n, Finset.univ.sup M, fun i => h_loc_25027.getD i 0, ?_⟩
  unfold coefficient_sequence_condition
  refine ⟨(f : Ω), fun h0 => eq_zero_of_rat_mul_integral (Subtype.ext h0), fun l hl i hi e he => ?_⟩
  by_cases core_of_structural_hypotheses : x (2 * l + 1) = 0
  · exact Or.inl core_of_structural_hypotheses
  · exact Or.inr (h_arg_10672.mono (Finset.le_sup (Finset.mem_univ ((⟨l, hl⟩, ⟨i, hi⟩, ⟨e, by omega⟩) :
      Fin r × Fin r × Fin 2))) (hM (⟨l, hl⟩, ⟨i, hi⟩, ⟨e, by omega⟩) core_of_structural_hypotheses))

end w_arith.EffectiveForm_1
