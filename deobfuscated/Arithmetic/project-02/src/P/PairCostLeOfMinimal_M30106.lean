import P.CommonValuationCriteria_M26430

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.IntermediateFieldSpan

open w_arith.IntermediateFieldIndependence_2 IntermediateField Module
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}
  {V : Type} [AddCommGroup V] [Module Ω V]

theorem adapted_coordinate_mem (W : Submodule Ω V) (i : Fin (finrank Ω W)) : exists_valuation_adapted_coordinates W i ∈ W := by
  unfold exists_valuation_adapted_coordinates
  split_ifs
  · exact (finBasis Ω W i).2
  · exact W.zero_mem

theorem weighted_subspace_height_congr {ν ν' : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {W : Submodule Ω V}
    (h : ∀ b, ∀ v ∈ W, ν b v = ν' b v) : weighted_subspace_height ν W = weighted_subspace_height ν' W := by
  unfold weighted_subspace_height
  refine congrArg _ (funext fun b => congrArg eta_100 ?_)
  unfold compact_chart_density_gluing
  refine iInf_congr fun g => Finset.prod_congr rfl fun i _ => h b _ ?_
  exact W.sum_mem fun j _ => W.smul_mem _ (adapted_coordinate_mem W j)

theorem finrank_map_quot_add_finrank {H U : Submodule Ω V} (h_le_936 : H ≤ U) [FiniteDimensional Ω U] :
    finrank Ω (U.map H.mkQ) + finrank Ω H = finrank Ω U := by
  have h := LinearMap.finrank_range_add_finrank_ker (H.mkQ.domRestrict U)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at h
  rw [← h, (Submodule.comapSubtypeEquivOfLe h_le_936).finrank_eq]

theorem exists_submodule_of_finrank_succ (W : Submodule Ω V) {m : ℕ} (hW : finrank Ω W = m + 1) :
    ∃ H ≤ W, finrank Ω H = m := by
  have : FiniteDimensional Ω W := Module.finite_of_finrank_eq_succ hW
  let e := finBasisOfFinrankEq Ω W hW
  refine ⟨Submodule.span Ω (Set.range fun i : Fin m => (e i.castSucc : V)), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (e _).2
  · rw [finrank_span_eq_card, Fintype.card_fin]
    exact (e.linearIndependent.comp _ (Fin.castSucc_injective m)).map' W.subtype W.ker_subtype

theorem pair_cost_le_of_minimal (hB : TrivialPolynomialReduction L t) (hSub : bounded_subspace_of_le) (h_loc_22129 : line_height_eq_size_of_mem_bounded_subspace) (har_101 : frame_valuation_condition) (polynomial_degree_bound_of_dimension_and_order : valuation_ascent_condition)
    {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {H W : Submodule Ω V} (hW : is_bounded_subspace ν W) (h_le_4621 : H ≤ W) {m : ℕ}
    (hH : finrank Ω H = m) (hWr : finrank Ω W = m + 2) {η : ℝ} (hη : 0 < η) :
    ∃ G, H ≤ G ∧ G ≤ W ∧ finrank Ω G = m + 1 ∧ (weighted_subspace_height ν H + weighted_subspace_height ν W) / 2 - η ≤ weighted_subspace_height ν G := by
  have : FiniteDimensional Ω W := Module.finite_of_finrank_eq_succ hWr
  let f := H.mkQ
  have hkf : LinearMap.ker f = H := Submodule.ker_mkQ H
  obtain ⟨hQa, hQe⟩ := har_101 L Ω t hB V (V ⧸ H) V ν f W hW
  have h_loc_2998 : W ⊓ LinearMap.ker f = H := by rw [hkf]; exact inf_eq_right.mpr h_le_4621
  rw [h_loc_2998] at hQe
  have h2 : finrank Ω (W.map f) = 2 := by
    have h := finrank_map_quot_add_finrank h_le_4621
    change finrank Ω (W.map f) + finrank Ω H = finrank Ω W at h
    omega
  obtain ⟨y, hy, hy0, h_loc_14963⟩ :=
    polynomial_degree_bound_of_dimension_and_order L Ω t hB (V ⧸ H) V V (fun b => exists_factor_cyclic_quotient (ν b) f W) (W.map f) η hQa h2 hη
  obtain ⟨-, uniform_points_of_field_descent⟩ := h_loc_22129 L Ω t hB (V ⧸ H) V V (fun b => exists_factor_cyclic_quotient (ν b) f W) (W.map f) y hQa hy hy0
  let G := W ⊓ (Ω ∙ y).comap f
  have h_loc_8218 : G ≤ W := inf_le_left
  have hHG : H ≤ G := le_inf h_le_4621 fun x hx => by
    show f x ∈ Ω ∙ y
    rw [LinearMap.mem_ker.mp (hkf.symm ▸ hx : x ∈ LinearMap.ker f)]
    exact Submodule.zero_mem _
  have h_le_2568 : is_bounded_subspace ν G := hSub L Ω t hB V V V ν W G hW h_loc_8218
  have h_loc_7814 : G.map f = Ω ∙ y := by
    refine le_antisymm ((Submodule.map_mono inf_le_right).trans (Submodule.map_comap_le _ _)) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨x, ⟨hx, show f x ∈ Ω ∙ y by rw [hxy]; exact Submodule.mem_span_singleton_self y⟩, hxy⟩
  have h_loc_16545 : G ⊓ LinearMap.ker f = H := by rw [hkf]; exact inf_eq_right.mpr hHG
  obtain ⟨-, h_loc_10555⟩ := har_101 L Ω t hB V (V ⧸ H) V ν f G h_le_2568
  rw [h_loc_16545, h_loc_7814] at h_loc_10555
  have hcong : weighted_subspace_height (fun b => exists_factor_cyclic_quotient (ν b) f G) (Ω ∙ y) = weighted_subspace_height (fun b => exists_factor_cyclic_quotient (ν b) f W) (Ω ∙ y) := by
    refine weighted_subspace_height_congr fun b z hz => ?_
    unfold exists_factor_cyclic_quotient
    congr 1
    ext s
    constructor
    · rintro ⟨v, wed_100, hfv, hs⟩
      exact ⟨v, h_loc_8218 wed_100, hfv, hs⟩
    · rintro ⟨v, wed_100, hfv, hs⟩
      exact ⟨v, ⟨wed_100, show f v ∈ Ω ∙ y by rw [hfv]; exact hz⟩, hfv, hs⟩
  have : FiniteDimensional Ω G := Submodule.finiteDimensional_of_le h_loc_8218
  have h_mem_2016 := finrank_map_quot_add_finrank hHG
  change finrank Ω (G.map f) + finrank Ω H = finrank Ω G at h_mem_2016
  rw [h_loc_7814, finrank_span_singleton hy0] at h_mem_2016
  refine ⟨G, hHG, h_loc_8218, by omega, ?_⟩
  linarith

theorem bounded_subspace_estimate_induction_step (hB : TrivialPolynomialReduction L t) (hSub : bounded_subspace_of_le) (h_loc_22129 : line_height_eq_size_of_mem_bounded_subspace) (har_101 : frame_valuation_condition)
    (h_le_2249 : valued_extension_descent_condition) (polynomial_degree_bound_of_dimension_and_order : valuation_ascent_condition) (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (m : ℕ) :
    ∀ W : Submodule Ω V, is_bounded_subspace ν W → finrank Ω W = m + 2 → ∀ ε : ℝ, 0 < ε →
      ∃ H ≤ W, finrank Ω H = m + 1 ∧ ((m : ℝ) + 1) * weighted_subspace_height ν W ≤ ((m : ℝ) + 2) * weighted_subspace_height ν H + ε := by
  induction m with
  | zero =>
    intro W hW hWr ε hε
    obtain ⟨v, wed_100, height_cons_one_le_sum, h_loc_15804⟩ := polynomial_degree_bound_of_dimension_and_order L Ω t hB V V V ν W (ε / 2) hW hWr (half_pos hε)
    obtain ⟨-, h_ne_zero_17⟩ := h_loc_22129 L Ω t hB V V V ν W v hW wed_100 height_cons_one_le_sum
    refine ⟨Ω ∙ v, (Submodule.span_singleton_le_iff_mem _ _).mpr wed_100, finrank_span_singleton height_cons_one_le_sum, ?_⟩
    rw [h_ne_zero_17]
    push_cast
    linarith
  | succ m ih =>
    intro W hW hWr ε hε
    obtain ⟨a, ha⟩ := h_le_2249 L Ω t hB V V V ν W hW
    let S : Set ℝ := {x | ∃ U ≤ W, finrank Ω U = m + 2 ∧ weighted_subspace_height ν U = x}
    have h_loc_22759 : S.Nonempty := by
      obtain ⟨U, hU, h_loc_3192⟩ := exists_submodule_of_finrank_succ W (m := m + 2) (by rw [hWr])
      exact ⟨_, U, hU, h_loc_3192, rfl⟩
    have h_loc_14547 : BddAbove S := by
      refine ⟨weighted_subspace_height ν W + a, ?_⟩
      rintro _ ⟨U, hU, h_loc_3192, rfl⟩
      have h1 := ha U hU
      have h2 : ((finrank Ω W : ℝ) - finrank Ω U) = 1 := by rw [h_loc_3192, hWr]; push_cast; ring
      rw [h2, mul_one] at h1
      linarith
    have hk : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    let δ : ℝ := ε / (8 * ((m : ℝ) + 2))
    have hδ : 0 < δ := by positivity
    have h_le_3415 : ((m : ℝ) + 2) * δ = ε / 8 := by
      simp only [δ]
      field_simp
    obtain ⟨_, ⟨F, h_le_891, h_le_5518, rfl⟩, hF⟩ := exists_lt_of_lt_csSup h_loc_22759 (sub_lt_self (sSup S) hδ)
    obtain ⟨H, h_loc_9366, h_loc_2273, h_loc_20960⟩ :=
      ih F (hSub L Ω t hB V V V ν W F hW h_le_891) h_le_5518 (ε / 2) (half_pos hε)
    obtain ⟨G, -, h_loc_8218, h_mem_2016, h_loc_19712⟩ :=
      pair_cost_le_of_minimal hB hSub h_loc_22129 har_101 polynomial_degree_bound_of_dimension_and_order hW (h_loc_9366.trans h_le_891) h_loc_2273 hWr hδ
    have h_le_6322 : weighted_subspace_height ν G ≤ sSup S := le_csSup h_loc_14547 ⟨G, h_loc_8218, h_mem_2016, rfl⟩
    refine ⟨F, h_le_891, h_le_5518, ?_⟩
    have h1 : weighted_subspace_height ν W ≤ 2 * weighted_subspace_height ν F + 4 * δ - weighted_subspace_height ν H := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hk.le
    push_cast
    linarith

theorem bounded_subspace_estimate_of_positive_rank (hB : TrivialPolynomialReduction L t) (hSub : bounded_subspace_of_le) (h_loc_22129 : line_height_eq_size_of_mem_bounded_subspace) (har_101 : frame_valuation_condition)
    (h_le_2249 : valued_extension_descent_condition) (polynomial_degree_bound_of_dimension_and_order : valuation_ascent_condition) (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (n : ℕ) :
    ∀ W : Submodule Ω V, is_bounded_subspace ν W → finrank Ω W = n + 1 → ∀ ε : ℝ, 0 < ε →
      ∃ v ∈ W, v ≠ 0 ∧ weighted_subspace_height ν W / ((n : ℝ) + 1) - ε ≤ bivariate_polynomial_size ν v := by
  induction n with
  | zero =>
    intro W hW hWr ε hε
    have eva_108 : W ≠ ⊥ := by
      rintro rfl
      rw [finrank_bot] at hWr
      omega
    obtain ⟨v, wed_100, height_cons_one_le_sum⟩ := Submodule.exists_mem_ne_zero_of_ne_bot eva_108
    have : FiniteDimensional Ω W := Module.finite_of_finrank_eq_succ hWr
    have h_le_18 : Ω ∙ v = W := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr wed_100) (by rw [finrank_span_singleton height_cons_one_le_sum, hWr])
    obtain ⟨-, h_ne_zero_17⟩ := h_loc_22129 L Ω t hB V V V ν W v hW wed_100 height_cons_one_le_sum
    refine ⟨v, wed_100, height_cons_one_le_sum, ?_⟩
    rw [← h_ne_zero_17, h_le_18]
    simp only [Nat.cast_zero, zero_add, div_one]
    linarith
  | succ n ih =>
    intro W hW hWr ε hε
    obtain ⟨H, h_le_4621, h_loc_2273, h_loc_20960⟩ :=
      bounded_subspace_estimate_induction_step hB hSub h_loc_22129 har_101 h_le_2249 polynomial_degree_bound_of_dimension_and_order ν n W hW hWr (ε / 2) (half_pos hε)
    obtain ⟨v, wed_100, height_cons_one_le_sum, h_loc_15804⟩ :=
      ih H (hSub L Ω t hB V V V ν W H hW h_le_4621) h_loc_2273 (ε / 2) (half_pos hε)
    refine ⟨v, h_le_4621 wed_100, height_cons_one_le_sum, ?_⟩
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hq : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
    have hpq : 1 ≤ ((n : ℝ) + 1 + 1) * ((n : ℝ) + 1) := by nlinarith
    have key : weighted_subspace_height ν W / ((n : ℝ) + 1 + 1) - weighted_subspace_height ν H / ((n : ℝ) + 1) ≤ ε / 2 := by
      rw [div_sub_div _ _ hq.ne' hp.ne', div_le_iff₀ (by positivity)]
      nlinarith
    push_cast
    linarith

end w_arith.IntermediateFieldIndependence_2.IntermediateFieldSpan

namespace w_arith.IntermediateFieldIndependence_2

open Module

theorem intermediate_field_valuation_criterion_11 : valuation_divisor_condition_1 := by
  intro _ _ hSub _ h_loc_22129 har_101 h_le_2249 _ polynomial_degree_bound_of_dimension_and_order L Ω _ _ _ t hB V _ _ _ _ _ _ _ _ ν W ε hW h_ne_zero_699 hε
  have hW' := hW
  obtain ⟨-, N, r, e, he, -⟩ := hW'
  have : FiniteDimensional Ω W := he ▸ FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  have hpos : 0 < finrank Ω W := by
    rw [pos_iff_ne_zero]
    intro h
    exact h_ne_zero_699 (Submodule.finrank_eq_zero.mp h)
  obtain ⟨n, hn⟩ : ∃ n, finrank Ω W = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  obtain ⟨v, wed_100, height_cons_one_le_sum, h_loc_15804⟩ :=
    IntermediateFieldSpan.bounded_subspace_estimate_of_positive_rank hB hSub h_loc_22129 har_101 h_le_2249 polynomial_degree_bound_of_dimension_and_order ν n W hW hn ε hε
  refine ⟨v, wed_100, height_cons_one_le_sum, ?_⟩
  rw [hn]
  push_cast
  exact h_loc_15804

end w_arith.IntermediateFieldIndependence_2
