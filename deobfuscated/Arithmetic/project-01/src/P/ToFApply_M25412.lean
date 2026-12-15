import Mathlib
import P.PowMemWittEvaluationSubmodule_M86150

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.H.PolynomialSpan_1

open Finset

noncomputable section

theorem im_beta_pos {n : ℕ} (P : FinitePadicDifferentialData n) (u : ℂ) (hu : u ∈ matrix_point_compatibility) (k : Fin n) :
    0 < (P.β u k).im := by
  have hu' : 0 < u.im := hu
  have hq : eval_product_coeff_relation u ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_q_param_1, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  have h1 := P.residual_le_im k (eval_product_coeff_relation u) hq
  have h2 := P.frame_residual_pos
  have h3 : 0 ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) hu'.le
  have h4 : (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (eval_product_coeff_relation u)).im := by
    simp [FinitePadicDifferentialData.β, Complex.add_im, Complex.mul_im]
  rw [h4]
  linarith

theorem degree_bound_strict_growth (E X z s : ℕ) (hz2 : 2 ≤ z) (h_loc_18056 : z ≤ 8) (hs : s ≤ 2)
    (hK : 319277809664 * X < E + 1) :
    4 * ((2 * (2 * E) + 1) ^ s * (2 ^ 8 * X * (8 * E + E + 2 * E + 1) ^ (z - 1))) <
      (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) := by
  have hF0 : 0 < E + 1 := by omega
  have h1 : (2 * (2 * E) + 1) ^ s ≤ 16 * (E + 1) ^ s := by
    calc (2 * (2 * E) + 1) ^ s ≤ (4 * (E + 1)) ^ s := Nat.pow_le_pow_left (by omega) s
      _ = 4 ^ s * (E + 1) ^ s := mul_pow _ _ _
      _ ≤ 16 * (E + 1) ^ s := Nat.mul_le_mul_right _ (by
          calc 4 ^ s ≤ 4 ^ 2 := Nat.pow_le_pow_right (by norm_num) hs
            _ = 16 := by norm_num)
  have h2 : (8 * E + E + 2 * E + 1) ^ (z - 1) ≤ 11 ^ 7 * (E + 1) ^ (z - 1) := by
    calc (8 * E + E + 2 * E + 1) ^ (z - 1) ≤ (11 * (E + 1)) ^ (z - 1) :=
          Nat.pow_le_pow_left (by omega) _
      _ = 11 ^ (z - 1) * (E + 1) ^ (z - 1) := mul_pow _ _ _
      _ ≤ 11 ^ 7 * (E + 1) ^ (z - 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpos : 0 < (E + 1) ^ s * (E + 1) ^ (z - 1) := Nat.mul_pos (pow_pos hF0 _) (pow_pos hF0 _)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) = (E + 1) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := by
    rw [← pow_add, ← pow_add, ← pow_succ']
    congr 1
    omega
  calc 4 * ((2 * (2 * E) + 1) ^ s * (2 ^ 8 * X * (8 * E + E + 2 * E + 1) ^ (z - 1)))
      ≤ 4 * (16 * (E + 1) ^ s * (2 ^ 8 * X * (11 ^ 7 * (E + 1) ^ (z - 1)))) := by gcongr
    _ = (319277809664 * X) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := by ring
    _ < (E + 1) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := Nat.mul_lt_mul_of_pos_right hK hpos
    _ = (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) := parabolic_lie_automorphism_exp_of_nilpotent_ad.symm

def extend_derivation_fraction_field {n : ℕ} (T : Finset (Fin n)) (m : T → ℕ) (k : Fin n) : ℕ :=
  if h : k ∈ T then m ⟨k, h⟩ else 0

theorem prod_extend_exponent {n : ℕ} (T : Finset (Fin n)) (t : Fin n → ℂ) (m : T → ℕ) :
    ∏ k, t k ^ extend_derivation_fraction_field T m k = ∏ s : T, t s ^ m s := by
  rw [← Finset.prod_subset (Finset.subset_univ T) (fun k _ hk => by simp [extend_derivation_fraction_field, hk])]
  rw [← Finset.prod_coe_sort T]
  apply Finset.prod_congr rfl
  intro s _
  simp [extend_derivation_fraction_field, s.2]

def toF {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) : T →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun s => (m s : ℕ))

theorem to_f_apply {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) (s : T) :
    toF m s = (m s : ℕ) := by
  simp [toF]

theorem to_finsupp_injective {n : ℕ} {T : Finset (Fin n)} {E : ℕ} {m m' : T → Fin (E + 1)}
    (h : toF m = toF m') : m = m' := by
  funext s
  apply Fin.ext
  rw [← to_f_apply m s, ← to_f_apply m' s, h]

theorem aeval_encoded_monomial {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) (t : T → ℂ) :
    MvPolynomial.eval t (MvPolynomial.monomial (toF m) (1 : ℂ)) = ∏ s : T, t s ^ (m s : ℕ) := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [to_f_apply]

end

end EllipticFunctionArithmetic.H.PolynomialSpan_1

namespace EllipticFunctionArithmetic.H

open EllipticFunctionArithmetic.H.PolynomialSpan_1 Finset

theorem valuation_absolute_value_bound_1 (h_le_8729 : compatible_valuation_family_card_bound) (h1b : differential_polynomial_independence) (h2 : is_locally_admissible) : valuation_absolute_value_bound_2 := by
  classical
  intro n P S i k i' k' v1 v2 Adj_101 x z δ hconst h_arg_5344 hv1 h_arg_12576 h_arg_13871 h_arg_6182 polynomial_span_condition_holds h_mem_2392 hrel h_loc_22248
    aev_102 h_ne_zero_706 hz2 h_loc_18056 hδ h_arg_9844 J' hJ'
  set E := 2 ^ 39 * δ ^ 8 with hE
  set T := evaluation_pair_mem_relation S i k i' k' with hT
  have positive_pairings : ∀ (w : Fin n) (U : Finset (Fin n)), (w ∈ S → w ∈ U) →
      (w ∈ U ∨ ∃ c : ℂ, ∀ u ∈ Adj_101, P.β u w = c) := by
    intro w U hU
    by_cases hw : w ∈ S
    · exact Or.inl (hU hw)
    · obtain ⟨c, hc⟩ := hconst w hw
      exact Or.inr ⟨c, fun u hu => hc u (h_mem_2392 (Finset.mem_coe.2 hu))⟩
  have h_mem_2350 : ∀ w, w ∈ S → (w = i ∨ w = k ∨ w = i' ∨ w = k') → w ∈ T := by
    intro w hw hw'
    refine Finset.mem_inter.2 ⟨hw, ?_⟩
    rcases hw' with h | h | h | h <;> simp [h]
  have has_fderiv_at_im_of_has_deriv_at : ∀ (a : Fin n), ∀ u ∈ Adj_101, 0 < (P.β u a).im :=
    fun a u hu => im_beta_pos P u (h_mem_2392 (Finset.mem_coe.2 hu)) a
  have h_mem_2358 : v1 ∈ T := h_mem_2350 v1 h_arg_5344 (by rcases hv1 with h | h <;> simp [h])
  have h_mem_582 : v2 ∈ T := h_mem_2350 v2 h_arg_6182 (by rcases polynomial_span_condition_holds with h | h <;> simp [h])
  have h21 : v2 ≠ v1 := by
    rintro rfl
    rcases polynomial_span_condition_holds with h | h
    · exact h_arg_12576 h
    · exact h_arg_13871 h
  have h_mem_1271 : v2 ∈ T.erase v1 := Finset.mem_erase.2 ⟨h21, h_mem_582⟩
  set adjoint_translation_formula := (T.erase v1).erase v2 with polynomial_relation_iff
  have h_loc_25005 : adjoint_translation_formula.card + 2 = T.card := by
    rw [polynomial_relation_iff, Finset.card_erase_of_mem h_mem_1271, Finset.card_erase_of_mem h_mem_2358]
    have : 0 < T.card := Finset.card_pos.2 ⟨v1, h_mem_2358⟩
    have : 1 < T.card := by
      have := Finset.card_erase_of_mem h_mem_2358
      have : 0 < (T.erase v1).card := Finset.card_pos.2 ⟨v2, h_mem_1271⟩
      omega
    omega
  have h_le_1834 : T.card ≤ 4 := by
    have hsub : T ⊆ ({i, k, i', k'} : Finset (Fin n)) := Finset.inter_subset_right
    have a0 := Finset.card_le_card hsub
    have a1 := Finset.card_insert_le i ({k, i', k'} : Finset (Fin n))
    have a2 := Finset.card_insert_le k ({i', k'} : Finset (Fin n))
    have a3 := Finset.card_insert_le i' ({k'} : Finset (Fin n))
    have le_one_sub_inv_mul := Finset.card_singleton k'
    omega
  have bracket_quadratic_form_le : finite_derivation_condition P.β Adj_101 x (T.erase v1) v1 := by
    refine finite_index_selection n P.β Adj_101 x 0 i k v1 (T.erase v1) hv1 (fun u hu => ⟨has_fderiv_at_im_of_has_deriv_at i u hu, has_fderiv_at_im_of_has_deriv_at k u hu⟩)
      hrel aev_102 (fun hik h_loc_4643 => positive_pairings i _ (fun hiS => Finset.mem_erase.2 ⟨?_, h_mem_2350 i hiS (by simp)⟩))
      (fun hik h_loc_18471 => positive_pairings k _ (fun h_mem_802 => Finset.mem_erase.2 ⟨?_, h_mem_2350 k h_mem_802 (by simp)⟩))
    · rw [h_loc_4643]; exact hik
    · rw [h_loc_18471]; exact fun h => hik h.symm
  have definable_formula_exists_arrays : finite_derivation_condition P.β Adj_101 x adjoint_translation_formula v2 := by
    refine finite_index_selection n P.β Adj_101 x 1 i' k' v2 adjoint_translation_formula polynomial_span_condition_holds (fun u hu => ⟨has_fderiv_at_im_of_has_deriv_at i' u hu, has_fderiv_at_im_of_has_deriv_at k' u hu⟩)
      h_loc_22248 h_ne_zero_706 (fun hik h_loc_4643 => positive_pairings i' _ (fun hiS => Finset.mem_erase.2 ⟨?_,
        Finset.mem_erase.2 ⟨fun h => h_arg_12576 h.symm, h_mem_2350 i' hiS (by simp)⟩⟩))
      (fun hik h_loc_18471 => positive_pairings k' _ (fun h_mem_802 => Finset.mem_erase.2 ⟨?_,
        Finset.mem_erase.2 ⟨fun h => h_arg_13871 h.symm, h_mem_2350 k' h_mem_802 (by simp)⟩⟩))
    · rw [h_loc_4643]; exact hik
    · rw [h_loc_18471]; exact fun h => hik h.symm
  have r1 := finite_module_criterion n P.β Adj_101 x (T.erase v1) v1 (8 * E) E bracket_quadratic_form_le
  rw [Finset.insert_erase h_mem_2358] at r1
  have r2 := finite_module_criterion n P.β Adj_101 x adjoint_translation_formula v2 (8 * E + E) (2 * E) definable_formula_exists_arrays
  rw [polynomial_relation_iff, Finset.insert_erase h_mem_1271] at r2
  have add_le_mul_add_div := evaluation_subspace_finrank_bound P.β Adj_101 x (8 * E + E + 2 * E) (2 * (2 * E)) adjoint_translation_formula
  have mul_pow_add_sq_le := h2 n P.β Adj_101 x z δ (8 * E + E + 2 * E) hδ h_arg_9844
  have polynomial_comparison := h_le_8729 z δ (8 * E + E + 2 * E) (by omega) h_loc_18056 hδ
  have hrank : Module.finrank ℂ (evaluation_subspace P.β Adj_101 x (8 * E) E T) ≤
      4 * ((2 * (2 * E) + 1) ^ adjoint_translation_formula.card * (2 ^ 8 * δ ^ 8 * (8 * E + E + 2 * E + 1) ^ (z - 1))) := by
    rw [← polynomial_relation_iff] at r2
    calc Module.finrank ℂ (evaluation_subspace P.β Adj_101 x (8 * E) E T)
        ≤ 2 * (2 * Module.finrank ℂ (evaluation_subspace P.β Adj_101 x (8 * E + E + 2 * E) (2 * (2 * E)) adjoint_translation_formula)) := by
          omega
      _ ≤ 2 * (2 * ((2 * (2 * E) + 1) ^ adjoint_translation_formula.card *
            Module.finrank ℂ (evaluation_subspace P.β Adj_101 x (8 * E + E + 2 * E) 0 ∅))) := by gcongr
      _ ≤ 4 * ((2 * (2 * E) + 1) ^ adjoint_translation_formula.card * (2 ^ 8 * δ ^ 8 * (8 * E + E + 2 * E + 1) ^ (z - 1))) := by
          have := mul_pow_add_sq_le.trans polynomial_comparison
          have abv_100 := Nat.mul_le_mul_left ((2 * (2 * E) + 1) ^ adjoint_translation_formula.card) this
          omega
  have h_le_2512 : (E + 1) ^ (z - 2) ≤ (supported_multiindices J' (8 * E)).card := by
    have eva_108 : J'.Nonempty := Finset.card_pos.1 (by omega)
    have := h1b J' E eva_108
    have e : J'.card - 1 = z - 2 := by omega
    rwa [e] at this
  have hK : 319277809664 * δ ^ 8 < E + 1 := by
    have h_loc_18377 : (2 : ℕ) ^ 39 = 549755813888 := by norm_num
    have hd : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ hδ
    rw [hE, h_loc_18377]
    omega
  have hlt := degree_bound_strict_growth E (δ ^ 8) z adjoint_translation_formula.card hz2 h_loc_18056 (by omega) hK
  let W := evaluation_subspace P.β Adj_101 x (8 * E) E T
  let ι := indexed_polynomial_data_2 J' (8 * E) × (T → Fin (E + 1))
  have h_le_1564 : Fintype.card ι = (supported_multiindices J' (8 * E)).card * (E + 1) ^ T.card := by
    simp [ι, Fintype.card_prod, Fintype.card_coe]
  let pro_100 : ι → W := fun q => ⟨fun u : Adj_101 => mono P.β x q.1.1 (extend_derivation_fraction_field T (fun s => (q.2 s : ℕ))) u,
    frame_generator_lift_property P.β Adj_101 x q.1.1 (Finset.mem_filter.1 q.1.2).1 _
      (fun k hk => by simp [extend_derivation_fraction_field, hk])
      (fun k => by
        unfold extend_derivation_fraction_field
        split_ifs with hk
        · exact Nat.lt_succ_iff.1 (q.2 ⟨k, hk⟩).2
        · exact Nat.zero_le _)⟩
  have extended_function_family : ∀ (q : ι) (u : Adj_101), ((pro_100 q : W) : Adj_101 → ℂ) u =
      mono P.β x q.1.1 (extend_derivation_fraction_field T (fun s => (q.2 s : ℕ))) u := fun q u => rfl
  have hlt' : Module.finrank ℂ W < Fintype.card ι := by
    rw [h_le_1564]
    calc Module.finrank ℂ W < (E + 1) ^ (z - 2) * (E + 1) ^ (adjoint_translation_formula.card + 2) := lt_of_le_of_lt hrank hlt
      _ ≤ (supported_multiindices J' (8 * E)).card * (E + 1) ^ T.card := by
          rw [h_loc_25005]
          exact Nat.mul_le_mul_right _ h_le_2512
  have h_linIndep_60 : ¬ LinearIndependent ℂ pro_100 := fun hli =>
    absurd hli.fintype_card_le_finrank (not_le.2 hlt')
  obtain ⟨g, hg, q0, tan_101⟩ := Fintype.not_linearIndependent_iff.1 h_linIndep_60
  have hg' : ∀ u : Adj_101, ∑ q : ι, g q * mono P.β x q.1.1 (extend_derivation_fraction_field T (fun s => (q.2 s : ℕ))) u = 0 := by
    intro u
    have := congrArg (fun w : W => (w : Adj_101 → ℂ) u) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, extended_function_family] at this
    exact this
  let Q : (Fin 8 → ℕ) → MvPolynomial T ℂ := fun α =>
    if h : α ∈ supported_multiindices J' (8 * E) then
      ∑ m : T → Fin (E + 1), g (⟨α, h⟩, m) • MvPolynomial.monomial (toF m) (1 : ℂ)
    else 0
  have hQ : ∀ a : indexed_polynomial_data_2 J' (8 * E),
      Q a.1 = ∑ m : T → Fin (E + 1), g (a, m) • MvPolynomial.monomial (toF m) (1 : ℂ) := by
    intro a
    simp only [Q, dif_pos a.2]
  refine ⟨Q, ⟨q0.1.1, q0.1.2, ?_⟩, ?_, ?_⟩
  ·
    intro h0
    have hc : (Q q0.1).coeff (toF q0.2) = (∑ m : T → Fin (E + 1),
        g (q0.1, m) • MvPolynomial.monomial (toF m) (1 : ℂ)).coeff (toF q0.2) := by
      rw [hQ q0.1]
    rw [h0, MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hc
    rw [Finset.sum_eq_single q0.2] at hc
    · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_pos rfl, smul_eq_mul,
        mul_one] at hc
      exact tan_101 hc.symm
    · intro m _ hm
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        if_neg (fun h => hm (to_finsupp_injective h)), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  ·
    intro α s
    by_cases hα : α ∈ supported_multiindices J' (8 * E)
    · rw [show Q α = ∑ m : T → Fin (E + 1), g (⟨α, hα⟩, m) • MvPolynomial.monomial (toF m) (1 : ℂ)
        from dif_pos hα]
      rw [MvPolynomial.degreeOf_le_iff]
      intro d hd
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hd
      obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] at hm
      split_ifs at hm with h_le_3771
      · rw [← h_le_3771, to_f_apply]
        exact Nat.lt_succ_iff.1 (m s).2
      · simp at hm
    · rw [show Q α = 0 from dif_neg hα, MvPolynomial.degreeOf_zero]
      exact Nat.zero_le _
  ·
    intro u hu
    have key := hg' ⟨u, hu⟩
    rw [Fintype.sum_prod_type] at key
    rw [← Finset.sum_coe_sort (supported_multiindices J' (8 * E))]
    rw [← key]
    apply Finset.sum_congr rfl
    intro a _
    rw [hQ a, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [MvPolynomial.smul_eval, aeval_encoded_monomial]
    simp only [mono, prod_extend_exponent]
    ring

end EllipticFunctionArithmetic.H
