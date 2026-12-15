import P.SpecializeClearedSubstitution_M43427
import P.UniformBoundOfParameterBounds_M39441
import P.BoundedRationalSubstitution_M42657
import P.WeightedSequenceEstimate_M21762

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.exists_symplectic_action_with_shift.cartier_image_condition translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open w_arith.V.is_adapted_family (specialize)
open w_arith.V.EffectiveForm_1 (Bounded_1)
open w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples (polynomial_property_holds)
open w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition.local_coordinates_polynomial_valuation_bound (log_residue_norm_mul log_residue_norm_le)
open w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1.RingOfIntegers_5 (adapted_family_specialize_comp witt_coeff_zero_ne_of_unit)
open Fintype (card)


private theorem trace_congruence_monotone (core_criterion_2 : siegel_generator_iteration_bounds) {b b' : ℕ} (h : b ≤ b') : hom_congruence_of_trace_nondegenerate 0 1 b ≤ hom_congruence_of_trace_nondegenerate 0 1 b' :=
  ((core_criterion_2 0).2.2 _ (core_criterion_2 0).1).1 _ _ _ _ le_rfl h

private theorem le_iterate_succ_of_le_pow (core_criterion_2 : siegel_generator_iteration_bounds) (b : ℕ) : b ≤ hom_congruence_of_trace_nondegenerate 0 1 b :=
  ((core_criterion_2 0).2.2 _ (core_criterion_2 0).1).1 0 (9 ^ 1) b b (Nat.zero_le _) le_rfl

private theorem trace_congruence_bound (core_criterion_2 : siegel_generator_iteration_bounds) (b : ℕ) : hom_congruence_of_trace_nondegenerate 0 1 b ≤ (b + 2) ^ 11 ^ 18 := by
  have h := (core_criterion_2 0).2.1 (9 ^ 1) b
  have he : (0 + 11) ^ (2 * 9 ^ 1) = 11 ^ 18 := by norm_num
  rw [he, zero_add] at h
  exact h



theorem arithmetic_generator_condition_holds : arithmetic_generator_condition := by
  intro exists_bihomogeneous_coordinates core_criterion_2 cancel bound wide algebra γ α β κ _ _ _ _ den num ρ u n len y g hn hy hyg hden hnum hρ F _ _ J
    γ' c z τ M hP h_loc_24495 hγ' szp_100
  have hy1 : 1 ≤ y := by omega
  have hg1 : 1 ≤ g := le_trans hy1 hyg
  set T := hom_congruence_of_trace_nondegenerate 0 1 (2 * g + 4) with h_arg_14208
  have hT : T ≤ (2 * g + 6) ^ 11 ^ 18 := trace_congruence_bound core_criterion_2 _
  have h_le_1198 : hom_congruence_of_trace_nondegenerate 0 1 g ≤ T := trace_congruence_monotone core_criterion_2 (by omega)
  have pol_110 : 2 * g + 4 ≤ T := le_iterate_succ_of_le_pow core_criterion_2 _
  set t := growth_threshold_1 T g with h_arg_10601
  set H := ring_size_bound T g n with h_arg_11003
  set cc := ring_complexity_bound T g n len with h_arg_11961
  set k' := length_growth_bound T g n len with h_arg_422
  have h_loc_4780 : k' = cc ^ 3 + t + 2 * g + 4 := rfl
  have htT : t = T * (g + 1) + g + 4 := rfl
  have h_loc_19150 : H = g * (g + t * (n * g + g + 1) + 1) := rfl
  have h_loc_5186 : cc = ((g + n + g + t + 2) * (H + 2) ^ len) ^ 10 := rfl
  have h_le_2860 : ∀ a < len, H * (H + 2) ^ a ≤ k' := fun a ha => geometric_term_le_bound T g n len ha
  have h_le_385 : cc + 1 ≤ k' := auxiliary_succ_le_bound T g n len
  have h_loc_16017 := nested_power_le_shifted_power hT (n := n) (len := len) (by omega) (by omega) hyg hy1
  rw [← h_arg_422] at h_loc_16017
  clear_value k' cc H t
  have h_loc_5913 : hom_congruence_of_trace_nondegenerate 0 1 g * (g + 1) ≤ T * (g + 1) := Nat.mul_le_mul_right _ h_le_1198
  have h_le_4764 : 2 * g + 4 ≤ k' := by omega
  have h_le_4480 : t ≤ k' := by omega
  have h_le_876 : hom_congruence_of_trace_nondegenerate 0 1 g * (g + 1) + g ≤ k' := by omega
  have h_ge_5 : k' ≥ cc ^ 3 := by omega
  have h_lt_1086 : 0 < k' := by omega
  have h_loc_13771 := linear_power_le_shifted_power hy1
  have hB1 : 1 ≤ (y + 2) ^ (2 * 10 ^ 19) := Nat.one_le_pow _ _ (by omega)
  beta_reduce at hP
  generalize (y + 2) ^ (2 * 10 ^ 19) = B at hP h_loc_16017 h_loc_13771 hB1
  have h_loc_16465 : card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len ≤ 3 * y + 3 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_bool]
    omega
  have hWY := Nat.pow_le_pow_left
    (show card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len + 2 ≤ 3 * y + 3 + 2 by omega) (6 * 10 ^ 18)
  obtain ⟨ρW, h_arg_6529, h_loc_14243⟩ := wide ((α ⊕ β) ⊕ Bool) (Option (β ⊕ κ)) n (3 * len) k' hn h_lt_1086
  beta_reduce at h_arg_6529 h_loc_14243
  generalize (card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len + 2) ^ (6 * 10 ^ 18) = h_le_4370
    at h_arg_6529 h_loc_14243 hWY
  generalize (3 * y + 3 + 2) ^ (6 * 10 ^ 18) = complex_vector_locus at h_loc_16017 h_loc_13771 hWY
  set ρ₀ : ℝ := 1 / ((g : ℝ) + 2) ^ B with h_arg_5771
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hg2 : (1 : ℝ) ≤ (g : ℝ) + 2 := by linarith
  have h_lt_421 : (0 : ℝ) < ((g : ℝ) + 2) ^ B := pow_pos (by linarith) _
  have h_lt_505 : 0 < ρ₀ := one_div_pos.2 h_lt_421
  have h_le_1783 : ρ₀ ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have h2 : (g : ℝ) + 2 ≤ ((g : ℝ) + 2) ^ B := le_self_pow₀ hg2 (by omega)
    linarith
  obtain ⟨hJ1, h_le_2506, h_le_3096, a0, ha0, h_le_4829, hUle⟩ :=
    bounded_rational_substitution exists_bihomogeneous_coordinates cancel bound den num hden hB1 hP h_lt_505 h_le_1783
  have h_loc_16021 : 0 < J := by linarith
  have h_loc_21952 : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
  have h_loc_17627 : (1 : ℝ) ≤ (k' : ℝ) + 2 := by linarith
  have h_lt_117 : (0 : ℝ) < ((k' : ℝ) + 2) ^ h_le_4370 := pow_pos (by linarith) _
  have h_lt_542 : 0 < ρW := pos_of_mul_pos_right (by linarith) h_lt_117.le
  have h_loc_9816 : (T : ℝ) * ((k' : ℝ) + 2) ^ complex_vector_locus ≤ ((g : ℝ) + 2) ^ B := by exact_mod_cast h_loc_16017
  have h_loc_18133 : ((k' : ℝ) + 2) ^ h_le_4370 ≤ ((k' : ℝ) + 2) ^ complex_vector_locus := pow_le_pow_right₀ h_loc_17627 hWY
  have adj_101 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have h_loc_17514 : (T : ℝ) * ρ₀ ≤ ρW := by
    rw [h_arg_5771, mul_one_div, div_le_iff₀ h_lt_421]
    have h1 : (T : ℝ) ≤ T * (((k' : ℝ) + 2) ^ h_le_4370 * ρW) := le_mul_of_one_le_right adj_101 h_arg_6529
    have h2 : (T : ℝ) * (((k' : ℝ) + 2) ^ h_le_4370 * ρW) ≤ T * ((k' : ℝ) + 2) ^ complex_vector_locus * ρW := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_loc_18133 adj_101) h_lt_542.le
    have h3 := mul_le_mul_of_nonneg_right h_loc_9816 h_lt_542.le
    linarith
  have h_loc_7760 : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have h_le_378 : ρ₀ ≤ ρW := le_trans (le_mul_of_one_le_left h_lt_505.le h_loc_7760) h_loc_17514
  set D := eval_nested_mv_polynomial c (z ∘ Sum.inl) den with h_arg_1973
  set U := 1 + a0 * D with h_arg_1752
  set modular_invariant_identity : (α ⊕ β) ⊕ Bool → 𝓞 F := Sum.elim z fun b => if b then U else a0 with h_arg_3703
  set τ' : (α ⊕ β) ⊕ Bool → ℝ := Sum.elim τ fun b => lie_hom_of_commutator (modular_invariant_identity (.inr b)) / J with h_arg_1740
  have h_le_4907 : ∀ l, 0 ≤ τ l := fun l =>
    (mul_nonneg_iff_of_pos_right h_loc_16021).1 ((integer_invariant_nonneg _).trans (hP.size l).1)
  have hgt : (g : ℝ) ≤ t := by exact_mod_cast (show g ≤ t by omega)
  have h_loc_5302 : (t : ℝ) ≤ k' := by exact_mod_cast h_le_4480
  have h_loc_7406 : (hom_congruence_of_trace_nondegenerate 0 1 g : ℝ) * (g + 1) + 4 ≤ t := by
    have h : hom_congruence_of_trace_nondegenerate 0 1 g * (g + 1) + 4 ≤ t := by omega
    exact_mod_cast h
  have h_le_6072 : ∀ l, 0 ≤ τ' l ∧ τ' l ≤ t := by
    rintro (l | _ | _)
    · exact ⟨h_le_4907 l, (hP.size l).2.trans hgt⟩
    · refine ⟨div_nonneg (integer_invariant_nonneg _) h_loc_16021.le, ?_⟩
      change lie_hom_of_commutator a0 / J ≤ t
      rw [div_le_iff₀ h_loc_16021]
      have h3 : (3 : ℝ) ≤ t := by exact_mod_cast (show 3 ≤ t by omega)
      have h4 := mul_le_mul_of_nonneg_right h3 h_loc_16021.le
      linarith
    · refine ⟨div_nonneg (integer_invariant_nonneg _) h_loc_16021.le, ?_⟩
      change lie_hom_of_commutator U / J ≤ t
      rw [div_le_iff₀ h_loc_16021]
      exact hUle.trans (mul_le_mul_of_nonneg_right h_loc_7406 h_loc_16021.le)
  have h_le_4076 : ∀ l, lie_hom_of_commutator (modular_invariant_identity l) ≤ τ' l * J ∧ τ' l ≤ k' := by
    rintro (l | b)
    · exact ⟨(hP.size l).1, (h_le_6072 _).2.trans h_loc_5302⟩
    · exact ⟨(div_mul_cancel₀ _ h_loc_16021.ne').symm.le, (h_le_6072 _).2.trans h_loc_5302⟩
  have exi_115 : ∀ f, eval (z ∘ Sum.inl) (specialize c f) = eval_nested_mv_polynomial c (z ∘ Sum.inl) f := fun f =>
    polynomial_property_holds γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) f
  have h_loc_4896 : ∀ i, (specialize c (cleared_substitution_family den num ρ i)).totalDegree ≤ k' ∧
      (∀ a, lie_hom_of_commutator ((specialize c (cleared_substitution_family den num ρ i)).coeff a) ≤ ρW * J) ∧
      eval modular_invariant_identity (specialize c (cleared_substitution_family den num ρ i)) = 0 := by
    intro i
    have hbq := bound γ ((α ⊕ β) ⊕ Bool) (cleared_substitution_family den num ρ i) (2 * g + 4)
      (bounded_rational_substitution_2 den num ρ hden hnum hρ i)
    refine ⟨(hbq.1 _ c).trans h_le_4764, fun a => ((hbq.2 F c (ρ₀ * J) h_le_2506 hP.small).1 a).trans ?_, ?_⟩
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h_loc_17514 h_loc_16021.le
    · rw [specialize_cleared_substitution]
      apply graph_equations_eval
      · intro l
        change eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) = eval (z ∘ Sum.inl) (specialize c (num l))
        rw [exi_115, exi_115]
        exact hP.rel l
      · intro i
        change eval (z ∘ Sum.inl) (specialize c (ρ i)) = 0
        rw [exi_115]
        exact h_loc_24495 i
      · change U = 1 + a0 * eval (z ∘ Sum.inl) (specialize c den)
        rw [exi_115]
  have h_le_3538 := weighted_sequence_estimate (H := H) (c := cc) (t₀ := t * (n * g + g + 1)) h_loc_16021 hg1 h_loc_19150
    (by omega) h_le_2860 h_le_385 γ' (fun j => log_residue_norm (modular_invariant_identity (if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)))
    (fun a ha => by
      have h1 : (3 * a + 1) % 3 = 1 := by omega
      have h2 : (3 * a + 1) / 3 = a := by omega
      simp only [h1, h2, ↓reduceIte]
      refine ⟨(hγ' a ha).1, (hγ' a ha).2, ?_⟩
      change log_residue_norm (z (.inl (u a))) ≤ g * J
      exact (log_residue_norm_le _).trans ((hP.size _).1.trans (mul_le_mul_of_nonneg_right (hP.size _).2 h_loc_16021.le)))
    (fun j _ hj => by
      simp only [hj, ↓reduceIte]
      exact h_le_4829)
  have first_period_eq : M * D ≠ 0 := mul_ne_zero hP.modulus.1 hP.det_den_ne_zero
  have h_le_5587 : log_residue_norm (M * D) ≤ k' * J := by
    rw [log_residue_norm_mul hP.modulus.1 hP.det_den_ne_zero]
    have h1 := hP.modulus.2
    have h2 := (log_residue_norm_le D).trans h_le_3096
    have h3 : ((hom_congruence_of_trace_nondegenerate 0 1 g * (g + 1) + g : ℕ) : ℝ) ≤ k' := by exact_mod_cast h_le_876
    push_cast at h3
    have h4 := mul_le_mul_of_nonneg_right h3 h_loc_16021.le
    have h5 : (hom_congruence_of_trace_nondegenerate 0 1 g : ℝ) * ((g + 1) * J) + g * J = ((hom_congruence_of_trace_nondegenerate 0 1 g : ℝ) * (g + 1) + g) * J := by ring
    linarith
  have h_le_3117 : number_field_bound h_le_4370 F ≤ ρW * J :=
    (((exists_bihomogeneous_coordinates F).2 h_le_4370).2.2 B (hWY.trans h_loc_13771)).trans (hP.local_log_height.trans (mul_le_mul_of_nonneg_right h_le_378 h_loc_16021.le))
  obtain ⟨p, hp, σ, hunit, hkp, h_loc_18204⟩ := h_loc_14243 F J modular_invariant_identity (fun i => specialize c (cleared_substitution_family den num ρ i))
    (fun j => if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)
    (fun j => if j % 3 = 1 then H * (H + 2) ^ (j / 3) else cc + 1) τ'
    (fun j => if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ' (j / 3) + (t * (n * g + g + 1) : ℕ) else cc)
    (M * D) h_le_3117 h_le_4076 h_loc_4896 h_le_3538 first_period_eq h_le_5587
  have := hp
  have h_loc_14607 : IsUnit (σ D) := isUnit_of_dvd_unit (map_dvd σ (dvd_mul_left D M)) hunit
  have h_loc_8730 : IsUnit (σ M) := isUnit_of_dvd_unit (map_dvd σ (dvd_mul_right M D)) hunit
  have hL := szp_100 p σ (lt_of_le_of_lt (by omega) hkp) h_loc_8730
  have h_loc_11326 : ∀ f, eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) f) = σ (eval_nested_mv_polynomial c (z ∘ Sum.inl) f) := fun f =>
    polynomial_property_holds γ α _ _ σ c (z ∘ Sum.inl) f
  have h_loc_4563 : (fun i => MvPolynomial.map σ (specialize c (cleared_substitution_family den num ρ i))) =
      graph_equations (specialize (σ ∘ c) den) (fun l => specialize (σ ∘ c) (num l)) (fun i => specialize (σ ∘ c) (ρ i)) :=
    funext fun i => by rw [adapted_family_specialize_comp, specialize_cleared_substitution]
  rw [h_loc_4563] at h_loc_18204
  have h_mem_816 : ∀ i, eval (fun l => σ (modular_invariant_identity l))
      (graph_equations (specialize (σ ∘ c) den) (fun l => specialize (σ ∘ c) (num l))
        (fun i => specialize (σ ∘ c) (ρ i)) i) = 0 := by
    apply graph_equations_eval
    · intro l
      change eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) den) * σ (z (.inr l)) =
        eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) (num l))
      rw [h_loc_11326, h_loc_11326, ← map_mul, hP.rel l]
    · intro i
      change eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) (ρ i)) = 0
      rw [h_loc_11326, h_loc_24495 i, map_zero]
    · change σ U = 1 + σ a0 * eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) den)
      rw [h_loc_11326, h_arg_1752, map_add, map_one, map_mul]
  have house_zero_2 := algebra g n g H len t cc hn h_loc_5186 k' h_ge_5 p α β κ (specialize (σ ∘ c) den)
    (fun l => specialize (σ ∘ c) (num l)) (fun i => specialize (σ ∘ c) (ρ i)) u τ' γ'
    ((bound γ α den g hden).1 _ _) (fun l => (bound γ α (num l) g (hnum l)).1 _ _)
    (fun i => (bound γ α (ρ i) g (hρ i)).1 _ _) h_le_6072 hL (fun l => σ (modular_invariant_identity l)) h_mem_816 h_loc_18204
  have hD : eval (fun l => σ (modular_invariant_identity (.inl (.inl l)))) (specialize (σ ∘ c) den) = σ D := h_loc_11326 den
  rw [hD] at house_zero_2
  exact witt_coeff_zero_ne_of_unit h_loc_14607 house_zero_2

end w_arith.FixedDegree_1
