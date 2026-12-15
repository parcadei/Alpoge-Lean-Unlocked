import P.NumberFieldCoordinateConditions_M92955
import P.CommuteOrBoundedCommonMultiple_M03498

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem differential_cover_transform {Ω K F : Type} [Field Ω] [Field K] [Field F] [Algebra Ω F] [Algebra F K] {l : List F}
    (h : four_term_relation Ω l) (m : ℕ) : ∃ z : List F, four_term_relation Ω z ∧ interpolant_of_list K z = (m : ℚ) • interpolant_of_list K l ∧ z.length = m * l.length := by
  induction m with
  | zero => exact ⟨[], by simp [four_term_relation], by simp [interpolant_nil], by simp⟩
  | succ m ih =>
    obtain ⟨z, h1, h2, h3⟩ := ih
    refine ⟨z ++ l, fun u hu => (List.mem_append.mp hu).elim (h1 u) (h u), ?_, by rw [List.length_append, h3]; ring⟩
    rw [interpolant_append, h2]; push_cast; module

theorem split_norm_sum_estimate {K σ : Type} [Field K] [Fintype σ] (f : is_metric_interpolant K →ₗ[ℚ] ℝ) (M : σ → is_metric_interpolant K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ α : σ →₀ ℕ, |f (mono M α)| ≤ c * (∑ i, α i : ℕ) := by
  refine ⟨∑ i, |f (M i)|, by positivity, fun α => ?_⟩
  rw [mono, map_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, Rat.smul_def, abs_mul, mul_comm, Rat.cast_natCast, Nat.abs_cast]
  gcongr
  exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem polynomial_equation_condition_holds : polynomial_equation_condition := by
  intro ⟨hC, hA⟩ h_arg_8010 h_loc_2838 h_le_8207 h_loc_16275 h_loc_8905 hTop h_loc_6388 L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc hσ X
  have := hx.closed
  obtain ⟨F, _, _, _, _, _, y, l, H, H', hy, scaled_det_eq_of_mem_span, hH, -, hd⟩ := h_le_8207 L Ω K t x ht hx B hB W σ o G e M hc o M hc X
  obtain ⟨S₀, hW⟩ := h_loc_16275 Ω F σ _ fun i => ⟨(hH i).2.1, (hd i).1⟩
  have n0 := (hW hσ.some).1
  obtain ⟨l₀, R, h_arg_6463, nR, projective_family_weight_2⟩ := h_loc_2838 L Ω K t x ht hx F y hy S₀ n0
  obtain ⟨C₁, hT⟩ := hTop L Ω K t x ht hx B hB F y hy W σ o G e M hc hσ _ H hH S₀ hW
  obtain ⟨D, hD⟩ : ∃ D, D = is_algebraic_of_mem_adjoin_1 K S₀ - interpolant_of_list K l₀ := ⟨_, rfl⟩
  obtain ⟨c, c0, hc'⟩ := split_norm_sum_estimate (B D) fun i => M i + X
  have d1 := flag_rank_pos hC hx hy
  refine ⟨2 * prime_matrix_condition_of_siegel_geometry Ω F + |B (exi_113 K t) D| + (2 * c + |B D D| + 2 * (|C₁| + l₀.length + l.length)),
    fun m I hI h1 h2 => ?_⟩
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := differential_cover_transform (K := K) scaled_det_eq_of_mem_span m
  have lie_adjoint_matrix : ∀ α : I, mono M α + ((m : ℚ) • X + D) = mono (fun i => M i + X) α + D := fun α => by
    rw [mono_add_const, (hI α α.2).1, add_assoc]
  have lie_derivation_defects : (m : ℚ) • X + D + interpolant_of_list K (l₀ ++ z) = is_algebraic_of_mem_adjoin_1 K S₀ + (m : ℚ) • (X + interpolant_of_list K l) := by
    rw [interpolant_append, determinant_product_equations_of_fintype, hD]; module
  obtain ⟨ν, U, shifted_commutator_sandwich_eq_zero, -, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := h_loc_6388 L Ω K t x ht hx B hB F y hy _ I _ _
    (h_loc_8905 L Ω K t x ht hx F W σ o G e M hc m I).1 (l₀ ++ z) ((m : ℚ) • X + D) _ trivial
    (fun u hu => (List.mem_append.mp hu).elim (h_arg_6463 u) (map_zeta_ratio_inv_action u)) (fun α => by
      rw [lie_adjoint_matrix]
      refine ⟨(matrix_abs_value.mono (fun i => ((absval_matrix_of_finite_lift (hH i).2.1).fg_adjoin_and_is_transcendence_basis (interpolant_matrix_bound l)).congr fun V hV => ?_) _).add
        (hD ▸ (absval_matrix_of_finite_lift n0).fg_adjoin_and_is_transcendence_basis (interpolant_matrix_bound l₀)), ?_⟩
      · rw [vanishing_bound_sub, (hH i).2.2 V hV, ← vanishing_bound_sub]; congr 1; abel
      · have a1 := h1 α α.2
        have a2 := neg_abs_le (B (exi_113 K t) D)
        have a3 : 0 ≤ 2 * c + |B D D| + 2 * (|C₁| + l₀.length + l.length) := by positivity
        have le_one_sub_inv_mul : (0 : ℝ) ≤ prime_matrix_condition_of_siegel_geometry Ω F := by positivity
        rw [dot_singleton_coordinate, map_add]
        nlinarith) (by rw [lie_derivation_defects]; exact hT m I hI)
  have sublattice_degree_inequalities : (1 : ℝ) ≤ I.card := by
    rcases I.eq_empty_or_nonempty with rfl | h
    · simp at h2
    · exact_mod_cast h.card_pos
  have scaled_product_le_scaled_sq : ∑ α ∈ I, B (mono (fun i => M i + X) α) (mono (fun i => M i + X) α) - (2 * c * m + |B D D|) * I.card ≤
      ∑ α : I, B (mono M α + ((m : ℚ) • X + D)) (mono M α + ((m : ℚ) • X + D)) := by
    have : (2 * c * m + |B D D|) * I.card = ∑ _α : I, (2 * c * m + |B D D|) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
    rw [this, ← Finset.sum_coe_sort I, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    have a1 := (abs_le.mp (hc' α)).1
    rw [(hI α α.2).1] at a1
    rw [lie_adjoint_matrix]
    generalize mono (fun i => M i + X) α = N at a1 ⊢
    simp only [map_add, LinearMap.add_apply, hB.symm N D]
    linarith [neg_abs_le (B D D)]
  obtain ⟨φ, h0, hφ⟩ := h_arg_8010 L Ω K t x ht hx _ _ ν U shifted_commutator_sandwich_eq_zero (by
    refine lt_of_lt_of_le ?_ ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    simp only [dot_singleton_coordinate]
    rw [← Finset.sum_div, ← Finset.mul_sum, List.length_append, unit_equation_ratio_height_le]
    push_cast
    generalize ∑ α : I, B (mono M α + ((m : ℚ) • X + D)) (mono M α + ((m : ℚ) • X + D)) = Q at scaled_product_le_scaled_sq ⊢
    have m0 : (0 : ℝ) ≤ m := by positivity
    have a0 : 0 ≤ (2 * prime_matrix_condition_of_siegel_geometry Ω F + |B (exi_113 K t) D|) * (m + 1) * I.card := by positivity
    have a1 : 0 ≤ (2 * c + |B D D| * m) * I.card := by positivity
    have a2 : 2 * (|C₁| + l₀.length + l.length) * (m + 1) * I.card < Q := by linarith
    have a3 : C₁ * (m + 1) * I.card ≤ |C₁| * (m + 1) * I.card := by gcongr; exact le_abs_self _
    have le_one_sub_inv_mul : ((l₀.length : ℝ) + l.length) * (m + 1) * 1 ≤ (l₀.length + l.length) * (m + 1) * I.card := by gcongr
    have iterate_two_pow_le_ack : 0 ≤ Q := le_trans (by positivity) a2.le
    have iterate_ack_le_higher_ack : (0 : ℝ) ≤ l₀.length * m + l.length := by positivity
    nlinarith [mul_le_mul_of_nonneg_right d1 iterate_two_pow_le_ack])
  obtain ⟨r, hr, tendsto_inv_pow_at_top_zero⟩ := id nR
  refine ⟨algebraMap F K r • map (algebraMap F K) φ, smul_ne_zero (by simpa using tendsto_inv_pow_at_top_zero)
    (fun h => h0 (map_injective _ (algebraMap F K).injective (by rw [h, map_zero]))), fun V hV => ?_⟩
  refine smul_mem_series_bound _ ?_ (hφ V hV).2
  rw [vanishing_bound_add, hD, vanishing_bound_sub, projective_family_weight_2 V hV, vanishing_bound_add, div_mul_cancel_left₀ (vanishing_bound_ne_zero _ V), mul_left_comm]
  exact mul_le_of_le_one_right' (mul_inv_le_one_of_le₀ (matrix_lift_vanishing_bound nR V hr) zero_le)

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
