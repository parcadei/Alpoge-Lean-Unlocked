import P.FiniteBasisValuationBound_M18579
import P.DifferentialCoverTransform_M09568
import P.CommuteOrBoundedCommonMultiple_M03498

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem core_hypothesis_holds_5 : admissibility_hypothesis := by
  intro ⟨hC, hA⟩ h_loc_2838 h_loc_10133 h_loc_10724 h_le_8207 h_loc_16275 h_loc_8905 hTop h_loc_22617 hUp L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M
    hc hσ o' M' hc'
  have := hx.closed
  obtain ⟨F, _, _, _, _, _, y, l, H, H', hy, -, hH, h_le_7456, hd⟩ := h_le_8207 L Ω K t x ht hx B hB W σ o G e M hc o' M' hc' 0
  generalize 0 + interpolant_of_list K l = E at hH h_le_7456
  obtain ⟨E', l', hL⟩ := h_loc_10724 L Ω K t x ht hx B hB F y hy
  choose q R bracket_quadratic_form_le nR projective_family_weight_2 using fun i => h_loc_2838 L Ω K t x ht hx F y hy _ (h_le_7456 i).2.1
  have my := singleton_relation_of_trivial_reduction hx hy
  obtain ⟨S₀, hW⟩ := h_loc_16275 Ω F (σ ⊕ σ ⊕ σ) (Sum.elim (fun i => (H i).image (· i))
      (Sum.elim (fun i => (H' i).image (· i)) fun i => {1, y} * R i)) (by
    rintro (i | i | i)
    · exact ⟨(hH i).2.1, (hd i).1⟩
    · exact ⟨(h_le_7456 i).2.1, (hd i).2⟩
    · have n := (pair_one_admissible y).mul (nR i)
      have := (hL.add _ _ (is_algebraic_of_mem_adjoin_1 K ({1, y} * R i)) (absval_matrix_of_finite_lift (pair_one_admissible y)) (absval_matrix_of_finite_lift (nR i)) fun V _ => by
        rw [vanishing_bound_add, ← vanishing_bound_mul (pair_one_admissible y) (nR i)]).1
      rw [(hL.cl _ n).1, (hL.cl _ (nR i)).1, (hL.cl _ (pair_one_admissible y)).1] at this
      refine ⟨n, ?_⟩
      change 0 < (exists_monic_division_degree_bound Ω ({1, y} * R i)).finrank_adjoin_le_card_of_galois_labels
      have h1 := ((h_loc_10133 Ω F).1 _ (nR i)).2.1
      have h2 := ((h_loc_10133 Ω F).2.2 y my).2
      rw [this, CartierDivisor.support_partial_degree_add]
      omega)
  have tez_100 : ∀ i, AdmissibleScale Ω S₀ ((H i).image (· i)) := fun i => hW (.inl i)
  have twm_100 : ∀ i, AdmissibleScale Ω S₀ ((H' i).image (· i)) := fun i => hW (.inr (.inl i))
  obtain ⟨C₁, hT⟩ := hTop L Ω K t x ht hx B hB F y hy W σ o G e M hc hσ _ H hH S₀ tez_100
  obtain ⟨_, hT'⟩ := hTop L Ω K t x ht hx B hB F y hy W σ o' G e M' hc' hσ _ H' h_le_7456 S₀ twm_100
  obtain ⟨C₂, hU⟩ := hUp L Ω K t x ht hx B hB F y hy σ S₀ _ (fun i => {1, y} * R i) fun i =>
    ⟨twm_100 i, hW (.inr (.inr i)), y :: q i, fun u hu => (List.mem_cons.mp hu).elim (fun h => my u (by simp [h])) (bracket_quadratic_form_le i u),
      fun V hV => by rw [interpolant_cons, vanishing_bound_add, projective_family_weight_2 i V hV, vanishing_bound_add, vanishing_bound_add, vanishing_bound_mul (pair_one_admissible y) (nR i), mul_left_comm]⟩
  refine ⟨E, is_algebraic_of_mem_adjoin_1 K S₀, 2 * |C₁ + C₂|, fun m I hI => ?_⟩
  have low : ∀ o : valuation_index_type σ, valuation_coefficient_bound o m I := fun o α h => ⟨(hI α).mp h, fun β hβ _ => (hI β).mpr hβ⟩
  obtain ⟨ν, U, a1, a2, a3⟩ := hT m I (low o)
  obtain ⟨ν', U', evr_100, blm_100, -⟩ := hT' m I (low o')
  obtain ⟨_, p, hp⟩ := (h_loc_8905 L Ω K t x ht hx F W σ o G e M hc m I).1.eventually_filtration_succ_eq
  obtain ⟨_, _, -, -, -, k⟩ := h_loc_22617 L Ω K t x ht hx B hB F y hy _ I _ p _ ν' U' (hp _) evr_100
  have le := (k fun α => (algebraic_coordinate_data_norm h_loc_10133 hL tez_100 hσ.some α.1).sta_101 hB (finite_basis_valuation_bound hH S₀ ((hI α).mp α.2))).1
  clear k hp p
  obtain ⟨_, p, hp⟩ := (h_loc_8905 L Ω K t x ht hx F W σ o' G e M' hc' m I).1.eventually_filtration_succ_eq
  obtain ⟨ν₁, U₁, -, e2, shifted_commutator_sandwich_eq_zero, k⟩ := h_loc_22617 L Ω K t x ht hx B hB F y hy _ I _ p _ ν U (hp _) a1
  have s' := fun α : I => finite_basis_valuation_bound h_le_7456 S₀ ((hI α).mp α.2)
  obtain ⟨le', full⟩ := k fun α => (algebraic_coordinate_data_norm h_loc_10133 hL twm_100 hσ.some α.1).sta_101 hB (s' α)
  have mul_106 : weighted_subspace_height ν U ≤ ∑ α : I, (dot_singleton_coordinate Ω y B (mono M' α + (is_algebraic_of_mem_adjoin_1 K S₀ + (m : ℚ) • E))
      (mono M' α + (is_algebraic_of_mem_adjoin_1 K S₀ + (m : ℚ) • E)) / 2 + C₂ * (m + 1)) := by
    rw [e2]
    refine Finset.sum_le_sum fun α _ => ?_
    have := hU α.1 _ _ ((shifted_commutator_sandwich_eq_zero α).1.sta_101 (s' α)) ((full (by linarith) α).trans ((s' α).polynomial_expression_bound_map_of_monomials.commute_or_bounded_common_multiple hB))
    rw [(s' α).polynomial_expression_bound_map_of_monomials.dot_singleton_coordinate hB (s' α).polynomial_expression_bound_map_of_monomials, ← (hI α).mp α.2]
    push_cast
    exact this
  have lie_adjoint_matrix : ∀ (M : σ → is_metric_interpolant K), ∑ α ∈ I, B (mono (fun i => M i + E) α + is_algebraic_of_mem_adjoin_1 K S₀) (mono (fun i => M i + E) α + is_algebraic_of_mem_adjoin_1 K S₀) =
      ∑ α : I, B (mono M α + (is_algebraic_of_mem_adjoin_1 K S₀ + (m : ℚ) • E)) (mono M α + (is_algebraic_of_mem_adjoin_1 K S₀ + (m : ℚ) • E)) := fun M => by
    rw [← Finset.sum_coe_sort I]
    exact Finset.sum_congr rfl fun α _ => by rw [mono_add_const, (hI α).mp α.2, add_assoc, add_comm (is_algebraic_of_mem_adjoin_1 K S₀)]
  rw [lie_adjoint_matrix, lie_adjoint_matrix]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at mul_106
  simp only [dot_singleton_coordinate] at a3 mul_106
  rw [← Finset.sum_div, ← Finset.mul_sum] at a3 mul_106
  have d1 := flag_rank_pos hC hx hy
  have le_one_sub_inv_mul : (C₁ + C₂) * (m + 1) * I.card ≤ |C₁ + C₂| * (m + 1) * I.card := by gcongr; exact le_abs_self _
  have iterate_two_pow_le_ack : 0 ≤ |C₁ + C₂| * (m + 1) * I.card := by positivity
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le d1)
  nlinarith [mul_le_mul_of_nonneg_right d1 iterate_two_pow_le_ack]

theorem pairing_monomial_self_eq_sum {K σ : Type} [Field K] [Fintype σ] (B : is_metric_interpolant K →ₗ[ℚ] is_metric_interpolant K →ₗ[ℚ] ℝ) (M : σ → is_metric_interpolant K) (α : σ →₀ ℕ) :
    B (mono M α) (mono M α) = ∑ i, ∑ j, α i * α j * B (M i) (M j) := by
  rw [mono, LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [Nat.cast_smul_eq_nsmul]; ring

theorem valuation_extension_condition_137 : valued_intermediate_field_bound_1 := by
  intro h_loc_11122 h_loc_23357 hComp L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc o' M' hc'
  have := hx.closed
  rcases isEmpty_or_nonempty σ with _ | hσ
  · simp
  obtain ⟨E, D, C, h⟩ := hComp L Ω K t x ht hx B hB W σ o G e M hc hσ o' M' hc'
  have s := (h_loc_11122 L Ω K t x ht hx W σ o G e M hc o' M' hc').polynomial_expression_bound_map_of_monomials
  obtain ⟨c, c0, hb⟩ := split_norm_sum_estimate (B D) fun i => M i + E
  obtain ⟨c', h_loc_2249, hb'⟩ := split_norm_sum_estimate (B D) fun i => M' i + E
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Fintype.card σ := ⟨_, rfl⟩
  have h_loc_7310 : 1 ≤ ρ := by rw [hρ]; exact_mod_cast Fintype.card_pos
  have e1 : ∑ i, ∑ j, B (M i + E) (M j + E) = ∑ i, ∑ j, B (M' i + E) (M' j + E) := by
    have := s.add (ParameterIdentities.rfl (D := ∑ _i : σ, E))
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at this
    have := this.both hB this
    rw [LinearMap.map_sum₂, LinearMap.map_sum₂] at this
    simpa only [map_sum] using this
  have e2 : ∀ M : σ → is_metric_interpolant K, ∑ i, B (M i + E) (M i + E) = ∑ i, B (M i) (M i) + 2 * B E (∑ i, M i) + ∑ _i : σ, B E E :=
    fun M => by
      rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [map_add, LinearMap.add_apply, hB.symm (M i) E]; ring
  by_contra hn
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ∑ i, B (M i) (M i) - ∑ i, B (M' i) (M' i) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (ρ * (ρ + 1) * (|C| + 2 * c + 2 * c') / δ)
  rw [div_lt_iff₀ δ0] at hm
  obtain ⟨I, hI⟩ : ∃ I : Finset (σ →₀ ℕ), ∀ α, α ∈ I ↔ ∑ i, α i = m :=
    ⟨Finset.finsuppAntidiag Finset.univ m, fun α => by simp⟩
  have field_absolute_value : (0 : ℝ) < I.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨Finsupp.single hσ.some m, (hI _).mpr (by simp [Finsupp.single_apply])⟩
  have k : ∑ α ∈ I, B (mono (fun i => M i + E) α) (mono (fun i => M i + E) α) ≤
      ∑ α ∈ I, B (mono (fun i => M' i + E) α) (mono (fun i => M' i + E) α) + (|C| + 2 * c + 2 * c') * (m + 1) * I.card := by
    have h1 := h m I hI
    simp only [map_add, LinearMap.add_apply, hB.symm _ D, Finset.sum_add_distrib] at h1
    have a1 := Finset.card_nsmul_le_sum I (fun α => B D (mono (fun i => M i + E) α)) (-(c * m)) fun α hα => by
      rw [← (hI α).mp hα]; exact (abs_le.mp (hb α)).1
    have a2 := Finset.sum_le_card_nsmul I (fun α => B D (mono (fun i => M' i + E) α)) (c' * m) fun α hα => by
      rw [← (hI α).mp hα]; exact (abs_le.mp (hb' α)).2
    have a3 : C * (m + 1) * I.card ≤ |C| * (m + 1) * I.card := by gcongr; exact le_abs_self _
    rw [nsmul_eq_mul] at a1 a2
    nlinarith [mul_nonneg c0 field_absolute_value.le, mul_nonneg h_loc_2249 field_absolute_value.le]
  simp only [pairing_monomial_self_eq_sum] at k
  have k' := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ ρ * (ρ + 1))
  rw [mul_add (ρ * (ρ + 1)), h_loc_23357 σ m I hI _ ρ hρ, h_loc_23357 σ m I hI _ ρ hρ, e1, e2, e2, s.right hB] at k'
  have m0 : (0 : ℝ) ≤ m := by positivity
  have mul_106 : I.card * (m * (m + ρ) * δ) ≤ I.card * (ρ * (ρ + 1) * (|C| + 2 * c + 2 * c') * (m + 1)) := by
    rw [hδ]; linarith
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := le_of_mul_le_mul_left mul_106 field_absolute_value
  nlinarith [mul_lt_mul_of_pos_right hm (by positivity : (0 : ℝ) < m + 1), mul_nonneg (mul_nonneg m0 δ0.le) (sub_nonneg.mpr h_loc_7310)]

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
