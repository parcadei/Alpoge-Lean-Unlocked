import P.UniformLocalApproximationCondition_M62012

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.ConstantFamily_1
open Ari_102 Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102

section h_arg_10429
variable {B : Type} [Fintype B]

theorem equivariant_domain_volume_le {τ : B → ℝ} {c c' N N' t : ℝ} (β : B) (ht : 0 ≤ t) (hN₀ : 0 ≤ N')
    (hc : c' ≤ c + τ β * t) (hN : N' ≤ N + t) :
    volume.real (EquivariantDomainMap τ c' N') ≤ volume.real (EquivariantDomainMap τ c N) + t * N' ^ (Fintype.card B - 1) := by
  classical
  let e : B → ℝ := Pi.single β (-t)
  let nonproportional_of_distinct_unit_residues : Set (B → ℝ) := (fun x => x + e) ⁻¹' EquivariantDomainMap τ c N
  let thin : Set (B → ℝ) := Set.Icc 0 (Function.update (fun _ => N') β t)
  have h_le_8549 : volume nonproportional_of_distinct_unit_residues = volume (EquivariantDomainMap τ c N) := measure_preimage_add_right _ _ _
  have h_loc_5707 : volume.real thin = t * N' ^ (Fintype.card B - 1) := by
    have hle : (0 : B → ℝ) ≤ Function.update (fun _ => N') β t := le_update_iff.mpr ⟨ht, fun _ _ => hN₀⟩
    rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
    simp [Finset.prod_update_of_mem (Finset.mem_univ β), Finset.card_sdiff]
  have hsub : EquivariantDomainMap τ c' N' ⊆ nonproportional_of_distinct_unit_residues ∪ thin := by
    intro x hx
    rcases le_total (x β) t with h | h
    · exact Or.inr ⟨hx.1, le_update_iff.mpr ⟨h, fun γ _ => (domain_coordinates_bounded τ c' N' x hx γ).2⟩⟩
    · refine Or.inl ⟨fun γ => ?_, ?_, ?_⟩
      · by_cases hγ : γ = β
        · subst hγ
          simpa [e] using h
        · simpa [e, hγ] using hx.1 γ
      · have h₁ : ∑ γ, (x + e) γ = ∑ γ, x γ - t := by
          simp [e, Finset.sum_add_distrib, sub_eq_add_neg]
        have := hx.2.1
        rw [h₁]
        linarith
      · have h₁ : ∑ γ, τ γ * (x + e) γ = ∑ γ, τ γ * x γ - τ β * t := by
          simp [e, mul_add, Finset.sum_add_distrib, sub_eq_add_neg, Pi.single_apply]
        have := hx.2.2
        rw [h₁]
        linarith
  have hfin : volume (nonproportional_of_distinct_unit_residues ∪ thin) ≠ ⊤ :=
    measure_union_ne_top (h_le_8549 ▸ volume_equivariant_domain_ne_top τ c N) isCompact_Icc.measure_ne_top
  calc volume.real (EquivariantDomainMap τ c' N') ≤ volume.real (nonproportional_of_distinct_unit_residues ∪ thin) := measureReal_mono hsub hfin
    _ ≤ volume.real nonproportional_of_distinct_unit_residues + volume.real thin := measureReal_union_le _ _
    _ = _ := by rw [h_loc_5707, measureReal_def, h_le_8549, measureReal_def]

theorem volume_strip_le [Nonempty B] {N s : ℝ} (hN : 0 < N) (hs : 0 ≤ s) (hsN : s ≤ N) :
    2 * s * (N + s) ^ (Fintype.card B - 1) ≤
      (2 * Fintype.card B) ^ Fintype.card B * (s / N) * volume.real (bounded_real_vectors B N) := by
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card B = b + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  have wed_100 := le_volume_bounded_vectors (B := B) hN
  have hb₀ : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc 2 * s * (N + s) ^ (Fintype.card B - 1) ≤ 2 * s * (2 * N) ^ (Fintype.card B - 1) := by
        gcongr
        linarith
    _ = s / N * (2 * N) ^ Fintype.card B := by
        rw [hb, Nat.add_sub_cancel, pow_succ]
        field_simp
    _ = (2 * Fintype.card B) ^ Fintype.card B * (s / N) * (N / Fintype.card B) ^ Fintype.card B := by
        rw [mul_right_comm, ← mul_pow, mul_comm (s / N)]
        congr 2
        field_simp
    _ ≤ _ := by gcongr

end h_arg_10429

theorem adic_bound_nonneg (b : ℕ) : 0 ≤ is_adic_complete_span_singleton b := by unfold is_adic_complete_span_singleton; positivity

theorem finite_measure_condition_holds_2 : finite_family_measure_condition_1 := by
  intro B _ N s hN hs hsN
  unfold is_adic_complete_span_singleton
  refine ⟨?_, ?_⟩
  · rw [add_mul, one_mul]
    rcases isEmpty_or_nonempty B with hB | hB
    · have h : bounded_real_vectors B (N + s) ⊆ bounded_real_vectors B N := fun x hx => ⟨hx.1, by simpa using hN, hx.2.2⟩
      exact (measureReal_mono h (volume_equivariant_domain_ne_top _ _ _)).trans (le_add_of_nonneg_right (by positivity))
    · have h := equivariant_domain_volume_le (τ := 0) (c := 0) (c' := 0) (N := N) (N' := N + s) (t := 2 * s) hB.some
        (by positivity) (by positivity) (by simp) (by linarith)
      exact h.trans (add_le_add le_rfl (volume_strip_le hN hs hsN))
  · rintro τ c - ⟨β, hβ⟩
    have : Nonempty B := ⟨β⟩
    have h := equivariant_domain_volume_le (τ := τ) (c := c) (c' := c + s) (N := N) (N' := N + s) (t := 2 * s) β
      (by positivity) (by positivity) (by nlinarith) (by linarith)
    exact h.trans (add_le_add le_rfl (volume_strip_le hN hs hsN))

theorem finite_set_integral_bound : finite_measure_monotonicity := by
  intro exists_eval_growth_lipschitz ι _ _ dep S
  have hC := adic_bound_nonneg (o097893 dep)
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) := Nat.cast_nonneg _
  refine ⟨volume_le_card (PolynomialCoefficientMeasures.one_le_relation_prime_pow S) (fun _ => le_rfl) 0 _, ?_⟩
  have hN := S.period_index_pos
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.discriminant_eq ▸ S.eight_le_delta
  have h_le_3292 : (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) / S.P.N ≤
      (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have h_le_245 : (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (h_le_3292.trans (PolynomialCoefficientMeasures.card_relation_terms_mul_epsilon_le S))
    linarith
  refine (weighted_volume_bound (PolynomialCoefficientMeasures.one_le_relation_prime_pow S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [PolynomialCoefficientMeasures.equivariant_map_of_integral_condition (by positivity)]
  refine mul_le_mul_of_nonneg_left
    ((exists_eval_growth_lipschitz (PolynomialElimination_2.RelationTerm dep) _ _ hN analytic_polynomial_condition_of_special_linear h_le_245).1.trans ?_) S.measure_parameter_pos.le
  unfold isa_101
  rw [mul_assoc]
  gcongr

theorem finite_set_probability_estimate : finite_measure_normalization := by
  intro exists_eval_growth_lipschitz ι _ _ dep S
  have hC := adic_bound_nonneg (o097893 dep)
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) := Nat.cast_nonneg _
  set b : ℝ := ((Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℕ) : ℝ) with h_arg_12842
  set s := 4 * b * S.P.Δ with hs
  have hN := S.period_index_pos
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.discriminant_eq]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [PolynomialCoefficientMeasures.card_relation_terms_mul_epsilon_le S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) (S.P.N - s)) ≤
      volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) :=
    domain_volume_monotone le_rfl (by linarith)
  refine ⟨volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) (S.P.N - s)),
    volume_le_card (PolynomialCoefficientMeasures.one_le_relation_prime_pow S) (fun _ => le_rfl) 0 _, measureReal_nonneg, hle, ?_⟩
  have h := (exists_eval_growth_lipschitz (PolynomialElimination_2.RelationTerm dep) _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : is_adic_complete_span_singleton (o097893 dep) * (s / (S.P.N - s)) * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) (S.P.N - s)) ≤
      is_adic_complete_span_singleton (o097893 dep) * (8 * b * S.P.ε) * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) := by gcongr
  have e : fueter_polya_constant (o097893 dep) = is_adic_complete_span_singleton (o097893 dep) * (8 * b) := rfl
  rw [e]
  linarith

theorem finite_set_measure_bound_3 : finite_measure_comparison_2 := by
  intro exists_eval_growth_lipschitz ι _ _ dep S τ c hτ
  have hC := adic_bound_nonneg (o097893 dep)
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.eight_le_delta]
  have hε := S.ok.ε_pos
  have linear_functional_bound_of_thresholds := (exists_eval_growth_lipschitz (PolynomialElimination_2.RelationTerm dep) S.P.N (4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ) S.period_index_pos
    (by positivity) (by linarith [PolynomialMeasure_5.relation_card_mul_delta_le S, S.period_index_pos])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ / S.P.N =
      4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε := by
    rw [S.ok.discriminant_eq, div_eq_iff S.period_index_pos.ne']
    ring
  rw [ratio] at linear_functional_bound_of_thresholds
  have ideal_height_bound_of_extension := mul_le_mul_of_nonneg_left linear_functional_bound_of_thresholds S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (PolynomialMeasure_5.relation_count_bound S)
    (show 0 ≤ is_adic_complete_span_singleton (o097893 dep) * (4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε) by positivity)
  have e : fueter_polya_bound (o097893 dep) = 8 * (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) * is_adic_complete_span_singleton (o097893 dep) := rfl
  rw [e]
  unfold PolynomialMeasure_5.is_analytic_over_of_involution_preserving
  linarith

theorem finite_set_measure_comparison : finite_measure_invariance := by
  intro linear_functional_bound_of_thresholds ι _ _ dep C₀ S t h τ c c' hτ hc
  have hC : 0 ≤ fueter_polya_bound (o097893 dep) := by
    unfold fueter_polya_bound; have := adic_bound_nonneg (o097893 dep); positivity
  have hε := S.ok.ε_pos
  have hl := S.analytic_parameter_pos
  have count := mul_le_mul_of_nonneg_right (weighted_volume_bound (w := fun β : PolynomialElimination_2.RelationTerm dep => (S.p : ℝ) ^ β.1.2)
    (fun β => PolynomialCoefficientMeasures.one_le_relation_prime_pow S _) hτ.1 c S.P.N) (CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one (S.one_le_valuation_of_integral_ratios t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (PolynomialMeasure_5.relative_error_bound h)).2 (measureReal_nonneg (μ := volume)
    (s := EquivariantDomainMap τ (c + Fintype.card (PolynomialElimination_2.RelationTerm dep)) (S.P.N + Fintype.card (PolynomialElimination_2.RelationTerm dep))))
  have wide : (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) * 1 ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.eight_le_delta]) (Nat.cast_nonneg _)
  have mab_100 := (PolynomialMeasure_5.linear_forms_mono S τ hc (N₁ := S.P.N + Fintype.card (PolynomialElimination_2.RelationTerm dep)) (by linarith)).trans
    (linear_functional_bound_of_thresholds dep S τ c' hτ)
  have small : fueter_polya_bound (o097893 dep) * S.P.ε * S.X.analytic_at_of_local_condition S.P ≤ fueter_polya_bound (o097893 dep) * 1 * S.X.analytic_at_of_local_condition S.P := by
    gcongr; exact PolynomialMeasure_5.epsilon_le_one S
  have bound : PolynomialMeasure_5.is_analytic_over_of_involution_preserving S τ (c + Fintype.card (PolynomialElimination_2.RelationTerm dep))
      (S.P.N + Fintype.card (PolynomialElimination_2.RelationTerm dep)) ≤ (2 + fueter_polya_bound (o097893 dep)) * S.X.analytic_at_of_local_condition S.P := by
    linarith [PolynomialMeasure_5.linear_forms_le_twice_bound S τ c']
  have ideal_height_bound_of_extension := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold fueter_polya_threshold
  unfold PolynomialMeasure_5.is_analytic_over_of_involution_preserving PolynomialMeasure_5.lie_102 LocalMatrixApproximation.polynomial_measure_constant_2 at *
  rw [val_eq_ratio_multiplier] at count
  linarith

end w_arith.E.ConstantFamily_1
