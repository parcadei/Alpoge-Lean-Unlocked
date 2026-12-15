module
public import P.ExistsAlgebraicallyClosedLift_M16715
public import P.LambdaCoordinateBound_M58869
public import P.WeightedBasisChangeBound_M67234
public import P.RamificationBoundSumEqFourMul_M59774
import P.LogAbsDiscrNonneg_M08139

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {hT : FramePoleHypotheses} {s : WeightedBasisData} {d : ℕ} {Ω : Type}

private theorem WeightedLatticeBasis.weighted_basis_change_bound {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q Q' : ℝ} {f : Fin n → K}
    {lam : Fin n → ℝ} (h : WeightedLatticeBasis E Λ N Q f lam) (hQ : Q ≤ Q') (hN : ∀ v t, 0 ≤ N v t) :
    WeightedLatticeBasis E Λ N Q' f lam := by
  obtain ⟨N₀, hN₀, h_monic_37, hc⟩ := h.index
  exact
    { linearIndependent := h.linearIndependent
      span_eq := h.span_eq
      mem := h.mem
      index := ⟨N₀, hN₀, h_monic_37.trans hQ, hc⟩
      norm_le := h.norm_le
      coeff_le_valuation_sum := fun v c a => (h.coeff_le_valuation_sum v c a).trans (mul_le_mul_of_nonneg_right hQ (hN v _)) }

theorem LocalHeightFamily.unit_chart_weight_estimate (V : LocalHeightFamily hT s d Ω) (o : Ω) {B : ℝ} (hB : 0 ≤ B)
    (hQ : V.local_log_height * ((discr (V.X o).F).natAbs : ℝ) ^ V.local_log_height ≤ Real.exp B)
    (h : ∀ a, V.lam o ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩ ≤ Real.exp B)
    (h' : ∀ a, Real.exp (-B) ≤ V.lam o ⟨ValuationUnitChart.exists_bounded_power_expansion s.σ.g s.σ.two_le, a⟩) : (V.X o).period_subring_compatibility B := by
  set C := V.C o
  have hN : ∀ k v t, 0 ≤ (C.presentation_relation hT).norm s.unimodular_tuple_pair_height_weight k v t := fun _ _ _ => LocalFrameFamily.place_norm_nonneg _
  have h4 := (V.reduced o (ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le)).weighted_basis_change_bound hQ (hN _)
  have h_loc_9582 := (V.reduced o (ValuationUnitChart.exists_bounded_power_expansion s.σ.g s.σ.two_le)).weighted_basis_change_bound hQ (hN _)
  refine ⟨_, _, _, _, _, _, _, _, _, h4, h_loc_9582, fun l hl => ?_, fun t ht => ?_, fun v t _ => hN _ v t,
    fun v t ht => ?_, h, h'⟩
  · have hb := LocalPolynomialData.scaled_chart_eq_coordinate C (V.admissible o) hl hT 4
    refine ⟨fun t ht => hb ▸ LocalFrameFamily.discrete_iff_forall_chart.1 ht l, fun t ht => ?_⟩
    rw [← hb] at ht
    exact LocalFrameFamily.exists_denominator_outside_prime_1 h4.span_eq h4.mem ht
  · exact LocalFrameFamily.prod_mem_integer_coordinates ht (prod_mem_degree_mul fun i => LocalFrameFamily.mem_of_mem_discrete_subset (ht i))
  · calc _ ≤ ∏ i, (C.presentation_relation hT).norm s.unimodular_tuple_pair_height_weight 4 v (t i) := LocalFrameFamily.norm_prod_three_le t
      _ ≤ _ := le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => hN _ v _) (Real.one_le_exp hB)

theorem WeightedTranslationFamily.period_matrix_of_small_size (h_loc_22416 : padic_number_field_polynomial_condition) (hT : FramePoleHypotheses) (hs : s.SeparatedBasisData)
    (V : WeightedTranslationFamily s d Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o → (V.X o).period_subring_compatibility (δ * V.J o) := by
  obtain ⟨W, rfl⟩ := V.exists_local_height_family hT
  obtain ⟨ρ₁, h_le_7006, h₁⟩ := W.chart_scale_le_exp h_loc_22416 hs hδ
  obtain ⟨ρ₂, h_ne_zero_1154, h₂⟩ := W.lambda_coordinate_bound h_loc_22416 hs hδ
  set L : ℝ := (W.local_log_height : ℝ)
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have exh_100 : 0 ≤ Real.log (L + 1) := Real.log_nonneg (by linarith)
  set h_loc_20279 := δ / (L + Real.log (L + 1) + 1)
  have h_lt_13 : 0 < h_loc_20279 := div_pos hδ (by positivity)
  have h_le_5177 : h_loc_20279 * (L + Real.log (L + 1)) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨min ρ₁ (min ρ₂ h_loc_20279), lt_min h_le_7006 (lt_min h_ne_zero_1154 h_lt_13), fun o ho => ?_⟩
  have blo_104 := W.one_le_log_norm_discr_sum o
  have hs₁ := ho.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith))
  have hs₂ := ho.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by linarith))
  have hs₃ := ho.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by linarith))
  have hsize := (W.X o).one_le_prod_max_abs_1
  have hD : 1 + Real.log |(discr (W.X o).F : ℝ)| ≤ (W.X o).size := log_discr_le_prime_weight _
  have hpos : (0 : ℝ) < ((discr (W.X o).F).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero (W.X o).F)
  have h_le_6487 : Real.log ((discr (W.X o).F).natAbs : ℝ) ≤ h_loc_20279 * W.J o := by
    rw [Nat.cast_natAbs]
    push_cast
    linarith
  refine W.unit_chart_weight_estimate o (by positivity) ?_ (h₁ o hs₁) (h₂ o hs₂)
  calc L * ((discr (W.X o).F).natAbs : ℝ) ^ W.local_log_height
      ≤ Real.exp (Real.log (L + 1)) * Real.exp (L * Real.log ((discr (W.X o).F).natAbs : ℝ)) := by
        rw [Real.exp_log (by linarith), ← Real.log_rpow hpos, Real.exp_log (by positivity), Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = Real.exp (Real.log (L + 1) + L * Real.log ((discr (W.X o).F).natAbs : ℝ)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (δ * W.J o) := by
        apply Real.exp_le_exp.2
        have h1 : Real.log (L + 1) ≤ Real.log (L + 1) * (h_loc_20279 * W.J o) :=
          le_mul_of_one_le_right exh_100 (by linarith)
        have h2 : L * Real.log ((discr (W.X o).F).natAbs : ℝ) ≤ L * (h_loc_20279 * W.J o) :=
          mul_le_mul_of_nonneg_left h_le_6487 hL
        nlinarith

theorem number_ring_of_frame_poles (h_loc_22416 : padic_number_field_polynomial_condition) (hT : FramePoleHypotheses) : number_ring_condition := by
  intro g d hg δ hδ
  refine ⟨genus_dimension g, ?_⟩
  by_contra H
  have H' : ∀ n : ℕ, ∃ X : ApproximateRootTranslations g d, X.dedekind_uniform_bound (genus_dimension g) ∧ ∃ (J : ℝ) (e : Fin (dimension_degree_bound g d) → X.K),
      X.PrescribedLocalNorms J e ∧ X.size ≤ 1 / ((n : ℝ) + 1) * J ∧ ¬X.period_subring_compatibility (δ * J) := by
    intro n
    by_contra hn
    push Not at hn
    exact H ⟨1 / ((n : ℝ) + 1), by positivity, fun X hX J e he hs => hn X hX J e he hs⟩
  choose X hX J e he hs hnb using H'
  have hJ₀ : ∀ n, 0 ≤ J n := fun n =>
    (mul_nonneg_iff_of_pos_left (by positivity)).1 (zero_le_one.trans ((X n).one_le_prod_max_abs_1.trans (hs n)))
  have blo_104 : ∀ n, (X n).size ≤ J n := fun n =>
    (hs n).trans (mul_le_of_le_one_left (hJ₀ n) (div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
      (by positivity)))
  obtain ⟨ρ, hρ, hb⟩ := period_bound_of_separated_basis hg
    (fun _ _ hs' _ V => WeightedTranslationFamily.period_matrix_of_small_size h_loc_22416 hT hs' V hδ) X J e hX blo_104 he
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hρ
  exact hnb n (hb n ((hs n).trans (mul_le_mul_of_nonneg_right hn.le (hJ₀ n))))

end w_arith.scalar_extension_condition_1
