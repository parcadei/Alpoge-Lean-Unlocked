module
public import P.ExistsPrimeMeasureThreshold_M92190
public import P.ResidueLevelShift_M82195
public import P.EventMeasureMonoOfImp_M48302
public import P.FrameMatrixMulApplyMono_M86775
public import P.ExistsMaximalIdealOfValuation_M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeCountingMeasure_1

open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasure_2
open ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasureIntegral

open Classical in
theorem holds_outside_small_exception_of_forall {ω : indexed_polynomial_family_parameter_condition} {ε : ℝ} (hε : 0 ≤ ε) {R : Nat.Primes → Prop} (h : ∀ P ∈ ω.S, R P) :
    ω.hol_101 ε R := by
  unfold indexed_polynomial_family_parameter_condition.hol_101
  rw [Finset.filter_false_of_mem (fun P hP => not_not.2 (h P hP)), Finset.sum_empty]
  exact hε

open Classical in
theorem exists_prime_measure_threshold (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (PrimeToLevelData : ℝ), 2 ≤ PrimeToLevelData → multiplicity_scale_condition e N 1 PrimeToLevelData → ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) → ∀ v : ℤ, (v = 0 ∨ v = 1) →
      sc.ω.hol_101 (sc.T ^ c₁)⁻¹ fun P => ∀ (h_le_1176 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), prime_power_residue_condition_1 sc.τ E (fun α => exists_uniform_adjoint_residual_bound fun o => combine_residue_families_1 (B' o) (Z o) α) →
          ∃ ev : (w.core P).W'.M.F, admissible_parameter ev ∧
            dist (w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v Z) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v B')))
              ((w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ
                (fun π => projective_residue_weight (w.sys P h_le_1176) sc.n (pri_103 sc.n fun _ => 1) 0 (E (e.up π)) (E (e.lo π))
                  (((v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ⊞₂ ev)) ≤
              √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + (sc.T ^ c₁)⁻¹ := by
  classical
  refine ⟨8 * c₁ + 64, ?_⟩
  intro c hc w sc g h_loc_2635 hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC PrimeToLevelData blo_104 weight_difference_bound Θ hΘ B' Z hU v wed_100
  apply holds_outside_small_exception_of_forall (inv_nonneg.2 (pow_nonneg (by linarith [sc.hundred_le_thirtieth_power]) _))
  intro P h_loc_14536 h_le_1176 _ E hE
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := h_loc_2635.2.2.2.1
  have h_mem_2083 : sc.T ^ c ≤ (g.β * sc.T) ^ c := by
    apply pow_le_pow_left₀ adj_101.le
    have : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ pol_110) hβ
    nlinarith
  have h_loc_23734 : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine le_trans hC.card_le ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_loc_715 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective (fun π => e.up π) (up_injective_1 e)
  have h_loc_19448 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P h_loc_14536).2
  have hloc : ∀ {Γ : Type} (f : Box Q × Box N → Γ), Loc (fun o => f (B' o, Z o)) := by
    intro Γ f
    obtain ⟨I, hI⟩ := hU.1
    exact ⟨I, fun x y hxy => congrArg f (hI hxy)⟩
  let Φ : Box Q × Box N ≃ Box Q × Box N :=
    (Equiv.prodComm _ _).trans ((Equiv.prodShear (Equiv.refl (Box N))
      (fun z => Equiv.addRight (fun α => (((z α).val : ℕ) : ZMod (Q α))))).trans (Equiv.prodComm _ _))
  have h_mem_481 : siegel_uniformization_1 (exi_114 (fun o => combine_residue_families_1 (B' o) (Z o)) Z) := hU.comp (uniform_fibers_of_equiv Φ)
  have matrix_field_condition : siegel_uniformization_1 (exi_114 (shift_box_coordinates e v fun o => combine_residue_families_1 (B' o) (Z o)) (shift_box_coordinates e v Z)) := by
    have h2 := h_mem_481.comp (uniform_fibers_of_equiv ((e.finite_polynomial_system_estimate (q := Q) v).prodCongr (e.finite_polynomial_system_estimate (q := N) v)))
    exact h2.comp (padic_condition_reindex_product e (Q := Q) (N := N))
  have h_le_5853 : siegel_uniformization_1 (exi_114 (shift_box_coordinates e v Z) (shift_box_coordinates e v B')) := by
    have h1 := hU.comp (uniform_fibers_of_equiv (Equiv.prodComm (Box Q) (Box N)))
    have h2 := h1.comp (uniform_fibers_of_equiv ((e.finite_polynomial_system_estimate (q := N) v).prodCongr (e.finite_polynomial_system_estimate (q := Q) v)))
    exact h2.comp (padic_condition_reindex_product e (Q := N) (N := Q))
  have h_ne_zero_1056 : 0 < g.β := lt_of_lt_of_le (pow_pos adj_101 c) hβ
  have h_lt_806 : (0 : ℝ) < (g.β * sc.T) ^ c := pow_pos (mul_pos h_ne_zero_1056 adj_101) c
  have h_loc_15435 : (Fintype.card Pl : ℝ) ≤ sc.T := h_loc_715.trans h_loc_23734
  have hme_102 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ pol_110
  have h_cont_120 : ((g.β * sc.T) ^ c)⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (by positivity) h_mem_2083
  have hLHS : w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v Z) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v B')) =
      witt_lift_matrix_condition (w.A.res P) (exi_114 (shift_box_coordinates e v Z) (shift_box_coordinates e v B')) := by
    rw [← (independent_sum_and_orthogonality (W := w.A.toNormalizedMeasureAction) h_le_5853.alg_100).1, residue_map_valuation_matrix (A := w.A) P h_le_5853.1]
  have h_loc_6187 : multiplicity_scale_condition e N (|v| * PrimeToLevelData) 1 := by
    intro π
    have h1 := weight_difference_bound π
    rcases wed_100 with rfl | rfl
    · simp
    · simpa using h1
  have h_loc_23033 : (100 : ℝ) ≤ sc.T ^ (c₁ + 2) := le_trans hT (le_self_pow₀ pol_110 (by omega))
  have h_le_4308 : ∀ α, (N α : ℝ) * (sc.T ^ (c₁ + 2)) ^ 8 ≤ Q α := by
    intro α
    have h_loc_9582 : (sc.T ^ (c₁ + 2)) ^ 8 ≤ sc.T ^ c := by
      rw [← pow_mul]; exact pow_le_pow_right₀ pol_110 (by omega)
    exact le_trans (mul_le_mul_of_nonneg_left h_loc_9582 (Nat.cast_nonneg _)) (hC.hundred_le_Q α)
  have d1 := ExtendedRiemannHypothesis_1.BlockNormalForm.ModularMass.residue_level_shift (w.A.res P) e v blo_104 h_loc_23033 h_loc_6187 h_le_4308 B' Z hU
  have h_loc_4980 : ∑ π : Pl, ((((P : ℕ) ^ sc.n : ℕ) : ℝ)) / (Q (e.up π) : ℝ) ≤
      Fintype.card Pl * ((g.β * sc.T) ^ c)⁻¹ := by
    calc ∑ π : Pl, ((((P : ℕ) ^ sc.n : ℕ) : ℝ)) / (Q (e.up π) : ℝ) ≤ ∑ h_arg_6281 : Pl, ((g.β * sc.T) ^ c)⁻¹ := by
          apply Finset.sum_le_sum
          intro π _
          have h_ne_zero_368 : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
          have hq := hC.measure_family (e.up π)
          have hpn : (((P : ℕ) : ℝ)) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_19448 _
          rw [div_le_iff₀ h_ne_zero_368, inv_mul_eq_div, le_div_iff₀ h_lt_806]
          push_cast
          nlinarith
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_loc_15700 : (Fintype.card Pl : ℝ) * ((g.β * sc.T) ^ c)⁻¹ ≤ 3 * sc.T * (sc.T ^ c)⁻¹ := by
    have h0 : (0 : ℝ) ≤ ((g.β * sc.T) ^ c)⁻¹ := by positivity
    have h1 : (0 : ℝ) ≤ (sc.T ^ c)⁻¹ := by positivity
    nlinarith
  obtain ⟨h_arg_11551, hfB⟩ := approximation_exponent_le_inv_pow hT hc (by positivity) h_loc_15700
  have h_ne_zero_368 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have lie_103 : ∀ α, (0 : ℝ) < N α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hcard : Real.log (Fintype.card ((∀ π, ZMod (Q (e.up π))) × (∀ π, ZMod (N (e.up π))))) ≤ sc.T ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rw [Real.log_mul (Finset.prod_ne_zero_iff.2 fun π _ => (h_ne_zero_368 _).ne')
      (Finset.prod_ne_zero_iff.2 fun π _ => (lie_103 _).ne'),
      Real.log_prod (fun π _ => (h_ne_zero_368 _).ne'), Real.log_prod (fun π _ => (lie_103 _).ne')]
    have hb : ∀ π : Pl, Real.log (Q (e.up π)) + Real.log (N (e.up π)) ≤ 2 * (sc.T / 100) := by
      intro π
      have h_loc_1709 : (N (e.up π) : ℝ) ≤ Q (e.up π) := by
        have := hC.hundred_le_Q (e.up π)
        nlinarith [lie_103 (e.up π)]
      have := Real.log_le_log (lie_103 _) h_loc_1709
      have := hC.pointwise_pos (e.up π)
      linarith
    have hs := Finset.sum_le_sum fun (π : Pl) (_ : π ∈ Finset.univ) => hb π
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    nlinarith
  obtain ⟨k, is_analytic_over, h_loc_16840, d2⟩ := ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueFamilyBounds.joint_residue_uniformization (w.A.res P) ((P : ℕ) ^ sc.n)
    (shift_box_coordinates e v fun o => combine_residue_families_1 (B' o) (Z o)) (shift_box_coordinates e v Z) matrix_field_condition h_loc_4980 h_arg_11551 hcard
  have h_loc_12039 : multiplicity_scale_condition e Q (|v| * (g.β * sc.T) ^ c) 1 := by
    intro π
    have h1 := hC.mul_weight_bound π
    have hH := hC.one_le_height_3
    have hx : (0 : ℝ) ≤ (g.β * sc.T) ^ c * Q (e.lo π) := mul_nonneg h_lt_806.le (h_ne_zero_368 _).le
    rcases wed_100 with rfl | rfl
    · simp
    · simp only [abs_one, Int.cast_one, one_mul, mul_one] at h1 ⊢
      nlinarith
  have weight_le : siegel_uniformization_1 (fun o => combine_residue_families_1 (B' o) (Z o)) := h_mem_481.exists_level_three_translate
  have hpr := residue_family_error_estimate_1 e (fun o => combine_residue_families_1 (B' o) (Z o)) weight_le v h_lt_806 h_loc_12039 E hE
  have h_loc_13545 : (Fintype.card Pl : ℝ) * (1 / (g.β * sc.T) ^ c + 2 * sc.τ) ≤ 3 * sc.T * (sc.T ^ c)⁻¹ := by
    have he := h_loc_2635.1.1
    have he0 := sc.ramification_index_pos
    have h_loc_6344 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one adj_101]
      have := sc.linear_count_le_log_cube
      have : 1 / sc.T ≤ 1 := by rw [div_le_one adj_101]; linarith
      linarith
    have h_loc_17262 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h_loc_6344 (by norm_num)
    have hτ1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le pol_110
    have hτ := sc.tau_eq_1
    have hinv : 1 / (g.β * sc.T) ^ c ≤ (sc.T ^ c)⁻¹ := by rw [one_div]; exact h_cont_120
    have hsum : 1 / (g.β * sc.T) ^ c + 2 * sc.τ ≤ 3 * (sc.T ^ c)⁻¹ := by linarith
    have hpos : 0 ≤ 1 / (g.β * sc.T) ^ c + 2 * sc.τ := by
      have := sc.tau_pos
      positivity
    calc (Fintype.card Pl : ℝ) * (1 / (g.β * sc.T) ^ c + 2 * sc.τ) ≤ sc.T * (3 * (sc.T ^ c)⁻¹) :=
          mul_le_mul h_loc_15435 hsum hpos adj_101.le
      _ = 3 * sc.T * (sc.T ^ c)⁻¹ := by ring
  obtain ⟨h_arg_12600, hfC⟩ := approximation_exponent_le_inv_pow hT hc (by have := sc.tau_pos; positivity) h_loc_13545
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast (Fact.out : (P : ℕ).Prime).pos
  have h_mem_1581 : Real.log (Fintype.card (Pl → ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T ^ 2 := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    have exh_100 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log hP0 h_loc_19448
    have hnl := sc.log_bound_eq
    have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have h_le_6114 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := le_trans (mul_le_mul_of_nonneg_left exh_100 form_nonneg_of_mem) hnl
    have h_loc_11775 : 0 ≤ Real.log ((P : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Fact.out : (P : ℕ).Prime).one_lt.le)
    have h_le_7625 : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) := mul_nonneg form_nonneg_of_mem h_loc_11775
    calc (Fintype.card Pl : ℝ) * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) ≤ sc.T * sc.T :=
          mul_le_mul h_loc_15435 h_le_6114 h_le_7625 adj_101.le
      _ = sc.T ^ 2 := by ring
  have h_loc_19964 : Loc (fun o π => (((shift_box_coordinates e v (fun o => combine_residue_families_1 (B' o) (Z o)) o π).val : ℕ) :
      ZMod ((P : ℕ) ^ sc.n))) :=
    hloc (fun p π => (((e.finite_polynomial_system_estimate v (combine_residue_families_1 p.1 p.2) (e.up π)).val : ℕ) : ZMod ((P : ℕ) ^ sc.n)))
  have h_loc_19681 : Loc (fun o π => E (e.up π) o + (v : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) o) :=
    hE.1.1.comp (fun IntegralMatrixHypotheses π => IntegralMatrixHypotheses (e.up π) + (v : ZMod ((P : ℕ) ^ sc.n)) * IntegralMatrixHypotheses (e.lo π))
  have d3 := com_125.dist_le_of_rare_disagreement_1 (w.A.res P) h_loc_19964 h_loc_19681 hpr h_arg_12600 h_mem_1581
  have intermediate_field_valuation_condition_holds_3 : ((((v : ZMod (P : ℕ))).val : ℕ) : ZMod ((P : ℕ) ^ sc.n)) = (v : ZMod ((P : ℕ) ^ sc.n)) := by
    haveI : Fact (1 < (P : ℕ)) := ⟨(Fact.out : (P : ℕ).Prime).one_lt⟩
    rcases wed_100 with rfl | rfl
    · simp
    · simp [ZMod.val_one]
  refine ⟨witt_lift_matrix_condition (w.core P).W' is_analytic_over, bou_100.parameter_condition_of_local (bounded_parameter_set_of_loc h_loc_16840) h_loc_16840, ?_⟩
  rw [hLHS, endpoint_residue_estimate_1 w P h_le_1176 sc.n e E hE.1 (v : ZMod (P : ℕ)) is_analytic_over h_loc_16840, intermediate_field_valuation_condition_holds_3]
  refine le_trans (dist_triangle _ (witt_lift_matrix_condition (w.A.res P)
    (exi_114 (shift_box_coordinates e v fun o => combine_residue_families_1 (B' o) (Z o)) (shift_box_coordinates e v Z))) _) ?_
  refine le_trans (add_le_add d1 (le_trans (dist_triangle _ _ _) (add_le_add d2
    (dist_pair_right_le (w.A.res P) _ _ _ d3)))) ?_
  have hA : √(Fintype.card σ : ℝ) * (4 * √(10 * Real.log PrimeToLevelData / PrimeToLevelData)) ≤
      √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) := by
    refine mul_four_le_mul_of_zero_or_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_
    rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α⟩⟩
    · left; simp [Fintype.card_eq_zero]
    · right
      exact four_le_theta_of_log_bound hT (by omega) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (N α)))
        (hC.hundred_le_Q α) (hΘ α)
  have h_loc_10516 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ pol_110 (by norm_num)
  have hsq : √(Fintype.card σ : ℝ) ≤ sc.T :=
    (Real.sqrt_le_sqrt (h_loc_23734.trans h_loc_10516)).trans_eq (Real.sqrt_sq adj_101.le)
  exact local_model_size_bound hT (Real.sqrt_nonneg _) hsq hA hfB hfC

end ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeCountingMeasure_1
