module

public import P.RationalBoxApproximation_M51188
public import P.CombineResidueCoordinatesSpec_M58629
public import P.PrimeUltrascaleBounds_M93821
public import P.LocalExponentSumSubCorrection_M52190
public import P.LargeScaleUniformEstimate_M53687
public import P.FrameMatrixCongr_M62203

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FiniteFiltrationBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem exists_galois_weight_threshold (hS : galois_field_measure_condition) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_arg_11590] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      BlockNormalForm.PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (ζ : ∀ α, ResidueCellEstimate w sc (N α) (st α)), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
    ∀ {v : ℤ} {Hn J₀ ϖ : ℝ}, 0 ≤ v → (v : ℝ) ≤ Hn → Hn ≤ H → 4 ≤ J₀ →
      (∀ π, Hn * J₀ * N (e.lo π) ≤ N (e.up π)) → ϖ ^ 2 = 10 * Real.log J₀ / J₀ → 0 ≤ ϖ →
      SquareCornerBounds (e.int_100 v (Inv_100.wei_100 fun α => (ζ α).toInv_100)) (BlockNormalForm.box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) v N)
        (9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T) := by
  obtain ⟨c₀, hc₀⟩ := BlockNormalForm.exists_uniform_family_bound hS
  refine ⟨c₀, ?_⟩
  intro c hc w sc g hR hG σ Pl h_arg_11590 _ _ _ _ _ e st m l L q₀ N Q _ _ H h_loc_4613 J ζ _ v Hn J₀ ϖ wed_100 h_mem_40 h_le_6175 hJ₀ weight_difference_bound hϖ h_ne_zero_1094
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have habs : ((|v| : ℤ) : ℝ) = (v : ℝ) := by rw [abs_of_nonneg wed_100]
  have h_loc_1740 := hc₀ c hc w sc g hR hG e st m l L q₀ N Q H h_loc_4613 J v
    (by simp only [Int.cast_abs] at habs ⊢; rw [habs]; linarith) ζ J₀ (by linarith) (by
      intro π
      have h1 := weight_difference_bound π
      have hN : (0 : ℝ) ≤ (N (e.lo π) : ℝ) := Nat.cast_nonneg _
      simp only [Int.cast_abs] at habs ⊢
      rw [habs, mul_one]
      have : (v : ℝ) * J₀ * N (e.lo π) ≤ Hn * J₀ * N (e.lo π) := by
        apply mul_le_mul_of_nonneg_right _ hN
        exact mul_le_mul_of_nonneg_right h_mem_40 (by linarith)
      linarith)
  have h_irred : √(10 * Real.log J₀ / J₀) = ϖ := by
    rw [← hϖ, Real.sqrt_sq h_ne_zero_1094]
  rw [h_irred] at h_loc_1740
  have hcard : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    rw [← h]
    push_cast
    linarith [(Nat.cast_nonneg (Fintype.card h_arg_11590) : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _)]
  intro X hX
  have hw := h_loc_1740 X hX
  have h_mem_1210 : Ari_102.PrimeLocalAnalysis.H (fun o => e.box_place_label v (X o)) ≤ Fintype.card Pl * (10 * Real.log J₀ / J₀) :=
    endpoint_order_condition.box_entropy_le e wed_100 h_mem_40 (by linarith) X hX weight_difference_bound
  have hloc : Loc (fun o => e.box_place_label v (X o)) := hX.1.comp fun x => e.box_place_label v x
  have h_loc_6445 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => e.box_place_label v (X o)) ^ 2 ≤ (ϖ * √(Fintype.card σ)) ^ 2 := by
    rw [local_value_sq_eq hloc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hϖ, mul_comm]
    exact h_mem_1210.trans (mul_le_mul_of_nonneg_right hcard (by rw [← hϖ]; positivity))
  have h_le_8256 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => e.box_place_label v (X o)) ≤ ϖ * √(Fintype.card σ) :=
    (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (by positivity) two_ne_zero).1 h_loc_6445
  have outside_exceptional_primes : dist ((e.int_100 v (Inv_100.wei_100 fun α => (ζ α).toInv_100)).Y X)
      ((BlockNormalForm.siegel_family_product e (fun α => (ζ α).toInv_100) v).Y X) ≤ ϖ * √(Fintype.card σ) := by
    change dist ((BlockNormalForm.siegel_family_product e (fun α => (ζ α).toInv_100) v).Y X ⊞₂
      (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => e.box_place_label v (X o)) _ ≤ _
    rw [dist_comm, Ari_102.MetricCone.dist_add_right_1, Ari_102.MetricCone.gauss_valuation_smul, NNReal.coe_one, one_mul]
    exact h_le_8256
  have hs : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have h_loc_21124 : 10 / sc.T ≤ 20 / sc.T := by
    apply div_le_div_of_nonneg_right (by norm_num) (by linarith)
  calc dist ((e.int_100 v (Inv_100.wei_100 fun α => (ζ α).toInv_100)).Y X)
        ((BlockNormalForm.box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) v N).Y X)
      ≤ dist ((e.int_100 v (Inv_100.wei_100 fun α => (ζ α).toInv_100)).Y X)
          ((BlockNormalForm.siegel_family_product e (fun α => (ζ α).toInv_100) v).Y X) +
        dist ((BlockNormalForm.siegel_family_product e (fun α => (ζ α).toInv_100) v).Y X)
          ((BlockNormalForm.box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) v N).Y X) := dist_triangle _ _ _
    _ ≤ ϖ * √(Fintype.card σ) + √(Fintype.card σ) * (5 * ϖ + 10 / sc.T) := by
        rw [dist_comm ((BlockNormalForm.siegel_family_product e _ v).Y X)]
        exact add_le_add outside_exceptional_primes hw
    _ ≤ 9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T := by
        have h1 : √(Fintype.card σ : ℝ) * (10 / sc.T) ≤ √(Fintype.card σ : ℝ) * (20 / sc.T) :=
          mul_le_mul_of_nonneg_left h_loc_21124 hs
        have h2 : 0 ≤ ϖ * √(Fintype.card σ : ℝ) := mul_nonneg h_ne_zero_1094 hs
        have e1 : 20 * Real.sqrt (Fintype.card σ) / sc.T = √(Fintype.card σ : ℝ) * (20 / sc.T) := by ring
        rw [e1]
        nlinarith

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FiniteFiltrationBounds
