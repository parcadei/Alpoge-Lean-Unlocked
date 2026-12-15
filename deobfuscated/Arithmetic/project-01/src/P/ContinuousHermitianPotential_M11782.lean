import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.AnalyticMatrixMaps

open w_arith.Hyperbolic_1

variable {N n : ℕ}

theorem pairing_sum_le_neg_log (h_loc_12706 : PrimeFamilyEstimates) {y : Space_1 N} (hy : y ≠ 0) {V : Fin n → Space_1 N}
    (hV : 0 < sum_100 (Fin.cons y V : Fin (n + 1) → Space_1 N)) :
    (n : ℝ) - ∑ j, measurable_fiber_integral_sum y (V j) ≤
      -Real.log (sum_100 (Fin.cons y V : Fin (n + 1) → Space_1 N)) + (n + 1) * Real.log (exists_bounded_radical_certificate y) := by
  set S := ∑ j, measurable_fiber_integral_sum y (V j) with h_loc_17124
  set g := sum_100 (Fin.cons y V : Fin (n + 1) → Space_1 N) with hg
  have hG := (h_loc_12706 N n).2 y hy
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => ((hG.2 (V j)).2.1)
  have hle : g ≤ exists_bounded_radical_certificate y ^ (n + 1) * (S / n) ^ n := hG.1 V
  have height_bound_prod : 0 < exists_bounded_radical_certificate y ^ (n + 1) * (S / n) ^ n := lt_of_lt_of_le hV hle
  have ha : exists_bounded_radical_certificate y ^ (n + 1) ≠ 0 := fun h => by rw [h, zero_mul] at height_bound_prod; exact lt_irrefl _ height_bound_prod
  have hb : (S / n) ^ n ≠ 0 := fun h => by rw [h, mul_zero] at height_bound_prod; exact lt_irrefl _ height_bound_prod
  have exh_100 : Real.log g ≤ (n + 1) * Real.log (exists_bounded_radical_certificate y) + n * Real.log (S / n) := by
    have := Real.log_le_log hV hle
    rw [Real.log_mul ha hb, Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have hlo_102 : (n : ℝ) * Real.log (S / n) ≤ S - n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp [h_loc_17124]
    · have hn : (0 : ℝ) < n := by exact_mod_cast hpos
      have hSn : S / n ≠ 0 := fun h => hb (by rw [h]; exact zero_pow hpos.ne')
      have h_lt_1189 : 0 < S / n := lt_of_le_of_ne (div_nonneg hS0 hn.le) (Ne.symm hSn)
      have := Real.log_le_sub_one_of_pos h_lt_1189
      calc (n : ℝ) * Real.log (S / n) ≤ n * (S / n - 1) := mul_le_mul_of_nonneg_left this hn.le
        _ = S - n := by field_simp
  linarith

private lemma hermitian_potential_smul_2 {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) (V : Space_1 k) :
    exists_hermitian_quadratic_potential H (c • V) = ‖c‖ ^ 2 * exists_hermitian_quadratic_potential H V := by
  unfold exists_hermitian_quadratic_potential
  rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star c = (starRingEnd ℂ) c from rfl, RCLike.mul_conj]; push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

private lemma continuous_hermitian_potential {k : ℕ} :
    Continuous fun p : (Fin k → Fin k → ℂ) × Space_1 k => exists_hermitian_quadratic_potential (Matrix.of p.1) p.2 := by
  unfold exists_hermitian_quadratic_potential
  refine Complex.continuous_re.comp ?_
  refine Continuous.dotProduct (by fun_prop) ?_
  exact Continuous.matrix_mulVec (by exact continuous_fst) continuous_snd

theorem analytic_cone_matrix_estimate (formHeight_1 : DifferentialExactnessHypotheses) (C : ConeMatrixWitness N n) {δ : ℝ} {φ : Space_1 N → ℝ}
    (hφ : field_point_condition φ) {X : ℂ → Space_1 N} {b : ℂ → Fin n → Space_1 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.homogeneous_system_of_integral_extension)
    (hs : ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.gram_form_eq_quadratic_of_sum δ φ (X z) (b z j) ≤ n) :
    ∑ j, Real.circleAverage (fun z => C.gram_form_eq_quadratic_of_sum δ φ (X z) (z • b z j)) 0 1 ≤ n := by
  obtain ⟨H, h_loc_1738, hH⟩ := (formHeight_1 N n C δ φ hφ).1
  have h_loc_20819 : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hcont : ∀ j, ContinuousOn (fun z => C.gram_form_eq_quadratic_of_sum δ φ (X z) (z • b z j)) (sphere (0 : ℂ) 1) := by
    intro j
    have h_loc_8274 : ContinuousOn X (closedBall (0 : ℂ) 1) := fun z hz => (hX z hz).continuousAt.continuousWithinAt
    have hbc : ContinuousOn b (closedBall (0 : ℂ) 1) := fun z hz => (hb z hz).continuousAt.continuousWithinAt
    have h_cont_93 : ContinuousOn (fun z => H (X z)) (closedBall (0 : ℂ) 1) := h_loc_1738.comp h_loc_8274 fun z hz => hXC z hz
    have hV : ContinuousOn (fun z : ℂ => z • b z j) (closedBall (0 : ℂ) 1) :=
      continuousOn_id.smul (continuous_apply j |>.comp_continuousOn hbc)
    have hQ := (continuous_hermitian_potential (k := N)).comp_continuousOn (h_cont_93.prodMk hV)
    refine (hQ.mono h_loc_20819).congr fun z hz => ?_
    rw [(hH (X z) (hXC z (h_loc_20819 hz))).2]
    rfl
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      CircleIntegrable (fun z => C.gram_form_eq_quadratic_of_sum δ φ (X z) (z • b z j)) 0 1 :=
    fun j _ => (hcont j).circleIntegrable zero_le_one
  rw [← Real.circleAverage_fun_sum hint]
  refine Real.circleAverage_mono_on_of_le_circle ?_ fun z hz => ?_
  · exact (continuousOn_finsetSum _ fun j _ => hcont j).circleIntegrable zero_le_one
  · rw [abs_one] at hz
    have coordinate_height_bound_one : ‖z‖ = 1 := by simpa using hz
    have h_loc_21766 := hXC z (h_loc_20819 hz)
    calc ∑ j, C.gram_form_eq_quadratic_of_sum δ φ (X z) (z • b z j) = ∑ j, C.gram_form_eq_quadratic_of_sum δ φ (X z) (b z j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(hH (X z) h_loc_21766).2, (hH (X z) h_loc_21766).2, hermitian_potential_smul_2, coordinate_height_bound_one, one_pow, one_mul]
      _ ≤ n := hs z hz

end w_arith.Hyperbolic_1.AnalyticMatrixMaps
