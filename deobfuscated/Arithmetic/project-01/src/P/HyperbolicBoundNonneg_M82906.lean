import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w_arith.Hyperbolic_1.ComplexDerivativeIntegral

variable {N : ℕ}

private lemma hyperbolic_bound_nonneg (v : Space_1 N) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun i _ => by positivity

private lemma radical_bound_pos_of_unit {v : Space_1 N} (wed_100 : v ≠ 0) : 0 < exists_bounded_radical_certificate v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 wed_100
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

private lemma has_deriv_at_sum_norm_sq {X : ℂ → Space_1 N} {z : ℂ} {t : ℝ} (hX : DifferentiableAt ℂ X (↑t * z)) :
    HasDerivAt (fun s : ℝ => exists_bounded_radical_certificate (X (↑s * z)))
      (∑ i, 2 * inner ℝ (X (↑t * z) i) ((z • deriv X (↑t * z)) i)) t := by
  have h1 : HasDerivAt (X ∘ fun w : ℂ => w * z) (z • deriv X (↑t * z)) (↑t) :=
    hX.hasDerivAt.scomp (↑t) (hasDerivAt_mul_const z)
  have h2 : HasDerivAt (fun s : ℝ => X (↑s * z)) (z • deriv X (↑t * z)) t := by
    have h3 := h1.scomp t (Complex.ofRealCLM.hasDerivAt (x := t))
    simpa [Function.comp_def] using h3
  unfold exists_bounded_radical_certificate
  exact HasDerivAt.fun_sum fun i _ => ((hasDerivAt_pi.1 h2) i).norm_sq

private lemma abs_sum_inner_le (a b : Space_1 N) (c : ℝ) (hc : 0 < c) (hb : ∑ i, ‖b i‖ ^ 2 ≤ c ^ 2 * exists_bounded_radical_certificate a) :
    |∑ i, 2 * inner ℝ (a i) (b i)| ≤ 2 * c * exists_bounded_radical_certificate a := by
  have key : ∀ i, |2 * inner ℝ (a i) (b i)| ≤ c * ‖a i‖ ^ 2 + ‖b i‖ ^ 2 / c := by
    intro i
    have h1 : |inner ℝ (a i) (b i)| ≤ ‖a i‖ * ‖b i‖ := abs_real_inner_le_norm _ _
    have h2 : c * ‖a i‖ ^ 2 + ‖b i‖ ^ 2 / c - 2 * (‖a i‖ * ‖b i‖) = (c * ‖a i‖ - ‖b i‖) ^ 2 / c := by
      field_simp
      ring
    have h3 : 0 ≤ (c * ‖a i‖ - ‖b i‖) ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
    rw [abs_mul, abs_two]
    linarith
  calc |∑ i, 2 * inner ℝ (a i) (b i)| ≤ ∑ i, |2 * inner ℝ (a i) (b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (c * ‖a i‖ ^ 2 + ‖b i‖ ^ 2 / c) := Finset.sum_le_sum fun i _ => key i
    _ = c * exists_bounded_radical_certificate a + (∑ i, ‖b i‖ ^ 2) / c := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      rfl
    _ ≤ c * exists_bounded_radical_certificate a + c ^ 2 * exists_bounded_radical_certificate a / c := by gcongr
    _ = 2 * c * exists_bounded_radical_certificate a := by
      field_simp
      ring

theorem lattice_weight_sum_of_deriv_bound (hE : analytic_differential_condition_4) (L r : ℝ) (hr : r < 1) :
    ∃ κ : ℝ, ∀ X : ℂ → Space_1 N, DifferentiableOn ℂ X (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, X z ≠ 0) →
      IntegrableOn (fun z => exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z)) (ball 0 1) → lattice_weight_sum X ≤ L →
        ∀ z ∈ closedBall (0 : ℂ) r, Real.exp (-κ) * exists_bounded_radical_certificate (X 0) ≤ exists_bounded_radical_certificate (X z) ∧ exists_bounded_radical_certificate (X z) ≤ Real.exp κ * exists_bounded_radical_certificate (X 0) := by
  obtain ⟨b, hb⟩ := hE N L
  have h_lt_51 : max r 0 < 1 := max_lt hr one_pos
  have hs0 : 0 < 1 - max r 0 := by linarith
  have h_ne_zero_368 : 0 ≤ |b| * |L| / (1 - max r 0) ^ 2 := by positivity
  have hc0 : 0 < Real.sqrt (|b| * |L| / (1 - max r 0) ^ 2 + 1) := Real.sqrt_pos.2 (by linarith)
  have h_loc_19875 : Real.sqrt (|b| * |L| / (1 - max r 0) ^ 2 + 1) ^ 2 = |b| * |L| / (1 - max r 0) ^ 2 + 1 :=
    Real.sq_sqrt (by linarith)
  refine ⟨2 * Real.sqrt (|b| * |L| / (1 - max r 0) ^ 2 + 1), fun X hX h_loc_24386 hint h_loc_24591 z hz => ?_⟩
  have hz' : ‖z‖ ≤ max r 0 := (mem_closedBall_zero_iff.1 hz).trans (le_max_left _ _)
  have h_loc_23040 : ∀ a : ℂ, ‖a‖ ≤ max r 0 →
      exists_bounded_radical_certificate (deriv X a) ≤ |b| * |L| / (1 - max r 0) ^ 2 * exists_bounded_radical_certificate (X a) := by
    intro a ha
    have hsub : ball a (1 - max r 0) ⊆ ball (0 : ℂ) 1 := by
      intro w hw
      rw [mem_ball, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      calc ‖w‖ = ‖(w - a) + a‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - a‖ + ‖a‖ := norm_add_le _ _
        _ < 1 := by linarith
    have hnn : ∀ w, 0 ≤ exists_bounded_radical_certificate (deriv X w) / exists_bounded_radical_certificate (X w) := fun w => div_nonneg (hyperbolic_bound_nonneg _) (hyperbolic_bound_nonneg _)
    have hI : ∫ w in ball a (1 - max r 0), exists_bounded_radical_certificate (deriv X w) / exists_bounded_radical_certificate (X w) ≤ lattice_weight_sum X := by
      unfold lattice_weight_sum
      exact setIntegral_mono_set hint (ae_of_all _ hnn) hsub.eventuallyLE
    have hI0 : 0 ≤ ∫ w in ball a (1 - max r 0), exists_bounded_radical_certificate (deriv X w) / exists_bounded_radical_certificate (X w) :=
      setIntegral_nonneg measurableSet_ball fun w _ => hnn w
    have key := hb X a (1 - max r 0) hs0 (hX.mono hsub) (fun w hw => h_loc_24386 w (hsub hw)) (hint.mono_set hsub)
      (hI.trans h_loc_24591)
    have h_loc_2332 : 0 < exists_bounded_radical_certificate (X a) := radical_bound_pos_of_unit (h_loc_24386 a (by rw [mem_ball_zero_iff]; linarith))
    have h1 : (1 - max r 0) ^ 2 * (exists_bounded_radical_certificate (deriv X a) / exists_bounded_radical_certificate (X a)) ≤ |b| * |L| := by
      calc _ ≤ b * ∫ w in ball a (1 - max r 0), exists_bounded_radical_certificate (deriv X w) / exists_bounded_radical_certificate (X w) := key
        _ ≤ |b| * ∫ w in ball a (1 - max r 0), exists_bounded_radical_certificate (deriv X w) / exists_bounded_radical_certificate (X w) :=
          mul_le_mul_of_nonneg_right (le_abs_self b) hI0
        _ ≤ |b| * |L| := mul_le_mul_of_nonneg_left ((hI.trans h_loc_24591).trans (le_abs_self L)) (abs_nonneg b)
    have h2 : exists_bounded_radical_certificate (deriv X a) / exists_bounded_radical_certificate (X a) ≤ |b| * |L| / (1 - max r 0) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact (div_le_iff₀ h_loc_2332).1 h2
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ‖(↑t : ℂ) * z‖ ≤ max r 0 := by
    intro t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖z‖ ≤ 1 * max r 0 := mul_le_mul ht.2 hz' (norm_nonneg _) zero_le_one
      _ = max r 0 := one_mul _
  have combine_arithmetic_bounds : ∀ t ∈ Icc (0 : ℝ) 1, (↑t : ℂ) * z ∈ ball (0 : ℂ) 1 := fun t ht => by
    rw [mem_ball_zero_iff]
    linarith [hmem t ht]
  have h_lt_898 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < exists_bounded_radical_certificate (X (↑t * z)) := fun t ht => radical_bound_pos_of_unit (h_loc_24386 _ (combine_arithmetic_bounds t ht))
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => Real.log (exists_bounded_radical_certificate (X (↑s * z))))
      ((∑ i, 2 * inner ℝ (X (↑t * z) i) ((z • deriv X (↑t * z)) i)) / exists_bounded_radical_certificate (X (↑t * z))) t := by
    intro t ht
    have hd : DifferentiableAt ℂ X (↑t * z) := hX.differentiableAt (isOpen_ball.mem_nhds (combine_arithmetic_bounds t ht))
    exact (has_deriv_at_sum_norm_sq hd).log (h_lt_898 t ht).ne'
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖(∑ i, 2 * inner ℝ (X (↑t * z) i) ((z • deriv X (↑t * z)) i)) / exists_bounded_radical_certificate (X (↑t * z))‖ ≤
        2 * Real.sqrt (|b| * |L| / (1 - max r 0) ^ 2 + 1) := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    have h_loc_6618 := h_lt_898 t ht'
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h_loc_6618, div_le_iff₀ h_loc_6618]
    apply abs_sum_inner_le _ _ _ hc0
    have coordinate_height_bound_one : ‖z‖ ≤ 1 := by linarith
    calc ∑ i, ‖(z • deriv X (↑t * z)) i‖ ^ 2 ≤ exists_bounded_radical_certificate (deriv X (↑t * z)) := by
          unfold exists_bounded_radical_certificate
          gcongr with i
          rw [Pi.smul_apply, smul_eq_mul, norm_mul]
          calc ‖z‖ * ‖deriv X (↑t * z) i‖ ≤ 1 * ‖deriv X (↑t * z) i‖ := by gcongr
            _ = _ := one_mul _
      _ ≤ |b| * |L| / (1 - max r 0) ^ 2 * exists_bounded_radical_certificate (X (↑t * z)) := h_loc_23040 _ (hmem t ht')
      _ ≤ Real.sqrt (|b| * |L| / (1 - max r 0) ^ 2 + 1) ^ 2 * exists_bounded_radical_certificate (X (↑t * z)) := by
          rw [h_loc_19875]
          gcongr
          linarith
  have h_loc_1382 := norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht => (hderiv t ht).hasDerivWithinAt) hbound 1
    (right_mem_Icc.2 zero_le_one)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero, mul_one] at h_loc_1382
  rw [Real.norm_eq_abs, abs_le] at h_loc_1382
  have h0 : 0 < exists_bounded_radical_certificate (X 0) := radical_bound_pos_of_unit (h_loc_24386 0 (by simp))
  have coordinate_height_bound_one : 0 < exists_bounded_radical_certificate (X z) := by simpa using h_lt_898 1 (right_mem_Icc.2 zero_le_one)
  constructor
  · have := Real.exp_le_exp.2 (show -(2 * Real.sqrt (|b| * |L| / (1 - max r 0) ^ 2 + 1)) + Real.log (exists_bounded_radical_certificate (X 0)) ≤
      Real.log (exists_bounded_radical_certificate (X z)) by linarith)
    rwa [Real.exp_add, Real.exp_log h0, Real.exp_log coordinate_height_bound_one] at this
  · have := Real.exp_le_exp.2 (show Real.log (exists_bounded_radical_certificate (X z)) ≤
      2 * Real.sqrt (|b| * |L| / (1 - max r 0) ^ 2 + 1) + Real.log (exists_bounded_radical_certificate (X 0)) by linarith)
    rwa [Real.exp_add, Real.exp_log h0, Real.exp_log coordinate_height_bound_one] at this

end w_arith.Hyperbolic_1.ComplexDerivativeIntegral
