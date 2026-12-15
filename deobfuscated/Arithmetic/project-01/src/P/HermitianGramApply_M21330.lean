import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.CoordinateMatrixTransform_M04318
import P.CoordinateTransformIdentityEqSum_M58051
import P.MatrixPowerBoundConjugate_M35319
import P.PairedBoundsOfIterateLe_M38597
import P.EvalSmulOfHomogeneousTernary_M20279
import P.ContinuousCoordinateMatrixTransform_M81619

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.FiniteMatrix_3

namespace w_arith.Hyperbolic_1

open w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.ComplexMatrixMeasure
open w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.FiniteMatrix
open w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.ContinuousIntegral_1
open w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.PolynomialDistribution
open w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.ContinuousMeasures_2

private def prime_field_compatibility {N R : ℕ} (n : ℕ) (H : Space_1 N → Fin N → Fin N → ℂ)
    (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (φ : Space_1 N → ℝ) (y : Space_1 N)
    (c : Matrix (Fin R) (Fin R) ℂ) : Prop :=
  (∃ m > 0, ∀ x : Space_1 R, m * exists_bounded_radical_certificate x ≤ (star x ⬝ᵥ c *ᵥ x).re) ∧
  (Matrix.of (H y) * coordinate_matrix_transform (fun i l => MvPolynomial.eval y (σ i l)) c).trace.re < n ∧
  Real.exp (-φ y) <
    matrix_power_bound n (complex_coordinate_matrix y * coordinate_matrix_transform (fun i l => MvPolynomial.eval y (σ i l)) c * complex_coordinate_matrix y)

private theorem coordinate_transform_add {N R : ℕ} (s : Fin R → Space_1 N) (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) :
    coordinate_matrix_transform s (c₁ + c₂) = coordinate_matrix_transform s c₁ + coordinate_matrix_transform s c₂ := by
  simp only [coordinate_matrix_transform, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

private theorem coordinate_matrix_transform_smul {N R : ℕ} (s : Fin R → Space_1 N) (t : ℝ) (c : Matrix (Fin R) (Fin R) ℂ) :
    coordinate_matrix_transform s (t • c) = t • coordinate_matrix_transform s c := by
  simp only [coordinate_matrix_transform, Matrix.smul_apply, Finset.smul_sum, smul_assoc]

private theorem hermitian_gram_apply {k R : ℕ} (S : Matrix (Fin k) (Fin R) ℂ) (w : Space_1 R) :
    exists_hermitian_quadratic_potential (Sᴴ * S) w = exists_bounded_radical_certificate (S *ᵥ w) := by
  unfold exists_hermitian_quadratic_potential exists_bounded_radical_certificate
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem hermitian_real_smul {R : ℕ} {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) (t : ℝ) :
    (t • c).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hc.eq, star_trivial]

private theorem quadratic_form_re_linear {R : ℕ} (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) (x : Space_1 R) :
    (star x ⬝ᵥ (a • c₁ + b • c₂) *ᵥ x).re = a * (star x ⬝ᵥ c₁ *ᵥ x).re + b * (star x ⬝ᵥ c₂ *ᵥ x).re := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]

private theorem trace_transform_re_linear {N R : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (s : Fin R → Space_1 N)
    (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) :
    (A * coordinate_matrix_transform s (a • c₁ + b • c₂)).trace.re = a * (A * coordinate_matrix_transform s c₁).trace.re + b * (A * coordinate_matrix_transform s c₂).trace.re := by
  rw [coordinate_transform_add, coordinate_matrix_transform_smul, coordinate_matrix_transform_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul]


theorem polynomial_elimination_condition_holds_8 : substitution_of_integral_polynomial_tests := by
  intro h_loc_12706 h_loc_18719 formHeight_1 N n C δ φ hsup
  obtain ⟨h_loc_9134, ⟨R, e, σ, hhom, hlo_136⟩, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := h_loc_18719 N n C.toCone
  obtain ⟨⟨H, h_loc_1738, hH⟩, ⟨exi_122, analytic_polynomial_condition_of_special_linear⟩, -, -⟩ := formHeight_1 N n C δ φ hsup.1
  set S : Set (Space_1 N) := {y ∈ C.homogeneous_system_of_integral_extension | exists_bounded_radical_certificate y = 1} with h_loc_17124
  set s : Space_1 N → Fin R → Space_1 N := fun y i l => MvPolynomial.eval y (σ i l) with h_arg_579
  have h_mem_2431 : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ i, C.HomogeneousOppositeMap y (s y i) := fun y hy i =>
    (hlo_136 y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have h_mem_1209 : ∀ y ∈ C.homogeneous_system_of_integral_extension, Matrix.of (H y) *ᵥ y = 0 := by
    intro y hy
    refine mul_vec_eq_zero_of_translation ((hH y hy).1) fun V a => ?_
    have := ((analytic_polynomial_condition_of_special_linear y hy).2 V).2.2 1 a one_ne_zero
    rw [one_smul, one_smul, (hH y hy).2, (hH y hy).2] at this
    exact this
  have hconv : ∀ y ∈ S, Convex ℝ {c | c.IsHermitian ∧ prime_field_compatibility n H σ φ y c} := by
    rintro y ⟨hy, hy1⟩ c₁ ⟨hh₁, ⟨m₁, hm₁, h_arg_13065⟩, hΦ₁, h_arg_7697⟩ c₂ ⟨hh₂, ⟨m₂, hm₂, h_arg_5362⟩, hΦ₂, h_arg_14660⟩ a b ha hb hab
    obtain ⟨V, hV⟩ := (exists_ad_nilpotent_eigenvector_of_row_pairings y hy).2.1
    have h_le_1103 : ∀ i, s y i ∈ Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → Space_1 N)) :=
      fun i => (exists_ad_nilpotent_eigenvector_of_row_pairings y hy).2.2.1 _ hV _ (h_mem_2431 y hy i)
    obtain ⟨U, M, analytic_differentiability_13⟩ := exists_matrix_of_span_cons hy1 h_le_1103
    refine ⟨(hermitian_real_smul hh₁ a).add (hermitian_real_smul hh₂ b), ⟨a * m₁ + b * m₂, ?_, fun x => ?_⟩, ?_, ?_⟩
    · rcases ha.lt_or_eq with ha' | ha'
      · positivity
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hm₂
    · rw [quadratic_form_re_linear]
      nlinarith [mul_le_mul_of_nonneg_left (h_arg_13065 x) ha, mul_le_mul_of_nonneg_left (h_arg_5362 x) hb]
    · show (Matrix.of (H y) * coordinate_matrix_transform (s y) (a • c₁ + b • c₂)).trace.re < n
      rw [trace_transform_re_linear]
      have h1 : a * (Matrix.of (H y) * coordinate_matrix_transform (s y) c₁).trace.re ≤ a * n := mul_le_mul_of_nonneg_left hΦ₁.le ha
      have h2 : b * (Matrix.of (H y) * coordinate_matrix_transform (s y) c₂).trace.re ≤ b * n := mul_le_mul_of_nonneg_left hΦ₂.le hb
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith [mul_lt_mul_of_pos_left hΦ₁ ha']
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hΦ₂
    · have hX : ∀ c : Matrix (Fin R) (Fin R) ℂ, c.IsHermitian → (∃ m > 0, ∀ x : Space_1 R,
          m * exists_bounded_radical_certificate x ≤ (star x ⬝ᵥ c *ᵥ x).re) → (Mᴴ * cᵀ * M).PosSemidef := by
        rintro c hc ⟨m, hm, h_loc_15008⟩
        exact (pos_def_of_quadratic_lower_bound hc hm h_loc_15008).posSemidef.transpose.conjTranspose_mul_mul_same M
      have h_loc_2519 : ∀ c : Matrix (Fin R) (Fin R) ℂ, (Mᴴ * cᵀ * M).PosSemidef →
          matrix_power_bound n (complex_coordinate_matrix y * coordinate_matrix_transform (s y) c * complex_coordinate_matrix y) =
            (Mᴴ * cᵀ * M).det.re * sum_100 (N := N) (fun a l => U l a) := fun c hc => by
        rw [analytic_differentiability_13 c, matrix_power_bound_conjugate h_loc_12706 U hc]
      have hP₁ := hX c₁ hh₁ ⟨m₁, hm₁, h_arg_13065⟩
      have hP₂ := hX c₂ hh₂ ⟨m₂, hm₂, h_arg_5362⟩
      have h_loc_10359 := h_loc_2519 c₁ hP₁ ▸ h_arg_7697
      have h_loc_10618 := h_loc_2519 c₂ hP₂ ▸ h_arg_14660
      have h_le_7156 : 0 ≤ (Mᴴ * c₁ᵀ * M).det.re := by
        have := hP₁.det_nonneg
        exact (Complex.nonneg_iff.1 this).1
      have hg : 0 < sum_100 (N := N) (fun a l => U l a) := by
        by_contra hg
        push Not at hg
        have := mul_nonpos_of_nonneg_of_nonpos h_le_7156 hg
        linarith [Real.exp_pos (-φ y)]
      have hsum : Mᴴ * (a • c₁ + b • c₂)ᵀ * M = ∑ i : Fin 2, ![a, b] i • ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M] i := by
        simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul]
      have hlt := det_lower_bound_convex_combination (n := n) Finset.univ ![a, b] ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M]
        (fun i _ => by fin_cases i <;> simp [ha, hb]) (by simp [hab])
        (fun i _ => by fin_cases i <;> simp [hP₁, hP₂]) (div_pos (Real.exp_pos (-φ y)) hg)
        (fun i _ => by
          fin_cases i
          · simpa using (div_lt_iff₀ hg).2 h_loc_10359
          · simpa using (div_lt_iff₀ hg).2 h_loc_10618)
      have h_loc_22438 : (Mᴴ * (a • c₁ + b • c₂)ᵀ * M).PosSemidef := hsum ▸ by
        simpa using (hP₁.smul ha).add (hP₂.smul hb)
      show Real.exp (-φ y) < matrix_power_bound n (complex_coordinate_matrix y * coordinate_matrix_transform (s y) (a • c₁ + b • c₂) * complex_coordinate_matrix y)
      rw [h_loc_2519 _ h_loc_22438, hsum]
      exact (div_lt_iff₀ hg).1 hlt
  have hopen : ∀ y ∈ S, ∀ c, prime_field_compatibility n H σ φ y c →
      ∀ᶠ p in 𝓝 (y, c), p.1 ∈ S → prime_field_compatibility n H σ φ p.1 p.2 := by
    rintro y ⟨hy, hy1⟩ c ⟨⟨m, hm, h_loc_15008⟩, hΦ, hΓ⟩
    have aev_102 : Continuous fun p : Space_1 N × Matrix (Fin R) (Fin R) ℂ => s p.1 :=
      continuous_pi fun i => continuous_pi fun l => (MvPolynomial.continuous_eval (σ i l)).comp continuous_fst
    have hF : Continuous fun p : Space_1 N × Matrix (Fin R) (Fin R) ℂ => coordinate_matrix_transform (s p.1) p.2 :=
      continuous_coordinate_matrix_transform.comp (aev_102.prodMk continuous_snd)
    have hT : ∀ p ∈ {p : Space_1 N × Matrix (Fin R) (Fin R) ℂ | p.1 ∈ S}, p.1 ∈ C.homogeneous_system_of_integral_extension := fun p hp => hp.1
    have h_loc_4279 : ContinuousWithinAt (fun p : Space_1 N × Matrix (Fin R) (Fin R) ℂ => Matrix.of (H p.1))
        {p | p.1 ∈ S} (y, c) :=
      ContinuousWithinAt.comp (f := Prod.fst) (x := (y, c)) (h_loc_1738 y hy) continuous_fst.continuousWithinAt hT
    have h_loc_20885 : Continuous fun q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
        (q.1 * q.2).trace.re :=
      Complex.continuous_re.comp ((continuous_fst.matrix_mul continuous_snd).matrix_trace)
    have h_cont_111 : ContinuousWithinAt (fun p : Space_1 N × Matrix (Fin R) (Fin R) ℂ =>
        (Matrix.of (H p.1) * coordinate_matrix_transform (s p.1) p.2).trace.re) {p | p.1 ∈ S} (y, c) :=
      ContinuousAt.comp_continuousWithinAt (x := (y, c))
        (f := fun p : Space_1 N × Matrix (Fin R) (Fin R) ℂ =>
          ((Matrix.of (H p.1) : Matrix (Fin N) (Fin N) ℂ), coordinate_matrix_transform (s p.1) p.2))
        h_loc_20885.continuousAt (h_loc_4279.prodMk hF.continuousWithinAt)
    have hφw : ContinuousWithinAt (fun p : Space_1 N × Matrix (Fin R) (Fin R) ℂ => Real.exp (-φ p.1))
        {p | p.1 ∈ S} (y, c) := by
      have : ContinuousWithinAt φ C.homogeneous_system_of_integral_extension y :=
        (hsup.1.1.continuousOn.mono fun z hz => hz.1) y hy
      exact (this.comp continuous_fst.continuousWithinAt hT).neg.rexp
    have h_cont_17 : Continuous fun p : Space_1 N × Matrix (Fin R) (Fin R) ℂ =>
        matrix_power_bound n (complex_coordinate_matrix p.1 * coordinate_matrix_transform (s p.1) p.2 * complex_coordinate_matrix p.1) :=
      continuous_matrix_power_bound.comp
        (((continuous_complex_coordinate_matrix.comp continuous_fst).matrix_mul hF).matrix_mul (continuous_complex_coordinate_matrix.comp continuous_fst))
    have h1 : ∀ᶠ p in 𝓝[{p : Space_1 N × Matrix (Fin R) (Fin R) ℂ | p.1 ∈ S}] (y, c),
        (Matrix.of (H p.1) * coordinate_matrix_transform (s p.1) p.2).trace.re < n :=
      h_cont_111.eventually_lt continuousWithinAt_const hΦ
    have h2 : ∀ᶠ p in 𝓝[{p : Space_1 N × Matrix (Fin R) (Fin R) ℂ | p.1 ∈ S}] (y, c),
        Real.exp (-φ p.1) < matrix_power_bound n (complex_coordinate_matrix p.1 * coordinate_matrix_transform (s p.1) p.2 * complex_coordinate_matrix p.1) :=
      hφw.eventually_lt h_cont_17.continuousWithinAt hΓ
    have h3 := (continuous_snd.tendsto (y, c)).eventually (eventually_quadratic_form_lower_bound hm h_loc_15008)
    have h12 := eventually_nhdsWithin_iff.1 (h1.and h2)
    filter_upwards [h12, h3] with p hp hp3 hpS
    exact ⟨⟨m / 2, by positivity, hp3⟩, (hp hpS).1, (hp hpS).2⟩
  have eva_108 : ∀ y ∈ S, ∃ c, c.IsHermitian ∧ prime_field_compatibility n H σ φ y c := by
    rintro y ⟨hy, hy1⟩
    obtain ⟨V, hV, h_loc_15747, h_arg_13469⟩ := hsup.2 y hy
    have hVs : ∀ j, V j ∈ Submodule.span ℂ (Set.range (s y)) := fun j =>
      (hlo_136 y hy (V j)).1 (by simpa using hV.2.1 j.succ)
    choose Sc hSc using fun j => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hVs j)
    set S' : Matrix (Fin n) (Fin R) ℂ := Matrix.of Sc
    have hξ : ∀ ξ : Space_1 N, ξ ⬝ᵥ y = 0 → exists_bounded_radical_certificate (fun j => ξ ⬝ᵥ V j) = exists_hermitian_quadratic_potential (S'ᴴ * S') fun i => ξ ⬝ᵥ s y i := by
      intro ξ _
      rw [hermitian_gram_apply]
      congr 1
      funext j
      rw [← hSc j, dotProduct_sum]
      simp only [Matrix.mulVec, dotProduct, S', Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have h_loc_19264 : (S'ᴴ * S').IsHermitian := Matrix.isHermitian_conjTranspose_mul_self S'
    have h_loc_3015 := hermitian_kernel_criterion hy1 (hH y hy).1 (h_mem_1209 y hy) h_loc_19264 hξ
    have h_le_6979 := hermitian_orthogonal_bound h_loc_12706 hy1 h_loc_19264 hξ
    simp only [(hH y hy).2] at h_loc_15747
    rw [h_loc_3015] at h_loc_15747
    rw [hy1, one_pow, mul_one, h_le_6979] at h_arg_13469
    have hcont : Continuous fun t : ℝ => S'ᴴ * S' + t • (1 : Matrix (Fin R) (Fin R) ℂ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h_loc_19379 : ∀ᶠ t in 𝓝 (0 : ℝ), (Matrix.of (H y) * coordinate_matrix_transform (s y) (S'ᴴ * S' + t • 1)).trace.re < n := by
      have : Continuous fun t : ℝ => (Matrix.of (H y) * coordinate_matrix_transform (s y) (S'ᴴ * S' + t • 1)).trace.re :=
        Complex.continuous_re.comp ((continuous_const.matrix_mul
          (continuous_coordinate_matrix_transform.comp (continuous_const.prodMk hcont))).matrix_trace)
      exact this.continuousAt.eventually_lt continuousAt_const (by simpa using h_loc_15747)
    have h_loc_17105 : ∀ᶠ t in 𝓝 (0 : ℝ), Real.exp (-φ y) <
        matrix_power_bound n (complex_coordinate_matrix y * coordinate_matrix_transform (s y) (S'ᴴ * S' + t • 1) * complex_coordinate_matrix y) := by
      have : Continuous fun t : ℝ => matrix_power_bound n (complex_coordinate_matrix y * coordinate_matrix_transform (s y) (S'ᴴ * S' + t • 1) *
          complex_coordinate_matrix y) :=
        continuous_matrix_power_bound.comp ((continuous_const.matrix_mul
          (continuous_coordinate_matrix_transform.comp (continuous_const.prodMk hcont))).matrix_mul continuous_const)
      exact continuousAt_const.eventually_lt this.continuousAt (by simpa using h_arg_13469)
    have exi_115 : ∀ᶠ t in 𝓝[>] (0 : ℝ), _ := nhdsWithin_le_nhds (h_loc_19379.and h_loc_17105)
    obtain ⟨t, ⟨h_arg_12215, h_arg_11253⟩, ht⟩ := (exi_115.and self_mem_nhdsWithin).exists
    refine ⟨S'ᴴ * S' + t • 1, h_loc_19264.add (hermitian_real_smul Matrix.isHermitian_one t), ⟨t, ht, fun x => ?_⟩, h_arg_12215, h_arg_11253⟩
    have := hermitian_gram_apply S' x
    unfold exists_hermitian_quadratic_potential at this
    have hx : 0 ≤ exists_bounded_radical_certificate (S' *ᵥ x) := Finset.sum_nonneg fun _ _ => by positivity
    have hxx : (star x ⬝ᵥ x).re = exists_bounded_radical_certificate x := by
      simp only [exists_bounded_radical_certificate, dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re,
      Complex.smul_re, smul_eq_mul, hxx]
    linarith
  have h_mem_363 : ∀ y ∈ S, ∀ c, prime_field_compatibility n H σ φ y c → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S →
      prime_field_compatibility n H σ φ (a • y) c := by
    rintro y ⟨hy, hy1⟩ c ⟨h_loc_15008, hΦ, hΓ⟩ a ha ⟨hay, -⟩
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    have hsa : s (a • y) = fun i => a ^ e • s y i := by
      funext i l
      simp [s, eval_smul_of_homogeneous_ternary (hhom i l) a y, smul_eq_mul]
    have hae : ‖a ^ e‖ = 1 := by rw [norm_pow, ha, one_pow]
    have h_analytic_40 : Matrix.of (H (a • y)) = Matrix.of (H y) := by
      refine hermitian_eq_of_quadratic_eq (hH _ hay).1 (hH y hy).1 fun V => ?_
      rw [← (hH _ hay).2, ← (hH y hy).2]
      have := ((analytic_polynomial_condition_of_special_linear y hy).2 (a⁻¹ • V)).2.2 a 0 ha0
      rw [zero_smul, add_zero, smul_smul, mul_inv_cancel₀ ha0, one_smul] at this
      rw [this, (hH y hy).2, (hH y hy).2, hermitian_potential_smul_2, norm_inv, ha, inv_one, one_pow, one_mul]
    have hφa : φ (a • y) = φ y := hsup.1.2 a y ha0
    refine ⟨h_loc_15008, ?_, ?_⟩
    · show (Matrix.of (H (a • y)) * coordinate_matrix_transform (s (a • y)) c).trace.re < n
      rw [h_analytic_40, hsa, coordinate_transform_smul_invariant _ _ hae]
      exact hΦ
    · show Real.exp (-φ (a • y)) < matrix_power_bound n (complex_coordinate_matrix (a • y) * coordinate_matrix_transform (s (a • y)) c * complex_coordinate_matrix (a • y))
      rw [hφa, hsa, coordinate_transform_smul_invariant _ _ hae, coordinate_matrix_unit_smul _ ha]
      exact hΓ
  obtain ⟨c, hc⟩ := exists_hermitian_convex_selection h_loc_9134 (fun y hy => hy.2) _ hconv hopen eva_108 h_mem_363
  refine ⟨R, e, σ, c, hhom, fun y hy hy1 => ?_⟩
  have hyS : y ∈ S := ⟨hy, hy1⟩
  obtain ⟨h_loc_19264, ⟨m, hm, h_loc_15008⟩, hΦ, hΓ⟩ := hc y hyS
  refine ⟨h_mem_2431 y hy, fun V hV => (hlo_136 y hy V).1 hV, pos_def_of_quadratic_lower_bound h_loc_19264 hm h_loc_15008, fun b _ hξ => ⟨?_, ?_⟩⟩
  · have := hermitian_kernel_criterion hy1 (hH y hy).1 (h_mem_1209 y hy) h_loc_19264 hξ
    simp only [(hH y hy).2]
    rw [this]
    exact hΦ.le
  · rw [hermitian_orthogonal_bound h_loc_12706 hy1 h_loc_19264 hξ]
    exact hΓ.le

end w_arith.Hyperbolic_1
