import P.ModelLiftingPrinciples_M40020

noncomputable section

open Finset Real

namespace w_arith.PolynomialLinearAlgebra_1.Order

private def complex_growth_weight (R δ s : ℝ) (w : ℂ) : ℝ :=
  ‖w‖ ^ 2 * (cos (s / (2 * R) + δ) / sin (s / (2 * R) + δ))

private lemma cotangent_shift_identity {x y a b ℓ R δ s₀ : ℝ} (hℓ : ℓ ^ 2 = a ^ 2 + b ^ 2) (h_ne_zero_134 : 0 ≤ ℓ)
    (hR : 0 < R) (hδ : 0 < δ) (hs₀ : 0 ≤ s₀) (hπ : (s₀ + ℓ) / (2 * R) + δ < π) :
    ((x + a) ^ 2 + (y + b) ^ 2) *
        (cos ((s₀ + ℓ) / (2 * R) + δ) / sin ((s₀ + ℓ) / (2 * R) + δ))
      - (x ^ 2 + y ^ 2) * (cos (s₀ / (2 * R) + δ) / sin (s₀ / (2 * R) + δ))
      + 2 * (x * b - y * a) ≤ 2 * R * ℓ := by
  rcases h_ne_zero_134.eq_or_lt with h0 | hpos
  · subst h0
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    subst ha hb
    simp
  have h_le_389 : 0 < 2 * R := by positivity
  set K := ℓ / (2 * R) with h_loc_10744
  have hK : 2 * R * K = ℓ := by rw [h_loc_10744]; field_simp
  let θ : ℝ → ℝ := fun t => (s₀ + t * ℓ) / (2 * R) + δ
  let g : ℝ → ℝ := fun t => ((x + t * a) ^ 2 + (y + t * b) ^ 2) * (cos (θ t) / sin (θ t))
    + 2 * t * (x * b - y * a) - 2 * R * ℓ * t
  have hθ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < θ t ∧ θ t < π := by
    intro t ht
    constructor
    · have : 0 ≤ (s₀ + t * ℓ) / (2 * R) := div_nonneg (by nlinarith [ht.1]) h_le_389.le
      simp only [θ]; linarith
    · have : (s₀ + t * ℓ) / (2 * R) ≤ (s₀ + ℓ) / (2 * R) :=
        div_le_div_of_nonneg_right (by nlinarith [ht.2]) h_le_389.le
      simp only [θ]; linarith
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g
      (2 * ((x + t * a) * a + (y + t * b) * b) * (cos (θ t) / sin (θ t))
        - ((x + t * a) ^ 2 + (y + t * b) ^ 2) * (K * (1 + (cos (θ t) / sin (θ t)) ^ 2))
        + 2 * (x * b - y * a) - 2 * R * ℓ) t := by
    intro t ht
    have hS : sin (θ t) ≠ 0 := (sin_pos_of_pos_of_lt_pi (hθ t ht).1 (hθ t ht).2).ne'
    have h_loc_20070 : HasDerivAt θ K t := by
      have := ((((hasDerivAt_id t).mul_const ℓ).const_add s₀).div_const (2 * R)).add_const δ
      convert this using 1
      all_goals first | rfl | simp [h_loc_10744]
    have h1 := (((hasDerivAt_id t).mul_const a).const_add x).pow 2
    have h2 := (((hasDerivAt_id t).mul_const b).const_add y).pow 2
    have hc := h_loc_20070.cos.div h_loc_20070.sin hS
    have h3 := ((hasDerivAt_id t).const_mul 2).mul_const (x * b - y * a)
    have h4 := (hasDerivAt_id t).const_mul (2 * R * ℓ)
    convert (((h1.add h2).mul hc).add h3).sub h4 using 1
    all_goals first | rfl | (norm_num only [id, Pi.div_apply, Pi.add_apply, Pi.pow_apply]; field_simp; ring)
  have hanti : AntitoneOn g (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun t ht => (hderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
      set c := cos (θ t) / sin (θ t)
      have local_valuation_transfer_of_variable_family : ℓ * (2 * ((x + t * a) * a + (y + t * b) * b) * c
          - ((x + t * a) ^ 2 + (y + t * b) ^ 2) * (K * (1 + c ^ 2))
          + 2 * (x * b - y * a) - 2 * R * ℓ)
          = -(2 * R * ((a - K * ((x + t * a) * c - (y + t * b))) ^ 2
            + (b - K * ((x + t * a) + (y + t * b) * c)) ^ 2)) := by
        linear_combination (-2 * R) * hℓ
          + (-2 * (c * (a * (x + t * a) + b * (y + t * b)) + (b * (x + t * a) - a * (y + t * b)))
            + K * ((x + t * a) ^ 2 + (y + t * b) ^ 2) * (1 + c ^ 2)) * hK
      by_contra hE
      have := mul_pos hpos (not_le.mp hE)
      rw [local_valuation_transfer_of_variable_family] at this
      nlinarith [sq_nonneg (a - K * ((x + t * a) * c - (y + t * b))),
        sq_nonneg (b - K * ((x + t * a) + (y + t * b) * c))]
  have hle := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [g, θ, zero_mul, add_zero, one_mul, mul_one, mul_zero, sub_zero] at hle
  linarith

private lemma imag_pairing_le_radius {R δ s₀ : ℝ} (p v : ℂ) (hR : 0 < R) (hδ : 0 < δ) (hs₀ : 0 ≤ s₀)
    (hπ : (s₀ + ‖v‖) / (2 * R) + δ < π) :
    complex_growth_weight R δ (s₀ + ‖v‖) (p + v) - complex_growth_weight R δ s₀ p + 2 * (star p * v).im
      ≤ 2 * R * ‖v‖ := by
  have hℓ : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have key := cotangent_shift_identity (x := p.re) (y := p.im) hℓ (norm_nonneg v) hR hδ hs₀ hπ
  have e1 : ‖p + v‖ ^ 2 = (p.re + v.re) ^ 2 + (p.im + v.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have e2 : ‖p‖ ^ 2 = p.re ^ 2 + p.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have spe_100 : (star p * v).im = p.re * v.im - p.im * v.re := by
    simp [Complex.mul_im]; ring
  rw [complex_growth_weight, complex_growth_weight, e1, e2, spe_100]
  linarith

private lemma polygon_area_le_radius_mul_length (w : ℕ → ℂ) (n : ℕ) (hw : ∑ i ∈ range n, w i = 0) {R : ℝ}
    (hR : 0 < R) (hπ : (∑ i ∈ range n, ‖w i‖) / (2 * R) < π) :
    ∑ j ∈ range n, (star (∑ i ∈ range j, w i) * w j).im ≤ R * ∑ i ∈ range n, ‖w i‖ := by
  set δ := (π - (∑ i ∈ range n, ‖w i‖) / (2 * R)) / 2 with h_arg_13908
  have hδ : 0 < δ := by rw [h_arg_13908]; linarith
  have h_lt_99 : (∑ i ∈ range n, ‖w i‖) / (2 * R) + δ < π := by rw [h_arg_13908]; linarith
  have exists_square_parameter_configuration : ∀ j ∈ range n,
      complex_growth_weight R δ (∑ i ∈ range (j + 1), ‖w i‖) (∑ i ∈ range (j + 1), w i)
        - complex_growth_weight R δ (∑ i ∈ range j, ‖w i‖) (∑ i ∈ range j, w i)
        + 2 * (star (∑ i ∈ range j, w i) * w j).im ≤ 2 * R * ‖w j‖ := by
    intro j hj
    have hs0 : 0 ≤ ∑ i ∈ range j, ‖w i‖ := sum_nonneg fun _ _ => norm_nonneg _
    have hsn : ∑ i ∈ range (j + 1), ‖w i‖ ≤ ∑ i ∈ range n, ‖w i‖ :=
      sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.1 hj))
        fun _ _ _ => norm_nonneg _
    have hπ' : ((∑ i ∈ range j, ‖w i‖) + ‖w j‖) / (2 * R) + δ < π := by
      rw [← sum_range_succ]
      have := div_le_div_of_nonneg_right hsn (by positivity : (0 : ℝ) ≤ 2 * R)
      linarith
    have := imag_pairing_le_radius (∑ i ∈ range j, w i) (w j) hR hδ hs0 hπ'
    rwa [sum_range_succ, sum_range_succ]
  have hsum := sum_le_sum exists_square_parameter_configuration
  have h_mem_1115 : ∑ j ∈ range n,
      (complex_growth_weight R δ (∑ i ∈ range (j + 1), ‖w i‖) (∑ i ∈ range (j + 1), w i)
        - complex_growth_weight R δ (∑ i ∈ range j, ‖w i‖) (∑ i ∈ range j, w i))
      = complex_growth_weight R δ (∑ i ∈ range n, ‖w i‖) (∑ i ∈ range n, w i)
        - complex_growth_weight R δ (∑ i ∈ range 0, ‖w i‖) (∑ i ∈ range 0, w i) :=
    sum_range_sub (fun j => complex_growth_weight R δ (∑ i ∈ range j, ‖w i‖) (∑ i ∈ range j, w i)) n
  rw [sum_add_distrib, h_mem_1115, ← mul_sum, ← mul_sum, hw] at hsum
  have house_zero_2 : ∀ s, complex_growth_weight R δ s 0 = 0 := fun s => by simp [complex_growth_weight]
  rw [sum_range_zero, sum_range_zero, house_zero_2, house_zero_2, sub_zero, zero_add] at hsum
  linarith

private lemma polygon_isoperimetric (w : ℕ → ℂ) (n : ℕ) (hw : ∑ i ∈ range n, w i = 0) :
    2 * π * ∑ j ∈ range n, (star (∑ i ∈ range j, w i) * w j).im
      ≤ (∑ i ∈ range n, ‖w i‖) ^ 2 := by
  set L := ∑ i ∈ range n, ‖w i‖ with h_loc_21268
  have hL : 0 ≤ L := sum_nonneg fun _ _ => norm_nonneg _
  rcases hL.eq_or_lt with h0 | hpos
  · have := polygon_area_le_radius_mul_length w n hw one_pos (by rw [← h_loc_21268, ← h0]; simp [pi_pos])
    rw [← h_loc_21268, ← h0] at this
    rw [← h0]
    nlinarith [pi_pos]
  apply le_of_forall_gt_imp_ge_of_dense
  intro A hA
  have h_ne_zero_1198 : 0 < A := lt_of_le_of_lt (sq_nonneg L) hA
  have hR : 0 < A / (2 * π * L) := by positivity
  have hπ : L / (2 * (A / (2 * π * L))) < π := by
    rw [show L / (2 * (A / (2 * π * L))) = π * (L ^ 2 / A) by field_simp]
    have : L ^ 2 / A < 1 := (div_lt_one h_ne_zero_1198).2 hA
    nlinarith [pi_pos]
  have := polygon_area_le_radius_mul_length w n hw hR hπ
  rw [← h_loc_21268] at this
  have e : A / (2 * π * L) * L * (2 * π) = A := by field_simp
  nlinarith [pi_pos]

theorem finite_norm_estimate_holds : finite_norm_estimate := by
  intro k v wed_100
  let w : ℕ → ℂ := fun i => if h : i < k then v ⟨i, h⟩ else 0
  have hwv : ∀ i : Fin k, w i = v i := fun i => by simp [w, i.isLt]
  have hsum : ∀ f : ℂ → ℂ, ∑ i : Fin k, f (v i) = ∑ i ∈ range k, f (w i) := fun f => by
    rw [← Fin.sum_univ_eq_sum_range (fun i => f (w i)) k]
    simp only [hwv]
  have hnorm : ∑ i : Fin k, ‖v i‖ = ∑ i ∈ range k, ‖w i‖ := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ‖w i‖) k]
    simp only [hwv]
  have hw : ∑ i ∈ range k, w i = 0 := by
    have := hsum id
    simp only [id] at this
    rw [← this]; exact wed_100
  have h_loc_876 : ∑ j, ∑ i with i < j, (star (v i) * v j).im
      = ∑ j ∈ range k, (star (∑ i ∈ range j, w i) * w j).im := by
    have inner : ∀ j : Fin k, ∑ i with i < j, (star (v i) * v j).im
        = (star (∑ i ∈ range (j : ℕ), w i) * w j).im := by
      intro j
      rw [star_sum, sum_mul, Complex.im_sum, sum_filter]
      have hr : ∑ i ∈ range (j : ℕ), (star (w i) * w j).im
          = ∑ i ∈ range k, if i < (j : ℕ) then (star (w i) * w j).im else 0 := by
        rw [← sum_filter]
        congr 1
        ext i
        simp only [mem_filter, mem_range]
        have := j.isLt
        omega
      rw [hr, ← Fin.sum_univ_eq_sum_range
        (fun i => if i < (j : ℕ) then (star (w i) * w j).im else 0) k]
      refine sum_congr rfl fun i _ => ?_
      simp only [hwv, Fin.lt_def]
    simp only [inner]
    exact Fin.sum_univ_eq_sum_range (fun j => (star (∑ i ∈ range j, w i) * w j).im) k
  have hconj : ∑ j ∈ range k, (star (∑ i ∈ range j, star (w i)) * star (w j)).im
      = -∑ j ∈ range k, (star (∑ i ∈ range j, w i) * w j).im := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← star_sum, star_star, ← Complex.conj_im, map_mul, Complex.star_def, Complex.conj_conj]
  have hpos := polygon_isoperimetric w k hw
  have hneg := polygon_isoperimetric (fun i => star (w i)) k (by rw [← star_sum, hw, star_zero])
  simp only [norm_star] at hneg
  rw [hconj] at hneg
  rw [h_loc_876, hnorm]
  rcases abs_cases (∑ j ∈ range k, (star (∑ i ∈ range j, w i) * w j).im) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rw [h] <;> nlinarith [pi_pos]

end w_arith.PolynomialLinearAlgebra_1.Order
