import P.CoefficientBoundOfAlgebraicIndependenc_M22060

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.FiniteScaleParameters

open Module

namespace index

variable {N : Type} [AddCommGroup N] [Module ℚ N]

lemma bilinear_rat_smul_left (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (r : ℚ) (x y : N) :
    B (r • x) y = (r : ℝ) * B x y := by
  rw [map_smul, LinearMap.smul_apply, Rat.smul_def]

lemma bilinear_smul_right (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (r : ℚ) (x y : N) :
    B x (r • y) = (r : ℝ) * B x y := by
  rw [map_smul, Rat.smul_def]

lemma trace_pair_decomposition (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (r : ℚ) (z x y : N) :
    B z (x + r • y) = B z x + (r : ℝ) * B z y := by
  rw [map_add, bilinear_smul_right]

lemma symmetric_form_add_smul_self (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (hs : ∀ D D', B D D' = B D' D) (r : ℚ) (x y : N) :
    B (x + r • y) (x + r • y) = B x x + 2 * (r : ℝ) * B x y + (r : ℝ) ^ 2 * B y y := by
  simp only [map_add, LinearMap.add_apply, bilinear_rat_smul_left, bilinear_smul_right]
  rw [hs y x]
  ring

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] (Z : RankLevelSizeBounds K W N)

lemma ramification_index_pos (int_109 : Z.EquivariantRadialContraction) : 0 < Z.B Z.f Z.H := by
  rcases int_109.cont_diff_and_polynomial_of_linear_generators.2.lt_or_eq with h | h
  · exact h
  · have := int_109.congruence_orbit_bound Z.H h.symm
    linarith [int_109.cont_diff_and_polynomial_of_linear_generators.1]

lemma quadratic_form_comparison (int_109 : Z.EquivariantRadialContraction) (s : ℝ) (hs : 0 ≤ s) (D : N) :
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * Z.B D D ≤ (Z.B Z.H D + s * Z.B Z.f D) ^ 2 := by
  have he := ramification_index_pos Z int_109
  obtain ⟨t, ht⟩ := int_109.rat D
  obtain ⟨p, hp⟩ := int_109.rat Z.H
  have hp0 : (p : ℝ) ≠ 0 := by rw [← hp]; exact he.ne'
  set r : ℚ := t / p with hr
  have trace_bound_of_entry_bounds : (t : ℝ) = (r : ℝ) * p := by
    rw [hr, Rat.cast_div]; field_simp
  have hf : Z.B Z.f (D + (-r) • Z.H) = 0 := by
    rw [trace_pair_decomposition, ht, hp, trace_bound_of_entry_bounds]; push_cast; ring
  have ha := int_109.congruence_orbit_bound _ hf
  rw [symmetric_form_add_smul_self Z.B int_109.symm] at ha
  have hb := trace_pair_decomposition Z.B (-r) Z.H D Z.H
  rw [int_109.symm D Z.H] at ha
  rw [ht, trace_bound_of_entry_bounds, ← hp]
  push_cast at ha
  have hh : 0 ≤ Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H := by nlinarith [int_109.cont_diff_and_polynomial_of_linear_generators.1]
  nlinarith [sq_nonneg (Z.B Z.H D - r * Z.B Z.H Z.H - r * s * Z.B Z.f Z.H),
    mul_nonneg hh (by linarith : 0 ≤ -(Z.B D D + 2 * (-(r : ℝ)) * Z.B Z.H D
      + (-(r : ℝ)) ^ 2 * Z.B Z.H Z.H))]

lemma con_100 (int_109 : Z.EquivariantRadialContraction) (P D : N) (hP : 0 < Z.B P P) (hfP : 0 < Z.B Z.f P)
    (hD : 0 < Z.B D D) (h_loc_22298 : 0 ≤ Z.B P D) : 0 < Z.B Z.f D := by
  obtain ⟨t, ht⟩ := int_109.rat D
  obtain ⟨p, hp⟩ := int_109.rat P
  rcases lt_trichotomy (Z.B Z.f D) 0 with h | h | h
  · have hp0 : (p : ℝ) ≠ 0 := by rw [← hp]; exact hfP.ne'
    set r : ℚ := -t / p with hr
    have hrp : (r : ℝ) * p = -t := by rw [hr, Rat.cast_div]; field_simp; push_cast; ring
    have hr0 : 0 < (r : ℝ) := by
      rw [hr, Rat.cast_div]; push_cast
      exact div_pos (by rw [← ht]; linarith) (by rw [← hp]; exact hfP)
    have hf : Z.B Z.f (D + r • P) = 0 := by
      rw [trace_pair_decomposition, ht, hp]; linarith
    have hE := int_109.congruence_orbit_bound _ hf
    rw [symmetric_form_add_smul_self Z.B int_109.symm, int_109.symm D P] at hE
    nlinarith [mul_pos hr0 hr0, mul_nonneg hr0.le h_loc_22298]
  · have := int_109.congruence_orbit_bound D h
    linarith
  · exact h

lemma splitting_height_term_nonneg (int_109 : Z.EquivariantRadialContraction) (D : N) : 0 ≤ q Z D := by
  have := quadratic_form_comparison Z int_109 0 le_rfl D
  unfold q
  simp only [mul_zero, zero_mul, add_zero] at this
  linarith

def cont_diff_and_polynomial_of_linear_generators (x y : N) : ℝ := Z.B Z.H x * Z.B Z.H y - Z.B Z.H Z.H * Z.B x y

lemma quadratic_add_rat_smul (int_109 : Z.EquivariantRadialContraction) (r : ℚ) (x y : N) :
    q Z (x + r • y) = q Z y * ((r : ℝ) * r) + 2 * cont_diff_and_polynomial_of_linear_generators Z x y * r + q Z x := by
  unfold q cont_diff_and_polynomial_of_linear_generators
  rw [symmetric_form_add_smul_self Z.B int_109.symm, trace_pair_decomposition]
  ring

lemma exists_uniform_bound_of_small_sq_integral (int_109 : Z.EquivariantRadialContraction) (x y : N) : cont_diff_and_polynomial_of_linear_generators Z x y ^ 2 ≤ q Z x * q Z y := by
  have key : ∀ r : ℝ, 0 ≤ q Z y * (r * r) + 2 * cont_diff_and_polynomial_of_linear_generators Z x y * r + q Z x := by
    intro r
    refine Rat.denseRange_cast.induction_on r ?_ ?_
    · exact isClosed_le continuous_const (by fun_prop)
    · intro a
      rw [← quadratic_add_rat_smul Z int_109]
      exact splitting_height_term_nonneg Z int_109 _
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

lemma quadratic_form_add_le_1 (int_109 : Z.EquivariantRadialContraction) (x y : N) (u v : ℝ) (hu : 0 ≤ u) (wed_100 : 0 ≤ v)
    (hx : q Z x ≤ u ^ 2) (hy : q Z y ≤ v ^ 2) : q Z (x + y) ≤ (u + v) ^ 2 := by
  have e := quadratic_add_rat_smul Z int_109 1 x y
  simp only [one_smul, Rat.cast_one, mul_one] at e
  have hc := exists_uniform_bound_of_small_sq_integral Z int_109 x y
  have hxy : q Z x * q Z y ≤ u ^ 2 * v ^ 2 :=
    mul_le_mul hx hy (splitting_height_term_nonneg Z int_109 y) (sq_nonneg u)
  have huv : 0 ≤ u * v := mul_nonneg hu wed_100
  have hb : cont_diff_and_polynomial_of_linear_generators Z x y ≤ u * v := by
    rcases le_or_gt (cont_diff_and_polynomial_of_linear_generators Z x y) (u * v) with h | h
    · exact h
    · nlinarith
  rw [e]
  nlinarith

lemma pol_100 (int_109 : Z.EquivariantRadialContraction) : ∀ (m : ℕ) (D : Fin m → N) (b : Fin m → ℝ),
    (∀ i, 0 ≤ b i ∧ q Z (D i) ≤ b i ^ 2) → q Z (∑ i, D i) ≤ (∑ i, b i) ^ 2 := by
  intro m
  induction m with
  | zero => intro D b _; simp [q]
  | succ m ih =>
    intro D b hb
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact quadratic_form_add_le_1 Z int_109 _ _ _ _ (hb 0).1
      (Finset.sum_nonneg fun i _ => (hb i.succ).1) (hb 0).2
      (ih (fun i => D i.succ) (fun i => b i.succ) fun i => hb i.succ)

end index

theorem index : standard_monomial_index_condition := by
  intro K W N _ _ _ _ _ Z int_109
  exact ⟨index.ramification_index_pos Z int_109, index.quadratic_form_comparison Z int_109, index.con_100 Z int_109, index.pol_100 Z int_109⟩

end w_arith.ValuedFieldExtensions_5.FiniteScaleParameters
