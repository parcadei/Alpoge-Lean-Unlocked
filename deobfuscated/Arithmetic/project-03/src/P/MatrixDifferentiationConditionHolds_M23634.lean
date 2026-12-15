module
public import P.DifferentiableThetaValue_M84769
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix

private def directional_derivative_1 {g : ℕ} (κ : (Fin g → ℂ) → ℂ) (v z : Fin g → ℂ) : ℂ :=
  fderiv ℂ κ z v / κ z

private lemma exists_integral_period_coordinates {g K : ℕ} (hK : 0 < K) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) (z : Fin g → ℂ) :
    ∃ s t : Fin g → ℝ, s ∈ Set.Icc 0 1 ∧ t ∈ Set.Icc 0 1 ∧ ∃ p q : Fin g → ℤ,
      z = (K : ℂ) • (τ *ᵥ (fun j => (s j : ℂ)) + fun j => (t j : ℂ)) +
        (K : ℂ) • weierstrass_uniformization_point τ p q := by
  obtain ⟨-, hpos⟩ := hτ
  set u : Fin g → ℂ := (K : ℂ)⁻¹ • z with hu
  obtain ⟨S, hS⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hpos.isUnit (fun j => (u j).im)
  set T : Fin g → ℝ := fun j => (u j).re - ((τ.map Complex.re) *ᵥ S) j with hT
  have key : u = τ *ᵥ (fun j => (S j : ℂ)) + fun j => (T j : ℂ) := by
    funext j
    have h1 := congrFun hS j
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at h1
    apply Complex.ext
    · simp [hT, Matrix.mulVec, dotProduct, Complex.re_sum]
    · rw [← h1]; simp [Matrix.mulVec, dotProduct, Complex.im_sum]
  refine ⟨fun j => S j - ⌊S j⌋, fun j => T j - ⌊T j⌋, ?_, ?_, fun j => ⌊S j⌋, fun j => ⌊T j⌋, ?_⟩
  · exact ⟨fun j => by simp, fun j => by
      simp only [Pi.one_apply]; linarith [Int.lt_floor_add_one (S j)]⟩
  · exact ⟨fun j => by simp, fun j => by
      simp only [Pi.one_apply]; linarith [Int.lt_floor_add_one (T j)]⟩
  · have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    have hz : z = (K : ℂ) • u := by simp [hu, smul_smul, hK0]
    rw [hz, key, ← smul_add]
    congr 1
    funext j
    simp only [weierstrass_uniformization_point, Pi.add_apply, Matrix.mulVec, dotProduct]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring

private lemma bounded_range_of_siegel_periodic {g K : ℕ} (hK : 0 < K)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) {F : (Fin g → ℂ) → ℂ} (hF : Continuous F)
    (hper : ∀ (p q : Fin g → ℤ) z, F (z + (K : ℂ) • weierstrass_uniformization_point τ p q) = F z) :
    Bornology.IsBounded (Set.range F) := by
  set Φ : (Fin g → ℝ) × (Fin g → ℝ) → (Fin g → ℂ) := fun st =>
    (K : ℂ) • (τ *ᵥ (fun j => (st.1 j : ℂ)) + fun j => (st.2 j : ℂ)) with hΦ
  have h_cont_19 : Continuous Φ := by
    simp only [hΦ]
    fun_prop
  have hC : IsCompact ((F ∘ Φ) '' (Set.Icc (0 : Fin g → ℝ) 1 ×ˢ Set.Icc (0 : Fin g → ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image (hF.comp h_cont_19)
  refine hC.isBounded.subset ?_
  rintro _ ⟨z, rfl⟩
  obtain ⟨s, t, hs, ht, p, q, hz⟩ := exists_integral_period_coordinates hK hτ z
  exact ⟨(s, t), ⟨hs, ht⟩, by simp only [Function.comp_apply, hΦ, hz, hper]⟩

private lemma has_fderiv_at_add_const {g : ℕ} {κ : (Fin g → ℂ) → ℂ} (hκ : Differentiable ℂ κ)
    (w z : Fin g → ℂ) : HasFDerivAt (fun y => κ (y + w)) (fderiv ℂ κ (z + w)) z :=
  (hasFDerivAt_comp_add_right w).mpr (hκ (z + w)).hasFDerivAt

private lemma has_fderiv_at_sub_const {g : ℕ} {κ : (Fin g → ℂ) → ℂ} (hκ : Differentiable ℂ κ)
    (w z : Fin g → ℂ) : HasFDerivAt (fun y => κ (y - w)) (fderiv ℂ κ (z - w)) z := by
  simp only [sub_eq_add_neg]
  exact has_fderiv_at_add_const hκ (-w) z

private lemma quasiperiodic_derivative_translation {g K : ℕ} (hK : 0 < K) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) {κ : (Fin g → ℂ) → ℂ} (hκ : Differentiable ℂ κ) (h_loc_8506 : ∀ z, κ z ≠ 0)
    (hq : ∀ p q : Fin g → ℤ, ∃ (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ (z + (K : ℂ) • weierstrass_uniformization_point τ p q) = Complex.exp (a ⬝ᵥ z + c) * κ z)
    (w : Fin g → ℂ) : ∃ C : ℂ, ∀ z, κ (z + w) * κ (z - w) = C * κ z ^ 2 := by
  set G : (Fin g → ℂ) → ℂ := fun z => κ (z + w) * κ (z - w) / κ z ^ 2 with hG
  have h_loc_19712 : Differentiable ℂ G := by
    intro z
    simp only [hG]
    have h2 : κ z ^ 2 ≠ 0 := pow_ne_zero _ (h_loc_8506 z)
    fun_prop (disch := exact h2)
  have hper : ∀ (p q : Fin g → ℤ) z, G (z + (K : ℂ) • weierstrass_uniformization_point τ p q) = G z := by
    intro p q z
    obtain ⟨a, c, h⟩ := hq p q
    have e1 : z + (K : ℂ) • weierstrass_uniformization_point τ p q + w = (z + w) + (K : ℂ) • weierstrass_uniformization_point τ p q := by
      abel
    have e2 : z + (K : ℂ) • weierstrass_uniformization_point τ p q - w = (z - w) + (K : ℂ) • weierstrass_uniformization_point τ p q := by
      abel
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Complex.exp (a ⬝ᵥ (z + w) + c) * Complex.exp (a ⬝ᵥ (z - w) + c) =
        Complex.exp (a ⬝ᵥ z + c) ^ 2 := by
      rw [← Complex.exp_add, sq, ← Complex.exp_add]
      congr 1
      simp only [dotProduct_add, dotProduct_sub]
      ring
    simp only [hG]
    rw [e1, e2, h, h, h, mul_pow, ← parabolic_lie_automorphism_exp_of_nilpotent_ad]
    have h0 := Complex.exp_ne_zero (a ⬝ᵥ (z + w) + c)
    have h_loc_23187 := Complex.exp_ne_zero (a ⬝ᵥ (z - w) + c)
    have h3 := h_loc_8506 z
    field_simp
  have hb := bounded_range_of_siegel_periodic hK hτ h_loc_19712.continuous hper
  refine ⟨G 0, fun z => ?_⟩
  have h := h_loc_19712.apply_eq_apply_of_bounded hb z 0
  rw [← h]
  simp only [hG]
  have h3 := h_loc_8506 z
  field_simp

private lemma directional_derivative_midpoint_identity {g : ℕ} {κ : (Fin g → ℂ) → ℂ} (hκ : Differentiable ℂ κ)
    (h_loc_8506 : ∀ z, κ z ≠ 0) {w : Fin g → ℂ} {C : ℂ}
    (hC : ∀ z, κ (z + w) * κ (z - w) = C * κ z ^ 2) (v z : Fin g → ℂ) :
    directional_derivative_1 κ v (z + w) + directional_derivative_1 κ v (z - w) = 2 * directional_derivative_1 κ v z := by
  have h1 := (has_fderiv_at_add_const hκ w z).fun_mul (has_fderiv_at_sub_const hκ w z)
  have h_loc_24996 : (fun y => κ (y + w) * κ (y - w)) = fun y => C * (κ y * κ y) := by
    funext y; rw [hC y, sq]
  rw [h_loc_24996] at h1
  have h2 := ((hκ z).hasFDerivAt.fun_mul (hκ z).hasFDerivAt).const_mul C
  have E := congrArg (fun L => L v) (h1.unique h2)
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul] at E
  have hzw := h_loc_8506 (z + w)
  have h_loc_14673 := h_loc_8506 (z - w)
  have hz := h_loc_8506 z
  have h_loc_13822 := hC z
  simp only [directional_derivative_1]
  field_simp
  linear_combination (κ z) * E - 2 * fderiv ℂ κ z v * h_loc_13822

private lemma sub_zero_additive_of_midpoint {g : ℕ} {ℓ : (Fin g → ℂ) → ℂ}
    (blo_104 : ∀ z w, ℓ (z + w) + ℓ (z - w) = 2 * ℓ z) (u v : Fin g → ℂ) :
    ℓ (u + v) - ℓ 0 = (ℓ u - ℓ 0) + (ℓ v - ℓ 0) := by
  set h : Fin g → ℂ := (2 : ℂ)⁻¹ • (u + v)
  set k : Fin g → ℂ := (2 : ℂ)⁻¹ • (u - v)
  have e1 : h + k = u := by simp only [h, k]; module
  have e2 : h - k = v := by simp only [h, k]; module
  have spe_100 : h + h = u + v := by simp only [h]; module
  have complex_sequence_estimate := blo_104 h k
  have mutual_dependence_and_separation_1 := blo_104 h h
  rw [e1, e2] at complex_sequence_estimate
  rw [spe_100, sub_self] at mutual_dependence_and_separation_1
  linear_combination mutual_dependence_and_separation_1 - complex_sequence_estimate

private lemma centered_directional_derivative_real_smul {g : ℕ} {κ : (Fin g → ℂ) → ℂ} (hκ : Differentiable ℂ κ)
    (v : Fin g → ℂ)
    (blo_104 : ∀ z w, directional_derivative_1 κ v (z + w) + directional_derivative_1 κ v (z - w) = 2 * directional_derivative_1 κ v z)
    (r : ℝ) (y : Fin g → ℂ) :
    directional_derivative_1 κ v (r • y) - directional_derivative_1 κ v 0 = r * (directional_derivative_1 κ v y - directional_derivative_1 κ v 0) := by
  let f : (Fin g → ℂ) →+ ℂ := AddMonoidHom.mk' (fun z => directional_derivative_1 κ v z - directional_derivative_1 κ v 0)
    (sub_zero_additive_of_midpoint blo_104)
  have hm : Measurable f :=
    ((measurable_fderiv_apply_const ℂ κ v).div hκ.continuous.measurable).sub_const _
  have h := map_real_smul f (MeasureTheory.Measure.AddMonoidHom.continuous_of_measurable f hm) r y
  simpa [f, Complex.real_smul] using h

private lemma centered_directional_derivative_add {g : ℕ} {κ : (Fin g → ℂ) → ℂ} (hκ : Differentiable ℂ κ)
    (h_loc_8506 : ∀ z, κ z ≠ 0) (z : Fin g → ℂ)
    (log_height_add_le_of_finrank_le : ∀ y₁ y₂, directional_derivative_1 κ z (y₁ + y₂) - directional_derivative_1 κ z 0 =
      (directional_derivative_1 κ z y₁ - directional_derivative_1 κ z 0) + (directional_derivative_1 κ z y₂ - directional_derivative_1 κ z 0))
    (h_loc_17422 : ∀ (r : ℝ) y, directional_derivative_1 κ z (r • y) - directional_derivative_1 κ z 0 =
      r * (directional_derivative_1 κ z y - directional_derivative_1 κ z 0)) :
    directional_derivative_1 κ z (Complex.I • z) - directional_derivative_1 κ z 0 =
        Complex.I * (directional_derivative_1 κ z z - directional_derivative_1 κ z 0) ∧
      κ z = κ 0 *
        Complex.exp (directional_derivative_1 κ z 0 + (directional_derivative_1 κ z z - directional_derivative_1 κ z 0) / 2) := by
  set α := directional_derivative_1 κ z 0
  set m : (Fin g → ℂ) → ℂ := fun y => directional_derivative_1 κ z y - α with hm
  set β₁ := m z
  set β₂ := m (Complex.I • z)
  set h : ℂ → ℂ := fun s => κ (s • z) with hh
  have h_le_545 : ∀ s, HasDerivAt h (fderiv ℂ κ (s • z) z) s := by
    intro s
    have := (hκ (s • z)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).smul_const z)
    rw [one_smul] at this
    exact this
  have hsplit : ∀ s : ℂ, m (s • z) = s.re * β₁ + s.im * β₂ := by
    intro s
    have e : s • z = (s.re : ℝ) • z + (s.im : ℝ) • (Complex.I • z) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
    rw [e]
    simp only [hm] at log_height_add_le_of_finrank_le h_loc_17422 ⊢
    rw [log_height_add_le_of_finrank_le, h_loc_17422, h_loc_17422]
  have has_deriv_at_radial_eval : ∀ s, fderiv ℂ κ (s • z) z = h s * (α + (s.re * β₁ + s.im * β₂)) := by
    intro s
    rw [← hsplit s]
    have h0 := h_loc_8506 (s • z)
    simp only [hm, hh, α, directional_derivative_1]
    field_simp
    ring
  have hdiff : Differentiable ℂ h := fun s => (h_le_545 s).differentiableAt
  have h_loc_11510 : (fun s : ℂ => s.re * β₁ + s.im * β₂) = fun s => deriv h s / h s - α := by
    funext s
    rw [(h_le_545 s).deriv, has_deriv_at_radial_eval s]
    have h0 : h s ≠ 0 := h_loc_8506 (s • z)
    field_simp
    ring
  have h_loc_19712 : DifferentiableAt ℂ (fun s : ℂ => s.re * β₁ + s.im * β₂) 0 := by
    rw [h_loc_11510]
    exact (((hdiff.analyticAt 0).deriv.differentiableAt).div (hdiff 0) (h_loc_8506 _)).sub_const α
  obtain hG := h_loc_19712.hasDerivAt
  have twisted_real_part_cosine_bound : HasDerivAt (fun t : ℝ => (t : ℂ).re * β₁ + (t : ℂ).im * β₂)
      (deriv (fun s : ℂ => s.re * β₁ + s.im * β₂) 0) 0 := by
    simpa using hG.comp_ofReal (z := 0)
  have h_cont_6 : HasDerivAt (fun t : ℝ => (t : ℂ).re * β₁ + (t : ℂ).im * β₂) β₁ 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const β₁
    simpa using this
  have exists_normalized_moment_derivative := twisted_real_part_cosine_bound.unique h_cont_6
  have h_loc_17868 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I
  have has_fderiv_at_im_of_has_deriv_at : HasDerivAt ((fun s : ℂ => s.re * β₁ + s.im * β₂) ∘ fun t : ℝ => (t : ℂ) * Complex.I)
      (deriv (fun s : ℂ => s.re * β₁ + s.im * β₂) 0 * Complex.I) 0 := by
    have hG' : HasDerivAt (fun s : ℂ => s.re * β₁ + s.im * β₂)
        (deriv (fun s : ℂ => s.re * β₁ + s.im * β₂) 0) (((0 : ℝ) : ℂ) * Complex.I) := by
      simpa using hG
    exact hG'.comp (0 : ℝ) h_loc_17868
  have h_cont_127 : HasDerivAt ((fun s : ℂ => s.re * β₁ + s.im * β₂) ∘ fun t : ℝ => (t : ℂ) * Complex.I)
      β₂ 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const β₂
    convert this using 1
    all_goals first | (funext t; simp) | simp
  have has_deriv_at_linear_mul_difference := has_fderiv_at_im_of_has_deriv_at.unique h_cont_127
  have hβ : β₂ = Complex.I * β₁ := by rw [← has_deriv_at_linear_mul_difference, exists_normalized_moment_derivative, mul_comm]
  refine ⟨hβ, ?_⟩
  have h_le_3485 : ∀ s : ℂ, s.re * β₁ + s.im * β₂ = s * β₁ := by
    intro s
    rw [hβ]
    conv_rhs => rw [← Complex.re_add_im s]
    ring
  set φ : ℂ → ℂ := fun s => h s * Complex.exp (-(α * s + β₁ * s ^ 2 / 2)) with hφ
  have h_diff_31 : ∀ s, HasDerivAt φ 0 s := by
    intro s
    have hp : HasDerivAt (fun s : ℂ => -(α * s + β₁ * s ^ 2 / 2)) (-(α + β₁ * s)) s := by
      have h1 := (hasDerivAt_id s).const_mul α
      have h2 := ((hasDerivAt_id s).mul (hasDerivAt_id s)).const_mul β₁
      have h3 := (h1.add (h2.div_const 2)).neg
      convert h3 using 1
      all_goals first | (funext x; simp only [id, Pi.neg_apply, Pi.add_apply, Pi.mul_apply]; ring) |
        (simp only [id]; ring)
    have := (h_le_545 s).mul hp.cexp
    convert this using 1
    rw [has_deriv_at_radial_eval s, h_le_3485 s]
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (h_diff_31 s).differentiableAt)
    (fun s => (h_diff_31 s).deriv) 1 0
  have h_le_170 : φ 0 = κ 0 := by simp [hφ, hh]
  have hφ1 : φ 1 = κ z * Complex.exp (-(α + β₁ / 2)) := by
    simp only [hφ, hh, one_smul, one_pow, mul_one]
  rw [h_le_170, hφ1] at hc
  have hx : -(α + β₁ / 2) + (α + (directional_derivative_1 κ z z - α) / 2) = 0 := by
    simp only [β₁, hm]; ring
  rw [← hc, mul_assoc, ← Complex.exp_add, hx, Complex.exp_zero, mul_one]

private lemma imaginary_linearity_of_diagonal_identity {g : ℕ} {b : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    (hl : ∀ y₁ y₂ x, b (y₁ + y₂) x = b y₁ x + b y₂ x)
    (hr : ∀ y x₁ x₂, b y (x₁ + x₂) = b y x₁ + b y x₂)
    (hs : ∀ (c : ℂ) y x, b y (c • x) = c * b y x)
    (hd : ∀ x, b (Complex.I • x) x = Complex.I * b x x) (x y : Fin g → ℂ) :
    b (Complex.I • y) x = Complex.I * b y x := by
  have h0 : ∀ x, b 0 x = 0 := by
    intro x
    have := hl 0 0 x
    rw [add_zero] at this
    linear_combination -this
  have hneg : ∀ y x, b (-y) x = -b y x := by
    intro y x
    have := hl y (-y) x
    rw [add_neg_cancel, h0] at this
    linear_combination -this
  have h_loc_18809 : Complex.I • Complex.I • x = -x := by rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have decode_assignment := hd (x + y)
  have E2 := hd (Complex.I • x + y)
  simp only [smul_add, h_loc_18809, hl, hr, hneg, hs] at decode_assignment E2
  have hx := hd x
  have hy := hd y
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (1 / 2 : ℂ) * (decode_assignment - hx - hy) - (Complex.I / 2) * (E2 - hx - hy) +
    (1 / 2 : ℂ) * (b (Complex.I • y) x - b (Complex.I • x) y - Complex.I * b y x -
      Complex.I * b (Complex.I • x) x) * hI

private lemma complex_smul_left_of_imaginary_linearity {g : ℕ} {b : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    (hl : ∀ y₁ y₂ x, b (y₁ + y₂) x = b y₁ x + b y₂ x)
    (h_loc_17422 : ∀ (r : ℝ) y x, b (r • y) x = r * b y x)
    (hI : ∀ y x, b (Complex.I • y) x = Complex.I * b y x) (c : ℂ) (y x : Fin g → ℂ) :
    b (c • y) x = c * b y x := by
  have e : c • y = (c.re : ℝ) • y + (c.im : ℝ) • (Complex.I • y) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  rw [e, hl, h_loc_17422, h_loc_17422, hI]
  conv_rhs => rw [← Complex.re_add_im c]
  ring

theorem matrix_differentiation_condition_holds : exists_quadratic_exponential_representation := by
  intro g K τ κ hK hτ hκ h_loc_8506 hq
  choose C hC using quasiperiodic_derivative_translation hK hτ hκ h_loc_8506 hq
  have blo_104 : ∀ v z w,
      directional_derivative_1 κ v (z + w) + directional_derivative_1 κ v (z - w) = 2 * directional_derivative_1 κ v z :=
    fun v z w => directional_derivative_midpoint_identity hκ h_loc_8506 (hC w) v z
  set b : (Fin g → ℂ) → (Fin g → ℂ) → ℂ := fun y x => directional_derivative_1 κ x y - directional_derivative_1 κ x 0
    with hb
  have hl : ∀ y₁ y₂ x, b (y₁ + y₂) x = b y₁ x + b y₂ x := fun y₁ y₂ x =>
    sub_zero_additive_of_midpoint (blo_104 x) y₁ y₂
  have h_loc_17422 : ∀ (r : ℝ) y x, b (r • y) x = r * b y x := fun r y x =>
    centered_directional_derivative_real_smul hκ x (blo_104 x) r y
  have hr : ∀ y x₁ x₂, b y (x₁ + x₂) = b y x₁ + b y x₂ := by
    intro y x₁ x₂
    simp only [hb, directional_derivative_1, map_add, add_div]
    ring
  have hs : ∀ (c : ℂ) y x, b y (c • x) = c * b y x := by
    intro c y x
    simp only [hb, directional_derivative_1, map_smul, smul_eq_mul, mul_div_assoc]
    ring
  have h_loc_17868 := fun z => centered_directional_derivative_add hκ h_loc_8506 z (fun y₁ y₂ => hl y₁ y₂ z) (fun r y => h_loc_17422 r y z)
  have hI : ∀ y x, b (Complex.I • y) x = Complex.I * b y x := fun y x =>
    imaginary_linearity_of_diagonal_identity hl hr hs (fun x => (h_loc_17868 x).1) x y
  have exists_bounded_automorphy_factor_1 := complex_smul_left_of_imaginary_linearity hl h_loc_17422 hI
  let polar_bilinear_form : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ b hl
    (fun c y x => by rw [exists_bounded_automorphy_factor_1, smul_eq_mul]) hr (fun c y x => by rw [hs, smul_eq_mul])
  set e : Fin g → Fin g → ℂ := fun i j => if i = j then 1 else 0 with he
  refine ⟨fun i j => b (e i) (e j) / 2, fun i => fderiv ℂ κ 0 (e i) / κ 0, Complex.log (κ 0),
    fun z => ?_⟩
  have h1 : b z z = ∑ j, z j * b z (e j) := by
    have := LinearMap.pi_apply_eq_sum_univ (polar_bilinear_form z) z
    simpa [polar_bilinear_form, he] using this
  have h2 : ∀ j, b z (e j) = ∑ i, z i * b (e i) (e j) := by
    intro j
    have := LinearMap.pi_apply_eq_sum_univ (polar_bilinear_form.flip (e j)) z
    simpa [polar_bilinear_form, he] using this
  have h_loc_13741 : z ⬝ᵥ (fun i j => b (e i) (e j) / 2) *ᵥ z = b z z / 2 := by
    rw [h1]
    simp only [h2, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have coefficient_linear_map_3 : fderiv ℂ κ 0 z = ∑ i, z i * fderiv ℂ κ 0 (e i) := by
    have := LinearMap.pi_apply_eq_sum_univ (fderiv ℂ κ 0 : (Fin g → ℂ) →ₗ[ℂ] ℂ) z
    simpa [he] using this
  have ha : (fun i => fderiv ℂ κ 0 (e i) / κ 0) ⬝ᵥ z = directional_derivative_1 κ z 0 := by
    simp only [directional_derivative_1, coefficient_linear_map_3, dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [(h_loc_17868 z).2, h_loc_13741, ha]
  simp only [hb, Complex.exp_add, Complex.exp_log (h_loc_8506 0)]
  ring

end w_arith.AbelianHeights_1
