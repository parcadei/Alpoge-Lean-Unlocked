module
public import P.ExtensionDegreeCondition_M52356

@[expose] public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

open ComplexConjugate

private lemma inversion_coordinate_identity {a b g₁ g₂ : ℝ} (hn : a * a + b * b ≠ 0)
    (hg : g₁ * g₁ + g₂ * g₂ ≠ 0) (h : a * a + b * b = 2 * (a * g₁ + b * g₂)) :
    a / (a * a + b * b) = (g₁ * b - g₂ * a) / ((a * a + b * b) * (g₁ * g₁ + g₂ * g₂)) * -g₂ +
        g₁ / (2 * (g₁ * g₁ + g₂ * g₂)) ∧
      b / (a * a + b * b) = (g₁ * b - g₂ * a) / ((a * a + b * b) * (g₁ * g₁ + g₂ * g₂)) * g₁ +
        g₂ / (2 * (g₁ * g₁ + g₂ * g₂)) := by
  have hs : a * g₁ + b * g₂ ≠ 0 := fun h₀ => hn (by rw [h, h₀, mul_zero])
  have hg' : g₁ ^ 2 + g₂ ^ 2 ≠ 0 := by rwa [sq, sq]
  rw [h]
  constructor <;> field_simp <;> ring

private lemma determinant_eq_scaled_displacement {a b n v₁ v₂ r p₁ p₂ o₁ o₂ : ℝ} (hn : n ≠ 0)
    (h₁ : o₁ + a / n = r * v₁ + p₁) (h₂ : o₂ + b / n = r * v₂ + p₂) :
    a * v₂ - b * v₁ = ((p₁ - o₁) * v₂ - (p₂ - o₂) * v₁) * n := by
  have e₁ : p₁ - o₁ = a / n - r * v₁ := by linarith
  have e₂ : p₂ - o₂ = b / n - r * v₂ := by linarith
  rw [e₁, e₂]
  field_simp
  ring

private lemma parallel_vector_eq_projection {a b v₁ v₂ : ℝ} (wed_100 : v₁ * v₁ + v₂ * v₂ ≠ 0)
    (h : a * v₂ - b * v₁ = 0) :
    a = (a * v₁ + b * v₂) / (v₁ * v₁ + v₂ * v₂) * v₁ ∧
      b = (a * v₁ + b * v₂) / (v₁ * v₁ + v₂ * v₂) * v₂ := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff wed_100, eq_div_iff wed_100]
  exact ⟨by linear_combination v₂ * h, by linear_combination -v₁ * h⟩

private lemma inversion_circle_equation {a b v₁ v₂ k : ℝ} (hk : k ≠ 0)
    (h : a * v₂ - b * v₁ = k * (a * a + b * b)) :
    (a - v₂ / (2 * k)) * (a - v₂ / (2 * k)) + (b - -v₁ / (2 * k)) * (b - -v₁ / (2 * k)) =
      v₂ / (2 * k) * (v₂ / (2 * k)) + -v₁ / (2 * k) * (-v₁ / (2 * k)) := by
  have e : (a - v₂ / (2 * k)) * (a - v₂ / (2 * k)) + (b - -v₁ / (2 * k)) * (b - -v₁ / (2 * k)) -
      (v₂ / (2 * k) * (v₂ / (2 * k)) + -v₁ / (2 * k) * (-v₁ / (2 * k))) =
      (a * a + b * b) - (a * v₂ - b * v₁) / k := by ring
  rw [h, mul_div_cancel_left₀ _ hk, sub_self] at e
  exact sub_eq_zero.mp e

private def centered_complex_map (O z : ℂ) : ℂ := O + (conj (z - O))⁻¹

private lemma centered_map_involutive (O z : ℂ) : centered_complex_map O (centered_complex_map O z) = z := by
  simp [centered_complex_map]

private lemma centered_map_injective (O : ℂ) : Function.Injective (centered_complex_map O) :=
  Function.LeftInverse.injective (centered_map_involutive O)

private lemma centered_complex_map_re (O z : ℂ) :
    (centered_complex_map O z).re = O.re + (z.re - O.re) /
      ((z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im)) := by
  rw [centered_complex_map, Complex.add_re, Complex.inv_re, Complex.normSq_conj, Complex.conj_re,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im]

private lemma centered_complex_map_im (O z : ℂ) :
    (centered_complex_map O z).im = O.im + (z.im - O.im) /
      ((z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im)) := by
  rw [centered_complex_map, Complex.add_im, Complex.inv_im, Complex.normSq_conj, Complex.conj_im, neg_neg,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im]

private lemma squared_distance_ne_zero {O z : ℂ} (hz : z ≠ O) :
    (z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im) ≠ 0 := by
  have h := Complex.normSq_eq_zero.not.mpr (sub_ne_zero.mpr hz)
  rwa [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h

private lemma centered_inversion_distance {O z w : ℂ} (hz : z ≠ O) (hw : w ≠ O) :
    ‖centered_complex_map O z - centered_complex_map O w‖ = ‖z - w‖ / (‖z - O‖ * ‖w - O‖) := by
  have hz' : conj (z - O) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hz)
  have hw' : conj (w - O) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hw)
  rw [centered_complex_map, centered_complex_map, add_sub_add_left_eq_sub, inv_sub_inv hz' hw', ← map_sub, ← map_mul,
    norm_div, Complex.norm_conj, Complex.norm_conj, norm_mul, sub_sub_sub_cancel_right,
    norm_sub_rev w z]

private lemma centered_inversion_circle_to_line {O c z : ℂ} (hz : z ≠ O) (hc : ‖z - c‖ = ‖O - c‖) :
    ∃ r : ℝ, centered_complex_map O z =
      r * (Complex.I * (c - O)) + (O + (c - O) / ((2 * Complex.normSq (c - O) : ℝ) : ℂ)) := by
  have hn := squared_distance_ne_zero hz
  have h_loc_16330 : (z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im) =
      2 * ((z.re - O.re) * (c.re - O.re) + (z.im - O.im) * (c.im - O.im)) := by
    have h := congrArg (· ^ 2) hc
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h
    linear_combination h
  have hg : (c.re - O.re) * (c.re - O.re) + (c.im - O.im) * (c.im - O.im) ≠ 0 := by
    intro h
    have h₁ : c.re - O.re = 0 := by
      nlinarith [mul_self_nonneg (c.re - O.re), mul_self_nonneg (c.im - O.im)]
    have h₂ : c.im - O.im = 0 := by
      nlinarith [mul_self_nonneg (c.re - O.re), mul_self_nonneg (c.im - O.im)]
    apply hn
    rw [h_loc_16330, h₁, h₂]
    ring
  obtain ⟨h₁, h₂⟩ := inversion_coordinate_identity hn hg h_loc_16330
  refine ⟨((c.re - O.re) * (z.im - O.im) - (c.im - O.im) * (z.re - O.re)) /
    (((z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im)) *
      ((c.re - O.re) * (c.re - O.re) + (c.im - O.im) * (c.im - O.im))), ?_⟩
  apply Complex.ext
  · simp only [centered_complex_map_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofReal_re, Complex.sub_re,
      Complex.sub_im, Complex.normSq_apply]
    linear_combination h₁
  · simp only [centered_complex_map_im, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.normSq_apply]
    linear_combination h₂

private lemma collinear_or_cospherical_of_inversion {O : ℂ} {U A : Set ℂ}
    (hA : Collinear ℝ A) (hU : ∀ z ∈ U, z ≠ O → centered_complex_map O z ∈ A) :
    Collinear ℝ U ∨ EuclideanGeometry.Cospherical U := by
  obtain ⟨p, v, hp⟩ := (collinear_iff_exists_forall_eq_smul_vadd A).1 hA
  have hU' : ∀ z ∈ U, z ≠ O → ∃ r : ℝ, centered_complex_map O z = r * v + p := fun z hz h_mem_1253 => by
    obtain ⟨r, hr⟩ := hp _ (hU z hz h_mem_1253)
    exact ⟨r, by rw [hr, vadd_eq_add, Complex.real_smul]⟩
  rcases eq_or_ne v 0 with rfl | wed_100
  · refine Or.inl ((collinear_pair ℝ O (centered_complex_map O p)).subset fun z hz => ?_)
    by_cases h_mem_1253 : z = O
    · exact Or.inl h_mem_1253
    obtain ⟨r, hr⟩ := hU' z hz h_mem_1253
    rw [mul_zero, zero_add] at hr
    refine Or.inr ?_
    rw [← hr, centered_map_involutive]
    exact Set.mem_singleton z
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (p.re - O.re) * v.im - (p.im - O.im) * v.re := ⟨_, rfl⟩
  have h_loc_4251 : ∀ z ∈ U, (z.re - O.re) * v.im - (z.im - O.im) * v.re =
      k * ((z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im)) := fun z hz => by
    by_cases h_mem_1253 : z = O
    · simp [h_mem_1253]
    obtain ⟨r, hr⟩ := hU' z hz h_mem_1253
    have h₁ := congrArg Complex.re hr
    have h₂ := congrArg Complex.im hr
    simp only [centered_complex_map_re, centered_complex_map_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h₁ h₂
    rw [hk]
    linear_combination determinant_eq_scaled_displacement (squared_distance_ne_zero h_mem_1253) h₁ h₂
  have h_loc_21870 : v.re * v.re + v.im * v.im ≠ 0 := by
    have h := Complex.normSq_eq_zero.not.mpr wed_100
    rwa [Complex.normSq_apply] at h
  rcases eq_or_ne k 0 with hk₀ | hk₀
  · refine Or.inl ((collinear_iff_exists_forall_eq_smul_vadd U).2 ⟨O, v, fun z hz => ?_⟩)
    have h := h_loc_4251 z hz
    rw [hk₀, zero_mul] at h
    obtain ⟨h₁, h₂⟩ := parallel_vector_eq_projection h_loc_21870 h
    refine ⟨((z.re - O.re) * v.re + (z.im - O.im) * v.im) / (v.re * v.re + v.im * v.im), ?_⟩
    rw [vadd_eq_add, Complex.real_smul]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination h₁
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination h₂
  · refine Or.inr ⟨O + ⟨v.im / (2 * k), -v.re / (2 * k)⟩,
      ‖(⟨v.im / (2 * k), -v.re / (2 * k)⟩ : ℂ)‖, fun z hz => ?_⟩
    have h := inversion_circle_equation hk₀ (h_loc_4251 z hz)
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
      Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
    linear_combination h

theorem complex_polynomial_estimate : multivariate_coefficient_condition_2 := by
  intro B hL S T hS hTS hB hT
  have hB' : (B : ℕ∞) < T.encard := lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_succ B)) hB
  rcases hT with hT | ⟨c, ρ, hc⟩
  · obtain ⟨T', h_arg_11975, hcard, hT'⟩ := hL S T hS hTS hB' hT
    exact ⟨T', h_arg_11975, hcard, Or.inl hT'⟩
  obtain ⟨O, h_loc_22810⟩ := Set.nonempty_of_encard_ne_zero (pos_of_gt hB').ne'
  have h_loc_13705 := hTS h_loc_22810
  have log_height_rat_cast_le_1 : complex_set_condition_1 (centered_complex_map O '' (S \ {O})) := by
    rintro _ ⟨z, ⟨h_mem_158, h_mem_1253⟩, rfl⟩ _ ⟨w, ⟨h_loc_23872, h_loc_8144⟩, rfl⟩
    obtain ⟨q, hq⟩ := hS z h_mem_158 w h_loc_23872
    obtain ⟨q₁, hq₁⟩ := hS z h_mem_158 O h_loc_13705
    obtain ⟨q₂, hq₂⟩ := hS w h_loc_23872 O h_loc_13705
    refine ⟨q / (q₁ * q₂), ?_⟩
    rw [centered_inversion_distance h_mem_1253 h_loc_8144, hq, hq₁, hq₂]
    push_cast
    rfl
  have h_loc_17868 : Collinear ℝ (centered_complex_map O '' (T \ {O})) := by
    refine (collinear_iff_exists_forall_eq_smul_vadd _).2
      ⟨O + (c - O) / ((2 * Complex.normSq (c - O) : ℝ) : ℂ), Complex.I * (c - O), ?_⟩
    rintro _ ⟨z, ⟨h_loc_16434, h_mem_1253⟩, rfl⟩
    have bounded_integral_weighted_coeff : ‖z - c‖ = ‖O - c‖ := by
      rw [← Complex.dist_eq, ← Complex.dist_eq, hc z h_loc_16434, hc O h_loc_22810]
    obtain ⟨r, hr⟩ := centered_inversion_circle_to_line h_mem_1253 bounded_integral_weighted_coeff
    exact ⟨r, by rw [hr, vadd_eq_add, Complex.real_smul]⟩
  have hcard : (B : ℕ∞) < (centered_complex_map O '' (T \ {O})).encard := by
    rw [(centered_map_injective O).encard_image]
    refine lt_of_not_ge fun h => hB.not_ge ?_
    rw [← Set.encard_sdiff_singleton_add_one h_loc_22810]
    push_cast
    gcongr
  obtain ⟨T'', h_arg_12506, h_arg_11777, hT''⟩ :=
    hL _ _ log_height_rat_cast_le_1 (Set.image_mono fun z hz => ⟨hTS hz.1, hz.2⟩) hcard h_loc_17868
  refine ⟨{z ∈ S | z = O ∨ centered_complex_map O z ∈ T''}, fun z hz => hz.1, ?_,
    collinear_or_cospherical_of_inversion hT'' fun z hz h_mem_1253 => hz.2.resolve_left h_mem_1253⟩
  calc (S \ {z ∈ S | z = O ∨ centered_complex_map O z ∈ T''}).encard
      = (centered_complex_map O '' (S \ {z ∈ S | z = O ∨ centered_complex_map O z ∈ T''})).encard :=
        ((centered_map_injective O).encard_image _).symm
    _ ≤ (centered_complex_map O '' (S \ {O}) \ T'').encard := by
      refine Set.encard_le_encard ?_
      rintro _ ⟨z, ⟨h_mem_158, hz⟩, rfl⟩
      obtain ⟨h_mem_1253, h_loc_16434⟩ := not_or.mp fun h => hz ⟨h_mem_158, h⟩
      exact ⟨⟨z, ⟨h_mem_158, h_mem_1253⟩, rfl⟩, h_loc_16434⟩
    _ ≤ 4 := h_arg_11777

end Corollaries_1.ArithmeticHeights_1
