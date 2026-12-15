import P.DirectionalValuationData_M17190
import P.ExistsUniformScaledTaylorRadius_M48247
import P.HalfLeOfChooseBound_M26076
import P.ScaledPerturbationBoundOfLargeScale_M56771

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1

open Filter Topology
open DerivativeNorm NatFinsetSum RealNorm

private theorem linear_map_single_eq_mul (D : (Fin 3 → ℝ) →L[ℝ] ℝ) (i : Fin 3) (t : ℝ) :
    D (Pi.single i t) = t * D (Pi.single i 1) := by
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private theorem homogeneous_taylor_estimate {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x k q e y : Fin 3 → ℝ}
    {D : (Fin 3 → ℝ) →L[ℝ] ℝ} {δ r l Q : ℝ}
    (hE : ∀ l' > (0 : ℝ), ∀ z : Fin 3 → ℝ, ‖z‖ ≤ r * l' →
      |v (l' • x + z) - l' ^ (n + 1) * v x - l' ^ n * D z| ≤ δ * l' ^ n * ‖z‖)
    (hδ : 0 < δ) (hl : 0 < l) (he : ‖e‖ ≤ 1) (hQ : ‖k‖ + ‖q‖ ≤ Q) (h_loc_14562 : 1 + c + Q ≤ r * l)
    (h_loc_11337 : y = l • x + e) {m : ℕ} (hm : 1 ≤ m) :
    v (k + (m : ℝ) • (y + Pi.single 0 (c : ℝ)) - q) ≤
      (m : ℝ) ^ n * m * (l * l ^ n * v x) + (m : ℝ) ^ n * l ^ n * ((m : ℝ) *
        (D e + c * D (Pi.single 0 1)) + (D k - D q)) +
      δ * ((m : ℝ) ^ n * l ^ n) * ((m : ℝ) * (1 + c + Q)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h_ne_zero_368 : 0 ≤ Q := (by positivity : (0 : ℝ) ≤ ‖k‖ + ‖q‖).trans hQ
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h1 : ‖e + Pi.single 0 (c : ℝ)‖ ≤ 1 + c := by
    calc _ ≤ ‖e‖ + ‖(Pi.single 0 (c : ℝ) : Fin 3 → ℝ)‖ := norm_add_le _ _
      _ ≤ 1 + c := by rw [Pi.norm_single, Real.norm_eq_abs, abs_of_nonneg hc0]; linarith
  have hz : ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)‖ ≤ (m : ℝ) * (1 + c + Q) := by
    calc _ ≤ ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ))‖ + ‖k - q‖ := norm_add_le _ _
      _ ≤ (m : ℝ) * (1 + c) + Q * 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm0]
        have := mul_le_mul_of_nonneg_left h1 hm0.le
        linarith [norm_sub_le k q]
      _ ≤ (m : ℝ) * (1 + c) + Q * m := by gcongr
      _ = (m : ℝ) * (1 + c + Q) := by ring
  have hzr : ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)‖ ≤ r * (m * l) := by
    refine hz.trans ?_
    calc (m : ℝ) * (1 + c + Q) ≤ m * (r * l) := mul_le_mul_of_nonneg_left h_loc_14562 hm0.le
      _ = r * (m * l) := by ring
  have h2 := (abs_le.1 (hE (m * l) (mul_pos hm0 hl) _ hzr)).2
  rw [show ((m : ℝ) * l) • x + ((m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)) =
      k + (m : ℝ) • (y + Pi.single 0 (c : ℝ)) - q by subst h_loc_11337; simp only [mul_smul, smul_add]; abel] at h2
  simp only [map_add, map_sub, map_smul, smul_eq_mul, linear_map_single_eq_mul D 0 (c : ℝ)] at h2
  rw [mul_pow, mul_pow, pow_succ, pow_succ] at h2
  have h3 : δ * ((m : ℝ) ^ n * l ^ n) * ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)‖ ≤
      δ * ((m : ℝ) ^ n * l ^ n) * ((m : ℝ) * (1 + c + Q)) :=
    mul_le_mul_of_nonneg_left hz (by positivity)
  linarith

private theorem scaled_taylor_error_bound {n : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x e y : Fin 3 → ℝ}
    {D : (Fin 3 → ℝ) →L[ℝ] ℝ} {δ r l : ℝ}
    (h_loc_1938 : ∀ z : Fin 3 → ℝ, ‖z‖ ≤ r * l →
      |v (l • x + z) - l ^ (n + 1) * v x - l ^ n * D z| ≤ δ * l ^ n * ‖z‖)
    (hδ1 : δ ≤ 1) (level_ne_one : 1 ≤ l) (h_loc_14562 : 2 ≤ r * l) (he : ‖e‖ ≤ 1) (h_loc_11337 : y = l • x + e)
    (h_le_8551 : 2 * ‖D‖ + 2 < l * v x) :
    0 < v (y - Pi.single 0 l⁻¹) := by
  have hlo_200 : 0 < l := by linarith
  have hz : ‖e - Pi.single 0 l⁻¹‖ ≤ 2 := by
    calc _ ≤ ‖e‖ + ‖(Pi.single 0 l⁻¹ : Fin 3 → ℝ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
        rw [Pi.norm_single, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hlo_200)]
        have : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ level_ne_one
        linarith
      _ = 2 := by norm_num
  have h1 := (abs_le.1 (h_loc_1938 _ (hz.trans h_loc_14562))).1
  rw [show l • x + (e - Pi.single 0 l⁻¹) = y - Pi.single 0 l⁻¹ by rw [h_loc_11337]; abel, pow_succ] at h1
  have h2 : |D (e - Pi.single 0 l⁻¹)| ≤ ‖D‖ * ‖e - Pi.single 0 l⁻¹‖ := by
    have h := D.le_opNorm (e - Pi.single 0 l⁻¹)
    rwa [Real.norm_eq_abs] at h
  have h3 : 0 ≤ ‖e - Pi.single 0 l⁻¹‖ := norm_nonneg _
  have hL : 0 < l ^ n := pow_pos hlo_200 n
  have hG : 0 ≤ ‖D‖ := norm_nonneg D
  have p1 : 0 ≤ l ^ n * (D (e - Pi.single 0 l⁻¹) + ‖D‖ * ‖e - Pi.single 0 l⁻¹‖) :=
    mul_nonneg hL.le (by linarith [neg_abs_le (D (e - Pi.single 0 l⁻¹))])
  have p2 : δ * ‖e - Pi.single 0 l⁻¹‖ ≤ 1 * 2 := by
    rcases le_or_gt 0 δ with hδ | hδ
    · exact mul_le_mul hδ1 hz h3 zero_le_one
    · have := mul_nonpos_iff.2 (Or.inr ⟨hδ.le, h3⟩); linarith
  have projection_eq_of_bracket_eq_zero : 0 ≤ l ^ n * (2 - δ * ‖e - Pi.single 0 l⁻¹‖) := mul_nonneg hL.le (by linarith)
  have transpose_mul_form_eq_form_mul : 0 ≤ l ^ n * ‖D‖ * (2 - ‖e - Pi.single 0 l⁻¹‖) := mul_nonneg (by positivity) (by linarith)
  have closed_pair_orbit_bound : 0 < l ^ n * (l * v x - 2 * ‖D‖ - 2) := mul_pos hL (by linarith)
  linarith

private theorem polynomial_growth_estimate_of_degree_le {n c m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {F R V l L is_compatible_embedding symmetric_shear_conjugation bidegree_component_1 BoundedPolynomialData h A exi_122 δ G Q C1 card_common_zeros_le_of_not_dvd : ℝ}
    (hδ1 : δ ≤ 1) (coefficient_norm_4 : 1 ≤ L) (hne_106 : 0 ≤ G) (h_ne_zero_368 : 0 ≤ Q) (h_loc_6123 : 0 ≤ C1) (h_le_5207 : 0 ≤ card_common_zeros_le_of_not_dvd)
    (height_linear_forms_le : F * R ≤ (m : ℝ) ^ n * m * (l * L * V) + (m : ℝ) ^ n * L * ((m : ℝ) * (is_compatible_embedding + c * symmetric_shear_conjugation) + (bidegree_component_1 - BoundedPolynomialData)) +
      δ * ((m : ℝ) ^ n * L) * ((m : ℝ) * (1 + c + Q)) + δ)
    (hei_109 : (m : ℝ) ^ (n + 1) * h - A * m ^ n * exi_122 ≤ F * R)
    (hlo : L * (c * symmetric_shear_conjugation - C1 * δ) ≤ h - l * L * V - L * is_compatible_embedding)
    (analytic_polynomial_condition_of_special_linear : |exi_122 - L * symmetric_shear_conjugation| ≤ L * (card_common_zeros_le_of_not_dvd * δ)) (hg0 : |symmetric_shear_conjugation| ≤ G) (h_le_5788 : bidegree_component_1 - BoundedPolynomialData ≤ G * Q) :
    |F * R - (m : ℝ) ^ (n + 1) * h| ≤ L * ((n : ℝ) ^ n * |A| * (G + card_common_zeros_le_of_not_dvd) + n ^ n * G * Q + n ^ (n + 1) * C1 +
      n ^ (n + 1) * (1 + c + Q) + 1) := by
  have h_le_2578 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hP0 : 0 ≤ (m : ℝ) ^ n := by positivity
  have hP : (m : ℝ) ^ n ≤ (n : ℝ) ^ n := pow_le_pow_left₀ (by linarith) hmn' n
  have h_loc_542 : (m : ℝ) ^ n * m ≤ (n : ℝ) ^ n * n := mul_le_mul hP hmn' (by linarith) (by positivity)
  rw [pow_succ] at hei_109
  rw [pow_succ (m : ℝ), pow_succ (n : ℝ), abs_le]
  constructor
  · have v2 : |exi_122| ≤ L * (G + card_common_zeros_le_of_not_dvd) := by
      have h1 : |L * symmetric_shear_conjugation| ≤ L * G := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ L)]
        exact mul_le_mul_of_nonneg_left hg0 (by linarith)
      have h2 : L * (card_common_zeros_le_of_not_dvd * δ) ≤ L * card_common_zeros_le_of_not_dvd := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h_le_5207 hδ1) (by linarith)
      have h3 := abs_sub_abs_le_abs_sub exi_122 (L * symmetric_shear_conjugation)
      linarith
    have v1 : |A * (m : ℝ) ^ n * exi_122| = |A| * (m : ℝ) ^ n * |exi_122| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hP0]
    have v3 : |A| * (m : ℝ) ^ n * |exi_122| ≤ |A| * (n : ℝ) ^ n * (L * (G + card_common_zeros_le_of_not_dvd)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hP (abs_nonneg A)) v2 (abs_nonneg _) (by positivity)
    have le_mul_pow_succ_of_div_le := le_abs_self (A * (m : ℝ) ^ n * exi_122)
    have integer_height_one_prime : 0 ≤ L * ((n : ℝ) ^ n * G * Q) := by positivity
    have v6 : 0 ≤ L * ((n : ℝ) ^ n * n * C1) := by positivity
    have h_le_5573 : 0 ≤ L * ((n : ℝ) ^ n * n * (1 + c + Q)) := by positivity
    linarith
  · have u1 : 0 ≤ (m : ℝ) ^ n * m * (h - l * L * V - L * is_compatible_embedding - L * (c * symmetric_shear_conjugation - C1 * δ)) :=
      mul_nonneg (by positivity) (by linarith)
    have mem_subfield_of_algebraic_sequence : 0 ≤ (m : ℝ) ^ n * L * (G * Q - (bidegree_component_1 - BoundedPolynomialData)) := mul_nonneg (by positivity) (by linarith)
    have triple_sub_one_mul_eq_zero : 0 ≤ ((n : ℝ) ^ n - (m : ℝ) ^ n) * L * G * Q :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hne_106) h_ne_zero_368
    have u4 : 0 ≤ (m : ℝ) ^ n * m * L * C1 * (1 - δ) := mul_nonneg (by positivity) (by linarith)
    have h_loc_20248 : 0 ≤ ((n : ℝ) ^ n * n - (m : ℝ) ^ n * m) * L * C1 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h_loc_6123
    have h_loc_7277 : 0 ≤ (1 - δ) * ((m : ℝ) ^ n * m) * L * (1 + c + Q) := mul_nonneg (by positivity) (by positivity)
    have h_le_7867 : 0 ≤ ((n : ℝ) ^ n * n - (m : ℝ) ^ n * m) * L * (1 + c + Q) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have h_le_8648 : 0 ≤ L * ((n : ℝ) ^ n * |A| * (G + card_common_zeros_le_of_not_dvd)) := by positivity
    linarith

private theorem filtered_coefficient_growth_estimate {n : ℕ} {Mie_100 F FilteredCoefficientConditions S ThetaOrbitSeparation Pm L K' A' analytic_growth_bound_of_local_estimates bidegree_component_1 BoundedPolynomialData δ h maximal_valuation_difference l V is_compatible_embedding symmetric_shear_conjugation c C1 card_common_zeros_le_of_not_dvd Q : ℝ}
    (hF : F = (n + 1) * Mie_100) (hFn : 0 < Mie_100) (mem_of_coeff_mem : 0 ≤ FilteredCoefficientConditions) (coefficient_norm_4 : 1 ≤ L) (hδ : 0 < δ) (h_loc_542 : 0 ≤ Pm)
    (hMp : 0 ≤ ThetaOrbitSeparation) (hA' : A' = L * K' / F)
    (h_loc_19796 : FilteredCoefficientConditions * ((analytic_growth_bound_of_local_estimates / (n + 1) - δ) / 2) - 2 ^ n * A' * S ≤ maximal_valuation_difference - Pm * ThetaOrbitSeparation * h / F)
    (hR1 : F * maximal_valuation_difference ≤ Pm * ThetaOrbitSeparation * (l * L * V) + Pm * L * (ThetaOrbitSeparation * (is_compatible_embedding + c * symmetric_shear_conjugation) + (bidegree_component_1 - BoundedPolynomialData)) +
      δ * (Pm * L) * (ThetaOrbitSeparation * (1 + c + Q)) + δ)
    (hlo : L * (c * symmetric_shear_conjugation - C1 * δ) ≤ h - l * L * V - L * is_compatible_embedding)
    (residue_matrix_finset_property : L * bidegree_component_1 - L * (3 * Q * card_common_zeros_le_of_not_dvd * δ) ≤ analytic_growth_bound_of_local_estimates) :
    Mie_100 / 2 * FilteredCoefficientConditions * bidegree_component_1 - 2 ^ n * K' * S ≤ Pm * (bidegree_component_1 - BoundedPolynomialData) + δ * (Pm * ThetaOrbitSeparation * C1 + Pm * (ThetaOrbitSeparation * (1 + c + Q)) + 1 +
      Mie_100 * FilteredCoefficientConditions * (3 * Q * card_common_zeros_le_of_not_dvd) / 2 + F * FilteredCoefficientConditions / 2) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hF0 : 0 < F := by rw [hF]; positivity
  have m1 := mul_le_mul_of_nonneg_left h_loc_19796 hF0.le
  have e1 : F * (FilteredCoefficientConditions * ((analytic_growth_bound_of_local_estimates / (n + 1) - δ) / 2) - 2 ^ n * A' * S) =
      Mie_100 * FilteredCoefficientConditions * analytic_growth_bound_of_local_estimates / 2 - F * FilteredCoefficientConditions * δ / 2 - 2 ^ n * (L * K') * S := by
    rw [hA', hF]; field_simp
  have e2 : F * (maximal_valuation_difference - Pm * ThetaOrbitSeparation * h / F) = F * maximal_valuation_difference - Pm * ThetaOrbitSeparation * h := by field_simp
  have tez_100 : 0 ≤ Pm * ThetaOrbitSeparation * (h - l * L * V - L * is_compatible_embedding - L * (c * symmetric_shear_conjugation - C1 * δ)) :=
    mul_nonneg (mul_nonneg h_loc_542 hMp) (by linarith)
  have twm_100 : 0 ≤ Mie_100 * FilteredCoefficientConditions / 2 * (analytic_growth_bound_of_local_estimates - (L * bidegree_component_1 - L * (3 * Q * card_common_zeros_le_of_not_dvd * δ))) :=
    mul_nonneg (by positivity) (by linarith)
  have analytic_tensor_entry : 0 ≤ δ * (L - 1) * (1 + F * FilteredCoefficientConditions / 2) := mul_nonneg (mul_nonneg hδ.le (by linarith)) (by positivity)
  have key : L * (Mie_100 / 2 * FilteredCoefficientConditions * bidegree_component_1 - 2 ^ n * K' * S) ≤ L * (Pm * (bidegree_component_1 - BoundedPolynomialData) + δ * (Pm * ThetaOrbitSeparation * C1 +
      Pm * (ThetaOrbitSeparation * (1 + c + Q)) + 1 + Mie_100 * FilteredCoefficientConditions * (3 * Q * card_common_zeros_le_of_not_dvd) / 2 + F * FilteredCoefficientConditions / 2)) := by
    linarith only [m1, e1, e2, hR1, tez_100, twm_100, analytic_tensor_entry]
  exact le_of_mul_le_mul_left key (by linarith)

private theorem dot_product_lower_bound_of_approximation {k b g : Fin 3 → ℝ} {L ε : ℝ} (hb : ∀ i, |b i - L * g i| ≤ ε) :
    L * ∑ i, k i * g i - 3 * ‖k‖ * ε ≤ k ⬝ᵥ b := by
  have h_loc_5629 : ∀ i, L * (k i * g i) - ‖k‖ * ε ≤ k i * b i := by
    intro i
    have h2 : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm k i
    have h3 : |k i * (b i - L * g i)| ≤ ‖k‖ * ε := by
      rw [abs_mul]; exact mul_le_mul h2 (hb i) (abs_nonneg _) (norm_nonneg _)
    have h4 := neg_abs_le (k i * (b i - L * g i))
    have h5 : k i * (b i - L * g i) = k i * b i - L * (k i * g i) := by ring
    linarith
  simp only [dotProduct, Fin.sum_univ_three]
  linarith [h_loc_5629 0, h_loc_5629 1, h_loc_5629 2]
private theorem smooth_presentation_descent (D : (Fin 3 → ℝ) →L[ℝ] ℝ) (k : Fin 3 → ℝ) :
    D k = ∑ i, k i * D (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single k]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => linear_map_single_eq_mul D i (k i)

private theorem homogeneous_gradient_lattice_estimate (hdiff : differentiable_map_condition_1) {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x k q : Fin 3 → ℝ} {A : ℝ}
    (hx : 0 < v x) (hd : DifferentiableAt ℝ v x) (hom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z)
    (H : ∀ (w : Fin 3 → ℤ) (ε : ℝ), 0 < ε → 0 < v ((fun i => (w i : ℝ)) - Pi.single 0 ε) →
      ∃ (h h' b' : ℝ) (b : Fin 3 → ℝ),
      v ((fun i => (w i : ℝ)) - Pi.single 0 ε) ≤ h' ∧ (∀ t, h' + t * b' ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 t)) ∧
      h' + c * b' ≤ h ∧ (∀ i t, h + t * b i ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) + Pi.single i t)) ∧
      ∀ (M : ℕ), ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
        (∀ m : ℕ, 1 ≤ m → m * h + (n * h + (k ⬝ᵥ b / (n + 1) - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
        (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * h - A * m ^ n * b 0 ≤ (n + 1).factorial * R m) ∧
        ∀ m ≤ M, (n + 1).factorial * R m ≤ v (k + (m : ℝ) • ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ)) - q) + η)
    {G Q C1 card_common_zeros_le_of_not_dvd K' : ℝ} (hG : G = ‖fderiv ℝ v x‖) (hQ : Q = ‖k‖ + ‖q‖) (integral_finset : C1 = (1 + c) * (G + 4))
    (finite_group_eq : card_common_zeros_le_of_not_dvd = 2 + c + C1) (hK' : K' = (n : ℝ) ^ n * |A| * (G + card_common_zeros_le_of_not_dvd) + n ^ n * G * Q + n ^ (n + 1) * C1 +
      n ^ (n + 1) * (1 + c + Q) + 1) {M : ℕ} (hM : n ≤ M) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (n.factorial : ℝ) / 2 * M.choose n * fderiv ℝ v x k - 2 ^ n * K' * ∑ j ∈ Finset.range n, (M.choose j : ℝ) ≤
      ((M : ℝ) + 1) ^ n * (fderiv ℝ v x k - fderiv ℝ v x q) + δ * (((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) * C1 +
        ((M : ℝ) + 1) ^ n * (((M : ℝ) + 1) * (1 + c + Q)) + 1 + n.factorial * (M.choose n : ℝ) * (3 * Q * card_common_zeros_le_of_not_dvd) / 2 +
        (n + 1).factorial * (M.choose n : ℝ) / 2) := by
  set D := fderiv ℝ v x with hD
  have hne_106 : 0 ≤ G := hG ▸ norm_nonneg _
  have h_ne_zero_368 : 0 ≤ Q := by rw [hQ]; positivity
  have h_loc_6123 : 0 ≤ C1 := by rw [integral_finset]; positivity
  have h_le_5207 : 0 ≤ card_common_zeros_le_of_not_dvd := by rw [finite_group_eq]; positivity
  obtain ⟨r, hr, hE⟩ := exists_uniform_scaled_taylor_radius hd hom hδ
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min r 1 / 2 := ⟨_, rfl⟩
  have h_le_4907 : 0 < τ := by rw [hτ]; exact half_pos (lt_min hr one_pos)
  obtain ⟨l, hl⟩ : ∃ l : ℝ,
      l = max (max 1 (1 / (τ * δ))) (max (2 * (1 + c + Q) / r) ((2 * G + 2) / v x)) + 1 := ⟨_, rfl⟩
  have h_le_3456 := le_max_left (max 1 (1 / (τ * δ))) (max (2 * (1 + c + Q) / r) ((2 * G + 2) / v x))
  have h_loc_4803 := le_max_right (max 1 (1 / (τ * δ))) (max (2 * (1 + c + Q) / r) ((2 * G + 2) / v x))
  have h_loc_2122 := le_max_left (1 : ℝ) (1 / (τ * δ))
  have h_loc_24031 := le_max_right (1 : ℝ) (1 / (τ * δ))
  have h_loc_580 := le_max_left (2 * (1 + c + Q) / r) ((2 * G + 2) / v x)
  have h_loc_501 := le_max_right (2 * (1 + c + Q) / r) ((2 * G + 2) / v x)
  have level_ne_one : 1 ≤ l := by rw [hl]; linarith only [h_le_3456, h_loc_2122]
  have hlo_200 : 0 < l := by linarith
  have h_le_3392 : 1 ≤ min r 1 / 2 * l * δ := by
    rw [← hτ]
    have h1 : 1 / (τ * δ) < l := by rw [hl]; linarith only [h_le_3456, h_loc_24031]
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith only [h1]
  have h_loc_14562 : 2 * (1 + c + Q) ≤ r * l := by
    have h1 : 2 * (1 + c + Q) / r < l := by rw [hl]; linarith only [h_loc_4803, h_loc_580]
    rw [div_lt_iff₀ hr] at h1
    linarith only [h1]
  have h_le_8551 : 2 * ‖D‖ + 2 < l * v x := by
    have h1 : (2 * G + 2) / v x < l := by rw [hl]; linarith only [h_loc_4803, h_loc_501]
    rw [div_lt_iff₀ hx] at h1
    rw [← hG]
    linarith only [h1]
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℤ, w = fun i => ⌈l * x i⌉ := ⟨_, rfl⟩
  have hy : ‖(fun i => (w i : ℝ)) - l • x‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [hw, Real.norm_eq_abs]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [abs_le]
    constructor <;> linarith [Int.le_ceil (l * x i), Int.ceil_lt_add_one (l * x i)]
  obtain ⟨e, he⟩ : ∃ e : Fin 3 → ℝ, e = (fun i => (w i : ℝ)) - l • x := ⟨_, rfl⟩
  have h_loc_11337 : (fun i => (w i : ℝ)) = l • x + e := by rw [he]; abel
  rw [← he] at hy
  have h_le_6108 : 2 ≤ r * l := by linarith only [h_loc_14562, h_ne_zero_368, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hpos := scaled_taylor_error_bound (hE l hlo_200) hδ1 level_ne_one h_le_6108 hy h_loc_11337 h_le_8551
  obtain ⟨h, h', b', b, hb1, hb2, h_mem_2364, h_loc_15306, h5⟩ := H w l⁻¹ (inv_pos.2 hlo_200) hpos
  obtain ⟨hlo, -, pri_105⟩ := scaled_perturbation_bound_of_large_scale (n := n) hδ hδ1 hr level_ne_one h_le_3392 (by linarith only [h_loc_14562, h_ne_zero_368])
    (hE l hlo_200) (by rw [← he]; exact hy) hb1 hb2 h_mem_2364 h_loc_15306
  rw [← he, pow_succ', ← hG, ← integral_finset] at hlo
  rw [← hG, ← integral_finset, ← finite_group_eq] at pri_105
  obtain ⟨R, h_loc_13567, hRb, h_le_7125⟩ := h5 (M + 1) δ hδ
  have h_mem_608 : ‖k‖ + ‖q‖ ≤ Q := hQ.ge
  have h_le_4426 : 1 + c + Q ≤ r * l := by linarith only [h_loc_14562, h_ne_zero_368, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have h_le_5788 : D k - D q ≤ G * Q := by
    have h1 : |D (k - q)| ≤ ‖D‖ * ‖k - q‖ := by simpa [Real.norm_eq_abs] using D.le_opNorm (k - q)
    have h2 : ‖k - q‖ ≤ Q := (norm_sub_le k q).trans h_mem_608
    rw [map_sub, ← hG] at h1
    have := mul_le_mul_of_nonneg_left h2 hne_106
    linarith [le_abs_self (D k - D q)]
  have hg0 : |D (Pi.single 0 1)| ≤ G := by
    have h1 : |D (Pi.single 0 1)| ≤ ‖D‖ * ‖(Pi.single 0 1 : Fin 3 → ℝ)‖ := by
      simpa [Real.norm_eq_abs] using D.le_opNorm (Pi.single 0 1)
    rw [Pi.norm_single, norm_one, mul_one, ← hG] at h1
    exact h1
  have coefficient_norm_4 : 1 ≤ l ^ n := one_le_pow₀ level_ne_one
  have hFn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hF : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by push_cast [Nat.factorial_succ]; ring
  have h_lt_898 : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = l ^ n * K' / (n + 1).factorial := ⟨_, rfl⟩
  have h_loc_8421 : ∀ m ∈ Set.Icc 1 n, |R m - (m : ℝ) ^ (n + 1) * h / (n + 1).factorial| ≤ A' := by
    rintro m ⟨hm1, hmn⟩
    have height_linear_forms_le := (h_le_7125 m (by omega)).trans (add_le_add (homogeneous_taylor_estimate (D := D) hE hδ hlo_200 hy h_mem_608 h_le_4426 h_loc_11337 hm1) le_rfl)
    have hb := polynomial_growth_estimate_of_degree_le hm1 hmn hδ1 coefficient_norm_4 hne_106 h_ne_zero_368 h_loc_6123 h_le_5207 height_linear_forms_le (hRb m hm1) hlo (pri_105 0) hg0 h_le_5788
    rw [← hK'] at hb
    rw [hA', show R m - (m : ℝ) ^ (n + 1) * h / (n + 1).factorial =
      ((n + 1).factorial * R m - (m : ℝ) ^ (n + 1) * h) / (n + 1).factorial by field_simp,
      abs_div, abs_of_pos h_lt_898]
    exact div_le_div_of_nonneg_right hb h_lt_898.le
  have h_loc_19796 := (hdiff n R).2 h (k ⬝ᵥ b / (n + 1) - δ) A' M h_loc_13567 h_loc_8421
  have hR1 := (h_le_7125 (M + 1) le_rfl).trans
    (add_le_add (homogeneous_taylor_estimate (D := D) hE hδ hlo_200 hy h_mem_608 h_le_4426 h_loc_11337 (Nat.le_add_left 1 M)) le_rfl)
  push_cast at hR1 h_loc_19796
  rw [pow_succ] at h_loc_19796
  have residue_matrix_finset_property : l ^ n * D k - l ^ n * (3 * Q * card_common_zeros_le_of_not_dvd * δ) ≤ k ⬝ᵥ b := by
    have h1 := dot_product_lower_bound_of_approximation (k := k) (g := fun i => D (Pi.single i 1)) pri_105
    rw [← smooth_presentation_descent D k] at h1
    have h2 : 3 * ‖k‖ * (l ^ n * (card_common_zeros_le_of_not_dvd * δ)) ≤ l ^ n * (3 * Q * card_common_zeros_le_of_not_dvd * δ) := by
      have : ‖k‖ ≤ Q := by linarith only [h_mem_608, norm_nonneg q]
      have h3 : 0 ≤ l ^ n * (card_common_zeros_le_of_not_dvd * δ) := by positivity
      have := mul_le_mul_of_nonneg_right this h3
      linarith
    linarith
  exact filtered_coefficient_growth_estimate hF hFn (Nat.cast_nonneg _) coefficient_norm_4 hδ (by positivity) (by positivity) hA' h_loc_19796 hR1 hlo residue_matrix_finset_property

private theorem homogeneous_lattice_estimate_of_differentiable (hdiff : differentiable_map_condition_1) {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x k q : Fin 3 → ℝ} {A : ℝ}
    (hx : 0 < v x) (hd : DifferentiableAt ℝ v x) (hom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z)
    (H : ∀ (w : Fin 3 → ℤ) (ε : ℝ), 0 < ε → 0 < v ((fun i => (w i : ℝ)) - Pi.single 0 ε) →
      ∃ (h h' b' : ℝ) (b : Fin 3 → ℝ),
      v ((fun i => (w i : ℝ)) - Pi.single 0 ε) ≤ h' ∧ (∀ t, h' + t * b' ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 t)) ∧
      h' + c * b' ≤ h ∧ (∀ i t, h + t * b i ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) + Pi.single i t)) ∧
      ∀ (M : ℕ), ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
        (∀ m : ℕ, 1 ≤ m → m * h + (n * h + (k ⬝ᵥ b / (n + 1) - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
        (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * h - A * m ^ n * b 0 ≤ (n + 1).factorial * R m) ∧
        ∀ m ≤ M, (n + 1).factorial * R m ≤ v (k + (m : ℝ) • ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ)) - q) + η) :
    ∃ K : ℝ, ∀ M : ℕ, n ≤ M → (n.factorial : ℝ) / 2 * M.choose n * fderiv ℝ v x k -
      K * ∑ j ∈ Finset.range n, (M.choose j : ℝ) ≤ ((M : ℝ) + 1) ^ n * fderiv ℝ v x (k - q) := by
  obtain ⟨G, hG⟩ : ∃ G, G = ‖fderiv ℝ v x‖ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ‖k‖ + ‖q‖ := ⟨_, rfl⟩
  obtain ⟨C1, integral_finset⟩ : ∃ C1 : ℝ, C1 = (1 + c) * (G + 4) := ⟨_, rfl⟩
  obtain ⟨card_common_zeros_le_of_not_dvd, finite_group_eq⟩ : ∃ card_common_zeros_le_of_not_dvd : ℝ, card_common_zeros_le_of_not_dvd = 2 + c + C1 := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = (n : ℝ) ^ n * |A| * (G + card_common_zeros_le_of_not_dvd) + n ^ n * G * Q + n ^ (n + 1) * C1 +
      n ^ (n + 1) * (1 + c + Q) + 1 := ⟨_, rfl⟩
  refine ⟨2 ^ n * K', fun M hM => ?_⟩
  have exists_square_parameter_configuration := fun (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) =>
    homogeneous_gradient_lattice_estimate hdiff hx hd hom H hG hQ integral_finset finite_group_eq hK' hM hδ hδ1
  have h_le_6425 : 0 ≤ (((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) * C1 +
        ((M : ℝ) + 1) ^ n * (((M : ℝ) + 1) * (1 + c + Q)) + 1 + n.factorial * (M.choose n : ℝ) * (3 * Q * card_common_zeros_le_of_not_dvd) / 2 +
        (n + 1).factorial * (M.choose n : ℝ) / 2) := by rw [finite_group_eq, integral_finset, hQ, hG]; positivity
  generalize (((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) * C1 +
        ((M : ℝ) + 1) ^ n * (((M : ℝ) + 1) * (1 + c + Q)) + 1 + n.factorial * (M.choose n : ℝ) * (3 * Q * card_common_zeros_le_of_not_dvd) / 2 +
        (n + 1).factorial * (M.choose n : ℝ) / 2) = ApproximateDerivation at exists_square_parameter_configuration h_le_6425
  refine le_of_forall_pos_le_add fun θ hθ => ?_
  have hδ : 0 < min 1 (θ / (ApproximateDerivation + 1)) := lt_min one_pos (by positivity)
  have hlo_102 := exists_square_parameter_configuration _ hδ (min_le_left _ _)
  have h_loc_18716 : min 1 (θ / (ApproximateDerivation + 1)) * ApproximateDerivation ≤ θ := by
    calc min 1 (θ / (ApproximateDerivation + 1)) * ApproximateDerivation ≤ θ / (ApproximateDerivation + 1) * (ApproximateDerivation + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) h_le_6425 (by positivity)
      _ = θ := by field_simp
  rw [map_sub]
  linarith

theorem weighted_continuity : differential_regularity_of_level_hypotheses := by
  intro hdiff n c v x k q A _ hx hd hom H
  obtain ⟨K, hK⟩ := homogeneous_lattice_estimate_of_differentiable hdiff hx hd hom H
  have := half_le_of_choose_bound hK
  simp only [map_sub, map_smul, smul_eq_mul] at this ⊢
  linarith

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
