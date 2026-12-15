import P.AdmissibleScale_M54950
import P.ExistsBoundedIndexSpanningFamily_M49599
import P.IntCastInjectiveOfSevenLe_M04225
import P.PrimeIdealExtensionStep_M21861

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open Ari_102.PrimeLocalAnalysis.polynomial_point_condition (prime_ideal_extension_step)

section coprime_plane_polynomial_conditions
variable {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def integer_points_with_infinity (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)

open Classical in
private def projective_weighted_value (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0

private theorem projective_weighted_value_at_residue [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (z : Fin k → M.F)
    (s : ℤ) : int_109 p c z s = finite_point_modification p (integer_points_with_infinity K c) (projective_weighted_value c z) ((s : K) : OnePoint K) := rfl

private theorem projective_weighted_value_zero_off_support {z : Fin k → M.F} (hz : ∀ i, (z i).mul_volume_ball_le_lintegral_of_circle_average = 0) (v : OnePoint K) :
    (projective_weighted_value c z v).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  unfold projective_weighted_value
  split_ifs
  · exact hz _
  · exact Mri_100.projection_eq_zero_of_galois

variable (hc : Function.Injective fun i => (c i : K))
include hc

private theorem projective_weighted_value_at_node (z : Fin k → M.F) (i : Fin k) : projective_weighted_value c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [projective_weighted_value, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]

private theorem sum_projective_nodes {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ integer_points_with_infinity K c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)

private theorem card_projective_nodes : (integer_points_with_infinity K c).card = k := by
  classical
  rw [integer_points_with_infinity, Finset.card_image_of_injective _ fun _ _ e => hc (OnePoint.coe_injective e), Finset.card_univ,
    Fintype.card_fin]
end coprime_plane_polynomial_conditions

private theorem int_cast_ne_of_sub_lt_char {K : Type} [Ring K] {p : ℕ} [CharP K p] {a b : ℤ} (h0 : a < b) (hp : b - a < p) :
    (a : K) ≠ b := by
  intro e
  have h : ((b - a : ℤ) : K) = 0 := by rw [Int.cast_sub, e, sub_self]
  rw [CharP.intCast_eq_zero_iff K p] at h
  obtain ⟨m, hm⟩ := h
  rcases lt_trichotomy m 0 with hm0 | rfl | hm0
  · nlinarith
  · omega
  · nlinarith

private theorem exists_distinct_integer_nodes (K : Type) [Field K] {p k h : ℕ} [CharP K p] (hp : h + 1 + k < p) :
    (Function.Injective fun i : Fin k => ((((i : ℕ) : ℤ) + 1 : ℤ) : K)) ∧
      (Function.Injective fun v : Fin (h + 2) => ((prime_ideal_extension_step (h + 2) v : ℤ) : K)) ∧
      ∀ (i : Fin k) (v : Fin (h + 2)), ((((i : ℕ) : ℤ) + 1 : ℤ) : K) ≠ ((prime_ideal_extension_step (h + 2) v : ℤ) : K) := by
  refine ⟨fun i j e => ?_, polynomial_point_condition.fin_three_cast_injective_1 K p (by omega), fun i v e => ?_⟩
  · rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · exact absurd e (int_cast_ne_of_sub_lt_char (by omega) (by omega))
    · exact Fin.ext hij
    · exact absurd e.symm (int_cast_ne_of_sub_lt_char (by omega) (by omega))
  · refine int_cast_ne_of_sub_lt_char (p := p) ?_ ?_ e.symm
    · simp only [prime_ideal_extension_step]; omega
    · simp only [prime_ideal_extension_step]; omega

theorem scalar_extension_estimates : ScalarExtensionEstimates := by
  intro p _ _ V n t η l ν q log_terms_le_fractional_powers hν pro_100
  unfold prime_sequence_bound at pro_100
  have t0 : 0 < t := by linarith [log_terms_le_fractional_powers.exi_138]
  have t1 : 1 ≤ t := by linarith [log_terms_le_fractional_powers.exi_138]
  have hl : l ≤ ⌈l⌉₊ := Nat.le_ceil l
  have exists_compatible_local_transform : (⌈l⌉₊ : ℝ) < l + 1 := Nat.ceil_lt_add_one (by linarith [log_terms_le_fractional_powers.par.exists_square_decomposition_of_quartic])
  have prime_condition_of_torsion_uniformization : t ^ 7 + 3 ≤ l := by
    have a : t ≤ t ^ 7 := le_self_pow₀ t1 (by norm_num)
    have b : t ≤ t ^ 13 := le_self_pow₀ t1 (by norm_num)
    have : t ^ 7 * t ≤ t ^ 7 * t ^ 13 := mul_le_mul_of_nonneg_left b (by positivity)
    nlinarith [log_terms_le_fractional_powers.pow, pow_add t 7 13, log_terms_le_fractional_powers.exi_138]
  have hh : (exists_balanced_sum_decomposition t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
  generalize hk : ⌈l⌉₊ = k at pro_100 hl exists_compatible_local_transform
  generalize hH : exists_balanced_sum_decomposition t = h at hh ⊢
  have hp : h + 1 + k < p := by
    have : (h : ℝ) + 1 + k < p := by linarith [log_terms_le_fractional_powers.par.lp]
    exact_mod_cast this
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 3 ≤ k := by
    have : (3 : ℝ) ≤ k := by linarith [pow_pos t0 7]
    exact_mod_cast this
  obtain ⟨hc', hc, hd⟩ := exists_distinct_integer_nodes (AlgebraicClosure (ZMod p)) hp
  have com_109 : (0 : ℝ) < k := by positivity
  set c' : Fin k → ℤ := fun i => ((i : ℕ) : ℤ) + 1
  set z : Fin k → V.M.F := fun i => q (c' i)
  set g : ℤ → V.M.F := int_109 p c' z
  have hz : ∑ i, isi_100 (z i) = k * ν := by simp [z, fun σ => (pro_100 σ).1]
  have h_loc_19819 : ∀ σ, isi_100 (g σ) = isi_100 (g 0) := fun σ => by
    simp only [g, projective_weighted_value_at_residue]
    exact finite_modification_basepoint_independent p _ _ _ _
  refine ⟨fun σ => (k : ℝ≥0)⁻¹ • g σ, (k : ℝ)⁻¹ * isi_100 (g 0), fun σ => ?_⟩
  obtain ⟨hq, -, hg⟩ := pro_100 σ
  obtain ⟨low, mab_100⟩ := hg (g σ) rfl
  have h_loc_6445 : isi_100 ((k : ℝ≥0)⁻¹ • g σ) = (k : ℝ)⁻¹ * isi_100 (g σ) := by rw [gauss_valuation_smul]; simp
  have hdist : dist ((k : ℝ≥0)⁻¹ • g σ) (q σ) ≤ 3 / t := by
    have e : q σ = (k : ℝ≥0)⁻¹ • ((k : ℝ≥0) • q σ) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [e, MetricCone.dist_smul_smul]
    calc ((k : ℝ≥0)⁻¹ : ℝ) * dist (g σ) ((k : ℝ≥0) • q σ) ≤ (k : ℝ)⁻¹ * (3 * l / t) := by
          push_cast; gcongr
      _ = 3 / t * (l / k) := by ring
      _ ≤ 3 / t := mul_le_of_le_one_right (by positivity) ((div_le_one com_109).2 hl)
  refine ⟨by rw [h_loc_6445, h_loc_19819], hdist, fun a ha => ?_⟩
  set G := isi_100 (g σ) with hG
  have period_function_space : 0 ≤ G := matrix_norm_nonneg _
  rw [← h_loc_19819 σ, ← hG]
  have key : k * ν - G ≤ residue_scale_1 η l / (ν - 1) := by
    have first_variable_not_mem_ideal : 0 ≤ k * ν - G := by linarith [(filtration_bound_le_sum p hc' z σ).trans_eq hz]
    have valuation_aeval_lt_one_iff_specialize : ν - (k : ℝ)⁻¹ * G ≤ 3 / t := by
      have := polynomial_point_condition.abs_integral_test_sub_le_dist (q σ) ((k : ℝ≥0)⁻¹ • g σ)
      rw [hq, h_loc_6445, dist_comm] at this
      exact (le_abs_self _).trans (this.trans hdist)
    have matrix_submodule_bound_combined : 3 / t ≤ 2 := by rw [div_le_iff₀ t0]; linarith [log_terms_le_fractional_powers.exi_138]
    have h_loc_16545 : k * (ν - 2) ≤ G := by
      have : k * (ν - (k : ℝ)⁻¹ * G) ≤ k * 2 := mul_le_mul_of_nonneg_left (by linarith) com_109.le
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ com_109.ne', one_mul] at this
      linarith
    rw [le_div_iff₀ (by linarith)]
    have : 2 * k * ((k * ν - G) * (ν - 1)) ≤ 2 * k * residue_scale_1 η l := by
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * k * (ν - 1) ≤ k * ν + G by linarith) first_variable_not_mem_ideal]
    exact le_of_mul_le_mul_left this (by positivity)
  have disjoint_span_image_1 : Disjoint (integer_points_with_infinity (AlgebraicClosure (ZMod p)) (prime_ideal_extension_step (h + 2))) (integer_points_with_infinity _ c') := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [integer_points_with_infinity, Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨i, e⟩ := hx'
    exact hd i v (OnePoint.coe_injective e)
  have test := number_field_zeta_condition.disjoint_projective_sets_estimate p V.mass _ _ disjoint_span_image_1 (by rw [card_projective_nodes hc']; exact ad_mul_vec_eq_inclusion_mul_ad_mul_projection) (projective_weighted_value (prime_ideal_extension_step (h + 2)) a)
    (fun _ => 0) (projective_weighted_value c' z)
    (fun v => ⟨projective_weighted_value_zero_off_support ha v, Mri_100.projection_eq_zero_of_galois, projective_weighted_value_zero_off_support (fun i => (pro_100 _).2.1) v⟩) (k : ℝ≥0)
    (by rw [card_projective_nodes hc']; simp) ((σ : AlgebraicClosure (ZMod p)) : OnePoint _)
  have hz' : ∑ v ∈ integer_points_with_infinity _ c', isi_100 (projective_weighted_value c' z v) = k * ν := by
    rw [sum_projective_nodes hc', ← hz]
    exact Finset.sum_congr rfl fun i _ => congrArg isi_100 (projective_weighted_value_at_node hc' z i)
  simp only [box_zero_eq_top, bilinear_form_zero_right, Finset.sum_const_zero, add_zero, sum_projective_nodes hc, projective_weighted_value_at_node hc, hz',
    ← projective_weighted_value_at_residue] at test
  change ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (prime_ideal_extension_step (h + 2) v)) * G) - G * (k * ν - G) ≤
    matrix_family_bilinear_form (int_109 p (prime_ideal_extension_step (h + 2)) a σ) (g σ) at test
  change _ ≤ matrix_family_bilinear_form (int_109 p (prime_ideal_extension_step (h + 2)) a σ) ((k : ℝ≥0)⁻¹ • g σ)
  rw [matrix_family_bilinear_form_smul_right]
  have e : ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (prime_ideal_extension_step (h + 2) v)) * G) =
      G * ∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (prime_ideal_extension_step (h + 2) v))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [e] at test
  have main : G * (∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (prime_ideal_extension_step (h + 2) v))) - residue_scale_1 η l / (ν - 1))
      ≤ matrix_family_bilinear_form (int_109 p (prime_ideal_extension_step (h + 2)) a σ) (g σ) := by
    nlinarith [mul_le_mul_of_nonneg_left key period_function_space]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left main (by positivity)

end w_arith.E.PrimeResidueEstimates
