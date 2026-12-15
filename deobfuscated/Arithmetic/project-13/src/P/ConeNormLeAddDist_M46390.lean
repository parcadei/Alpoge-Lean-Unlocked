import P.AdmissibleScale_M54950
import P.ExistsBoundedIndexSpanningFamily_M49599
import P.IntCastInjectiveOfSevenLe_M04225
import P.PrimeIdealExtensionStep_M21861

section

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 MetricCone

namespace scale_residue_class_condition

variable {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X]

theorem four_mul_dist_half_sq (x y : X) :
    4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 = 2 * isi_100 x ^ 2 - isi_100 y ^ 2 + 2 * dist y x ^ 2 := by
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [dist_sq_eq_symm_integral, gauss_valuation_smul, bilinear_form_smul_left, hc, matrix_family_bilinear_form]
  ring

theorem dist_half_le (x y : X) (e c : ℝ) (hd : dist y x ≤ e) (hc : 0 < c) (hx : c / 2 + e ≤ isi_100 x) :
    dist ((1 / 2 : ℝ≥0) • y) x ≤ isi_100 x - isi_100 y / 2 + e ^ 2 / c := by
  have h4 := four_mul_dist_half_sq x y
  have hr : isi_100 y ≤ isi_100 x + dist y x := by
    have := dist_triangle y x 0
    unfold isi_100
    linarith
  have has_matrix_derivative_at_ratio : 0 ≤ dist y x := dist_nonneg
  have hD0 : 0 ≤ dist ((1 / 2 : ℝ≥0) • y) x := dist_nonneg
  have hq : e ^ 2 / c * c = e ^ 2 := div_mul_cancel₀ _ hc.ne'
  have tan_101 : 0 ≤ e ^ 2 / c := div_nonneg (sq_nonneg e) hc.le
  have hA : c / 2 ≤ 2 * isi_100 x - isi_100 y := by linarith
  have h_diff_20 : dist y x ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ has_matrix_derivative_at_ratio hd 2
  have hsq : 4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 ≤ 4 * (isi_100 x - isi_100 y / 2 + e ^ 2 / c) ^ 2 := by
    have key : 2 * e ^ 2 ≤ 4 * ((2 * isi_100 x - isi_100 y) * (e ^ 2 / c)) := by
      nlinarith [mul_le_mul_of_nonneg_right hA tan_101]
    nlinarith [sq_nonneg (isi_100 x - isi_100 y), sq_nonneg (e ^ 2 / c)]
  nlinarith

end scale_residue_class_condition

theorem residue_class_condition_holds_1 : scale_residue_class_condition := fun x y e c hd hc hx => by
  have := scale_residue_class_condition.dist_half_le x y e c hd hc hx
  linarith

end w_arith.E.PrimeResidueEstimates

end

end

section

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

private theorem projective_weighted_value_at_residue [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (z : Fin k → M.F)
    (s : ℤ) : int_109 p c z s = finite_point_modification p (integer_points_with_infinity K c) (projective_weighted_value c z) ((s : K) : OnePoint K) := rfl

private theorem projective_weighted_value_zero_off_support {z : Fin k → M.F} (hz : ∀ i, (z i).mul_volume_ball_le_lintegral_of_circle_average = 0) (v : OnePoint K) :
    (projective_weighted_value c z v).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  unfold projective_weighted_value
  split_ifs
  · exact hz _
  · exact Mri_100.projection_eq_zero_of_galois

variable (hc : Function.Injective fun i => (c i : K))
include hc

private theorem projective_weighted_value_at_node (z : Fin k → M.F) (i : Fin k) :
    projective_weighted_value c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [projective_weighted_value, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]

private theorem sum_projective_nodes {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ integer_points_with_infinity K c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)

private theorem card_projective_nodes : (integer_points_with_infinity K c).card = k := by
  classical
  rw [integer_points_with_infinity, Finset.card_image_of_injective _ fun _ _ e => hc (OnePoint.coe_injective e),
      Finset.card_univ,
    Fintype.card_fin]
end coprime_plane_polynomial_conditions

private theorem int_cast_ne_of_sub_lt_char {K : Type} [Ring K] {p : ℕ} [CharP K p] {a b : ℤ} (h0 : a < b)
    (hp : b - a < p) :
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
      ∀ (i : Fin k) (v : Fin (h + 2)), ((((i : ℕ) : ℤ) + 1 : ℤ) : K) ≠
          ((prime_ideal_extension_step (h + 2) v : ℤ) : K) := by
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
  have test := number_field_zeta_condition.disjoint_projective_sets_estimate p V.mass _ _ disjoint_span_image_1 (by rw [card_projective_nodes hc']; exact ad_mul_vec_eq_inclusion_mul_ad_mul_projection)
      (projective_weighted_value (prime_ideal_extension_step (h + 2)) a)
    (fun _ => 0) (projective_weighted_value c' z)
    (fun v => ⟨projective_weighted_value_zero_off_support ha v, Mri_100.projection_eq_zero_of_galois, projective_weighted_value_zero_off_support (fun i => (pro_100 _).2.1) v⟩)
        (k : ℝ≥0)
    (by rw [card_projective_nodes hc']; simp) ((σ : AlgebraicClosure (ZMod p)) : OnePoint _)
  have hz' : ∑ v ∈ integer_points_with_infinity _ c', isi_100 (projective_weighted_value c' z v) = k * ν := by
    rw [sum_projective_nodes hc', ← hz]
    exact Finset.sum_congr rfl fun i _ => congrArg isi_100 (projective_weighted_value_at_node hc' z i)
  simp only [box_zero_eq_top, bilinear_form_zero_right, Finset.sum_const_zero, add_zero, sum_projective_nodes hc,
      projective_weighted_value_at_node hc, hz',
    ← projective_weighted_value_at_residue] at test
  change ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (prime_ideal_extension_step (h + 2) v)) * G) - G *
      (k * ν - G) ≤
    matrix_family_bilinear_form (int_109 p (prime_ideal_extension_step (h + 2)) a σ) (g σ) at test
  change _ ≤ matrix_family_bilinear_form (int_109 p (prime_ideal_extension_step (h + 2)) a σ) ((k : ℝ≥0)⁻¹ • g σ)
  rw [matrix_family_bilinear_form_smul_right]
  have e : ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (prime_ideal_extension_step (h + 2) v)) * G) =
      G * ∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (prime_ideal_extension_step (h + 2) v))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [e] at test
  have main : G * (∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (prime_ideal_extension_step (h + 2) v))) - residue_scale_1
      η l / (ν - 1))
      ≤ matrix_family_bilinear_form (int_109 p (prime_ideal_extension_step (h + 2)) a σ) (g σ) := by
    nlinarith [mul_le_mul_of_nonneg_left key period_function_space]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left main (by positivity)

end w_arith.E.PrimeResidueEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open Ari_102.PrimeLocalAnalysis.polynomial_point_condition (prime_ideal_extension_step)

namespace residue_estimate_transfer

variable {X : Type*} [MetricSpace X] [MetricCone X]

theorem cone_norm_le_add_dist (x y : X) : isi_100 x ≤ isi_100 y + dist x y := by
  unfold isi_100
  linarith [dist_triangle x y 0]

theorem pairing_le_product_norms (x y : X) : matrix_family_bilinear_form x y ≤ isi_100 x * isi_100 y := by
  have h₁ := cone_norm_le_add_dist x y
  have h₂ := cone_norm_le_add_dist y x
  rw [dist_comm] at h₂
  have h₃ : 0 ≤ (dist x y - (isi_100 x - isi_100 y)) * (dist x y + (isi_100 x - isi_100 y)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold matrix_family_bilinear_form
  nlinarith

end residue_estimate_transfer

open residue_estimate_transfer in
theorem transfer_residue_estimate : residue_estimate_transfer := by
  intro hT hH p _ _ V n t η l ν r e r₀ q y a σ hR hν hq he wed_100
  obtain ⟨γ, μ, hγ⟩ := hT hR (by linarith) hq
  have h_lt_269 : (0 : ℝ) < t := by linarith [hR.exi_138]
  have h_loc_12196 : 3 / t ≤ 1 := by rw [div_le_one h_lt_269]; linarith [hR.exi_138]
  have h_le_5074 : 0 ≤ 3 / t := by positivity
  have hμ : ν - 3 / t ≤ μ := by
    have h := cone_norm_le_add_dist (q σ) (γ σ)
    rw [(hq σ).1, (hγ σ).1, dist_comm] at h
    linarith [(hγ σ).2.1]
  have h_lt_965 : 0 < μ := by linarith
  have hS : ∑ v, (μ - dist (a v) (γ (prime_ideal_extension_step _ v))) - residue_scale_1 η l / (ν - 1) ≤
      isi_100 (int_109 p (prime_ideal_extension_step _) a σ) := by
    have h := ((hγ σ).2.2 a fun v => (wed_100 v).2.2.1).trans (pairing_le_product_norms _ _)
    rw [(hγ σ).1, mul_comm (isi_100 _)] at h
    exact le_of_mul_le_mul_left h h_lt_965
  have ind_103 : ∀ v, isi_100 (a v) - μ + dist (a v) (γ (prime_ideal_extension_step _ v)) ≤
      if (v : ℕ) < 2 then 2 * e + 2 * r₀ else e ^ 2 / ν + 2 * r₀ := by
    intro v
    obtain ⟨hy, polynomial_descent_of_dehomogenization, -, ha⟩ := wed_100 v
    obtain ⟨h_lt_128, h_arg_1526, -⟩ := hγ (prime_ideal_extension_step _ v)
    have module_condition_of_extension := (hq (prime_ideal_extension_step _ v)).1
    have h_le_1642 : dist (y v) (γ (prime_ideal_extension_step _ v)) ≤ e - 1 + 3 / t := by
      linarith [dist_triangle (y v) (q (prime_ideal_extension_step _ v)) (γ (prime_ideal_extension_step _ v)),
          dist_comm (q (prime_ideal_extension_step _ v)) (γ (prime_ideal_extension_step _ v))]
    have hay := cone_norm_le_add_dist (a v) (equivariant_prime_family_bound v • y v)
    have h_loc_15856 := dist_triangle (a v) (equivariant_prime_family_bound v • y v) (γ (prime_ideal_extension_step _ v))
    unfold equivariant_prime_family_bound at hay h_loc_15856 ha
    split_ifs at hay h_loc_15856 ha ⊢ with polynomial_span_condition_holds
    · rw [one_smul] at hay h_loc_15856 ha
      have hr := cone_norm_le_add_dist (y v) (q (prime_ideal_extension_step _ v))
      rw [hy, module_condition_of_extension] at hr
      rw [hy] at hay
      linarith
    · have h_loc_2946 := hH (γ (prime_ideal_extension_step _ v)) (y v) e ν (by linarith) (by linarith) (by rw [h_lt_128]; linarith)
      rw [MetricCone.gauss_valuation_smul, hy] at hay
      rw [hy] at h_loc_2946
      push_cast at hay h_loc_2946
      linarith
  have hsum : ∑ v : Fin (exists_balanced_sum_decomposition t + 2), (isi_100 (a v) - μ + dist (a v) (γ (prime_ideal_extension_step _ v))) ≤
      2 * (2 * e + 2 * r₀) + exists_balanced_sum_decomposition t * (e ^ 2 / ν + 2 * r₀) := by
    refine (Finset.sum_le_sum fun v _ => ind_103 v).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsplit : ∑ v, isi_100 (a v) - ∑ v, (μ - dist (a v) (γ (prime_ideal_extension_step _ v))) =
      ∑ v, (isi_100 (a v) - μ + dist (a v) (γ (prime_ideal_extension_step _ v))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h_le_3117 : prime_weight_parameter t η l ν e (2 * r₀) =
      residue_scale_1 η l / (ν - 1) + (2 * (2 * e + 2 * r₀) + exists_balanced_sum_decomposition t * (e ^ 2 / ν + 2 * r₀)) := by
    unfold prime_weight_parameter
    ring
  rw [h_le_3117]
  linarith

end w_arith.E.PrimeResidueEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open Ari_102.PrimeLocalAnalysis.polynomial_point_condition (prime_ideal_extension_step)

namespace residue_class_bound_1

section Field
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem interpolate_filtration_of_two_terms {k : ℕ} {c : Fin (k + 2) → ℤ} (hc : Function.Injective fun i => (c i : K))
    (z : Fin (k + 2) → M.F) (hz : ∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → z v = 0) (s : ℤ) :
    int_109 p c z s = z 0 ⊞₂ z 1 := by
  classical
  have scaled_pair_sum : ∀ i, (if h : ∃ j, ((c j : K) : OnePoint K) =
      ((c i : K) : OnePoint K) then z h.choose else 0) =
      z i := fun i => by
    have h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
    simp only [dite_eq_left h]
    rw [hc (OnePoint.coe_injective h.choose_spec)]
  have ne : ((c 0 : K) : OnePoint K) ≠ ((c 1 : K) : OnePoint K) := fun e => by
    have := hc (OnePoint.coe_injective e)
    simp at this
  unfold int_109
  rw [finite_point_modification_stable (N := {((c 0 : K) : OnePoint K), ((c 1 : K) : OnePoint K)}) p]
  · refine Eq.trans ?_ (congrArg₂ (· ⊞₂ ·) (scaled_pair_sum 0) (scaled_pair_sum 1))
    convert finite_modification_pair p _ _ ne
  · intro v wed_100
    rcases Finset.mem_insert.1 wed_100 with rfl | wed_100
    · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    · rw [Finset.mem_singleton.1 wed_100]
      exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩
  · intro v wed_100 hn
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 wed_100
    rw [scaled_pair_sum]
    refine hz i ?_
    by_contra hi
    have : i = 0 ∨ i = 1 := by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
    rcases this with rfl | rfl <;> simp at hn
end Field

end residue_class_bound_1

open residue_class_bound_1 in
theorem residue_class_estimate : residue_class_bound_1 := by
  intro p _ _ V k z r σ hk hz
  have hc := polynomial_point_condition.fin_three_cast_injective_1 (AlgebraicClosure (ZMod p)) p hk
  let z' : Fin (k + 2) → V.M.F := fun v => if 2 ≤ (v : ℕ) then 0 else z v
  have two : int_109 p (prime_ideal_extension_step _) z' σ = z 0 ⊞₂ z 1 := by
    rw [interpolate_filtration_of_two_terms p hc z' (fun v wed_100 => ite_eq_left_iff.2 fun h => absurd wed_100 h) σ]
    simp [z']
  rw [← two]
  refine (dist_interpolate_int_le_sum p hc z z' σ).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have nonproportional_of_distinct_unit_residues : ∀ i : Fin k, dist (z i.succ.succ) (z' i.succ.succ) ≤ r := fun i => by
    simp only [z', Fin.val_succ, le_add_iff_nonneg_left, zero_le, ite_true]
    exact hz _ (by simp)
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => nonproportional_of_distinct_unit_residues i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  simp only [z', Fin.val_zero, Fin.val_succ]
  simp only [show ¬ 2 ≤ 0 from by omega, show ¬ 2 ≤ 0 + 1 from by omega, ite_false, dist_self,
                                                                    zero_add]
  exact sum

end w_arith.E.PrimeResidueEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace weighted_residue_bound_2

theorem sum_min_shift_div_pow (k : ℕ) : ∑ v : Fin (k + 2), (equivariant_prime_family_bound v : ℝ) = 2 + k / 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [equivariant_prime_family_bound, Fin.val_succ]
  ring

end weighted_residue_bound_2

theorem weighted_residue_estimate_1 : weighted_residue_bound_2 := by
  intro K A d C n j s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hs hj h_le_6526 h_loc_679
  have ok := hs.ok
  obtain ⟨C', rfl, height_bound_scaled_monomial⟩ := w_arith.Pri_100.eventually_exists_rat_combination (C₀ := 10) hA le_rfl 1
      (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  have height_bound_scaled_monomial := w_arith.Pri_100.eventually_iff_affine_relations.1 height_bound_scaled_monomial s ok
  have hw := w_arith.Pri_100.eventually_iff_affine_relations.1 w_arith.Pri_100.eventually_number_field_approximation s ok
  have h_loc_9582 := w_arith.Pri_100.eventually_iff_affine_relations.1 (w_arith.Pri_100.aeval_bind_of_aeval_eq 8 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))
    (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))) s ok
  obtain ⟨ht, core_of_structural_hypotheses, h_le_2706⟩ := w_arith.Pri_100.eventually_iff_affine_relations.1 w_arith.Pri_100.eventually_scale_bounds s ok
  rw [pow_one] at h_loc_9582
  have hlo : 0 ≤ lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam := by linarith [hw.lower_scale_ge]
  have e : (scale_tolerance (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam : ℝ) = lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam :=
      Real.coe_toNNReal _ hlo
  have blo_104 : 1 ≤ s.J := by linarith
  obtain ⟨w, hw₀, -, h_loc_10644⟩ := height_bound_scaled_monomial U.y₁ U.y₂ _ _ _ _ U.left_is_rat U.right_is_rat (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)
  set c := scale_tolerance (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam
  have hz := hw₀.smul hA c
  set R := ⌈(c : ℝ) * (w_arith.Pri_100.hom_200 s + 1 + (w_arith.Pri_100.hom_200 s + 1) + 1) + 2⌉₊
  have round : ∀ v : Fin (exists_balanced_sum_decomposition (w_arith.Pri_100.hom_200 s) + 2), ∃ u, A.type_a_weight_parity_condition u ∧ scale_radius_condition u 1 R ∧
      d.D u ≤ equivariant_prime_family_bound v * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) ∧ dist u (equivariant_prime_family_bound v • c • w) ≤
          2 ∧ |u.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 := by
    intro v
    have wed_100 : (equivariant_prime_family_bound v : ℝ) ≤ 1 := by unfold equivariant_prime_family_bound; split_ifs <;> norm_num
    obtain ⟨u, fin, relation_term_weight, hD, mab_100, mean⟩ := (hz.smul hA (equivariant_prime_family_bound v)).modular_transition hA one_pos
      (R' := R) (by
        refine le_trans ?_ (Nat.le_ceil _)
        have : 0 ≤ (c : ℝ) * (w_arith.Pri_100.hom_200 s + 1 + (w_arith.Pri_100.hom_200 s + 1) + 1) := by positivity
        nlinarith [(equivariant_prime_family_bound v).2])
    exact ⟨u, fin, relation_term_weight, hD, by simpa using mab_100, by simpa using mean⟩
  choose u fin relation_term_weight hD mab_100 mean using round
  have h_loc_21451 : ∀ v, (equivariant_prime_family_bound v • U.g v • c • w).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun v => by
    rw [Mri_100.residue_weight_eq_succ, (smul_preserves_invariants _ _).2, hz.mean, mul_zero]
  have h_loc_19040 : ∀ v, dist (U.g v • u v) (equivariant_prime_family_bound v • U.g v • c • w) ≤ 2 := fun v => by
    rw [← smul_comm (U.g v) (equivariant_prime_family_bound v), _root_.dist_smul]
    exact mab_100 v
  refine ⟨fun v => U.g v • c • w, fun v => U.g v • u v, R, isi_100 (c • w), ?_, fun v => ⟨(fin v).aeval_preserves_congruence _,
    scale_radius_one_iff.1 ((filtration_conditions_smul (U.g v)).2 (relation_term_weight v)), by
      rw [(smul_preserves_invariants _ _).2]; exact mean v, by
        rw [isi_100, isi_100, ← _root_.dist_smul (U.g v) (c • w) 0, pri_109], h_loc_19040 v,
    (dist_normalize_le_of_zero (paired_integrals_unit A) _ (h_loc_21451 v)).1.trans (h_loc_19040 v)⟩, ?_, ?_⟩
  · have hc : (c : ℝ) ≤ s.lam := e ▸ hw.lo_le
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    nlinarith
  · calc ∑ v, d.D (U.g v • u v) = ∑ v, d.D (u v) := Finset.sum_congr rfl fun v _ => d.degree_invariant_of_weight_parity _ (fin v)
      _ ≤ ∑ v, (equivariant_prime_family_bound v : ℝ) * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) :=
          Finset.sum_le_sum fun v _ => hD v
      _ = _ := by
        rw [← Finset.sum_mul, weighted_residue_bound_2.sum_min_shift_div_pow, e, lie_word_functional_of_graph_condition]
        push_cast
        ring
  · have hti : lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam * s.inu_100 1 ≤ 1 := by
      rw [Sc.inu_100, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    refine ((U.iterate_upper_bound_add.eve_100 U.lift₂).eve_100 h_loc_10644).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [map_to_residue_field_smul]
    refine polynomial_point_condition.scaled_pair_sum_estimate (𝒮 p) hj ⟨zero_le_one, le_rfl⟩ U.location U.local_data (fun E E' hE hle_121 => ?_) _
        (U.hat p v).1
      (U.hat p v).2
    rw [polynomial_point_condition.scaled_pair_sum, EquivariantResidueModel.map_nnreal_smul, EquivariantResidueModel.map_pair_add, DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul, e]
    have h₄ := (dist_triangle _ _ _).trans
        (add_le_add h₃ (dist_translate_scaled_sum _ _ ((𝒮 p).exi_102 ((𝒮 p).T.EquivariantPeriodMap j 1 E))
      ((𝒮 p).exi_102 ((𝒮 p).T.G j E'))))
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo, h₁ E hE, h₂ E' hle_121]

end w_arith.E.PrimeResidueEstimates

end

end
