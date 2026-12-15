import P.LocalComponentLifting_M78262

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open w_arith.Pri_100 (Ari_100 hom_200 weight_pairing_of_twisted_conjugacy eval_append_rename_right finsum_over_fiber_eq_base_add_ite)

namespace shadow_approximation_displacement_bound

private theorem invariant_smul {K : Type} [Field K] {W : NormalizedMeasureAction K} (g : residue_coordinate_space) (x : W.M.F) : isi_100 (g • x) =
    isi_100 x := by
  rw [isi_100, isi_100, ← dist_smul g x 0, pri_109]

private theorem bounded_filtration_floor {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {y : M.F} {R : ℝ}
    (hR : 0 ≤ R)
    (h : scale_radius_condition y 1 R) : weighted_atlas_transform.is_bounded_integral_filtration y ⌊R⌋₊ := by
  obtain ⟨hm, top, bot⟩ := h
  have step : ∀ a, y.step a = y.step (⌈a⌉ : ℤ) := fun a => by simpa using hm a
  have fl : ((⌊R⌋₊ : ℕ) : ℝ) = ((⌊R⌋ : ℤ) : ℝ) := by
    rw [← Int.natCast_floor_eq_floor hR]; rfl
  refine ⟨step, ?_, bot _ ?_⟩
  · rw [← top, step (-R), step (-((⌊R⌋₊ : ℕ) : ℝ)), fl, Int.ceil_neg, Int.ceil_neg,
        Int.floor_intCast]
  · exact Nat.lt_floor_add_one R

private def filtration_data_of_injective_cast {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ} (v : Fin k → ℕ)
    (wed_100 : Function.Injective fun a => ((v a : ℤ) : K)) (z : Fin k → M.F) (R : Fin k → ℕ)
    (hz : ∀ a, weighted_atlas_transform.is_bounded_integral_filtration (z a) (R a)) : weighted_atlas_transform.Data_1 M k where
  g a := cast_int_matrix K !![1, -(v a : ℤ); 0, 1]
  det a := by simp [cast_int_matrix, Matrix.det_fin_two]
  exists_uniform_weight_relation a b h e := h (wed_100 (by simpa [cast_int_matrix] using e.symm))
  z := z
  R := R
  int := hz

private theorem cast_injective_of_sub_not_dvd {K : Type} [Field K] (p : ℕ) [CharP K p] {k : ℕ} {v : Fin k → ℕ}
    (h : ∀ a b, a ≠ b → ¬ (p : ℤ) ∣ (v a : ℤ) - v b) : Function.Injective fun a =>
        ((v a : ℤ) : K) :=
  fun a b e => by
    by_contra hab
    refine h a b hab ((CharP.intCast_eq_zero_iff K p _).1 ?_)
    push_cast
    exact sub_eq_zero.2 (by exact_mod_cast e)

private theorem integral_filtration_congruence {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ} (v : Fin k → ℕ)
    (wed_100 : Function.Injective fun a => ((v a : ℤ) : K)) (z : Fin k → M.F) (R : Fin k → ℕ)
    (hz : ∀ a, weighted_atlas_transform.is_bounded_integral_filtration (z a) (R a)) {x : ℤ} (hx : ∀ a, ((x - v a : ℤ) : K) ≠ 0) :
    (filtration_data_of_injective_cast v wed_100 z R hz).uniform_polynomial_criterion ((x : K), ((1 : ℤ) : K)) :=
  ⟨fun e => by simpa using congrArg Prod.snd e, fun a => by
    have := hx a
    push_cast at this
    simpa [filtration_data_of_injective_cast, weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, cast_int_matrix, sub_eq_add_neg] using this⟩

variable {p : ℕ} [Fact p.Prime] [NeZero p] {OrbitChartFamily : prime_measure_space_2 p} {n k : ℕ} {lam η : ℝ}

private theorem bounded_filtration_family_estimate (S : EquivariantResidueModel OrbitChartFamily n lam η) {v : Fin k → ℕ}
    (wed_100 : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p))) (z : Fin k → OrbitChartFamily.M.F)
    (R : Fin k → ℕ)
    (hz : ∀ a, weighted_atlas_transform.is_bounded_integral_filtration (z a) (R a)) (h0 : ∀ a, ((v a : ℤ) : AlgebraicClosure (ZMod p)) ≠ 0)
    (y : Fin k → S.W.M.F) :
    dist ((filtration_data_of_injective_cast v wed_100 z R hz).exi_113 (((0 : ℤ) : AlgebraicClosure (ZMod p)),
        ((1 : ℤ) : AlgebraicClosure (ZMod p))))
      (S.exi_102 (int_109 p (fun a => (v a : ℤ)) y 0)) ≤ ∑ a, dist (z a) (S.exi_102 (y a)) := by
  set D := filtration_data_of_injective_cast v wed_100 z R hz
  have hQ : D.uniform_polynomial_criterion (((0 : ℤ) : AlgebraicClosure (ZMod p)), ((1 : ℤ) : AlgebraicClosure (ZMod p))) :=
    integral_filtration_congruence v wed_100 z R hz fun a => by simpa using h0 a
  have hg : ∀ a, D.g a = weighted_atlas_transform.projective_point_matrix ((((v a : ℤ) : AlgebraicClosure (ZMod p))) : OnePoint _) :=
      fun a => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, filtration_data_of_injective_cast, weighted_atlas_transform.projective_point_matrix, cast_int_matrix]
  have e : D.exi_113 (((0 : ℤ) : AlgebraicClosure (ZMod p)), ((1 : ℤ) : AlgebraicClosure (ZMod p))) =
      int_109 p (fun a => (v a : ℤ)) D.z 0 := by
    rw [diagonal_fiber_identity p wed_100 OrbitChartFamily.mass D hg, ← D.fiber_value_eq_of_criterion hQ, Int.cast_one]
  rw [e, EquivariantResidueModel.exi_102, ← hom_of_submodule_bounds p wed_100]
  exact dist_interpolate_int_le_sum p wed_100 _ _ 0

private def integral_unimodular_tuple {A : DenseRationalPlaceSystem} {k : ℕ} (E : weighted_atlas_transform.Data_1 A.M k) (v : Fin k → ℕ) (H : ℕ)
    (hg : ∀ a, E.g a = cast_int_matrix ℚ !![1, -(v a : ℤ); 0, 1]) (hf : ∀ a, A.type_a_weight_parity_condition (E.z a))
    (hH : ∀ a, v a ≤ H)
    (h1 : 1 ≤ H) : DenseRationalPlaceSystem.IntegralUnimodularTuple A k where
  toData_1 := E
  exists_factorial_unit_threshold_of_std a := !![1, -(v a : ℤ); 0, 1]
  cast := hg
  one a := by simp [Matrix.det_fin_two]
  fin := hf
  H := H
  bound a := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := hH a
    fin_cases i <;> fin_cases j <;> simp <;> omega

private theorem uniform_radius_energy_estimate {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} (hA : d.UniformBoxBounds C) {k R₀ : ℕ}
    (hk : 0 < k)
    (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (residue_pair_value_1 : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin (0, 1))) (hR : ∀ a, E.R a = R₀) {B L μ : ℝ}
    (hD : ∀ a, d.D (E.z a) ≤ B) (hμ : ∀ a, (E.z a).mul_volume_ball_le_lintegral_of_circle_average = μ) (h_le_8774 : |μ| ≤ 2)
    (hL : C * ((k : ℝ) * R₀) ^ 2 * Real.log (2 * E.H * (k * R₀)) ≤ k * L) :
    IsRat d ((k : ℝ≥0)⁻¹ • E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (0, 1))).exists_maximal_ideal_of_valuation (R₀ + 2) (B + L) ∧
      ((k : ℝ≥0)⁻¹ • E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (0, 1))).mul_volume_ball_le_lintegral_of_circle_average = μ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ne : eventually_bounded_family_relation_of_mem_adjoin (0, 1) ≠ 0 := residue_pair_value_1.1
  have arithmetic_compatibility_of_three_comparisons : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R₀ := by
    simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, hR]
  have fib := E.fiber_value_eq_of_criterion residue_pair_value_1
  have mean : ((k : ℝ≥0)⁻¹ • E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (0, 1))).mul_volume_ball_le_lintegral_of_circle_average = μ := by
    rw [Mri_100.residue_weight_eq_succ, ← fib, weighted_atlas_transform.Data_1.projection_weight_eq_sum_1 _ ne]
    simp only [hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have range : filtration_level_condition ((k : ℝ≥0)⁻¹ • E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (0, 1))) R₀ := by
    have := (WeightFiltrationSplitting.filtration_level_of_bounded_integral (E.integral_filtration_at_infty ne)).smul (k : ℝ≥0)⁻¹
    rw [fib] at this
    convert this using 1
    rw [arithmetic_compatibility_of_three_comparisons]
    push_cast
    field_simp
  have fin := (DenseRationalPlaceSystem.weight_parity_transform E.toData_1 E.fin (eventually_bounded_family_relation_of_mem_adjoin (0, 1))).smul (k : ℝ≥0)⁻¹
  refine ⟨(IsRat.exists_maximal_ideal_of_valuation hA fin range).mono (by rw [mean]; linarith) ?_, mean⟩
  have exc_101 : ht ((0 : ℤ), (1 : ℤ)) = 0 := by simp [ht]
  have h₁ := hA.log_bound_5 E (0, 1) (isCoprime_zero_left.2 isUnit_one) residue_pair_value_1
  have hs : d.D ((k : ℝ≥0)⁻¹ • E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (0, 1))) = (k : ℝ)⁻¹ * d.D (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (0, 1))) := by
    simpa using d.density_shift_smul (k : ℝ≥0)⁻¹ 0 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (0, 1)))
  have hsum : ∑ a, d.D (E.z a) ≤ k * B := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ B fun a _ => hD a
  rw [exc_101, arithmetic_compatibility_of_three_comparisons] at h₁
  rw [hs, inv_mul_le_iff₀ hk']
  nlinarith

private theorem pairwise_exception_bound {C₀ : ℕ} {J ε V : ℝ} {k : ℕ} {v : Fin k → ℕ} (wed_100 : Function.Injective v)
    (height_cons_one_le_sum : ∀ a, 1 ≤ v a) (hV : ∀ a, (v a : ℝ) ≤ V) (exh_100 : 2 * Real.log V ≤ ε * prime_measure_cutoff C₀ J)
    (hε : 0 ≤ ε) :
    hol_101 ((k * k + k) * ε) fun p : TupleClosureAxioms C₀ J =>
      (∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧ ∀ a,
          ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) := by
  have h_loc_17741 : ∀ m : ℤ, m ≠ 0 → |(m : ℝ)| ≤ V → 2 * Real.log |(m : ℝ)| ≤ ε * prime_measure_cutoff C₀ J :=
      fun m hm h =>
    le_trans (by gcongr) exh_100
  have pair : ∀ a b : Fin k, hol_101 ε fun p : TupleClosureAxioms C₀ J => a ≠ b →
      ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b := fun a b => by
    by_cases hab : a = b
    · exact hol_101.pri_100 hε fun _ h => absurd hab h
    have hm : (v a : ℤ) - v b ≠ 0 := sub_ne_zero.2 fun e => hab (wed_100 (by exact_mod_cast e))
    refine (hol_101.exists_coeff_not_dvd hm (h_loc_17741 _ hm ?_)).mono le_rfl fun _ h _ => h
    have h₁ := hV a
    have h₂ := hV b
    have h₃ : (1 : ℝ) ≤ v a := by exact_mod_cast height_cons_one_le_sum a
    have h₄ : (1 : ℝ) ≤ v b := by exact_mod_cast height_cons_one_le_sum b
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have one : ∀ a : Fin k, hol_101 ε fun p : TupleClosureAxioms C₀ J => ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) := fun a => by
    have hm : (v a : ℤ) ≠ 0 := by have := height_cons_one_le_sum a; omega
    refine hol_101.exists_coeff_not_dvd hm (h_loc_17741 _ hm ?_)
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact hV a
  refine ((hol_101.outside_exception_forall fun a => hol_101.outside_exception_forall (pair a)).eve_100 (hol_101.outside_exception_forall one)).mono
      (le_of_eq (by ring))
    fun p h => ⟨fun a b => h.1 a b, h.2⟩

private theorem expectation_fin_congr {N N' : ℕ} (h : N = N') (F : ℕ → ℝ) :
    (𝔼 t : Fin N, F t) = 𝔼 t : Fin N', F t := by
  subst h
  rfl

private theorem log_le_eleven_mul {x J t : ℝ} (hx : 0 ≤ x) (h : x ≤ J ^ 11) (blo_104 : 1 ≤ J)
    (ht : Real.log J ≤ t) :
    Real.log x ≤ 11 * t := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using (Real.log_nonneg blo_104).trans ht
  · calc Real.log x ≤ Real.log (J ^ 11) := Real.log_le_log hx h
      _ = 11 * Real.log J := by rw [Real.log_pow]; norm_num
      _ ≤ 11 * t := by linarith

private theorem quadratic_log_error_bound {C t l k R₀ X : ℝ} (C0 : 0 ≤ C) (hC : 198 * C ≤ t) (t1 : 1 ≤ t)
    (tendsto_coeff_sum_smul : t ^ 6 ≤ l)
    (com_109 : 0 ≤ k) (hk : k ≤ 2 * l) (local_pair_relation : 0 ≤ R₀) (hR : R₀ ≤ 3 * l * t ^ 2)
    (hX : Real.log X ≤ 11 * t) :
    C * (k * R₀) ^ 2 * Real.log X ≤ k * l ^ 4 := by
  have t0 : 0 ≤ t := by linarith
  have analytic_at_of_local_condition : 0 ≤ l := le_trans (by positivity) tendsto_coeff_sum_smul
  calc C * (k * R₀) ^ 2 * Real.log X ≤ C * (k * R₀) ^ 2 * (11 * t) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
    _ = k * (11 * C * (k * R₀ ^ 2 * t)) := by ring
    _ ≤ k * (11 * C * ((2 * l) * (3 * l * t ^ 2) ^ 2 * t)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) com_109
        refine mul_le_mul_of_nonneg_right
            (mul_le_mul hk (pow_le_pow_left₀ local_pair_relation hR 2) (by positivity) (by positivity)) t0
    _ = k * ((198 * C) * (l ^ 3 * t ^ 5)) := by ring
    _ ≤ k * (t * (l ^ 3 * t ^ 5)) := by gcongr
    _ = k * (l ^ 3 * t ^ 6) := by ring
    _ ≤ k * (l ^ 3 * l) := by gcongr
    _ = k * l ^ 4 := by ring

private theorem quadratic_radius_error_bound {t l J H k R₀ : ℝ} (t1 : 1 ≤ t) (tendsto_coeff_sum_smul : t ^ 6 ≤ l) (height_succ_le_pow_two : 10 ^ 6 ≤ l)
    (h_le_3982 : l ^ 20 ≤ J)
    (hH : H ≤ 9 * J ^ 10) (com_109 : 0 ≤ k) (hk : k ≤ 2 * l) (local_pair_relation : 0 ≤ R₀) (hR : R₀ ≤ 3 * l * t ^ 2) :
    2 * H * (k * R₀) ≤ J ^ 11 := by
  have t0 : 0 ≤ t := by linarith
  have analytic_at_of_local_condition : 0 ≤ l := by linarith
  have t2 : t ^ 2 ≤ l := le_trans (pow_le_pow_right₀ t1 (by norm_num)) tendsto_coeff_sum_smul
  have h_loc_23798 : k * R₀ ≤ 6 * l ^ 3 := by
    calc k * R₀ ≤ (2 * l) * (3 * l * t ^ 2) := mul_le_mul hk hR local_pair_relation (by positivity)
      _ = 6 * l ^ 2 * t ^ 2 := by ring
      _ ≤ 6 * l ^ 2 * l := by gcongr
      _ = 6 * l ^ 3 := by ring
  have exists_affine_fourth_power_repr : 108 * l ^ 3 ≤ J := by
    calc 108 * l ^ 3 ≤ l * l ^ 3 := by gcongr; linarith
      _ = l ^ 4 := by ring
      _ ≤ l ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ J := h_le_3982
  calc 2 * H * (k * R₀) ≤ 2 * (9 * J ^ 10) * (6 * l ^ 3) := by gcongr
    _ = J ^ 10 * (108 * l ^ 3) := by ring
    _ ≤ J ^ 10 * J := by gcongr
    _ = J ^ 11 := by ring

private theorem log_power_le_inverse_power_mul {t l J N : ℝ} (tendsto_coeff_sum_smul : t ≤ l) (height_succ_le_pow_two : 10 ^ 6 ≤ l) (h_le_3982 : l ^ 20 ≤ J)
    (h_le_4289 : Real.log J ≤ t)
    (hN : J ^ 9 ≤ N) : 2 * Real.log (J ^ 11) ≤ l⁻¹ ^ 7 * N := by
  have analytic_at_of_local_condition : 0 < l := by linarith
  have complex_sequence_estimate : 1 ≤ J := (one_le_pow₀ (by linarith)).trans h_le_3982
  rw [Real.log_pow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  have exh_100 : Real.log J ≤ l := h_le_4289.trans tendsto_coeff_sum_smul
  calc 2 * ((11 : ℕ) * Real.log J) * l ^ 7 ≤ 22 * l * l ^ 7 := by
        push_cast
        have := mul_le_mul_of_nonneg_right exh_100 (pow_nonneg analytic_at_of_local_condition.le 7)
        linarith
    _ ≤ l * l * l ^ 7 := by gcongr; linarith
    _ = l ^ 9 := by ring
    _ ≤ l ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ J := h_le_3982
    _ ≤ J ^ 9 := le_self_pow₀ complex_sequence_estimate (by norm_num)
    _ ≤ N := hN

private theorem inverse_power_error_le_1 {l k : ℝ} (height_succ_le_pow_two : 10 ^ 6 ≤ l) (com_109 : 0 ≤ k) (hk : k ≤ 2 * l) :
    l⁻¹ ^ 5 + (k * k + k) * l⁻¹ ^ 7 ≤ 2 * l⁻¹ ^ 3 := by
  have analytic_at_of_local_condition : 0 < l := by linarith
  have x0 : 0 < l⁻¹ := inv_pos.2 analytic_at_of_local_condition
  have x1 : l⁻¹ ≤ 1 / 10 := by rw [inv_le_comm₀ analytic_at_of_local_condition (by norm_num)]; linarith
  have admissible_of_bounded_matrix_tests : k * l⁻¹ ≤ 2 := by rw [← div_eq_mul_inv, div_le_iff₀ analytic_at_of_local_condition]; linarith
  have h_le_2974 : 0 ≤ k * l⁻¹ := by positivity
  have hx2 : l⁻¹ ^ 2 ≤ 1 / 100 := by nlinarith
  have a1 : l⁻¹ ^ 5 ≤ l⁻¹ ^ 3 / 100 := by
    have := mul_le_mul_of_nonneg_left hx2 (pow_pos x0 3).le
    rw [show l⁻¹ ^ 5 = l⁻¹ ^ 3 * l⁻¹ ^ 2 by ring]
    linarith
  have a2 : l⁻¹ ^ 6 ≤ l⁻¹ ^ 5 := pow_le_pow_of_le_one x0.le (by linarith) (by norm_num)
  calc l⁻¹ ^ 5 + (k * k + k) * l⁻¹ ^ 7 =
        l⁻¹ ^ 5 + (k * l⁻¹) ^ 2 * l⁻¹ ^ 5 + (k * l⁻¹) * l⁻¹ ^ 6 := by ring
    _ ≤ l⁻¹ ^ 5 + 2 ^ 2 * l⁻¹ ^ 5 + 2 * l⁻¹ ^ 6 := by gcongr
    _ ≤ 2 * l⁻¹ ^ 3 := by linarith [pow_pos x0 3]

private theorem quadratic_defect_bound {nu r Y distinguished_element Ψ l t k : ℝ} (analytic_matrix_of_recurrence : 0 ≤ nu) (tendsto_inv_pow_at_top_zero : 0 ≤ r) (hr : r ≤ nu + 2)
    (hu : nu ≤ 3 / 2 * l * t) (hk : l ≤ k) (height_succ_le_pow_two : 10 ^ 6 ≤ l) (integral_base_of_positive_level : 4 ≤ t)
    (parabolic_lie_automorphism_exp_of_nilpotent_ad : Ψ ≤ r ^ 2 - Y + 4 * r ^ 2 / k)
    (hY : distinguished_element ≤ Y) : distinguished_element ≤ nu ^ 2 - Ψ + 23 * l * t ^ 2 := by
  have analytic_at_of_local_condition : 0 < l := by linarith
  have r2 : r ≤ 2 * l * t := by nlinarith
  have h1 : 4 * r ^ 2 / k ≤ 4 * r ^ 2 / l := div_le_div_of_nonneg_left (by positivity) analytic_at_of_local_condition hk
  have h2 : 4 * r ^ 2 / l ≤ 16 * l * t ^ 2 := by
    rw [div_le_iff₀ analytic_at_of_local_condition]
    nlinarith [pow_le_pow_left₀ tendsto_inv_pow_at_top_zero r2 2]
  have h3 : r ^ 2 ≤ nu ^ 2 + 4 * nu + 4 := by nlinarith
  have h4 : 4 * nu + 4 ≤ 7 * l * t ^ 2 := by nlinarith
  linarith

end shadow_approximation_displacement_bound

theorem residue_set_of_reduction (h_arg_1252 : residue_set_bound) (h_arg_5223 : residue_configuration_condition_1)
    (h_arg_8180 : finite_residue_condition)
    (h_loc_20115 : prime_reduction_condition) : shadow_approximation_displacement_bound := by
  intro _ A d C n a s _ _ _ 𝒮 T c I u uo R B ς e δ hA hs st hR hB hu hn i
  classical
  have ok := hs.ok
  obtain ⟨-, -, -, -, -, -, log_height_le_of_size_bound, -⟩ := h_arg_8180 hs
  have polynomial_criterion_of_valuation_reduction : (10 : ℝ) ^ 6 ≤ hom_200 s := (w_arith.Pri_100.le_threshold_of_le_million le_rfl).trans ok.1
  have dependent_of_height_axioms : 57 ≤ w_arith.Pri_100.Ari_100.al := by
    have := hs.exponent
    have := hs.order
    have := hs.accuracy
    nlinarith
  have tendsto_coeff_sum_smul : hom_200 s ^ 57 ≤ s.lam := ok.pow_le_lambda dependent_of_height_axioms
  have h_le_3982 : s.lam ^ 530 ≤ s.J := ok.lambda_pow_le_scale w_arith.Pri_100.Ari_100.exponent_lower_bound
  have h_le_4289 : Real.log s.J ≤ hom_200 s := ok.2.2.2
  have hC : 198 * C ≤ hom_200 s :=
    (w_arith.Pri_100.tre_100 (by linarith only [(inferInstance : w_arith.Pri_100.has_normalized_inverse_data C).le,
                                   (w_arith.Pri_100.Ari_100.m).cast_nonneg (α := ℝ)])).trans ok.1
  have C0 : 0 ≤ C := hA.nonneg
  have t1 : (1 : ℝ) ≤ hom_200 s := le_trans (by norm_num) polynomial_criterion_of_valuation_reduction
  have h_le_8469 : hom_200 s ^ 6 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans tendsto_coeff_sum_smul
  have h_le_4999 : hom_200 s ≤ s.lam := (le_self_pow₀ t1 (by norm_num)).trans tendsto_coeff_sum_smul
  have h_le_7023 : hom_200 s ^ 2 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans h_le_8469
  have t11 : 11 * hom_200 s ≤ s.lam := by nlinarith only [h_le_7023, polynomial_criterion_of_valuation_reduction, t1]
  have height_succ_le_pow_two : (10 : ℝ) ^ 6 ≤ s.lam := polynomial_criterion_of_valuation_reduction.trans h_le_4999
  have analytic_at_of_local_condition : 0 < s.lam := by linarith only [height_succ_le_pow_two]
  have l1 : (1 : ℝ) ≤ s.lam := by linarith only [height_succ_le_pow_two]
  have h_le_1330 : s.lam ^ 20 ≤ s.J := (pow_le_pow_right₀ l1 (by norm_num)).trans h_le_3982
  have complex_sequence_estimate : (1 : ℝ) ≤ s.J := (one_le_pow₀ l1).trans h_le_1330
  have h_le_3770 : s.lam ≤ s.J := (le_self_pow₀ l1 (by norm_num)).trans h_le_1330
  have hJ2 : 2 * s.lam ≤ s.J := by
    have : 2 * s.lam ≤ s.lam ^ 20 := by
      calc 2 * s.lam ≤ s.lam * s.lam := by gcongr; linarith only [height_succ_le_pow_two]
        _ = s.lam ^ 2 := by ring
        _ ≤ s.lam ^ 20 := pow_le_pow_right₀ l1 (by norm_num)
    exact this.trans h_le_1330
  have h_le_2053 : s.J ≤ s.J ^ 10 := le_self_pow₀ complex_sequence_estimate (by norm_num)
  have local_pair_relation : 0 ≤ R := SiegelGeneratorStep.IsRat.radius_nonneg_of_is_rat st.rat
  obtain ⟨w, finite_differential_height_data, h_arg_12688, block_coordinate_index, h_arg_8891, h_arg_5222⟩ :=
      st.rat.modular_transition hA one_pos (R' := R + 2) (by linarith only [])
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℕ, R₀ = ⌊R + 2⌋₊ := ⟨_, rfl⟩
  have h_loc_10718 : weighted_atlas_transform.is_bounded_integral_filtration w R₀ := hR₀ ▸ shadow_approximation_displacement_bound.bounded_filtration_floor (by linarith only [local_pair_relation]) h_arg_12688
  have h_loc_7938 : (R₀ : ℝ) ≤ R + 2 := hR₀ ▸ Nat.floor_le (by linarith only [local_pair_relation])
  set g := (c.box i).g
  have scaled_pair_sum : ∀ t, weighted_atlas_transform.is_bounded_integral_filtration (g t • w) R₀ := fun t =>
    scale_radius_one_iff.1 ((filtration_conditions_smul (g t) (δ := 1)).2 (scale_radius_one_iff.2 h_loc_10718))
  set k := ⌈s.lam⌉₊ with hk
  set m' := ⌈8 * s.J ^ 10 / k⌉₊ with hm'
  have exists_compatible_local_transform : s.lam ≤ k := Nat.le_ceil _
  have hku : (k : ℝ) ≤ 2 * s.lam := (Nat.ceil_lt_add_one analytic_at_of_local_condition.le).le.trans (by linarith only [l1])
  have com_109 : 0 < k := by exact_mod_cast analytic_at_of_local_condition.trans_le exists_compatible_local_transform
  have global_bound_of_local_estimates_1 : 8 * s.J ^ 10 ≤ (k : ℝ) * m' := by
    have := Nat.le_ceil (8 * s.J ^ 10 / k)
    rw [div_le_iff₀ (by positivity)] at this
    linarith only [this]
  have h_loc_11603 : (k : ℝ) * m' ≤ 9 * s.J ^ 10 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 8 * s.J ^ 10 / k by positivity)
    rw [← hm'] at this
    have h1 : (k : ℝ) * m' ≤ k * (8 * s.J ^ 10 / k + 1) := by gcongr
    rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_one] at h1
    have : (k : ℝ) ≤ s.J ^ 10 := hku.trans (hJ2.trans h_le_2053)
    linarith only [h1, this]
  have m0 : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · rw [h] at global_bound_of_local_estimates_1
      push_cast at global_bound_of_local_estimates_1
      linarith only [global_bound_of_local_estimates_1, pow_pos (by linarith only [complex_sequence_estimate] : (0 : ℝ) < s.J) 10]
    · exact h
  obtain ⟨v, E, wed_100, h_le_943, h_loc_2030, h_loc_3017, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ :=
      h_arg_1252 (K := ℚ) (M := A.M) (k := k) (m' := m') (R := R₀)
    (fun t => g t • w) (r := isi_100 w) com_109 m0 scaled_pair_sum (fun t => shadow_approximation_displacement_bound.invariant_smul _ _)
  have sub_mem_of_equal_images : Function.Injective v := fun a b h => by
    by_contra hab
    exact E.exists_uniform_weight_relation hab (by simp [h_le_943, cast_int_matrix, h])
  have h_le_1377 : 1 ≤ k * m' := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero com_109.ne' m0.ne')
  set Z := shadow_approximation_displacement_bound.integral_unimodular_tuple E v (k * m') h_le_943 (fun a => by rw [h_loc_2030]; exact finite_differential_height_data.aeval_preserves_congruence _)
      (fun a => (wed_100 a).2) h_le_1377 with h_arg_7554
  have residue_pair_value_1 : Z.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin (0, 1)) := ⟨by simp [eventually_bounded_family_relation_of_mem_adjoin], fun a => by
    have := (wed_100 a).1
    simp [Z, shadow_approximation_displacement_bound.integral_unimodular_tuple, weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, h_le_943, cast_int_matrix, eventually_bounded_family_relation_of_mem_adjoin]
    omega⟩
  have h_le_6101 : 2 ≤ s.lam * hom_200 s ^ 2 :=
    le_trans (by linarith only [height_succ_le_pow_two]) (le_mul_of_one_le_right analytic_at_of_local_condition.le (one_le_pow₀ t1))
  have h_loc_21996 : (R₀ : ℝ) ≤ 3 * s.lam * hom_200 s ^ 2 := by linarith only [h_loc_7938, hR, h_le_6101]
  have hH : (Z.H : ℝ) ≤ 9 * s.J ^ 10 := by
    show (((k * m' : ℕ)) : ℝ) ≤ _
    push_cast
    exact h_loc_11603
  have hX := shadow_approximation_displacement_bound.quadratic_radius_error_bound t1 h_le_8469 height_succ_le_pow_two h_le_1330 hH (Nat.cast_nonneg _) hku (Nat.cast_nonneg _) h_loc_21996
  have h_diff_62 := shadow_approximation_displacement_bound.log_le_eleven_mul (by positivity) hX complex_sequence_estimate h_le_4289
  have hL : C * ((k : ℝ) * R₀) ^ 2 * Real.log (2 * Z.H * (k * R₀)) ≤ k * s.lam ^ 4 :=
    shadow_approximation_displacement_bound.quadratic_log_error_bound C0 hC t1 h_le_8469 (Nat.cast_nonneg _) hku (Nat.cast_nonneg _) h_loc_21996 h_diff_62
  have h_loc_12138 : (Z.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R₀ := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, Z, shadow_approximation_displacement_bound.integral_unimodular_tuple, h_loc_3017]
  obtain ⟨exists_rat_of_ad_cube, mean'⟩ := shadow_approximation_displacement_bound.uniform_radius_energy_estimate hA com_109 Z residue_pair_value_1 (fun a => h_loc_3017 a) (B := B) (L := s.lam ^ 4)
      (μ := w.mul_volume_ball_le_lintegral_of_circle_average)
    (fun a => by show d.D (E.z a) ≤ B; rw [h_loc_2030]; exact (d.degree_invariant_of_weight_parity _ finite_differential_height_data).trans_le block_coordinate_index)
    (fun a => by show (E.z a).mul_volume_ball_le_lintegral_of_circle_average = w.mul_volume_ball_le_lintegral_of_circle_average; rw [h_loc_2030]; exact (smul_preserves_invariants _ _).2)
        (by linarith only [h_arg_5222]) hL

  set y := (k : ℝ≥0)⁻¹ • Z.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (0, 1)) with hy
  have h_loc_4634 : (Z.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ s.lam ^ 5 := by
    rw [h_loc_12138]
    calc (k : ℝ) * R₀ ≤ (2 * s.lam) * (3 * s.lam * hom_200 s ^ 2) :=
          mul_le_mul hku h_loc_21996 (Nat.cast_nonneg _) (by positivity)
      _ = 6 * s.lam ^ 2 * hom_200 s ^ 2 := by ring
      _ ≤ s.lam * s.lam ^ 2 * s.lam := by
          gcongr
          linarith only [height_succ_le_pow_two]
      _ = s.lam ^ 4 := by ring
      _ ≤ s.lam ^ 5 := pow_le_pow_right₀ l1 (by norm_num)
  have h_le_6254 : Real.log (2 * Z.H * Z.arithmetic_compatibility_of_three_comparisons) ≤ s.lam ^ 5 := by
    rw [h_loc_12138]
    exact h_diff_62.trans (t11.trans (le_self_pow₀ l1 (by norm_num)))
  have h_loc_22266 : ∑ a, d.D (Z.z a) ≤ s.J ^ 4 := by
    have hle : ∀ a, d.D (Z.z a) ≤ B := fun a => by
      show d.D (E.z a) ≤ B; rw [h_loc_2030]; exact (d.degree_invariant_of_weight_parity _ finite_differential_height_data).trans_le block_coordinate_index
    have := Finset.sum_le_card_nsmul Finset.univ (fun a => d.D (Z.z a)) B fun a _ => hle a
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    calc ∑ a, d.D (Z.z a) ≤ k * B := this
      _ ≤ (2 * s.lam) * s.J := by
          rcases le_total 0 B with hB0 | hB0
          · exact mul_le_mul hku hB hB0 (by positivity)
          · have h1 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hB0
            have h2 : 0 ≤ 2 * s.lam * s.J := by positivity
            linarith only [h1, h2]
      _ ≤ s.J * s.J := by gcongr
      _ = s.J ^ 2 := by ring
      _ ≤ s.J ^ 4 := pow_le_pow_right₀ complex_sequence_estimate (by norm_num)
  have hlo_133 := w_arith.Pri_100.eventually_iff_affine_relations.1 (w_arith.Pri_100.eventually_tuple_exception_bound (C₀ := 10) hA le_rfl 5
    (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))) s ok Z h_loc_4634 h_le_6254 h_loc_22266
  have h_le_6114 := w_arith.Pri_100.eventually_iff_affine_relations.1 (w_arith.Pri_100.eventually_ninth_pow_le_bound (C₀ := 10) le_rfl) s ok
  have h_le_771 : ∀ a, (v a : ℝ) ≤ s.J ^ 11 := fun a => by
    have : (v a : ℝ) ≤ k * m' := by exact_mod_cast (wed_100 a).2
    calc (v a : ℝ) ≤ 9 * s.J ^ 10 := this.trans h_loc_11603
      _ ≤ s.J * s.J ^ 10 := by gcongr; linarith only [hJ2, height_succ_le_pow_two]
      _ = s.J ^ 11 := by ring
  have h_le_6137 : 2 * Real.log (s.J ^ 11) ≤ s.inu_100 7 * prime_measure_cutoff 10 s.J :=
    shadow_approximation_displacement_bound.log_power_le_inverse_power_mul h_le_4999 height_succ_le_pow_two h_le_1330 h_le_4289 h_le_6114
  have h_loc_15324 := shadow_approximation_displacement_bound.pairwise_exception_bound (C₀ := 10) (J := s.J) sub_mem_of_equal_images (fun a => (wed_100 a).1) h_le_771 h_le_6137
    (by unfold Sc.inu_100; exact pow_nonneg (inv_nonneg.2 analytic_at_of_local_condition.le) _)
  have good := (st.good.eve_100 hlo_133).eve_100 h_loc_15324
  have hε : ς + s.inu_100 5 + (k * k + k) * s.inu_100 7 ≤ ς + 2 * s.inu_100 3 := by
    have := shadow_approximation_displacement_bound.inverse_power_error_le_1 height_succ_le_pow_two (Nat.cast_nonneg k) hku
    unfold Sc.inu_100
    linarith only [this]
  set Q : TupleClosureAxioms 10 s.J → Prop := fun p => ((∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧
    ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ)) ∧ UniformSectionFrameBounds (T.low p) c I δ (uo p) with hQ
  set h_loc_2887 : ∀ p, (𝒮 p).W.M.F := fun p => if Q p then
    (k : ℝ≥0)⁻¹ • int_109 (p.1 : ℕ) (fun a => (v a : ℤ)) (fun a => g (v a) • uo p) 0 else 0 with h_arg_6355

  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ, Ψ = 𝔼 t : Fin (k * m'),
      dist (g ((t : ℕ) + 1) • w) ((k : ℝ≥0)⁻¹ • E.exi_107.exi_113 ((((t : ℕ) + 1 : ℕ) : ℚ), 1)) ^ 2 :=
          ⟨_, rfl⟩
  have h_le_873 : Ψ ≤ isi_100 w ^ 2 - isi_100 ((k : ℝ≥0)⁻¹ • E.exi_107.exi_113 (0, 1)) ^ 2 + 4 * isi_100 w ^ 2 / k := by
    rw [hΨ]; exact parabolic_lie_automorphism_exp_of_nilpotent_ad
  have hm1 : k * m' = (k * m' - 1) + 1 := by omega
  have h_le_8535 : s.inu_100 5 ≤ 1 / 2 := by
    unfold Sc.inu_100
    rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    linarith only [le_self_pow₀ l1 (show 5 ≠ 0 by norm_num), height_succ_le_pow_two]
  have h_le_7383 : 0 ≤ s.inu_100 5 := by unfold Sc.inu_100; exact pow_nonneg (inv_nonneg.2 analytic_at_of_local_condition.le) _
  have det_pairing_change_frame : ((k : ℝ≥0)⁻¹ : ℝ) ≤ 1 := by
    push_cast
    exact inv_le_one_of_one_le₀ (by exact_mod_cast com_109)
  have shifted_commutator_sandwich_eq_zero : (1 : ℝ) ≤ k := by exact_mod_cast com_109
  have independent_residue_weight : ∀ p : TupleClosureAxioms 10 s.J, ((dist (A.map_105 p.1 u) ((𝒮 p).exi_102 (uo p)) ≤ e ∧
      UniformSectionFrameBounds (T.low p) c I δ (uo p)) ∧
      (∀ E' : weighted_atlas_transform.Data_1 (A.res p.1).M k, Z.IsValuationRingSpecialization p.1 E' → ∀ x : ℤ × ℤ, E'.uniform_polynomial_criterion (x.1, x.2) →
        dist (A.map_105 p.1 (Z.exi_113 (eventually_bounded_family_relation_of_mem_adjoin x))) (E'.exi_113 (x.1, x.2)) ≤ s.inu_100 5)) ∧
      ((∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧ ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ)) →
      Q p ∧ dist (A.map_105 p.1 y.exists_maximal_ideal_of_valuation) ((𝒮 p).exi_102 (h_loc_2887 p)) ≤ e + 5 ∧
        dist (g p.1 • uo p) (uo p) ≤ 3 * √Ψ + 2 * e + 5 := by
    rintro p ⟨⟨⟨hd, hab⟩, hf⟩, hnd⟩
    have hq : Q p := ⟨hnd, hab⟩
    set P := p.1 with hP
    have hc : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod P)) :=
      shadow_approximation_displacement_bound.cast_injective_of_sub_not_dvd (P : ℕ) hnd.1
    have h0 : ∀ a, ((v a : ℤ) : AlgebraicClosure (ZMod P)) ≠ 0 := fun a h =>
      hnd.2 a ((CharP.intCast_eq_zero_iff _ (P : ℕ) _).1 h)
    set E' := shadow_approximation_displacement_bound.filtration_data_of_injective_cast (M := (A.res P).M) v hc (fun a => A.map_105 P (E.z a)) E.R
      (fun a => DenseRationalPlaceSystem.bounded_filtration_map_residue _ (E.int a)) with hle_121
    have h_loc_10644 : Z.IsValuationRingSpecialization P E' := ⟨fun _ => rfl, fun _ => rfl, rfl⟩
    have mem_weight_of_fixed_of_mem_weight : dist (A.map_105 P w) ((𝒮 p).exi_102 (uo p)) ≤ 2 + e :=
      (dist_triangle _ (A.map_105 P u) _).trans
          (add_le_add ((dist_map_to_residue_field_le P w u).trans (by linarith only [h_arg_8891])) hd)
    have e0 : 0 ≤ e := dist_nonneg.trans hd
    refine ⟨hq, ?_, ?_⟩
    · have e1 : dist (A.map_105 P y.exists_maximal_ideal_of_valuation) (A.map_105 P y) ≤ 2 := by
        refine (dist_map_to_residue_field_le P _ _).trans ?_
        rw [show y.exists_maximal_ideal_of_valuation = y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average) from rfl, Mri_100.dist_scalar_action (paired_integrals_unit A),
            abs_neg, mean']
        linarith only [h_arg_5222]
      have h_loc_8574 : E'.uniform_polynomial_criterion (((0 : ℤ) : AlgebraicClosure (ZMod P)),
          ((1 : ℤ) : AlgebraicClosure (ZMod P))) :=
        shadow_approximation_displacement_bound.integral_filtration_congruence _ _ _ _ _ fun a => by simpa using h0 a
      have f1 := hf E' h_loc_10644 (0, 1) h_loc_8574
      have f2 := shadow_approximation_displacement_bound.bounded_filtration_family_estimate (𝒮 p) hc (fun a => A.map_105 P (E.z a)) E.R
        (fun a => DenseRationalPlaceSystem.bounded_filtration_map_residue _ (E.int a)) h0 (fun a => g (v a) • uo p)
      have map_ring_bifiltration_exp_mul_exp : ∑ a, dist (A.map_105 P (E.z a)) ((𝒮 p).exi_102 (g (v a) • uo p)) ≤ k * (2 + e) := by
        have := Finset.sum_le_card_nsmul Finset.univ
          (fun a => dist (A.map_105 P (E.z a)) ((𝒮 p).exi_102 (g (v a) • uo p))) (2 + e) fun a _ => by
          rw [h_loc_2030, map_to_residue_field_smul, EquivariantResidueModel.relation_map_smul, _root_.dist_smul]
          exact mem_weight_of_fixed_of_mem_weight
        rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have e2 : dist (A.map_105 P y) ((𝒮 p).exi_102 (h_loc_2887 p)) ≤ s.inu_100 5 + (2 + e) := by
        simp only [h_arg_6355, hq, ↓reduceIte]
        rw [EquivariantResidueModel.map_nnreal_smul, hy, DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul]
        have := (dist_triangle _ _ _).trans (add_le_add f1 (f2.trans map_ring_bifiltration_exp_mul_exp))
        rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by linarith only [shifted_commutator_sandwich_eq_zero])]
        linarith only [this, mul_nonneg (sub_nonneg.2 shifted_commutator_sandwich_eq_zero) h_le_7383]
      linarith only [dist_triangle (A.map_105 P y.exists_maximal_ideal_of_valuation) (A.map_105 P y) ((𝒮 p).exi_102 (h_loc_2887 p)), e1, e2, h_le_8535]
    · have h_loc_9582 : 8 * k ≤ (P : ℕ) := by
        have : (8 * k : ℝ) ≤ (P : ℕ) := by
          calc (8 * k : ℝ) ≤ 8 * s.J := by linarith only [hku, hJ2]
            _ ≤ s.J * s.J := by gcongr; linarith only [hJ2, height_succ_le_pow_two]
            _ = s.J ^ 2 := by ring
            _ ≤ s.J ^ 10 := pow_le_pow_right₀ complex_sequence_estimate (by norm_num)
            _ ≤ _ := p.2.1
        exact_mod_cast this
      have h4 : 4 * (P : ℕ) ≤ (k * m' - 1) + 1 := by
        rw [← hm1]
        have : (4 * (P : ℕ) : ℝ) ≤ k * m' := by linarith only [p.2.2, global_bound_of_local_estimates_1]
        exact_mod_cast this
      have hξ : ∀ x : ℕ, (∀ a, (x : prime_field_alg_closure P) ≠ ((v a : ℕ) : prime_field_alg_closure P)) →
          dist (A.map_105 P ((k : ℝ≥0)⁻¹ • E.exi_107.exi_113 ((x : ℚ), 1)))
              ((k : ℝ≥0)⁻¹ • E'.exi_107.exi_113 ((x : prime_field_alg_closure P), 1)) ≤
            s.inu_100 5 := fun x hx => by
        have h_loc_2183 : E.uniform_polynomial_criterion ((x : ℚ), 1) := ⟨by simp, fun a h => hx a (by
          rw [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, h_le_943] at h
          simp [cast_int_matrix] at h
          have : x = v a := by exact_mod_cast
                                 (sub_eq_zero.1 (by linarith only [h] : (x : ℚ) - v a = 0))
          rw [this])⟩
        have h_loc_11699 : E'.uniform_polynomial_criterion ((((x : ℤ)) : AlgebraicClosure (ZMod P)),
            ((1 : ℤ) : AlgebraicClosure (ZMod P))) :=
          shadow_approximation_displacement_bound.integral_filtration_congruence _ _ _ _ _ fun a h => hx a (by
            push_cast at h
            exact sub_eq_zero.1 h)
        have f := hf E' h_loc_10644 ((x : ℤ), 1) h_loc_11699
        have h_loc_22610 := h_loc_11699
        rw [Int.cast_natCast, Int.cast_one] at h_loc_22610
        simp only [eventually_bounded_family_relation_of_mem_adjoin, Int.cast_natCast, Int.cast_one] at f
        rw [E.fiber_value_eq_of_criterion h_loc_2183, E'.fiber_value_eq_of_criterion h_loc_22610, DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul]
        exact (mul_le_of_le_one_left dist_nonneg det_pairing_change_frame).trans f
      have mv := SiegelGeneratorStep.multiplicative_character_specialization P (m := k * m' - 1) h_loc_9582 h4 (g := g) (c.box i).g_add w
        (fun x : ℚ => (k : ℝ≥0)⁻¹ • E.exi_107.exi_113 (x, 1)) (fun x => (k : ℝ≥0)⁻¹ • E'.exi_107.exi_113 (x, 1))
        (fun a => ((v a : ℕ) : prime_field_alg_closure P)) hξ
      have h_loc_9708 := shadow_approximation_displacement_bound.expectation_fin_congr hm1.symm
        (fun t : ℕ => dist (g (t + 1) • w) ((k : ℝ≥0)⁻¹ • E.exi_107.exi_113 (((t + 1 : ℕ) : ℚ), 1)) ^ 2)
      have h_mem_2556 : dist (g P • A.map_105 P w) (A.map_105 P w) ≤ 3 * √Ψ + 2 * s.inu_100 5 := by
        rw [hΨ, ← h_loc_9708]
        exact mv
      rw [← EquivariantResidueModel.dist_embedding_eq (𝒮 p), EquivariantResidueModel.relation_map_smul]
      have t1 : dist (g P • (𝒮 p).exi_102 (uo p)) (g P • A.map_105 P w) ≤ 2 + e := by
        rw [_root_.dist_smul, dist_comm]
        exact mem_weight_of_fixed_of_mem_weight
      linarith only [dist_triangle4 (g P • (𝒮 p).exi_102 (uo p)) (g P • A.map_105 P w) (A.map_105 P w)
          ((𝒮 p).exi_102 (uo p)),
        dist_comm (A.map_105 P w) ((𝒮 p).exi_102 (uo p)), t1, h_mem_2556, mem_weight_of_fixed_of_mem_weight, h_le_8535]
  set I' := insert (c.name n) I with hI'
  have sub : I ⊆ I' := Finset.subset_insert _ _
  have : ∀ j, NeZero (size n s j) := fun j => ⟨by simp [size, Sc.hom_100]⟩
  have hlt_102 : ∀ j < n, ((size n s (j + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ (size n s j : ℕ) := fun j hj => by
    have e : 3 * n + 51 - j = (3 * n + 51 - (j + 1)) + 1 := by omega
    simp only [size]
    rw [e]
    have := log_height_le_of_size_bound (3 * n + 51 - (j + 1))
    have : (0 : ℝ) ≤ (s.hom_100 n 10 (3 * n + 51 - (j + 1)) : ℝ) * s.J ^ 45 := by positivity
    linarith
  have rat_norm_inv_two_le_one : ∀ j, 2 ≤ size n s j := fun j => by simp [size, Sc.hom_100]
  have hmem : ∀ j ≤ n, c.name j ∈ I' := fun j hj => by
    rcases hj.lt_or_eq with hj | rfl
    · exact Finset.mem_insert_of_mem (st.mem j hj)
    · exact Finset.mem_insert_self _ _
  have h3 : 3 ≤ k := by exact_mod_cast (show (3 : ℝ) ≤ k by linarith only [exists_compatible_local_transform, height_succ_le_pow_two])
  have hlk : (s.height_one_prime_weight : ℝ) ≤ k := by rw [Sc.height_one_prime_weight, Real.coe_toNNReal _ analytic_at_of_local_condition.le]; exact exists_compatible_local_transform
  have h_loc_6415 : ∀ a, (v a : ℝ) ≤ s.J ^ 40 :=
      fun a => (h_le_771 a).trans (pow_le_pow_right₀ complex_sequence_estimate (by norm_num))
  have h_loc_23078 : ∀ p, Q p → bou_100 (fin_110 I') (h_loc_2887 p) ∧ UniformSectionFrameBounds (T.low p) c I' (δ + 2) (h_loc_2887 p) := fun p hq => by
    simp only [h_arg_6355, hq, ↓reduceIte]
    have num := h_arg_5223 hs p
    have hinj : Function.Injective fun a => ((v a : ℕ) : ZMod (p.1 : ℕ)) := fun a b h =>
      shadow_approximation_displacement_bound.cast_injective_of_sub_not_dvd (K := ZMod (p.1 : ℕ)) (p.1 : ℕ) hq.1.1 (by simpa using h)
    exact h_loc_20115 (T.low p) c i v num.1 num.2.1 hlt_102 rat_norm_inv_two_le_one le_rfl hmem
      ((st.fix p).mono (FiniteWeights_1.trace_bound_observable_of_projection sub))
      (fun E hE hind => hq.2 E hE (hind.mono (fun _ _ h => h) (FiniteWeights_1.trace_bound_observable_of_projection sub))) h3 hlk
          h_loc_6415 hinj
  have hnorm : isi_100 y.exists_maximal_ideal_of_valuation ^ 2 ≤ isi_100 u ^ 2 - Ψ + 23 * s.lam * hom_200 s ^ 2 := by
    have hy0 : isi_100 y.exists_maximal_ideal_of_valuation ^ 2 ≤ isi_100 y ^ 2 := by
      rw [Mri_100.centered_norm_sq (paired_integrals_unit A)]
      linarith only [sq_nonneg y.mul_volume_ball_le_lintegral_of_circle_average]
    have h_loc_14010 : eventually_bounded_family_relation_of_mem_adjoin (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [eventually_bounded_family_relation_of_mem_adjoin]
    have h_loc_18099 : y = (k : ℝ≥0)⁻¹ • E.exi_107.exi_113 (0, 1) := by
      rw [hy, h_loc_14010, E.fiber_value_eq_of_criterion (h_loc_14010 ▸ residue_pair_value_1)]
      rfl
    have hr : isi_100 w ≤ isi_100 u + 2 := by
      unfold isi_100
      linarith only [dist_triangle w u 0, h_arg_8891]
    rw [← h_loc_18099] at h_le_873
    exact shadow_approximation_displacement_bound.quadratic_defect_bound (matrix_norm_nonneg u) (matrix_norm_nonneg w) hr hu exists_compatible_local_transform height_succ_le_pow_two
        (by linarith only [polynomial_criterion_of_valuation_reduction]) h_le_873 hy0
  refine ⟨Ψ, y.exists_maximal_ideal_of_valuation, h_loc_2887, ⟨exists_rat_of_ad_cube.mono (by linarith only [h_loc_7938]) le_rfl, fun j hj =>
      Finset.mem_insert_of_mem (st.mem j hj),
    fun p => ?_, good.mono hε fun p hp => ⟨(independent_residue_weight p hp).2.1, (h_loc_23078 p (independent_residue_weight p hp).1).2⟩⟩, hnorm,
    good.mono hε fun p hp => (independent_residue_weight p hp).2.2⟩
  by_cases hq : Q p
  · exact (h_loc_23078 p hq).1
  · simp only [h_arg_6355, hq, ↓reduceIte]
    exact fun h _ => pri_109 h

end w_arith.E.PrimePowerResidues
