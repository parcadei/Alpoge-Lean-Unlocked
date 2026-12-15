import Mathlib
import P.LieRepresentationOfAdjointGeneration_M68118
import P.PeriodCurveEqMarkedCurve_M98554
import P.SubstitutedMonomialBounds_M90283
import P.ExistsQuarticDuplicationMatrix_M72940
import P.NumberFieldDifferentialConditionHolds_M49429
import P.WeierstrassMarkedValueRelation_M70814

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPeriods

open residue_matrix_condition_6.WeierstrassPolynomials_1

def weierstrass_field_condition_17 : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (MarkedLabel l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖definable_exists_of_reindexing T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

lemma interpolation_bound_of_height {l : ℂ} (Λ : PeriodPairCorrespondence l) : Λ.M.det ≠ 0 := by
  intro hd
  rw [Matrix.det_fin_two] at hd
  have e1 : ((Λ.M 1 1 : ℝ) : ℂ) * Λ.L1.ω₁ + ((-(Λ.M 0 1 : ℝ)) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.first_period_eq, Λ.hM1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [hd]; simp
    push_cast at this ⊢
    linear_combination Λ.L2.ω₁ * this
  have e2 : ((-(Λ.M 1 0 : ℝ)) : ℂ) * Λ.L1.ω₁ + ((Λ.M 0 0 : ℝ) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.first_period_eq, Λ.hM1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [hd]; simp
    push_cast at this ⊢
    linear_combination Λ.L2.ω₂ * this
  have ist_101 := LinearIndependent.pair_iff.mp Λ.L1.indep (Λ.M 1 1 : ℝ) (-(Λ.M 0 1 : ℝ))
    (by simpa [Complex.real_smul] using e1)
  have ite_101 := LinearIndependent.pair_iff.mp Λ.L1.indep (-(Λ.M 1 0 : ℝ)) (Λ.M 0 0 : ℝ)
    (by simpa [Complex.real_smul] using e2)
  have h_loc_19828 : Λ.M 0 0 = 0 := by exact_mod_cast ite_101.2
  have hei_103 : Λ.M 0 1 = 0 := by have := ist_101.2; simp at this; exact_mod_cast this
  have hω := period_pair_fst_ne_zero Λ.L1
  apply hω
  rw [Λ.first_period_eq, h_loc_19828, hei_103]
  simp

lemma period_index_pos {l : ℂ} (Λ : PeriodPairCorrespondence l) : 0 < Λ.N := Int.natAbs_pos.mpr (interpolation_bound_of_height Λ)

lemma index_eq_abs_det {l : ℂ} (Λ : PeriodPairCorrespondence l) : (Λ.N : ℝ) = |(Λ.M.det : ℝ)| := by
  rw [PeriodPairCorrespondence.N, Nat.cast_natAbs, Int.cast_abs]

lemma period_norm_le_index_mul {l : ℂ} (Λ : PeriodPairCorrespondence l) : ‖Λ.L1.ω₁‖ ≤ Λ.N * ‖Λ.L2.ω₁‖ := by
  have hmem : ((Λ.M.det : ℤ) : ℂ) * Λ.L2.ω₁ ∈ Λ.L1.lattice := by
    apply PeriodPair.mem_lattice.mpr
    refine ⟨Λ.M 1 1, -Λ.M 0 1, ?_⟩
    rw [Λ.first_period_eq, Λ.hM1, Matrix.det_fin_two]
    push_cast
    ring
  have eva_108 : ((Λ.M.det : ℤ) : ℂ) * Λ.L2.ω₁ ≠ 0 :=
    mul_ne_zero (by exact_mod_cast interpolation_bound_of_height Λ) (period_pair_fst_ne_zero Λ.L2)
  have := (weierstrass_log_condition_2 Λ.L1 Λ.finite_scale_reduction).2 _ hmem eva_108
  rw [norm_mul, Complex.norm_intCast, ← index_eq_abs_det] at this
  exact this

lemma period_div_not_mem_lattice (L : PeriodPair) (k : ℕ) (hk : 2 ≤ k) : L.ω₁ / k ∉ L.lattice := by
  intro h
  have h' : ((1 / k : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂ ∈ L.lattice := by
    convert h using 1; push_cast; ring
  have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.mp h').1
  have hk' : ((1 / k : ℚ)).den = k := by
    rw [one_div, Rat.inv_natCast_den]; simp; omega
  omega

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPeriods

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPeriods

open residue_matrix_condition_6.WeierstrassPolynomials_1

lemma weierstrass_value_period_relation (double_le_scaled_pow : U.matrix_inv_and_det_derivative_formulas) {l : ℂ} (Λ : PeriodPairCorrespondence l) (z : ℂ) (hz : z ∉ Λ.L1.lattice) :
    (MarkedLabel l).toAffine.Nonsingular (U.shifted_weierstrass_value Λ.L1 (exists_adjoin_generator_smul_sq l) z) (U.period_pair_function Λ.L1 z) := by
  have eva_108 : U.point_of_period_pair Λ.L1 (exists_adjoin_generator_smul_sq l) (U.period_weierstrass_curve Λ.L1 (exists_adjoin_generator_smul_sq l)) z ≠ 0 :=
    fun h => hz (((double_le_scaled_pow Λ.L1 (exists_adjoin_generator_smul_sq l)).2.1 z).mp h)
  rw [← U.period_curve_eq_marked_curve Λ.L1 l Λ.weighted_density]
  unfold U.point_of_period_pair at eva_108
  split_ifs at eva_108 with h
  · exact h.2
  · exact absurd rfl eva_108

lemma period_pair_kernel_criterion (double_le_scaled_pow : U.matrix_inv_and_det_derivative_formulas) (h_arg_2522 : U.weierstrass_p_surjectivity_outside_lattice) {l : ℂ} (Λ : PeriodPairCorrespondence l) : l ≠ 0 ∧ l ≠ 1 := by
  constructor
  · intro hl
    obtain ⟨z, hz, bounded_specialize_integer_variables⟩ := h_arg_2522 Λ.L1 (exists_adjoin_generator_smul_sq l / 3)
    have h := weierstrass_value_period_relation double_le_scaled_pow Λ z hz
    have hx : U.shifted_weierstrass_value Λ.L1 (exists_adjoin_generator_smul_sq l) z = 0 := by simp [U.shifted_weierstrass_value, bounded_specialize_integer_variables]
    rw [hx] at h
    subst hl
    rw [WeierstrassCurve.Affine.nonsingular_iff'] at h
    simp [MarkedLabel, exists_adjoin_generator_smul_sq] at h
    obtain ⟨he, hy⟩ := h
    rw [WeierstrassCurve.Affine.equation_iff'] at he
    have : U.period_pair_function Λ.L1 z ^ 2 = 0 := by linear_combination he
    exact hy (pow_eq_zero_iff two_ne_zero |>.mp this)
  · intro hl
    obtain ⟨z, hz, bounded_specialize_integer_variables⟩ := h_arg_2522 Λ.L1 (exists_adjoin_generator_smul_sq l / 3 + 1)
    have h := weierstrass_value_period_relation double_le_scaled_pow Λ z hz
    have hx : U.shifted_weierstrass_value Λ.L1 (exists_adjoin_generator_smul_sq l) z = 1 := by simp [U.shifted_weierstrass_value, bounded_specialize_integer_variables]
    rw [hx] at h
    subst hl
    rw [WeierstrassCurve.Affine.nonsingular_iff'] at h
    simp [MarkedLabel, exists_adjoin_generator_smul_sq] at h
    obtain ⟨he, hy⟩ := h
    rw [WeierstrassCurve.Affine.equation_iff'] at he
    have : U.period_pair_function Λ.L1 z ^ 2 = 0 := by linear_combination he
    have hy0 := pow_eq_zero_iff two_ne_zero |>.mp this
    rcases hy with hy | hy
    · norm_num at hy
    · exact hy hy0

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPeriods

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPeriods

open residue_matrix_condition_6.WeierstrassPolynomials_1

lemma zero_nearest_period_tenth (L : PeriodPair) (hL : Med_100 L) :
    ∀ w ∈ L.lattice, ‖L.ω₁ / 10‖ ≤ ‖L.ω₁ / 10 - w‖ := by
  intro w hw
  by_cases h0 : w = 0
  · simp [h0]
  · have hs := (weierstrass_log_condition_2 L hL).2 w hw h0
    have h1 : ‖w‖ - ‖L.ω₁ / 10‖ ≤ ‖L.ω₁ / 10 - w‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le w _
    have h2 : ‖L.ω₁ / 10‖ = ‖L.ω₁‖ / 10 := by simp
    rw [h2] at h1 ⊢
    linarith [norm_nonneg L.ω₁]

lemma inv_period_norm_sq_le (matrix_geometry_identity : weierstrass_field_condition_17) (double_le_scaled_pow : U.matrix_inv_and_det_derivative_formulas) (h_arg_2522 : U.weierstrass_p_surjectivity_outside_lattice) {l : ℂ} (Λ : PeriodPairCorrespondence l) :
    ‖Λ.L1.ω₁‖⁻¹ ^ 2 ≤ 21 * max 1 ‖l‖ := by
  obtain ⟨hlo_200, level_ne_one⟩ := period_pair_kernel_criterion double_le_scaled_pow h_arg_2522 Λ
  set L := Λ.L1 with h_loc_21268
  set z : ℂ := L.ω₁ / ((10 : ℕ) : ℂ) with hz
  have h_mem_2075 : z ∉ L.lattice := period_div_not_mem_lattice L 10 (by norm_num)
  set P := U.point_of_period_pair L (exists_adjoin_generator_smul_sq l) (U.period_weierstrass_curve L (exists_adjoin_generator_smul_sq l)) z with hP
  have exists_det_difference_representation := (double_le_scaled_pow L (exists_adjoin_generator_smul_sq l)).2.1
  have hP0 : P ≠ 0 := fun h => h_mem_2075 ((exists_det_difference_representation z).mp h)
  have hlo_156 : (10 : ℕ) • P = 0 := by
    let φ : ℂ →+ (U.period_weierstrass_curve L (exists_adjoin_generator_smul_sq l)).toAffine.Point :=
      AddMonoidHom.mk' (U.point_of_period_pair L (exists_adjoin_generator_smul_sq l) (U.period_weierstrass_curve L (exists_adjoin_generator_smul_sq l))) (double_le_scaled_pow L (exists_adjoin_generator_smul_sq l)).1
    have e : (10 : ℕ) • P = φ ((10 : ℕ) • z) := by rw [map_nsmul]; rfl
    rw [e]
    have specialize_integer_variables : (10 : ℕ) • z = L.ω₁ := by
      rw [nsmul_eq_mul, hz]; field_simp
    rw [specialize_integer_variables]
    exact (exists_det_difference_representation L.ω₁).mpr L.ω₁_mem_lattice
  have hxP : definable_exists_of_reindexing P = U.shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) z := by
    have h_le_3726 := hP0
    simp only [hP, U.point_of_period_pair] at h_le_3726 ⊢
    split_ifs at h_le_3726 ⊢ with h
    · rfl
    · exact absurd rfl h_le_3726
  have h_loc_23541 : ∀ (T : (U.period_weierstrass_curve L (exists_adjoin_generator_smul_sq l)).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖definable_exists_of_reindexing T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖ := by
    rw [U.period_curve_eq_marked_curve L l Λ.weighted_density]; exact matrix_geometry_identity l hlo_200 level_ne_one
  have hx := h_loc_23541 P 10 (by norm_num) hlo_156 hP0
  rw [hxP] at hx
  have h_le_5012 : z = L.ω₁ / 10 := by rw [hz]; norm_num
  have hA := (weierstrass_differential_bound L Λ.finite_scale_reduction z (by rw [h_le_5012]; exact div_ne_zero (period_pair_fst_ne_zero L) (by norm_num))
    (by rw [h_le_5012]; exact zero_nearest_period_tenth L Λ.finite_scale_reduction)).2.2
  have ha : ‖z / L.ω₁‖ = 1 / 10 := by
    have e : L.ω₁ / 10 / L.ω₁ = 1 / 10 := by field_simp [period_pair_fst_ne_zero L]
    rw [h_le_5012, e]; norm_num
  rw [ha] at hA
  have hmax : max (1 / 10 : ℝ) ((1 / 10) ^ 2) = 1 / 10 := by norm_num
  rw [hmax] at hA
  have h_loc_968 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (period_pair_fst_ne_zero L)
  set q := ‖L.ω₁‖⁻¹ ^ 2 with hq
  have hinv : ‖1 / z ^ 2‖ = 100 * q := by
    rw [h_le_5012, hq, norm_div, norm_one, norm_pow, norm_div]
    simp only [Complex.norm_ofNat]
    field_simp
    norm_num
  have hwp : PeriodPair.weierstrassP L z = U.shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) z + exists_adjoin_generator_smul_sq l / 3 := by
    simp [U.shifted_weierstrass_value]
  have polynomial_differentiation : ‖exists_adjoin_generator_smul_sq l / 3‖ ≤ (1 + ‖l‖) / 3 := by
    rw [norm_div, Complex.norm_ofNat, exists_adjoin_generator_smul_sq, norm_neg]
    gcongr
    exact (norm_add_le _ _).trans (by simp)
  have exi_200 : ‖1 / z ^ 2‖ ≤ ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖ + ‖PeriodPair.weierstrassP L z‖ := by
    have := norm_sub_le (PeriodPair.weierstrassP L z) (PeriodPair.weierstrassP L z - 1 / z ^ 2)
    rw [sub_sub_cancel] at this
    linarith
  have h_le_5686 : ‖PeriodPair.weierstrassP L z‖ ≤ ‖U.shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) z‖ + ‖exists_adjoin_generator_smul_sq l / 3‖ := by
    rw [hwp]; exact norm_add_le _ _
  have hm1 : 1 ≤ max 1 ‖l‖ := le_max_left _ _
  have hml : ‖l‖ ≤ max 1 ‖l‖ := le_max_right _ _
  rw [hinv] at exi_200
  have tan_101 : 0 ≤ q := by positivity
  norm_num at hx
  nlinarith

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPeriods

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPeriods

theorem WeierstrassPeriods.weierstrass_differential_condition (matrix_geometry_identity : weierstrass_field_condition_17) (double_le_scaled_pow : U.matrix_inv_and_det_derivative_formulas) (h_arg_2522 : U.weierstrass_p_surjectivity_outside_lattice) : residue_matrix_condition_6.WeierstrassPolynomials_1.A.differential_bound_condition := fun _ Λ =>
  ⟨inv_period_norm_sq_le matrix_geometry_identity double_le_scaled_pow h_arg_2522 Λ, period_norm_le_index_mul Λ⟩

end residue_matrix_condition_6.WeierstrassPolynomials_1

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPeriods

open residue_matrix_condition_6.WeierstrassPolynomials_1 NumberField

lemma max_one_le_exp_pos_log (t : ℝ) : max 1 t ≤ Real.exp t.posLog := by
  rcases le_or_gt t 1 with h | h
  · rw [max_eq_left h]; exact Real.one_le_exp Real.posLog_nonneg
  · rw [max_eq_right h.le]
    have h1 : Real.log t ≤ t.posLog := by simp [Real.posLog_def]
    calc t = Real.exp (Real.log t) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp t.posLog := Real.exp_le_exp.mpr h1

lemma max_embedding_norm_le_exp_height {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ) (x : K) :
    max 1 ‖ι x‖ ≤ Real.exp (Height.logHeight₁ x) := by
  refine (max_one_le_exp_pos_log _).trans (Real.exp_le_exp.mpr ?_)
  rw [NumberField.logHeight₁_eq]
  set v := InfinitePlace.mk ι
  have wed_100 : v x = ‖ι x‖ := InfinitePlace.apply ι x
  have h1 : (v.mult : ℝ) * (v x).posLog ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (w x).posLog :=
    Finset.single_le_sum (f := fun w : InfinitePlace K => (w.mult : ℝ) * (w x).posLog)
      (fun w _ => mul_nonneg (by positivity) Real.posLog_nonneg) (Finset.mem_univ v)
  have h2 : 0 ≤ ∑ᶠ w : FinitePlace K, (w x).posLog := finsum_nonneg fun _ => Real.posLog_nonneg
  have h3 : (v x).posLog ≤ (v.mult : ℝ) * (v x).posLog :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  rw [← wed_100]
  linarith

lemma le_exp_of_sq_le (a t : ℝ) (ha : 0 ≤ a) (h : a ^ 2 ≤ Real.exp (2 * t)) : a ≤ Real.exp t := by
  have e : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e] at h
  exact (pow_le_pow_iff_left₀ ha (Real.exp_pos t).le two_ne_zero).mp h

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPeriods

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPeriods

theorem WeierstrassPeriods.weierstrass_exponential_bound_1 (matrix_geometry_identity : weierstrass_field_condition_17) (double_le_scaled_pow : U.matrix_inv_and_det_derivative_formulas) (h_arg_2522 : U.weierstrass_p_surjectivity_outside_lattice) : residue_matrix_condition_6.WeierstrassPolynomials_1.A.local_integrality_condition_4 := by
  intro l Λ ℓ K1 _ _ ι l1 r H
  obtain ⟨hl, _, _, hd, large_degree⟩ := H
  have h_loc_9470 : (0 : ℝ) < Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  have hb := residue_matrix_condition_6.G.log_height_eq_finrank_mul_affine_height K1 l1
  have hlh := Height.zero_le_logHeight₁ l1
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast period_index_pos Λ
  have h_loc_3459 : 0 ≤ Real.log (6 * (Λ.N : ℝ)) := Real.log_nonneg (by linarith)
  have log_height_linear_family : lie_residual_commutes l1 Λ.N = 3 * affineHeight_1 l1 + 26 * Real.log (6 * (Λ.N : ℝ)) := rfl
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast large_degree
  have hm : max 1 ‖l‖ ≤ Real.exp (ℓ / 3000) := by
    rw [← hl]
    refine (max_embedding_norm_le_exp_height ι l1).trans (Real.exp_le_exp.mpr ?_)
    rw [hb]
    have hg0 : 0 ≤ affineHeight_1 l1 := by
      by_contra hc; push Not at hc; nlinarith
    nlinarith
  have h_le_6503 : (Λ.N : ℝ) ≤ Real.exp (ℓ / 26000) := by
    have abv_100 : Real.log (6 * (Λ.N : ℝ)) ≤ ℓ / 26000 := by
      have hg0 : 0 ≤ affineHeight_1 l1 := by
        by_contra hc; push Not at hc; nlinarith
      nlinarith
    calc (Λ.N : ℝ) ≤ 6 * Λ.N := by linarith
      _ = Real.exp (Real.log (6 * (Λ.N : ℝ))) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (ℓ / 26000) := Real.exp_le_exp.mpr abv_100
  have hA := inv_period_norm_sq_le matrix_geometry_identity double_le_scaled_pow h_arg_2522 Λ
  have h_loc_968 : 0 < ‖Λ.L1.ω₁‖ := norm_pos_iff.mpr (period_pair_fst_ne_zero Λ.L1)
  have h_lt_293 : 0 < ‖Λ.L2.ω₁‖ := norm_pos_iff.mpr (period_pair_fst_ne_zero Λ.L2)
  have h21 : (21 : ℝ) ≤ Real.exp (ℓ / 100) := by
    have := Real.add_one_le_exp (ℓ / 100); linarith
  have tangent_size_one_of_height_axioms : ‖Λ.L1.ω₁‖⁻¹ ^ 2 ≤ Real.exp (ℓ / 100) * Real.exp (ℓ / 3000) :=
    hA.trans (mul_le_mul h21 hm (by positivity) (by positivity))
  have hN := period_norm_le_index_mul Λ
  have hinv : ‖Λ.L2.ω₁‖⁻¹ ≤ Λ.N * ‖Λ.L1.ω₁‖⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ h_lt_293, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ h_loc_968]
    linarith
  refine ⟨le_exp_of_sq_le _ _ (by positivity) ?_, le_exp_of_sq_le _ _ (by positivity) ?_⟩
  · refine tangent_size_one_of_height_axioms.trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · have hs : ‖Λ.L2.ω₁‖⁻¹ ^ 2 ≤ (Λ.N : ℝ) ^ 2 * ‖Λ.L1.ω₁‖⁻¹ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hinv 2
    have hN2 : (Λ.N : ℝ) ^ 2 ≤ Real.exp (ℓ / 26000) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h_le_6503 2
    refine hs.trans ((mul_le_mul hN2 tangent_size_one_of_height_axioms (by positivity) (by positivity)).trans ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by push_cast; nlinarith)

end residue_matrix_condition_6.WeierstrassPolynomials_1

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPeriods

open residue_matrix_condition_6.WeierstrassPolynomials_1 NumberField

lemma exists_nearest_lattice_point (L : PeriodPair) (z : ℂ) :
    ∃ wei_121 ∈ L.lattice, ∀ w ∈ L.lattice, ‖z - wei_121‖ ≤ ‖z - w‖ := by
  obtain ⟨y, hy, hd⟩ := L.isClosed_lattice.exists_infDist_eq_dist
    ⟨0, L.lattice.zero_mem⟩ z
  refine ⟨y, hy, fun w hw => ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm, ← hd]
  exact Metric.infDist_le_dist_of_mem hw

lemma norm_weierstrass_p_le (L : PeriodPair) (hL : Med_100 L) (z : ℂ)
    (hR : ∀ w ∈ L.lattice, ‖L.ω₁‖ ≤ ‖z - w‖) :
    ‖PeriodPair.weierstrassP L z‖ ≤ (1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2 := by
  obtain ⟨wei_121, hw0, stable_subspace_of_commuting_span⟩ := exists_nearest_lattice_point L z
  have h_loc_968 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (period_pair_fst_ne_zero L)
  set z' := z - wei_121
  have hper : PeriodPair.weierstrassP L z = PeriodPair.weierstrassP L z' :=
    (L.weierstrassP_sub_coe z ⟨wei_121, hw0⟩).symm
  have h_le_1002 : ‖L.ω₁‖ ≤ ‖z'‖ := hR wei_121 hw0
  have hz' : z' ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le h_loc_968 h_le_1002)
  have nonvanishing_on_closed_ball_of_frequently : ∀ w ∈ L.lattice, ‖z'‖ ≤ ‖z' - w‖ := by
    intro w hw
    have := stable_subspace_of_commuting_span (wei_121 + w) (L.lattice.add_mem hw0 hw)
    rw [show z - (wei_121 + w) = z' - w by simp [z']; ring] at this
    exact this
  obtain ⟨_, ha, hwp⟩ := weierstrass_differential_bound L hL z' hz' nonvanishing_on_closed_ball_of_frequently
  have hT : 1 ≤ ‖L.ω₂ / L.ω₁‖ := hL.2.2
  set a := ‖z' / L.ω₁‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hmax : max a (a ^ 2) ≤ ‖L.ω₂ / L.ω₁‖ ^ 2 := by
    apply max_le
    · nlinarith
    · exact pow_le_pow_left₀ ha0 ha 2
  have hinv : ‖1 / z' ^ 2‖ ≤ ‖L.ω₁‖⁻¹ ^ 2 := by
    rw [norm_div, norm_one, norm_pow, one_div, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ h_loc_968 h_le_1002) 2
  have hq : 0 ≤ ‖L.ω₁‖⁻¹ ^ 2 := by positivity
  have exi_200 : ‖PeriodPair.weierstrassP L z'‖ ≤
      ‖PeriodPair.weierstrassP L z' - 1 / z' ^ 2‖ + ‖1 / z' ^ 2‖ := by
    have := norm_add_le (PeriodPair.weierstrassP L z' - 1 / z' ^ 2) (1 / z' ^ 2)
    rwa [sub_add_cancel] at this
  rw [hper]
  have h_le_5314 : 252 * max a (a ^ 2) * ‖L.ω₁‖⁻¹ ^ 2 ≤
      252 * ‖L.ω₂ / L.ω₁‖ ^ 2 * ‖L.ω₁‖⁻¹ ^ 2 := by gcongr
  nlinarith

lemma half_le_abs_half_sub_int (n : ℤ) : (1 / 2 : ℝ) ≤ |(1 / 2 : ℝ) - n| := by
  rcases le_or_gt n 0 with h | h
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]; linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]; linarith

lemma half_period_dist_ge (L : PeriodPair) (t : ℂ)
    (ht : |t.im| ≤ (L.ω₂ / L.ω₁).im / 4) (hy : 0 ≤ (L.ω₂ / L.ω₁).im) :
    ∀ w ∈ L.lattice, ‖L.ω₁‖ * ((L.ω₂ / L.ω₁).im / 4) ≤ ‖L.ω₂ / 2 + t * L.ω₁ - w‖ := by
  intro w hw
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
  have hω := period_pair_fst_ne_zero L
  set τ := L.ω₂ / L.ω₁
  have e : L.ω₂ / 2 + t * L.ω₁ - (m * L.ω₁ + n * L.ω₂) =
      L.ω₁ * (t - m + (1 / 2 - n) * τ) := by
    simp only [τ]; field_simp; ring
  rw [e, norm_mul]
  gcongr
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  have has_fderiv_at_im_of_has_deriv_at : (t - m + (1 / 2 - n) * τ).im = t.im + ((1 / 2 : ℝ) - n) * τ.im := by
    simp [Complex.sub_im, Complex.add_im, Complex.mul_im]
  rw [has_fderiv_at_im_of_has_deriv_at]
  have h1 := half_le_abs_half_sub_int n
  have h2 : (1 / 2 : ℝ) * τ.im ≤ |((1 / 2 : ℝ) - n) * τ.im| := by
    rw [abs_mul, abs_of_nonneg hy]; exact mul_le_mul_of_nonneg_right h1 hy
  have h3 := abs_sub_abs_le_abs_sub (((1 / 2 : ℝ) - n) * τ.im) (-t.im)
  rw [abs_neg, sub_neg_eq_add, add_comm] at h3
  linarith

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPeriods

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPeriods

open residue_matrix_condition_6.WeierstrassPolynomials_1 NumberField

lemma sinh_period_bound (L : PeriodPair) (hL : Med_100 L) (hy : 4 ≤ (L.ω₂ / L.ω₁).im) :
    ‖PeriodPair.weierstrassP L (L.ω₂ / 2 + 1 / 2 * L.ω₁) - PeriodPair.weierstrassP L (L.ω₂ / 2)‖ *
      Real.sinh (Real.pi * ((L.ω₂ / L.ω₁).im / 4)) ≤
      12 * (2 * ((1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2)) := by
  set y := (L.ω₂ / L.ω₁).im
  set M := 2 * ((1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2)
  set φ : ℂ → ℂ := fun t =>
    PeriodPair.weierstrassP L (L.ω₂ / 2 + t * L.ω₁) - PeriodPair.weierstrassP L (L.ω₂ / 2)
  have h_loc_968 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (period_pair_fst_ne_zero L)
  have hy0 : 0 ≤ y := by linarith
  have h_le_8549 : ∀ t : ℂ, |t.im| ≤ y / 4 → ∀ w ∈ L.lattice, ‖L.ω₁‖ ≤ ‖L.ω₂ / 2 + t * L.ω₁ - w‖ :=
    fun t ht w hw => le_trans (by nlinarith) (half_period_dist_ge L t ht hy0 w hw)
  have hnot : ∀ t : ℂ, |t.im| ≤ y / 4 → L.ω₂ / 2 + t * L.ω₁ ∉ L.lattice := by
    intro t ht hmem
    have := h_le_8549 t ht _ hmem
    rw [sub_self, norm_zero] at this
    linarith
  have noe_100 : ∀ t : ℂ, |t.im| ≤ y / 4 →
      ‖PeriodPair.weierstrassP L (L.ω₂ / 2 + t * L.ω₁)‖ ≤
        (1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2 :=
    fun t ht => norm_weierstrass_p_le L hL _ (h_le_8549 t ht)
  have h0 : |(0 : ℂ).im| ≤ y / 4 := by simp; linarith
  have hdiff : DifferentiableOn ℂ φ {t : ℂ | |t.im| ≤ y / 4} := by
    intro t ht
    have hz := hnot t ht
    have hd : DifferentiableAt ℂ (PeriodPair.weierstrassP L) (L.ω₂ / 2 + t * L.ω₁) :=
      (L.differentiableOn_weierstrassP _ hz).differentiableAt
        (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
    have hc : DifferentiableAt ℂ (fun t : ℂ => L.ω₂ / 2 + t * L.ω₁) t := by fun_prop
    exact ((hd.comp t hc).sub (differentiableAt_const _)).differentiableWithinAt
  have hper : ∀ t : ℂ, |t.im| ≤ y / 4 → φ (t + 1) = φ t := by
    intro t _
    simp only [φ]
    have := L.weierstrassP_add_coe (L.ω₂ / 2 + t * L.ω₁) ⟨L.ω₁, L.ω₁_mem_lattice⟩
    rw [show L.ω₂ / 2 + (t + 1) * L.ω₁ = L.ω₂ / 2 + t * L.ω₁ + L.ω₁ by ring]
    rw [this]
  have hM : ∀ t : ℂ, |t.im| ≤ y / 4 → ‖φ t‖ ≤ M := by
    intro t ht
    simp only [φ, M]
    have h1 := noe_100 t ht
    have h2 := noe_100 0 h0
    rw [zero_mul, add_zero] at h2
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by ring
  have h_lt_654 : ∀ j : ℕ, j < 1 → ‖φ ((j : ℂ) / ((1 : ℕ) : ℂ))‖ ≤ 0 := by
    intro j hj
    have : j = 0 := by omega
    subst this
    simp [φ]
  have h_loc_3471 := residue_matrix_condition_6.WeierstrassPolynomials_1.number_field_differential_condition_holds_3 φ (y / 4) M 0 1 odd_one (by norm_num; linarith) le_rfl
    (by simpa using hdiff) (by simpa using hper) (by simpa using hM) h_lt_654 (1 / 2)
    (by simp)
  have hs : 0 < Real.sinh (Real.pi * (y / 4)) :=
    Real.sinh_pos_iff.mpr (by positivity)
  simp only [Nat.cast_one, mul_one, mul_zero, zero_mul, add_zero, zero_add] at h_loc_3471
  rw [le_div_iff₀ hs] at h_loc_3471
  exact h_loc_3471

lemma weierstrass_shift_cubic_root (L : PeriodPair) (c h : ℂ) (h2 : 2 * h ∈ L.lattice) (hh : h ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L h = 0 ∧
      Polynomial.eval (PeriodPair.weierstrassP L h - c / 3) (eventually_cubic_difference_relation L c) = 0 := by
  have hd : PeriodPair.derivWeierstrassP L h = 0 := by
    have e1 := L.derivWeierstrassP_neg h
    have e2 := L.derivWeierstrassP_sub_coe h ⟨2 * h, h2⟩
    rw [show h - 2 * h = -h by ring] at e2
    rw [e2] at e1
    linear_combination e1 / 2
  refine ⟨hd, ?_⟩
  have hsq := L.derivWeierstrassP_sq h hh
  rw [hd] at hsq
  simp only [eventually_cubic_difference_relation, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul]
  linear_combination (-1 / 4 : ℂ) * hsq

lemma exists_root_of_eval_prod_eq_zero (ρ : Fin 3 → ℂ) (x : ℂ)
    (h : Polynomial.eval x (∏ i : Fin 3, (Polynomial.X - Polynomial.C (ρ i))) = 0) :
    ∃ i, x = ρ i := by
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, _, hi⟩ := h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  exact ⟨i, hi⟩

lemma weierstrass_half_period_sub (L : PeriodPair) (c : ℂ) (h_arg_2062 : U.zeta_curve_condition) (ρ : Fin 3 → ℂ)
    (h_loc_2947 : eventually_cubic_difference_relation L c = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ρ i))) :
    ∃ i j, PeriodPair.weierstrassP L (L.ω₂ / 2 + 1 / 2 * L.ω₁) -
      PeriodPair.weierstrassP L (L.ω₂ / 2) = ρ j - ρ i ∧ ρ j ≠ ρ i := by
  have hn2 : L.ω₂ / 2 ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have hn3 : L.ω₂ / 2 + 1 / 2 * L.ω₁ ∉ L.lattice := by
    intro h
    have h' : ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂ ∈ L.lattice := by
      convert h using 1; push_cast; ring
    have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.mp h').1
    norm_num at this
  have par_101 : 2 * (L.ω₂ / 2) ∈ L.lattice := by
    rw [mul_div_cancel₀ _ two_ne_zero]; exact L.ω₂_mem_lattice
  have thr_100 : 2 * (L.ω₂ / 2 + 1 / 2 * L.ω₁) ∈ L.lattice := by
    rw [show 2 * (L.ω₂ / 2 + 1 / 2 * L.ω₁) = L.ω₁ + L.ω₂ by ring]
    exact L.lattice.add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
  obtain ⟨d2, r2⟩ := weierstrass_shift_cubic_root L c _ par_101 hn2
  obtain ⟨d3, add_le_mul_add_div⟩ := weierstrass_shift_cubic_root L c _ thr_100 hn3
  rw [h_loc_2947] at r2 add_le_mul_add_div
  obtain ⟨i, hi⟩ := exists_root_of_eval_prod_eq_zero ρ _ r2
  obtain ⟨j, hj⟩ := exists_root_of_eval_prod_eq_zero ρ _ add_le_mul_add_div
  refine ⟨i, j, ?_, ?_⟩
  · rw [← hi, ← hj]; ring
  · intro hij
    have heq : PeriodPair.weierstrassP L (L.ω₂ / 2 + 1 / 2 * L.ω₁) =
        PeriodPair.weierstrassP L (L.ω₂ / 2) := by
      have := hj.trans (hij.trans hi.symm)
      linear_combination this
    have := h_arg_2062 L _ _ hn3 hn2 heq (d3.trans d2.symm)
    rw [add_sub_cancel_left] at this
    have h' : ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂ ∈ L.lattice := by
      convert this using 1; push_cast; ring
    have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.mp h').1
    norm_num at this

lemma exp_neg_log_height_le_norm {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ) (δ : K) (hδ : δ ≠ 0) :
    Real.exp (-Height.logHeight₁ δ) ≤ ‖ι δ‖ := by
  have h := max_embedding_norm_le_exp_height ι δ⁻¹
  rw [Height.logHeight₁_inv, map_inv₀, norm_inv] at h
  have hpos : 0 < ‖ι δ‖ := norm_pos_iff.mpr ((map_ne_zero ι).mpr hδ)
  have h2 : ‖ι δ‖⁻¹ ≤ Real.exp (Height.logHeight₁ δ) := (le_max_right _ _).trans h
  rw [Real.exp_neg]
  rw [inv_le_comm₀ hpos (Real.exp_pos _)] at h2
  exact h2

lemma exi_138 (y ℓ : ℝ) (hℓ : 46000 ≤ ℓ) (hy : ℓ - 1 ≤ y) :
    6100 * (1 + y ^ 2) * Real.exp (ℓ / 40) < Real.sinh (Real.pi * (y / 4)) := by
  have hpi := Real.pi_gt_three
  have hy0 : 45999 ≤ y := by linarith
  set E := Real.exp (ℓ / 40)
  have hE : 1 ≤ E := Real.one_le_exp (by linarith)
  have hF := Real.pow_div_factorial_le_exp (7 / 10 * y) (by linarith) 4
  norm_num [Nat.factorial] at hF
  have hx : ℓ / 40 + 7 / 10 * y ≤ Real.pi * (y / 4) := by nlinarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : E * Real.exp (7 / 10 * y) ≤ Real.exp (Real.pi * (y / 4)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hx
  have hneg : Real.exp (-(Real.pi * (y / 4))) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ Real.pi * (y / 4) := by positivity
    linarith)
  rw [Real.sinh_eq]
  set P := (7 / 10 * y) ^ 4 / 24
  have hP : 12200 * (1 + y ^ 2) + 2 ≤ P := by
    simp only [P]
    have hy2 : 45999 ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy0 2
    nlinarith
  have h_loc_5202 : E * P ≤ E * Real.exp (7 / 10 * y) :=
    mul_le_mul_of_nonneg_left (by simpa [P] using hF) (by linarith)
  have double_block_equiv_1 := mul_le_mul_of_nonneg_left hP (by linarith : (0 : ℝ) ≤ E)
  nlinarith

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPeriods

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPeriods

open residue_matrix_condition_6.WeierstrassPolynomials_1 NumberField

lemma weierstrass_bound_of_root_heights (L : PeriodPair) (hL : Med_100 L) (h_arg_2062 : U.zeta_curve_condition) (c : ℂ) {K1 : Type} [Field K1]
    [NumberField K1] (ι : K1 →+* ℂ) (R : Fin 3 → K1) (B ℓ : ℝ)
    (hB : ∀ i, Height.logHeight₁ (R i) ≤ B)
    (h_loc_2947 : eventually_cubic_difference_relation L c = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (R i))))
    (hℓ : 46000 ≤ ℓ) (hq : ‖L.ω₁‖⁻¹ ≤ Real.exp (ℓ / 100))
    (hB' : 2 * B + (Module.finrank ℚ K1 : ℝ) * Real.log 2 ≤ ℓ / 400) :
    ‖L.ω₂ / L.ω₁‖ ≤ ℓ := by
  by_contra hc
  push Not at hc
  obtain ⟨hy0, twisted_real_part_cosine_bound, hT⟩ := hL
  set τ := L.ω₂ / L.ω₁ with hτ
  set y := τ.im
  have hn2 : ‖τ‖ ^ 2 = τ.re ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h_loc_14828 : τ.re ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq' (abs_le.mp twisted_real_part_cosine_bound).1 (abs_le.mp twisted_real_part_cosine_bound).2
    linarith
  have exc_100 : ℓ ^ 2 < ‖τ‖ ^ 2 := pow_lt_pow_left₀ hc (by linarith) two_ne_zero
  have uniform_points_of_field_descent : ℓ - 1 ≤ y := by
    have h : (ℓ - 1) ^ 2 ≤ y ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (by linarith) hy0.le two_ne_zero).mp h
  have h_le_1393 : 4 ≤ y := by linarith
  have hS := sinh_period_bound L ⟨hy0, twisted_real_part_cosine_bound, hT⟩ h_le_1393
  obtain ⟨i, j, hd, eva_108⟩ := weierstrass_half_period_sub L c h_arg_2062 (fun k => ι (R k)) h_loc_2947
  rw [hd] at hS
  have hδ : R j - R i ≠ 0 := by
    intro h; apply eva_108; rw [sub_eq_zero.mp h]
  have h_le_1979 : ι (R j) - ι (R i) = ι (R j - R i) := by rw [map_sub]
  have hei_109 := exp_neg_log_height_le_norm ι _ hδ
  have h_loc_19600 : Height.logHeight₁ (R j - R i) ≤ ℓ / 400 := by
    have := Height.logHeight₁_sub_le (R j) (R i)
    rw [NumberField.totalWeight_eq_finrank] at this
    linarith [hB i, hB j]
  have h_loc_3292 : Real.exp (-(ℓ / 400)) ≤ ‖ι (R j) - ι (R i)‖ := by
    rw [h_le_1979]; exact (Real.exp_le_exp.mpr (by linarith)).trans hei_109
  set s := Real.sinh (Real.pi * (y / 4))
  have hs : 0 < s := Real.sinh_pos_iff.mpr (by positivity)
  have rat_norm_inv_two_le_one : ‖L.ω₁‖⁻¹ ^ 2 ≤ Real.exp (ℓ / 50) := by
    have e : Real.exp (ℓ / 50) = Real.exp (ℓ / 100) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e]; exact pow_le_pow_left₀ (by positivity) hq 2
  have hτ2 : ‖τ‖ ^ 2 ≤ 1 / 4 + y ^ 2 := by linarith
  have h1 : Real.exp (-(ℓ / 400)) * s ≤ 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 50) := by
    calc Real.exp (-(ℓ / 400)) * s ≤ ‖ι (R j) - ι (R i)‖ * s :=
          mul_le_mul_of_nonneg_right h_loc_3292 hs.le
      _ ≤ 12 * (2 * ((1 + 252 * ‖τ‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2)) := hS
      _ ≤ 12 * (2 * ((1 + 252 * (1 / 4 + y ^ 2)) * Real.exp (ℓ / 50))) := by gcongr
      _ = 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 50) := by ring
  have h2 : s ≤ 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 50) * Real.exp (ℓ / 400) := by
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (ℓ / 400)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
    linarith
  have h3 : Real.exp (ℓ / 50) * Real.exp (ℓ / 400) ≤ Real.exp (ℓ / 40) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have h4 : s ≤ 6100 * (1 + y ^ 2) * Real.exp (ℓ / 40) := by
    have hE := Real.exp_pos (ℓ / 40)
    calc s ≤ 24 * (64 + 252 * y ^ 2) * (Real.exp (ℓ / 50) * Real.exp (ℓ / 400)) := by linarith
      _ ≤ 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 40) := by gcongr
      _ ≤ 6100 * (1 + y ^ 2) * Real.exp (ℓ / 40) := by
        have : 24 * (64 + 252 * y ^ 2) ≤ 6100 * (1 + y ^ 2) := by nlinarith
        exact mul_le_mul_of_nonneg_right this hE.le
  have := exi_138 y ℓ hℓ uniform_points_of_field_descent
  linarith

lemma root_log_height_le_parameter_height {K1 : Type} [Field K1] [NumberField K1] (l1 : K1) (r : Fin 3 → K1) (k : Fin 9) :
    Height.logHeight₁ (weierstrass_root_parameters l1 r k) ≤ Height.logHeight (weierstrass_root_parameters l1 r) := by
  rw [Height.logHeight₁_eq_logHeight]
  have h := Height.logHeight_comp_le (![k, 0] : Fin 2 → Fin 9) (weierstrass_root_parameters l1 r)
  convert h using 2
  funext j
  fin_cases j <;> rfl

lemma compare_matrix_subspace_sequences {K1 : Type} [Field K1] [NumberField K1] (l1 : K1) (r : Fin 3 → K1) (i : Fin 3) :
    Height.logHeight₁ (r i) ≤ Height.logHeight (weierstrass_root_parameters l1 r) := by
  fin_cases i
  · exact root_log_height_le_parameter_height l1 r 6
  · exact root_log_height_le_parameter_height l1 r 7
  · exact root_log_height_le_parameter_height l1 r 8

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPeriods

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPeriods NumberField

theorem WeierstrassPeriods.weierstrass_field_condition_18 (matrix_geometry_identity : weierstrass_field_condition_17) (double_le_scaled_pow : U.matrix_inv_and_det_derivative_formulas) (h_arg_2522 : U.weierstrass_p_surjectivity_outside_lattice) (h_arg_2062 : U.zeta_curve_condition) : residue_matrix_condition_6.WeierstrassPolynomials_1.A.period_ratio_bounds_of_cubic_splitting := by
  intro l Λ ℓ K1 _ _ ι l1 r H
  have he := WeierstrassPeriods.weierstrass_exponential_bound_1 matrix_geometry_identity double_le_scaled_pow h_arg_2522 l Λ ℓ K1 ι l1 r H
  obtain ⟨hl, hg, hh, hd, large_degree⟩ := H
  have h_loc_9470 : (0 : ℝ) < Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  have hb := residue_matrix_condition_6.G.log_height_eq_finrank_mul_affine_height K1 l1
  have hlh := Height.zero_le_logHeight₁ l1
  have hg0 : 0 ≤ affineHeight_1 l1 := by
    by_contra hc; push Not at hc; nlinarith
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast period_index_pos Λ
  have h_loc_3459 : 1 ≤ Real.log (6 * (Λ.N : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have log_height_linear_family : lie_residual_commutes l1 Λ.N = 3 * affineHeight_1 l1 + 26 * Real.log (6 * (Λ.N : ℝ)) := rfl
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast large_degree
  have h_loc_5194 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have exists_normalized_moment_derivative : (Module.finrank ℚ K1 : ℝ) * Real.log 2 ≤ ℓ / 26000 := by
    have : 26 * (Module.finrank ℚ K1 : ℝ) ≤ (Module.finrank ℚ K1 : ℝ) * lie_residual_commutes l1 Λ.N := by
      rw [log_height_linear_family]; nlinarith
    have h' : (Module.finrank ℚ K1 : ℝ) * Real.log 2 ≤ Module.finrank ℚ K1 :=
      mul_le_of_le_one_right h_loc_9470.le h_loc_5194
    nlinarith
  constructor
  ·
    refine weierstrass_bound_of_root_heights Λ.L1 Λ.finite_scale_reduction h_arg_2062 (exists_adjoin_generator_smul_sq l) ι ![0, 1, l1] (Height.logHeight₁ l1) ℓ ?_ ?_ hℓ he.1 ?_
    · intro i
      fin_cases i <;> simp [Height.logHeight₁_zero, Height.logHeight₁_one, hlh]
    · rw [Λ.weighted_density]
      simp [Fin.prod_univ_three, f, hl, mul_assoc]
    · rw [hb]
      have : (Module.finrank ℚ K1 : ℝ) * affineHeight_1 l1 ≤ (Module.finrank ℚ K1 : ℝ) * lie_residual_commutes l1 Λ.N / 3 := by
        rw [log_height_linear_family]; nlinarith
      nlinarith
  ·
    have nor_101 : eventually_cubic_difference_relation Λ.L2 (exists_adjoin_generator_smul_sq l) = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) := by
      rw [← hg]; simp [PeriodPairCorrespondence.trace_mul_nilpotent_eq_zero, PeriodPairCorrespondence.eval_sum_elim_eq_algebra_map_mul]
    refine weierstrass_bound_of_root_heights Λ.L2 Λ.exists_germ_transform h_arg_2062 (exists_adjoin_generator_smul_sq l) ι r (Height.logHeight (weierstrass_root_parameters l1 r)) ℓ (compare_matrix_subspace_sequences l1 r) nor_101
      hℓ he.2 ?_
    have wed_100 : Height.logHeight (weierstrass_root_parameters l1 r) ≤ (Module.finrank ℚ K1 : ℝ) * lie_residual_commutes l1 Λ.N := by
      rw [div_le_iff₀ h_loc_9470] at hh; linarith
    nlinarith

theorem WeierstrassPeriods.weierstrass_field_estimate (hf : residue_matrix_condition_6.WeierstrassPolynomials_1.A.period_ratio_bounds_of_cubic_splitting) : residue_matrix_condition_6.WeierstrassPolynomials_1.A.valuation_bound_condition_2 := by
  intro l Λ ℓ K1 _ _ ι l1 r H
  have hτ := (hf l Λ ℓ K1 ι l1 r H).1
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.large_degree
  have hN := period_norm_le_index_mul Λ
  have lie_103 : (0 : ℝ) ≤ Λ.N := Nat.cast_nonneg _
  have h_lt_293 : 0 < ‖Λ.L2.ω₁‖ := norm_pos_iff.mpr (period_pair_fst_ne_zero Λ.L2)
  have h_loc_968 : 0 < ‖Λ.L1.ω₁‖ := norm_pos_iff.mpr (period_pair_fst_ne_zero Λ.L1)
  have hA := (weierstrass_log_condition_2 Λ.L2 Λ.exists_germ_transform).1
  have hs : (1 / 2 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [Real.one_le_sqrt]; norm_num
    linarith
  have h_loc_7827 : ‖Λ.L1.ω₂‖ ≤ ℓ * (Λ.N * ‖Λ.L2.ω₁‖) := by
    have e : Λ.L1.ω₂ = Λ.L1.ω₁ * (Λ.L1.ω₂ / Λ.L1.ω₁) := by field_simp [period_pair_fst_ne_zero Λ.L1]
    rw [e, norm_mul]
    nlinarith [norm_nonneg (Λ.L1.ω₂ / Λ.L1.ω₁)]
  have row : ∀ (a b : ℤ) (has_normalized_inverse_data : ℝ), ‖(a : ℂ) * Λ.L2.ω₁ + (b : ℂ) * Λ.L2.ω₂‖ ≤ has_normalized_inverse_data * ‖Λ.L2.ω₁‖ →
      has_normalized_inverse_data ≤ Λ.N * ℓ → |(a : ℝ)| ≤ 2 * Λ.N * ℓ ∧ |(b : ℝ)| ≤ 2 * Λ.N * ℓ := by
    intro a b has_normalized_inverse_data h hB
    have h1 := (hA a b).trans h
    have h2 : Real.sqrt 3 / 2 * max |(a : ℝ)| |(b : ℝ)| ≤ has_normalized_inverse_data :=
      le_of_mul_le_mul_right h1 h_lt_293
    have h3 : max |(a : ℝ)| |(b : ℝ)| ≤ 2 * Λ.N * ℓ := by
      have hm : 0 ≤ max |(a : ℝ)| |(b : ℝ)| := le_max_of_le_left (abs_nonneg _)
      nlinarith
    exact ⟨(le_max_left _ _).trans h3, (le_max_right _ _).trans h3⟩
  have tendsto_inv_pow_at_top_zero := row (Λ.M 0 0) (Λ.M 0 1) Λ.N (by rw [← Λ.first_period_eq]; exact hN) (by nlinarith)
  have r1 := row (Λ.M 1 0) (Λ.M 1 1) (ℓ * Λ.N) (by rw [← Λ.hM1]; linarith)
    (by rw [mul_comm])
  intro i j
  fin_cases i <;> fin_cases j
  · exact tendsto_inv_pow_at_top_zero.1
  · exact tendsto_inv_pow_at_top_zero.2
  · exact r1.1
  · exact r1.2

end residue_matrix_condition_6.WeierstrassPolynomials_1

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPeriods

theorem weierstrass_differential_estimate_2 (matrix_geometry_identity : weierstrass_field_condition_17) : residue_matrix_condition_6.WeierstrassPolynomials_1.A.differential_bound_condition := weierstrass_differential_condition matrix_geometry_identity weierstrass_analytic_differential_condition zeta_weierstrass_identity

theorem weierstrass_exponential_bound_2 (matrix_geometry_identity : weierstrass_field_condition_17) : residue_matrix_condition_6.WeierstrassPolynomials_1.A.local_integrality_condition_4 := weierstrass_exponential_bound_1 matrix_geometry_identity weierstrass_analytic_differential_condition zeta_weierstrass_identity

theorem arithmetic_differential_of_weierstrass_field (matrix_geometry_identity : weierstrass_field_condition_17) : residue_matrix_condition_6.WeierstrassPolynomials_1.A.period_ratio_bounds_of_cubic_splitting := weierstrass_field_condition_18 matrix_geometry_identity weierstrass_analytic_differential_condition zeta_weierstrass_identity weierstrass_polynomial_result

theorem weierstrass_field_estimate_alt (matrix_geometry_identity : weierstrass_field_condition_17) : residue_matrix_condition_6.WeierstrassPolynomials_1.A.valuation_bound_condition_2 := weierstrass_field_estimate (arithmetic_differential_of_weierstrass_field matrix_geometry_identity)

end residue_matrix_condition_6.WeierstrassPolynomials_1
