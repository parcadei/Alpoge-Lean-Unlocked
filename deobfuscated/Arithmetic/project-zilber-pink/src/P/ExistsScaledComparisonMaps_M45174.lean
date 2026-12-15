import Mathlib
import P.WeierstrassMapAdditive_M72305

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2

open Polynomial WeierstrassCurve.Affine residue_matrix_condition_6.WeierstrassPolynomials_1.U residue_matrix_condition_6.V.WeierstrassPolynomials_3

noncomputable section

section RationalUltrascale

variable (L : PeriodPair) (β : ℂ) (hβ : β ≠ 0)

def fundamental_period_pair : PeriodPair where
  ω₁ := β⁻¹ * L.ω₁
  ω₂ := β⁻¹ * L.ω₂
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h' : s • L.ω₁ + t • L.ω₂ = 0 := by
      have := congrArg (fun x => β * x) h
      simp only [Complex.real_smul, mul_zero] at this ⊢
      rw [← this]; field_simp
    exact LinearIndependent.pair_iff.mp L.indep s t h'

theorem mem_scaled_lattice_iff (z : ℂ) : z ∈ (fundamental_period_pair L β hβ).lattice ↔ β * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, fundamental_period_pair]
  constructor
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by rw [← h]; field_simp⟩
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by
      have : z = β⁻¹ * (β * z) := by field_simp
      rw [this, ← h]; ring⟩

def weierstrass_point_equiv : L.lattice ≃ (fundamental_period_pair L β hβ).lattice where
  toFun u := ⟨β⁻¹ * u, (mem_scaled_lattice_iff L β hβ _).mpr (by rw [← mul_assoc, mul_inv_cancel₀ hβ, one_mul]; exact u.2)⟩
  invFun w := ⟨β * w, (mem_scaled_lattice_iff L β hβ _).mp w.2⟩
  left_inv u := by ext; simp only; field_simp
  right_inv w := by ext; simp only; field_simp

theorem weierstrass_p_mul (z : ℂ) :
    PeriodPair.weierstrassP L (β * z) = β⁻¹ ^ 2 * PeriodPair.weierstrassP (fundamental_period_pair L β hβ) z := by
  unfold PeriodPair.weierstrassP
  rw [← tsum_mul_left, ← (weierstrass_point_equiv L β hβ).tsum_eq]
  congr 1
  funext u
  simp only [weierstrass_point_equiv, Equiv.coe_fn_mk]
  have e : β * z - u = β * (z - β⁻¹ * u) := by field_simp
  rw [e]
  generalize z - β⁻¹ * ↑u = w
  simp only [one_div, mul_pow, mul_inv, inv_pow, inv_inv]
  have hb : β ^ 2 * (β ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hβ)
  linear_combination ((↑u : ℂ) ^ 2)⁻¹ * hb

theorem deriv_weierstrass_scaling (z : ℂ) :
    PeriodPair.derivWeierstrassP L (β * z) =
      β⁻¹ ^ 3 * PeriodPair.derivWeierstrassP (fundamental_period_pair L β hβ) z := by
  unfold PeriodPair.derivWeierstrassP
  rw [mul_neg, ← tsum_mul_left, ← (weierstrass_point_equiv L β hβ).tsum_eq]
  congr 2
  funext u
  simp only [weierstrass_point_equiv, Equiv.coe_fn_mk]
  have e : β * z - u = β * (z - β⁻¹ * u) := by field_simp
  rw [e]
  generalize z - β⁻¹ * ↑u = w
  ring

theorem lattice_le_of_mul_mem (h : ∀ z ∈ L.lattice, β * z ∈ L.lattice) : L.lattice ≤ (fundamental_period_pair L β hβ).lattice :=
  fun z hz => (mem_scaled_lattice_iff L β hβ z).mpr (h z hz)

end RationalUltrascale

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2

open Polynomial WeierstrassCurve.Affine residue_matrix_condition_6.WeierstrassPolynomials_1.U residue_matrix_condition_6.V.WeierstrassPolynomials_3

noncomputable section

section complex_matrix_function_condition

variable (l : ℂ) (L : PeriodPair) (hf : eventually_cubic_difference_relation L (exists_adjoin_generator_smul_sq l) = f l) (β : ℂ)

def transform_marked_point (P : (MarkedLabel l).toAffine.Point) : (MarkedLabel l).toAffine.Point :=
  point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) (β * ((weierstrass_map_additive l L hf).2.2 P).choose)

theorem map_point_of_period_pair (h_loc_21710 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (z : ℂ) :
    transform_marked_point l L hf β (point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z) = point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) (β * z) := by
  obtain ⟨log_height_add_le_of_finrank_le, exists_det_difference_representation, hsurj⟩ := weierstrass_map_additive l L hf
  have hc := (hsurj (point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z)).choose_spec
  unfold transform_marked_point
  rw [marked_period_lattice_kernel l L log_height_add_le_of_finrank_le exists_det_difference_representation] at hc ⊢
  rw [← mul_sub]
  exact h_loc_21710 _ hc

def exists_scaled_comparison_maps (h_loc_21710 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) :
    (MarkedLabel l).toAffine.Point →+ (MarkedLabel l).toAffine.Point :=
  AddMonoidHom.mk' (transform_marked_point l L hf β) (by
    intro P Q
    obtain ⟨log_height_add_le_of_finrank_le, exists_det_difference_representation, hsurj⟩ := weierstrass_map_additive l L hf
    obtain ⟨p, rfl⟩ := hsurj P
    obtain ⟨q, rfl⟩ := hsurj Q
    rw [← log_height_add_le_of_finrank_le, map_point_of_period_pair l L hf β h_loc_21710, map_point_of_period_pair l L hf β h_loc_21710, map_point_of_period_pair l L hf β h_loc_21710, mul_add,
      log_height_add_le_of_finrank_le])

theorem period_pair_mul (h_loc_21710 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (z : ℂ) :
    exists_scaled_comparison_maps l L hf β h_loc_21710 (point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z) = point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) (β * z) :=
  map_point_of_period_pair l L hf β h_loc_21710 z

end complex_matrix_function_condition

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open Polynomial WeierstrassCurve.Affine residue_matrix_condition_6.WeierstrassPolynomials_1.U residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2 residue_matrix_condition_6.V.WeierstrassPolynomials_3

theorem weierstrass_zeta_condition_1 : residue_matrix_condition_6.WeierstrassPolynomials_1.U.zeta_period_condition_4 := by
  intro l L hf β hβ h_loc_21710
  obtain ⟨log_height_add_le_of_finrank_le, exists_det_difference_representation, hsurj⟩ := weierstrass_map_additive l L hf
  obtain ⟨hlo_200, level_ne_one⟩ := period_pair_kernel_criterion l L log_height_add_le_of_finrank_le exists_det_difference_representation
  set L' := fundamental_period_pair L β hβ with hL'
  have h_le_2234 := lattice_le_of_mul_mem L β hβ h_loc_21710
  have hfin := marked_period_kernel_criterion l L L' log_height_add_le_of_finrank_le exists_det_difference_representation h_le_2234
  set ConjugatePeriodLattice := period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l) with h_mem_990
  refine ⟨exists_scaled_comparison_maps l L hf β h_loc_21710, period_pair_mul l L hf β h_loc_21710, ?_⟩
  set R : RatFunc ℂ := algebraMap ℂ (RatFunc ℂ) (β⁻¹ ^ 2) *
      (residue_matrix_condition_6.V.complex_vector_action l ConjugatePeriodLattice + algebraMap ℂ (RatFunc ℂ) (exists_adjoin_generator_smul_sq l / 3)) - algebraMap ℂ (RatFunc ℂ) (exists_adjoin_generator_smul_sq l / 3) with hR
  set D : ℂ[X] := ∏ T ∈ (finite_of_finite_affine_subgroup l ConjugatePeriodLattice).toFinset, (X - C (definable_exists_of_reindexing T)) with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun T _ => X_sub_C_ne_zero _)
  refine ⟨R.num * D, R.denom * D, mul_ne_zero (RatFunc.denom_ne_zero R) hD0, ?_⟩
  intro x y h hb
  rw [eval_mul] at hb
  obtain ⟨hdx, hne_103⟩ := mul_ne_zero_iff.mp hb
  obtain ⟨z, hz⟩ := hsurj (.some x y h)
  have h_mem_2075 : z ∉ L.lattice := by
    intro hm
    rw [(exists_det_difference_representation z).mpr hm] at hz
    cases hz
  obtain ⟨h1, e1⟩ := weierstrass_marked_value_relation l L exists_det_difference_representation z h_mem_2075
  rw [e1] at hz
  simp only [Point.some.injEq] at hz
  obtain ⟨rfl, rfl⟩ := hz
  have h_loc_20203 : z ∉ L'.lattice := by
    intro hm
    apply hne_103
    rw [hD, eval_prod]
    apply Finset.prod_eq_zero (i := point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z)
    · rw [mem_affine_subgroup_finset]
      refine ⟨(mem_period_kernel_iff_1 l L L' log_height_add_le_of_finrank_le _).mpr ⟨z, hm, rfl⟩, ?_⟩
      intro h0; exact h_mem_2075 ((exists_det_difference_representation z).mp h0)
    · rw [e1]; simp only [eval_sub, eval_X, eval_C]; exact sub_self _
  have h_loc_10657 : β * z ∉ L.lattice := fun hm => h_loc_20203 ((mem_scaled_lattice_iff L β hβ z).mpr hm)
  obtain ⟨h2, e2⟩ := weierstrass_marked_value_relation l L exists_det_difference_representation (β * z) h_loc_10657
  have hSC : ∀ T ∈ ConjugatePeriodLattice, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z ≠ residue_matrix_condition_6.V.eval_eq_zero_of_aeval_eq_zero_of_indep l ℂ T := by
    intro T hT he
    rw [adic_pushout_point_eq_self] at he
    obtain ⟨w, hw, rfl⟩ := (mem_period_kernel_iff_1 l L L' log_height_add_le_of_finrank_le T).mp hT
    have := (marked_period_lattice_kernel l L log_height_add_le_of_finrank_le exists_det_difference_representation z w).mp he
    exact h_loc_20203 (by have h3 := L'.lattice.add_mem (h_le_2234 this) hw; rwa [sub_add_cancel] at h3)
  obtain ⟨-, hlo_102⟩ := nonzero_of_avoids_subgroup l ConjugatePeriodLattice (point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z) hSC
  have hrep := lattice_translation_identity l ConjugatePeriodLattice (definable_exists_of_reindexing (point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z)) (fun T hT => (hlo_102 T hT).1)
  simp only [Algebra.algebraMap_self] at hrep
  have exi_115 := hrep.eval_binary_homogeneous_form.1
  obtain ⟨p, q, hq, h_loc_5661, wed_100, -⟩ := hrep
  rw [e1] at hq wed_100 exi_115
  simp only [definable_exists_of_reindexing] at hq wed_100 exi_115
  have tan_101 : q ≠ 0 := by rintro rfl; simp at hq
  have h_loc_14595 : R = algebraMap ℂ[X] (RatFunc ℂ)
      (C (β⁻¹ ^ 2) * (p + C (exists_adjoin_generator_smul_sq l / 3) * q) - C (exists_adjoin_generator_smul_sq l / 3) * q) / algebraMap ℂ[X] (RatFunc ℂ) q := by
    rw [hR, h_loc_5661]
    have := rat_func_map_ne_zero tan_101
    simp only [map_sub, map_mul, map_add, RatFunc.algebraMap_C]
    field_simp
    simp only [RatFunc.algebraMap_eq_C]
    try ring
  have h_loc_16249 := eval_ratfunc_div (RingHom.id ℂ) (shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) z)
    (C (β⁻¹ ^ 2) * (p + C (exists_adjoin_generator_smul_sq l / 3) * q) - C (exists_adjoin_generator_smul_sq l / 3) * q) q hq
  rw [← h_loc_14595] at h_loc_16249
  have ha := (weierstrass_rational_condition l L L' hf h_le_2234).2 z h_loc_20203
  have exists_linear_projection_eval_ne_zero : shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) (β * z) =
      (R.num * D).eval (shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) z) / (R.denom * D).eval (shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) z) := by
    rw [eval_mul, eval_mul, mul_div_mul_right _ _ hne_103]
    have spe_100 : RatFunc.eval (RingHom.id ℂ) (shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) z) R =
        R.num.eval (shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) z) / R.denom.eval (shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) z) := rfl
    rw [← spe_100, h_loc_16249]
    rw [← h_mem_990, exi_115, wed_100] at ha
    simp only [Polynomial.eval₂_id, eval_sub, eval_mul, eval_add, eval_C] at ha hq ⊢
    rw [show shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) (β * z) = PeriodPair.weierstrassP L (β * z) - exists_adjoin_generator_smul_sq l / 3 from rfl,
      weierstrass_p_mul L β hβ z, ← hL']
    generalize eval (shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) z) p = P0 at *
    generalize eval (shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) z) q = entry_condition at *
    generalize PeriodPair.weierstrassP L' z = W at *
    have hW : W = P0 / entry_condition + exists_adjoin_generator_smul_sq l / 3 := by rw [← ha]; ring
    rw [hW]
    field_simp
  refine ⟨period_pair_function L (β * z), exists_linear_projection_eval_ne_zero ▸ h2, ?_⟩
  have h_loc_19995 : point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z = Point.some _ _ h := e1
  rw [← h_loc_19995, period_pair_mul l L hf β h_loc_21710, e2]
  simp only [Point.some.injEq, and_true]
  exact exists_linear_projection_eval_ne_zero

end residue_matrix_condition_6.WeierstrassPolynomials_1
