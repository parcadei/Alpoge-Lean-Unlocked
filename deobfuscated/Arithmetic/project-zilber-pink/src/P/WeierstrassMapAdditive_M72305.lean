import Mathlib
import P.WeierstrassMarkedValueRelation_M34468
import P.InterpolationBoundOfHeight_M36872
import P.WeierstrassMarkedValueRelation_M70814
import P.ThetaAdditionLaw_M19232

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2

open Polynomial WeierstrassCurve.Affine residue_matrix_condition_6.WeierstrassPolynomials_1.U residue_matrix_condition_6.V.WeierstrassPolynomials_3

noncomputable section

theorem weierstrass_map_additive (l : ℂ) (L : PeriodPair) (hf : eventually_cubic_difference_relation L (exists_adjoin_generator_smul_sq l) = f l) :
    (∀ a b : ℂ, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) (a + b) = point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) a + point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) b) ∧
      (∀ z : ℂ, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z = 0 ↔ z ∈ L.lattice) ∧
      Function.Surjective (point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l)) := by
  have h := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_analytic_differential_condition L (exists_adjoin_generator_smul_sq l)
  rw [period_curve_eq_marked_curve L l hf] at h
  exact h

section Sums

variable (l : ℂ) (L L' : PeriodPair)

theorem period_point_lattice_criterion (log_height_add_le_of_finrank_le : ∀ a b : ℂ, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) (a + b) =
      point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) a + point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) b)
    (exists_det_difference_representation : ∀ z : ℂ, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z = 0 ↔ z ∈ L.lattice) (h_le_2234 : L.lattice ≤ L'.lattice)
    [Finite (period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l))] (z : ℂ) (hz : z ∉ L'.lattice) :
    PeriodPair.weierstrassP L' z - exists_adjoin_generator_smul_sq l / 3 =
      definable_exists_of_reindexing (point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z) + ∑ T ∈ (finite_of_finite_affine_subgroup l (period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l))).toFinset,
        (definable_exists_of_reindexing (point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z + T) - definable_exists_of_reindexing T) := by
  set C := period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l) with hC
  set S := point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z with hS
  have hfin : (C : Set (MarkedLabel l).toAffine.Point).Finite := Set.toFinite _
  have h_loc_23182 : z ∉ L.lattice := fun h => hz (h_le_2234 h)
  have key := period_point_relation l L L' log_height_add_le_of_finrank_le exists_det_difference_representation h_le_2234 hfin (fun w => 1 / (z - w) ^ 2 - 1 / w ^ 2) _
    (L'.hasSum_weierstrassP z)
  simp only [tsum_shifted_lattice_eq_weierstrass_sub L] at key
  rw [← finsum_mem_eq_finite_toFinset_sum _ hfin, sum_subgroup_eq_zero_add l C] at key
  obtain ⟨h_loc_5171, h_arg_14496⟩ := period_kernel_mem_consequence l L L' log_height_add_le_of_finrank_le 0 C.zero_mem
  have h_mem_1950 : rep l L L' 0 ∈ L.lattice := (exists_det_difference_representation _).mp h_arg_14496
  rw [PeriodPair.weierstrassP_sub_coe L z ⟨_, h_mem_1950⟩,
    PeriodPair.weierstrassP_coe L ⟨_, h_mem_1950⟩, sub_zero] at key
  have h_loc_5629 : ∀ T ∈ (finite_of_finite_affine_subgroup l C).toFinset,
      PeriodPair.weierstrassP L (z - rep l L L' T) - PeriodPair.weierstrassP L (rep l L L' T) =
        definable_exists_of_reindexing (S - T) - definable_exists_of_reindexing T := by
    intro T hT
    rw [mem_affine_subgroup_finset] at hT
    obtain ⟨hm, hψ⟩ := period_kernel_mem_consequence l L L' log_height_add_le_of_finrank_le T hT.1
    have four_mul_sq_le_size : rep l L L' T ∉ L.lattice := fun h => hT.2 (hψ ▸ (exists_det_difference_representation _).mpr h)
    have hme_111 : z - rep l L L' T ∉ L.lattice := fun h =>
      hz (by have := L'.lattice.add_mem (h_le_2234 h) hm; rwa [sub_add_cancel] at this)
    have e1 := (period_point_remainder l L exists_det_difference_representation _ hme_111).1
    have e2 := (period_point_remainder l L exists_det_difference_representation _ four_mul_sq_le_size).1
    rw [period_point_sub l L log_height_add_le_of_finrank_le, hψ] at e1
    rw [hψ] at e2
    rw [e1, e2]
    simp only [shifted_weierstrass_value]
    ring
  rw [Finset.sum_congr rfl h_loc_5629] at key
  have hS' := (period_point_remainder l L exists_det_difference_representation z h_loc_23182).1
  have hr := sum_subgroup_neg l C (fun T => definable_exists_of_reindexing (S + T) - definable_exists_of_reindexing T)
  simp only [reindexing_value_neg, ← sub_eq_add_neg] at hr
  rw [← hr, key, hS']
  simp only [shifted_weierstrass_value]
  ring

theorem period_point_lattice_comparison (log_height_add_le_of_finrank_le : ∀ a b : ℂ, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) (a + b) =
      point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) a + point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) b)
    (exists_det_difference_representation : ∀ z : ℂ, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z = 0 ↔ z ∈ L.lattice) (h_le_2234 : L.lattice ≤ L'.lattice)
    [Finite (period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l))] (z : ℂ) (hz : z ∉ L'.lattice) :
    period_pair_function L' z = ∑ᶠ T ∈ (period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l) : Set (MarkedLabel l).toAffine.Point),
      residue_matrix_condition_6.V.derivation_expansion_with_integral_remainder (point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z + T) := by
  set C := period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l) with hC
  set S := point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z with hS
  have hfin : (C : Set (MarkedLabel l).toAffine.Point).Finite := Set.toFinite _
  have key := period_point_relation l L L' log_height_add_le_of_finrank_le exists_det_difference_representation h_le_2234 hfin (fun w => -2 / (z - w) ^ 3) _
    (L'.hasSum_derivWeierstrassP z)
  simp only [tsum_shifted_lattice_eq_deriv_weierstrass L] at key
  have h_loc_5629 : ∀ T ∈ hfin.toFinset,
      PeriodPair.derivWeierstrassP L (z - rep l L L' T) / 2 = residue_matrix_condition_6.V.derivation_expansion_with_integral_remainder (S + -T) := by
    intro T hT
    rw [Set.Finite.mem_toFinset] at hT
    obtain ⟨hm, hψ⟩ := period_kernel_mem_consequence l L L' log_height_add_le_of_finrank_le T hT
    have hme_111 : z - rep l L L' T ∉ L.lattice := fun h =>
      hz (by have := L'.lattice.add_mem (h_le_2234 h) hm; rwa [sub_add_cancel] at this)
    have e1 := (period_point_remainder l L exists_det_difference_representation _ hme_111).2
    rw [period_point_sub l L log_height_add_le_of_finrank_le, hψ, sub_eq_add_neg] at e1
    rw [e1]; rfl
  have hneg : ∑ T ∈ hfin.toFinset, residue_matrix_condition_6.V.derivation_expansion_with_integral_remainder (S + -T) = ∑ T ∈ hfin.toFinset, residue_matrix_condition_6.V.derivation_expansion_with_integral_remainder (S + T) := by
    apply Finset.sum_nbij' (fun T => -T) (fun T => -T)
    · intro T hT; simp only [Set.Finite.mem_toFinset] at hT ⊢; exact C.neg_mem hT
    · intro T hT; simp only [Set.Finite.mem_toFinset] at hT ⊢; exact C.neg_mem hT
    · intro T _; simp
    · intro T _; simp
    · intro T _; rfl
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← hneg, ← Finset.sum_congr rfl h_loc_5629,
    ← Finset.sum_div, ← key]
  rfl

end Sums

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open Polynomial WeierstrassCurve.Affine residue_matrix_condition_6.WeierstrassPolynomials_1.U residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2

theorem weierstrass_rational_condition : residue_matrix_condition_6.WeierstrassPolynomials_1.U.finite_period_kernel_and_rational_eval := by
  intro l L L' hf h_le_2234
  obtain ⟨log_height_add_le_of_finrank_le, exists_det_difference_representation, -⟩ := weierstrass_map_additive l L hf
  obtain ⟨hlo_200, level_ne_one⟩ := period_pair_kernel_criterion l L log_height_add_le_of_finrank_le exists_det_difference_representation
  have := marked_period_kernel_criterion l L L' log_height_add_le_of_finrank_le exists_det_difference_representation h_le_2234
  refine ⟨inferInstance, fun z hz => ?_⟩
  have h_loc_23182 : z ∉ L.lattice := fun h => hz (h_le_2234 h)
  have hSC : ∀ T ∈ period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l), point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z ≠ residue_matrix_condition_6.V.eval_eq_zero_of_aeval_eq_zero_of_indep l ℂ T := by
    intro T hT he
    rw [adic_pushout_point_eq_self] at he
    obtain ⟨w, hw, rfl⟩ := (mem_period_kernel_iff_1 l L L' log_height_add_le_of_finrank_le T).mp hT
    have := (marked_period_lattice_kernel l L log_height_add_le_of_finrank_le exists_det_difference_representation z w).mp he
    exact hz (by have h2 := L'.lattice.add_mem (h_le_2234 this) hw; rwa [sub_add_cancel] at h2)
  have h1 := residue_matrix_condition_6.V.rational_field_property ℂ l hlo_200 level_ne_one (period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l)) ℂ
    (point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z) hSC
  simp only [adic_pushout_point_eq_self, Algebra.algebraMap_self, RingHom.id_apply] at h1
  rw [finsum_mem_eq_finite_toFinset_sum _ (residue_matrix_condition_6.V.WeierstrassPolynomials_3.finite_of_finite_affine_subgroup l _)] at h1
  rw [period_point_lattice_criterion l L L' log_height_add_le_of_finrank_le exists_det_difference_representation h_le_2234 z hz, ← (period_point_remainder l L exists_det_difference_representation z h_loc_23182).1]
  exact h1.symm

theorem weierstrass_rational_ring_property : residue_matrix_condition_6.WeierstrassPolynomials_1.U.zeta_lattice_condition := by
  intro l L L' hf h_le_2234 z hz
  obtain ⟨log_height_add_le_of_finrank_le, exists_det_difference_representation, -⟩ := weierstrass_map_additive l L hf
  obtain ⟨hlo_200, level_ne_one⟩ := period_pair_kernel_criterion l L log_height_add_le_of_finrank_le exists_det_difference_representation
  have := marked_period_kernel_criterion l L L' log_height_add_le_of_finrank_le exists_det_difference_representation h_le_2234
  have h_loc_23182 : z ∉ L.lattice := fun h => hz (h_le_2234 h)
  have hSC : ∀ T ∈ period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l), point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z ≠ residue_matrix_condition_6.V.eval_eq_zero_of_aeval_eq_zero_of_indep l ℂ T := by
    intro T hT he
    rw [adic_pushout_point_eq_self] at he
    obtain ⟨w, hw, rfl⟩ := (mem_period_kernel_iff_1 l L L' log_height_add_le_of_finrank_le T).mp hT
    have := (marked_period_lattice_kernel l L log_height_add_le_of_finrank_le exists_det_difference_representation z w).mp he
    exact hz (by have h2 := L'.lattice.add_mem (h_le_2234 this) hw; rwa [sub_add_cancel] at h2)
  have h1 := residue_matrix_condition_6.V.rational_field_criterion ℂ l hlo_200 level_ne_one (period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l)) ℂ
    (point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z) hSC
  simp only [adic_pushout_point_eq_self, Algebra.algebraMap_self] at h1
  rw [period_point_lattice_comparison l L L' log_height_add_le_of_finrank_le exists_det_difference_representation h_le_2234 z hz, ← (period_point_remainder l L exists_det_difference_representation z h_loc_23182).1,
    ← (period_point_remainder l L exists_det_difference_representation z h_loc_23182).2]
  exact h1.symm

end residue_matrix_condition_6.WeierstrassPolynomials_1

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2

open Polynomial WeierstrassCurve.Affine residue_matrix_condition_6.WeierstrassPolynomials_1.U residue_matrix_condition_6.V.WeierstrassPolynomials_3

noncomputable section

theorem eval_shifted_weierstrass_cubic (L : PeriodPair) (c z : ℂ) (hz : z ∉ L.lattice) :
    period_pair_function L z ^ 2 = (eventually_cubic_difference_relation L c).eval (shifted_weierstrass_value L c z) := by
  have h := L.derivWeierstrassP_sq z hz
  simp only [period_pair_function, shifted_weierstrass_value, eventually_cubic_difference_relation, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  linear_combination h / 4

theorem period_polynomial_eval_mul_sq (l : ℂ) (hlo_200 : l ≠ 0) (level_ne_one : l ≠ 1) (ConjugatePeriodLattice : AddSubgroup (MarkedLabel l).toAffine.Point)
    [Finite ConjugatePeriodLattice] (a v w : ℂ) (h : weighted_realization_estimate (RingHom.id ℂ) a (residue_matrix_condition_6.V.complex_vector_action l ConjugatePeriodLattice) v w) :
    (f l).eval a * w ^ 2 = (g l ConjugatePeriodLattice).eval v := by
  obtain ⟨p, q, hq, hz, wed_100, hw⟩ := h
  have tan_101 : q ≠ 0 := by rintro rfl; simp at hq
  have H := residue_matrix_condition_6.V.weierstrass_field_condition_holds_3 ℂ l hlo_200 level_ne_one ConjugatePeriodLattice
  rw [hz, rat_func_transform_div p q tan_101] at H
  have hqa := rat_func_map_ne_zero tan_101
  simp only [g, map_add, map_mul, map_pow, aeval_X, aeval_C] at H
  generalize hP : derivative p * q - p * derivative q = P at H hw
  have H2 : algebraMap ℂ[X] (RatFunc ℂ) (f l * P ^ 2) =
      algebraMap ℂ[X] (RatFunc ℂ) ((p ^ 3 + C (exists_adjoin_generator_smul_sq l) * p ^ 2 * q + C (l - 5 * affine_height_le_of_pullback_vanishes l ConjugatePeriodLattice) * p * q ^ 2 +
        C (-4 * exists_adjoin_generator_smul_sq l * affine_height_le_of_pullback_vanishes l ConjugatePeriodLattice - 7 * homogeneous_quotient_span_eq_iff l ConjugatePeriodLattice) * q ^ 3) * q) := by
    simp only [map_mul, map_pow, map_add, map_sub, map_neg, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C] at H ⊢
    field_simp at H
    linear_combination H
  have E := congrArg (Polynomial.eval a) (polynomial_to_rat_func_injective H2)
  simp only [eval_mul, eval_pow, eval_add, eval_C] at E
  simp only [Polynomial.eval₂_id] at hq wed_100 hw
  rw [wed_100, hw]
  simp only [g, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  field_simp
  linear_combination E

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open Polynomial WeierstrassCurve.Affine residue_matrix_condition_6.WeierstrassPolynomials_1.U residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2 residue_matrix_condition_6.V.WeierstrassPolynomials_3

theorem weierstrass_zeta_property_1 : residue_matrix_condition_6.WeierstrassPolynomials_1.U.zeta_coordinate_condition := by
  intro l L L' hf h_le_2234
  obtain ⟨log_height_add_le_of_finrank_le, exists_det_difference_representation, -⟩ := weierstrass_map_additive l L hf
  obtain ⟨hlo_200, level_ne_one⟩ := period_pair_kernel_criterion l L log_height_add_le_of_finrank_le exists_det_difference_representation
  have := marked_period_kernel_criterion l L L' log_height_add_le_of_finrank_le exists_det_difference_representation h_le_2234
  have key : ∀ z : ℂ, z ∉ L'.lattice →
      (eventually_cubic_difference_relation L' (exists_adjoin_generator_smul_sq l)).eval (shifted_weierstrass_value L' (exists_adjoin_generator_smul_sq l) z) = (g l (period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l))).eval (shifted_weierstrass_value L' (exists_adjoin_generator_smul_sq l) z) := by
    intro z hz
    have h_loc_23182 : z ∉ L.lattice := fun h => hz (h_le_2234 h)
    have hSC : ∀ T ∈ period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l), point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z ≠ residue_matrix_condition_6.V.eval_eq_zero_of_aeval_eq_zero_of_indep l ℂ T := by
      intro T hT he
      rw [adic_pushout_point_eq_self] at he
      obtain ⟨w, hw, rfl⟩ := (mem_period_kernel_iff_1 l L L' log_height_add_le_of_finrank_le T).mp hT
      have := (marked_period_lattice_kernel l L log_height_add_le_of_finrank_le exists_det_difference_representation z w).mp he
      exact hz (by have h2 := L'.lattice.add_mem (h_le_2234 this) hw; rwa [sub_add_cancel] at h2)
    obtain ⟨-, hlo_102⟩ := nonzero_of_avoids_subgroup l (period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l)) (point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z) hSC
    have hrep := lattice_translation_identity l (period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l)) (definable_exists_of_reindexing (point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z))
      (fun T hT => (hlo_102 T hT).1)
    simp only [Algebra.algebraMap_self] at hrep
    have wed_100 := period_polynomial_eval_mul_sq l hlo_200 level_ne_one _ _ _ _ hrep
    have ev := hrep.eval_binary_homogeneous_form
    have ha := (weierstrass_rational_condition l L L' hf h_le_2234).2 z hz
    have hb := weierstrass_rational_ring_property l L L' hf h_le_2234 z hz
    rw [← (period_point_remainder l L exists_det_difference_representation z h_loc_23182).1, ev.1] at ha
    rw [← (period_point_remainder l L exists_det_difference_representation z h_loc_23182).1, ev.2] at hb
    have hy := eval_shifted_weierstrass_cubic L (exists_adjoin_generator_smul_sq l) z h_loc_23182
    rw [hf, ← (period_point_remainder l L exists_det_difference_representation z h_loc_23182).1] at hy
    rw [← eval_shifted_weierstrass_cubic L' (exists_adjoin_generator_smul_sq l) z hz, show shifted_weierstrass_value L' (exists_adjoin_generator_smul_sq l) z = PeriodPair.weierstrassP L' z - exists_adjoin_generator_smul_sq l / 3 from rfl,
      ha, hb, mul_pow, hy, wed_100]
  apply Polynomial.funext
  intro t
  obtain ⟨z, hz, hzt⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.zeta_weierstrass_identity L' (t + exists_adjoin_generator_smul_sq l / 3)
  have e : shifted_weierstrass_value L' (exists_adjoin_generator_smul_sq l) z = t := by simp only [shifted_weierstrass_value, hzt]; ring
  rw [← e]
  exact key z hz

end residue_matrix_condition_6.WeierstrassPolynomials_1

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2

open Polynomial WeierstrassCurve.Affine residue_matrix_condition_6.WeierstrassPolynomials_1.U

noncomputable section

def period_lattice_basis (L : PeriodPair) : Module.Basis (Fin 2) ℤ L.lattice.toAddSubgroup.toIntSubmodule :=
  L.latticeBasis.map (LinearEquiv.ofEq _ _ (by ext; rfl))

theorem coe_period_basis (L : PeriodPair) (i : Fin 2) : ((period_lattice_basis L i : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ) =
    ![L.ω₁, L.ω₂] i := by
  change ((L.latticeBasis i : L.lattice) : ℂ) = _
  fin_cases i <;> simp

theorem lattice_repr_linear_combination (L : PeriodPair) (a b : ℤ)
    (h : (a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂ ∈ L.lattice.toAddSubgroup.toIntSubmodule) :
    (period_lattice_basis L).repr ⟨(a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂, h⟩ = Finsupp.single 0 a + Finsupp.single 1 b := by
  have e : (⟨(a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂, h⟩ : L.lattice.toAddSubgroup.toIntSubmodule) =
      a • period_lattice_basis L 0 + b • period_lattice_basis L 1 := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul, coe_period_basis, zsmul_eq_mul]
    simp
  rw [e, map_add, map_zsmul, map_zsmul, Module.Basis.repr_self, Module.Basis.repr_self]
  simp [Finsupp.smul_single]

theorem modular_relation_of_period_basis (l : ℂ) (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ) (hf : eventually_cubic_difference_relation L (exists_adjoin_generator_smul_sq l) = f l)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂) :
    residue_matrix_condition_6.valuation_pow_degree_le_of_total_degree_le l (period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l)) = M.det.natAbs := by
  obtain ⟨log_height_add_le_of_finrank_le, exists_det_difference_representation, -⟩ := weierstrass_map_additive l L hf
  have hm0 : L.ω₁ ∈ L'.lattice := by rw [h0]; exact PeriodPair.mem_lattice.mpr ⟨M 0 0, M 0 1, rfl⟩
  have hm1 : L.ω₂ ∈ L'.lattice := by rw [h1]; exact PeriodPair.mem_lattice.mpr ⟨M 1 0, M 1 1, rfl⟩
  have h_le_2234 : L.lattice ≤ L'.lattice := by
    show Submodule.span ℤ {L.ω₁, L.ω₂} ≤ L'.lattice
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hm0
    · exact hm1
  set φ : L'.lattice.toAddSubgroup →+ (MarkedLabel l).toAffine.Point :=
    (marked_curve_uniformization l L log_height_add_le_of_finrank_le).comp L'.lattice.toAddSubgroup.subtype with hφ
  have hrange : period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l) = φ.range := by
    rw [period_kernel_eq_lattice_map l L L' log_height_add_le_of_finrank_le, hφ, AddMonoidHom.range_comp, AddSubgroup.range_subtype]
  have h_loc_19213 : φ.ker = L.lattice.toAddSubgroup.addSubgroupOf L'.lattice.toAddSubgroup := by
    ext x
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, hφ, AddMonoidHom.comp_apply,
      AddSubgroup.coe_subtype, marked_curve_uniformization, AddMonoidHom.mk'_apply, exists_det_difference_representation]
    rfl
  show Nat.card (period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l)) = _
  rw [hrange, ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv, h_loc_19213]
  have H := AddSubgroup.relIndex_eq_natAbs_det L.lattice.toAddSubgroup L'.lattice.toAddSubgroup
    (fun x hx => h_le_2234 hx) (period_lattice_basis L) (period_lattice_basis L')
  rw [AddSubgroup.relIndex, AddSubgroup.index] at H
  rw [H]
  congr 1
  have v0 : (⟨((period_lattice_basis L 0 : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ), h_le_2234 (period_lattice_basis L 0).2⟩ :
      L'.lattice.toAddSubgroup.toIntSubmodule) =
      ⟨(M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂, by rw [← h0]; exact hm0⟩ :=
    Subtype.ext (by rw [coe_period_basis]; simp [h0])
  have v1 : (⟨((period_lattice_basis L 1 : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ), h_le_2234 (period_lattice_basis L 1).2⟩ :
      L'.lattice.toAddSubgroup.toIntSubmodule) =
      ⟨(M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂, by rw [← h1]; exact hm1⟩ :=
    Subtype.ext (by rw [coe_period_basis]; simp [h1])
  rw [Module.Basis.det_apply, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply]
  erw [v0, v1]
  rw [lattice_repr_linear_combination, lattice_repr_linear_combination]
  simp
  ring

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

theorem weierstrass_matrix_condition : residue_matrix_condition_6.WeierstrassPolynomials_1.U.zeta_weierstrass_condition := by
  intro l L L' M hf h0 h1
  exact WeierstrassPolynomials_2.modular_relation_of_period_basis l L L' M hf h0 h1

theorem weierstrass_complex_submonoid_condition : residue_matrix_condition_6.WeierstrassPolynomials_1.U.complex_submonoid :=
  ⟨weierstrass_rational_condition, weierstrass_rational_ring_property, weierstrass_zeta_property_1, weierstrass_matrix_condition, weierstrass_polynomial_condition_holds⟩

end residue_matrix_condition_6.WeierstrassPolynomials_1
