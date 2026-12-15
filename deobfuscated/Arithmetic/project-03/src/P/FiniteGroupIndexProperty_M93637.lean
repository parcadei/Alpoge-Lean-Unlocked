module
public import P.LocalDivisorSpaces_M06901
import Mathlib.Tactic.Module

public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open w_arith.number_field_valuation_condition_1

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

private theorem cube_smul_derivation {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [Module B M] [Algebra B A] (D : Derivation B A M) (s u v : A) :
    (s ^ 3 * u) • D v = (s * (s * u)) • D (s * v) - (s * u * (s * v)) • D s := by
  rw [D.leibniz]
  module

private def coordinate_condition (y : ι → K) (c : ι) (s : K) : Prop :=
  s ∈ exists_chart_for_parameter_fiber B y c ∧ s ≠ 0 ∧ s⁻¹ ∈ witt_transform_of_linear_independent B y

private theorem coordinate_condition.mul {y : ι → K} {c : ι} {s t : K} (hs : coordinate_condition (B := B) y c s)
    (ht : coordinate_condition (B := B) y c t) : coordinate_condition (B := B) y c (s * t) :=
  ⟨mul_mem hs.1 ht.1, mul_ne_zero hs.2.1 ht.2.1, mul_inv s t ▸ mul_mem hs.2.2 ht.2.2⟩

private theorem finite_group_index_property (y : ι → K) (c : ι) : coordinate_condition (B := B) y c 1 :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

private theorem exists_witt_multiplier {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι) {t : K}
    (ht : t ∈ witt_transform_of_linear_independent B y) : ∃ s, coordinate_condition (B := B) y c s ∧ s * t ∈ exists_chart_for_parameter_fiber B y c := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    refine ⟨y b / y c, ⟨div_coordinate_mem_chart_1 y b c, div_ne_zero (hy b) (hy c), ?_⟩, ?_⟩
    · rw [inv_div]
      exact div_mem_coordinate_field B y c b
    · rw [mul_comm, div_mul_div_cancel₀ (hy b)]
      exact div_coordinate_mem_chart_1 y a c
  | algebraMap r =>
    exact ⟨1, finite_group_index_property y c, by rw [one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add t t' _ _ ht ht' =>
    obtain ⟨s, hs, hst⟩ := ht
    obtain ⟨s', hs', hst'⟩ := ht'
    refine ⟨s * s', hs.mul hs', ?_⟩
    rw [show s * s' * (t + t') = s' * (s * t) + s * (s' * t') by ring]
    exact add_mem (mul_mem hs'.1 hst) (mul_mem hs.1 hst')
  | mul t t' _ _ ht ht' =>
    obtain ⟨s, hs, hst⟩ := ht
    obtain ⟨s', hs', hst'⟩ := ht'
    refine ⟨s * s', hs.mul hs', ?_⟩
    rw [mul_mul_mul_comm]
    exact mul_mem hst hst'

private theorem exists_common_witt_multiplier {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι)
    (F : Finset K) (hF : ∀ t ∈ F, t ∈ witt_transform_of_linear_independent B y) :
    ∃ s, coordinate_condition (B := B) y c s ∧ ∀ t ∈ F, s * t ∈ exists_chart_for_parameter_fiber B y c := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, finite_group_index_property y c, by simp⟩
  | insert t F _ ih =>
    obtain ⟨s, hs, hst⟩ := exists_witt_multiplier hy c (hF t (Finset.mem_insert_self t F))
    obtain ⟨s', hs', h_loc_22820⟩ := ih fun t' ht' => hF t' (Finset.mem_insert_of_mem ht')
    refine ⟨s * s', hs.mul hs', fun t' ht' => ?_⟩
    rcases Finset.mem_insert.1 ht' with rfl | ht'
    · rw [mul_right_comm]
      exact mul_mem hst hs'.1
    · rw [mul_assoc]
      exact mul_mem hs.1 (h_loc_22820 t' ht')

private theorem derivation_sum_clear_denominators {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [Module B M] [Algebra B A] (D : Derivation B A M) (s : A) {m : ℕ} (u v : Fin m → A) :
    s ^ 3 • ∑ i, u i • D (v i) =
      ∑ i, (s * (s * u i)) • D (s * v i) - (∑ i, s * u i * (s * v i)) • D s := by
  simp_rw [Finset.smul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib, smul_smul,
    cube_smul_derivation]

theorem finite_group_field_condition : nested_polynomial_condition_1 := by
  intro B K ι ν _ _ _ g y P c hy hP m u v h
  classical
  obtain ⟨s, ⟨hsC, hs0, h_loc_23778⟩, hsF⟩ := exists_common_witt_multiplier (B := B) hy c
    (Finset.univ.image (fun i => (u i : K)) ∪ Finset.univ.image fun i => (v i : K)) (by
      intro t ht
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩
      exacts [(u i).2, (v i).2])
  let period_series_value : exists_chart_for_parameter_fiber B y c := ⟨s, hsC⟩
  let r i : exists_chart_for_parameter_fiber B y c := ⟨s * u i, hsF _ (by simp)⟩
  let x i : exists_chart_for_parameter_fiber B y c := ⟨s * v i, hsF _ (by simp)⟩
  have hC := hP (m + 1) (Fin.cons (-∑ i, r i * x i) fun i => period_series_value * r i) (Fin.cons period_series_value x) fun j => by
    have hK := derivation_sum_clear_denominators (P.deriv j) s (fun i => (u i : K)) fun i => (v i : K)
    simp only [smul_eq_mul] at hK
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, r, x, period_series_value, Subalgebra.coe_mul,
      Subalgebra.coe_neg, AddSubmonoidClass.coe_finsetSum]
    linear_combination s ^ 3 * h j - hK
  let _ : Algebra (exists_chart_for_parameter_fiber B y c) (witt_transform_of_linear_independent B y) := (chart_base_change B y c).toAlgebra
  have : IsScalarTower B (exists_chart_for_parameter_fiber B y c) (witt_transform_of_linear_independent B y) := .of_algebraMap_eq fun _ => rfl
  let h_loc_15320 : witt_transform_of_linear_independent B y := ⟨s, chart_coordinate_le_transform B y c hsC⟩
  have hunit : IsUnit h_loc_15320 := isUnit_iff_exists_inv.2 ⟨⟨s⁻¹, h_loc_23778⟩, Subtype.ext (mul_inv_cancel₀ hs0)⟩
  have aeval_smul_of_homogeneous_2 (a : exists_chart_for_parameter_fiber B y c) (ω : Ω[witt_transform_of_linear_independent B y⁄B]) :
      a • ω = algebraMap (exists_chart_for_parameter_fiber B y c) (witt_transform_of_linear_independent B y) a • ω :=
    (algebraMap_smul _ a ω).symm
  have hs : algebraMap (exists_chart_for_parameter_fiber B y c) (witt_transform_of_linear_independent B y) period_series_value = h_loc_15320 := rfl
  have hr i : algebraMap (exists_chart_for_parameter_fiber B y c) (witt_transform_of_linear_independent B y) (r i) = h_loc_15320 * u i := rfl
  have hx i : algebraMap (exists_chart_for_parameter_fiber B y c) (witt_transform_of_linear_independent B y) (x i) = h_loc_15320 * v i := rfl
  have hT := congrArg (KaehlerDifferential.map B B (exists_chart_for_parameter_fiber B y c) (witt_transform_of_linear_independent B y)) hC
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_add, map_sum, map_zero,
    LinearMap.map_smul, KaehlerDifferential.map_D, aeval_smul_of_homogeneous_2, map_neg, map_mul, hs, hr, hx] at hT
  rw [← (hunit.pow 3).smul_eq_zero, derivation_sum_clear_denominators, ← hT, neg_smul]
  abel

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
