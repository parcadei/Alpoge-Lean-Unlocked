import Mathlib
import P.FgAdjoinAndIsTranscendenceBasis_M63070
import P.MatrixBoundsOfEntrywiseApprox_M00141

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PolynomialMatrix_4.AnalyticDegreeBounds
open Finset LinearApproximation LinearApproximation.A Real
open scoped ContDiff

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : List (Mie_100 ι)} {α D : ℕ}

theorem linear_functional_bound_of_thresholds {κ : Type} (hL : ProjectiveKobayashiChain α L) {F : κ → Mie_100 ι} (hF : ∀ a, WeightedIrreducibilityBounds (F a) ∧ ∀ j, deriv_eval_eq_sum_linear_coeff_mul_deriv j (F a) ∈ W (F a :: L) ^ α)
    (l : List κ) : ProjectiveKobayashiChain α (l.map F ++ L) := by
  induction l with
  | nil => exact hL
  | cons a l ih => exact ⟨ih, (hF a).1, fun j => fg_adjoin_and_is_transcendence_basis (List.cons_subset_cons _ (List.subset_append_right ..)) ((hF a).2 j)⟩

omit [DecidableEq ι] in
theorem fderiv_scalar_comp_apply {u : Mie_100 ι} {h : ℝ → ℝ} {q : ℝ} {x : ι → ℝ} (hu : DifferentiableAt ℝ u x) (hh : HasDerivAt h q (u x))
    (ξ : ι → ℝ) : fderiv ℝ (fun y => h (u y)) x ξ = q * fderiv ℝ u x ξ :=
  DFunLike.congr_fun (hh.comp_hasFDerivAt x hu.hasFDerivAt).fderiv ξ

omit [DecidableEq ι] in
theorem cont_diff_of_mem_word_power (h : ∀ f ∈ L, ContDiff ℝ ω f) {f : Mie_100 ι} (hf : f ∈ W L ^ D) : ContDiff ℝ ω f := by
  induction hf using Submodule.pow_induction_on_left' with
  | algebraMap c => exact contDiff_const
  | add x y i _ _ a b => exact a.add b
  | mem_mul m hm i x hx a =>
    refine ContDiff.mul ?_ a
    induction hm using Submodule.span_induction with
    | mem g hg =>
      obtain (rfl | ⟨i, rfl⟩) | hg := hg
      exacts [contDiff_const, contDiff_apply .., h g hg]
    | zero => exact contDiff_const
    | add x y _ _ a b => exact a.add b
    | smul c x _ a => exact a.const_smul c

theorem analytic_composition_derivative_condition {κ : Type} (hL : ProjectiveKobayashiChain α L ∧ ∀ f ∈ L, ContDiff ℝ ω f) {u q : κ → Mie_100 ι} {h : ℝ → ℝ} (hu : ∀ a, u a ∈ W L ^ D)
    (hh : ∀ a x, HasDerivAt h (q a x) (u a x) ∧ ContDiffAt ℝ ω h (u a x)) (hq : ∀ a, q a ∈ W ((fun x => h (u a x)) :: L) ^ 2)
    (l : List κ) : ProjectiveKobayashiChain (2 + (D + α)) ((l.map fun a x => h (u a x)) ++ L) ∧
      ∀ f ∈ (l.map fun a x => h (u a x)) ++ L, ContDiff ℝ ω f := by
  have c := (number_field_valuation_condition_holds_10.1 ι L α 0).2.2.2.2.2.2.1 hL.1
  have ana_103 : ∀ a, ContDiff ℝ ω fun x => h (u a x) := fun a =>
    contDiff_iff_contDiffAt.2 fun x => (hh a x).2.comp x (cont_diff_of_mem_word_power hL.2 (hu a)).contDiffAt
  refine ⟨linear_functional_bound_of_thresholds (c.2.1 _ (by omega)) (fun a => ⟨fun k => (ana_103 a).of_le le_top, fun j => ?_⟩) l, fun f hf => ?_⟩
  · have n := exists_injective_aeval_in_adjoin c.1 (hu a)
    exact Set.mem_of_eq_of_mem (funext fun x => fderiv_scalar_comp_apply (WeightedIrreducibilityBounds.d n.1 x) (hh a x).1 _)
      (mul_mem_of_add_weights (hq a) (fg_adjoin_and_is_transcendence_basis (List.subset_cons_self ..) (n.2 j)))
  · rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf
      exact ana_103 a
    · exact hL.2 f hf

omit [Fintype ι] [DecidableEq ι] in
theorem tez_100 {f : Mie_100 ι} (h : f ∈ L) : f ∈ W L ^ 1 := (pow_one (W L)).ge (image_mem_local_ring h)
omit [Fintype ι] [DecidableEq ι] in
theorem mem_mapped_list_append {κ : Type} [Fintype κ] (F : κ → Mie_100 ι) (a : κ) : F a ∈ univ.toList.map F ++ L :=
  List.mem_append_left _ (List.mem_map_of_mem (mem_toList.2 (mem_univ a)))
omit [Fintype ι] [DecidableEq ι] in
theorem neg_square_mem_cons_span_square {f : Mie_100 ι} : -(f * f) ∈ W (f :: L) ^ 2 :=
  neg_mem (mul_mem_of_add_weights (D := 1) (D' := 1) (tez_100 List.mem_cons_self) (tez_100 List.mem_cons_self))
end

theorem inverse_derivative_and_smoothness {s : ℝ} (h : s ≠ 0) : HasDerivAt (fun s : ℝ => s⁻¹) (-(s⁻¹ * s⁻¹)) s ∧ ContDiffAt ℝ ω (fun s : ℝ => s⁻¹) s :=
  ⟨(hasDerivAt_inv h).congr_deriv (by rw [sq, mul_inv]), contDiffAt_inv ℝ h⟩

def exists_rational_intertwiner_of_weight_vanishing (s : ℝ) : ℝ := 2 / π * arctan s

theorem abs_intertwiner_lt_one (s : ℝ) : |exists_rational_intertwiner_of_weight_vanishing s| < 1 := by
  rw [exists_rational_intertwiner_of_weight_vanishing, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_one pi_pos]
  linarith [abs_lt.2 ⟨neg_pi_div_two_lt_arctan s, arctan_lt_pi_div_two s⟩]

theorem normalized_arctan_scaled_tan {u : ℝ} (h : |u| < 1) : exists_rational_intertwiner_of_weight_vanishing (tan (π / 2 * u)) = u := by
  rw [abs_lt] at h
  rw [exists_rational_intertwiner_of_weight_vanishing, arctan_tan (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
  field_simp

theorem parameter_injective {s t : ℝ} (h : exists_rational_intertwiner_of_weight_vanishing s = exists_rational_intertwiner_of_weight_vanishing t) : s = t := arctan_injective (mul_left_cancel₀ (by positivity) h)

abbrev IndicatorDecomposition (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}
abbrev BoundedCoefficientFamily (g : ℕ) := IndicatorDecomposition g ⊕ IndicatorDecomposition g
variable {g : ℕ}

def indexed_univariate_polynomial (p : IndicatorDecomposition g) : Mie_100 (BoundedCoefficientFamily g) := fun t => exists_rational_intertwiner_of_weight_vanishing (t (.inl p))
def exists_fixed_tripotent_of_idempotent (i j : Fin g) : Mie_100 (BoundedCoefficientFamily g) :=
  if h : i < j then fun t => exists_rational_intertwiner_of_weight_vanishing (t (.inr ⟨(i, j), h.le⟩)) else fun _ => if i = j then 1 else 0
def commute_or_bounded_common_multiple (l : ℕ) : Mie_100 (BoundedCoefficientFamily g) :=
  if h : l < g then fun t => 2 + 2 * exists_rational_intertwiner_of_weight_vanishing (t (.inr ⟨(⟨l, h⟩, ⟨l, h⟩), le_rfl⟩)) else fun _ => 1
def eval_product_coeff_relation (k : ℕ) : Mie_100 (BoundedCoefficientFamily g) := ∏ l ∈ range k, commute_or_bounded_common_multiple l
def exists_continuous_polynomial_divided_difference (k : Fin g) : Mie_100 (BoundedCoefficientFamily g) := fun t => (eval_product_coeff_relation (k + 1) t)⁻¹
def derivation_expansion_with_integral_remainder (i j : Fin g) : Mie_100 (BoundedCoefficientFamily g) := fun t => matrix_mul_vec_eq_twice_component (fun a b => exists_fixed_tripotent_of_idempotent a b t) (fun k => exists_continuous_polynomial_divided_difference k t) i j
def coefficientNorm_1 (g : ℕ) : List (Mie_100 (BoundedCoefficientFamily g)) := (univ.toList.map fun l t => (1 + t l * t l)⁻¹) ++ []
def nondegenerate_matrix_conditions (g : ℕ) : List (Mie_100 (BoundedCoefficientFamily g)) := (univ.toList.map fun l t => arctan (t l)) ++ coefficientNorm_1 g
def period_coordinate_list (g : ℕ) : List (Mie_100 (BoundedCoefficientFamily g)) := univ.toList.map exists_continuous_polynomial_divided_difference ++ nondegenerate_matrix_conditions g
def exponential_coordinate_list (g : ℕ) : List (Mie_100 (BoundedCoefficientFamily g)) := (univ.toList.map fun (p : IndicatorDecomposition g) t => exp (-(2 * π) * derivation_expansion_with_integral_remainder p.1.1 p.1.2 t)) ++ period_coordinate_list g

theorem coefficient_product_succ (k : ℕ) (t : BoundedCoefficientFamily g → ℝ) : eval_product_coeff_relation (k + 1) t = eval_product_coeff_relation k t * commute_or_bounded_common_multiple k t := congrFun (prod_range_succ _ k) t

theorem auxiliary_factor_pos_le_four (l : ℕ) (t : BoundedCoefficientFamily g → ℝ) : 0 < commute_or_bounded_common_multiple l t ∧ commute_or_bounded_common_multiple l t ≤ 4 := by
  unfold commute_or_bounded_common_multiple
  split_ifs with h
  · have := abs_lt.1 (abs_intertwiner_lt_one (t (.inr ⟨(⟨l, h⟩, ⟨l, h⟩), le_rfl⟩)))
    constructor <;> linarith [this.1, this.2]
  · norm_num

theorem eval_product_coeff_pos (k : ℕ) (t : BoundedCoefficientFamily g → ℝ) : 0 < eval_product_coeff_relation k t := by
  induction k with
  | zero => exact one_pos
  | succ k ih => rw [coefficient_product_succ]; exact mul_pos ih (auxiliary_factor_pos_le_four k t).1

theorem product_eval_le_pow_mul {k n : ℕ} (h : k ≤ n) (hn : n ≤ g) (t : BoundedCoefficientFamily g → ℝ) : eval_product_coeff_relation n t ≤ 4 ^ g * eval_product_coeff_relation k t := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (eval_product_coeff_pos k t).le)
  clear hn
  induction h with
  | refl => exact le_mul_of_one_le_left (eval_product_coeff_pos k t).le (one_le_pow₀ (by norm_num))
  | step _ ih =>
    rw [coefficient_product_succ, pow_succ, mul_right_comm]
    exact mul_le_mul ih (auxiliary_factor_pos_le_four _ t).2 (auxiliary_factor_pos_le_four _ t).1.le (mul_pos (by positivity) (eval_product_coeff_pos k t)).le

theorem exists_uniform_section_bound (t : BoundedCoefficientFamily g → ℝ) : ReducedDiagonalBounds (4 ^ g) fun k => exists_continuous_polynomial_divided_difference k t :=
  ⟨fun _ => inv_pos.2 (eval_product_coeff_pos _ t), fun i => (le_mul_inv_iff₀ (eval_product_coeff_pos _ t)).2
    ((one_mul _).trans_le ((product_eval_le_pow_mul (Nat.zero_le _) i.2 t).trans_eq (mul_one _))), fun _ i h =>
      (le_mul_inv_iff₀ (eval_product_coeff_pos _ t)).2 ((inv_mul_le_iff₀ (eval_product_coeff_pos _ t)).2
        ((product_eval_le_pow_mul (Nat.succ_le_succ h) i.2 t).trans_eq (mul_comm _ _)))⟩

theorem valuation_transform_zero {i j : Fin g} (h : j < i) : exists_fixed_tripotent_of_idempotent i j = fun _ => 0 := by rw [exists_fixed_tripotent_of_idempotent, dif_neg h.not_gt, if_neg h.ne']

theorem exists_universal_support_polynomial (t : BoundedCoefficientFamily g → ℝ) : EquivariantThetaMap fun a b => exists_fixed_tripotent_of_idempotent a b t :=
  ⟨fun i => by simp [exists_fixed_tripotent_of_idempotent], fun _ _ h => by simp only [valuation_transform_zero h], fun i j => by
    unfold exists_fixed_tripotent_of_idempotent
    split_ifs
    exacts [(abs_intertwiner_lt_one _).le, by simp, by simp]⟩

theorem automorphic_term_mem_directional_data (l : BoundedCoefficientFamily g) : (fun t => exists_rational_intertwiner_of_weight_vanishing (t l)) ∈ W (nondegenerate_matrix_conditions g) ^ 1 :=
  Submodule.smul_mem _ (2 / π) (tez_100 (mem_mapped_list_append (fun l (t : BoundedCoefficientFamily g → ℝ) => arctan (t l)) l))

theorem coordinate_mem_first_power (i j : Fin g) : exists_fixed_tripotent_of_idempotent i j ∈ W (nondegenerate_matrix_conditions g) ^ 1 := by
  unfold exists_fixed_tripotent_of_idempotent
  by_cases h : i < j
  · rw [dif_pos h]; exact automorphic_term_mem_directional_data _
  · rw [dif_neg h]; exact derivation_variable_mem_supported _

theorem rational_phase_mem_field (k : ℕ) : eval_product_coeff_relation k ∈ W (nondegenerate_matrix_conditions g) ^ k := by
  induction k with
  | zero => exact derivation_variable_mem_supported 1
  | succ k ih =>
    rw [eval_product_coeff_relation, prod_range_succ]
    refine mul_mem_of_add_weights ih ?_
    unfold commute_or_bounded_common_multiple
    split_ifs
    exacts [add_mem (derivation_variable_mem_supported 2) (Submodule.smul_mem _ (2 : ℝ) (automorphic_term_mem_directional_data _)), derivation_variable_mem_supported 1]

theorem spectral_entry_expansion (i j : Fin g) : derivation_expansion_with_integral_remainder i j = ∑ k, exists_continuous_polynomial_divided_difference k * exists_fixed_tripotent_of_idempotent k i * exists_fixed_tripotent_of_idempotent k j := funext fun t => by simp [derivation_expansion_with_integral_remainder, matrix_mul_vec_eq_twice_component]

theorem integral_remainder_mem (i j : Fin g) : derivation_expansion_with_integral_remainder i j ∈ W (period_coordinate_list g) ^ 3 := by
  have h : ∀ a b, exists_fixed_tripotent_of_idempotent a b ∈ W (period_coordinate_list g) ^ 1 := fun a b => fg_adjoin_and_is_transcendence_basis (List.subset_append_right _ (nondegenerate_matrix_conditions g)) (coordinate_mem_first_power a b)
  have h' : ∀ k, exists_continuous_polynomial_divided_difference k ∈ W (period_coordinate_list g) ^ 1 := fun k => tez_100 (mem_mapped_list_append exists_continuous_polynomial_divided_difference k)
  rw [spectral_entry_expansion]
  exact sum_mem fun k _ => A.mul_mem_of_add_weights (A.mul_mem_of_add_weights (h' k) (h k i)) (h k j)

theorem exists_analytic_coordinate_list (g : ℕ) : ProjectiveKobayashiChain (g + 14) (exponential_coordinate_list g) ∧ ∀ f ∈ exponential_coordinate_list g, ContDiff ℝ ω f := by
  have co : ∀ (L : List (Mie_100 (BoundedCoefficientFamily g))) l, (fun t => t l) ∈ W L ^ 1 := fun L l => (pow_one (W L)).ge (rat_linear_map_mem_lie_subalgebra l)
  have c1 := analytic_composition_derivative_condition (L := []) (α := 0) (D := 2) (u := fun l (t : BoundedCoefficientFamily g → ℝ) => 1 + t l * t l) (h := fun s => s⁻¹)
    ⟨trivial, by simp⟩ (fun l => add_mem (derivation_variable_mem_supported 1) (A.mul_mem_of_add_weights (co _ l) (co _ l)))
    (fun l t => inverse_derivative_and_smoothness (by nlinarith [mul_self_nonneg (t l)])) (fun _ => neg_square_mem_cons_span_square) univ.toList
  have c2 := analytic_composition_derivative_condition (L := coefficientNorm_1 g) (q := fun l t => (1 + t l * t l)⁻¹) (h := arctan) c1 (co _)
    (fun l t => ⟨sq (t l) ▸ hasDerivAt_arctan' _, contDiff_arctan.contDiffAt⟩)
    (fun l => up one_le_two (tez_100 (List.mem_cons_of_mem _ (mem_mapped_list_append (fun l (t : BoundedCoefficientFamily g → ℝ) => (1 + t l * t l)⁻¹) l))))
    univ.toList
  have curve_point_vanishing_of_fiber_hypotheses := analytic_composition_derivative_condition (L := nondegenerate_matrix_conditions g) (D := g) (u := fun k : Fin g => eval_product_coeff_relation (k + 1)) (h := fun s => s⁻¹) c2
    (fun k => up k.2 (rational_phase_mem_field _)) (fun _ t => inverse_derivative_and_smoothness (eval_product_coeff_pos _ t).ne') (fun _ => neg_square_mem_cons_span_square) univ.toList
  have integer_ring_criterion_of_saturation := analytic_composition_derivative_condition (L := period_coordinate_list g) (u := fun (p : IndicatorDecomposition g) t => -(2 * π) * derivation_expansion_with_integral_remainder p.1.1 p.1.2 t) (h := exp) curve_point_vanishing_of_fiber_hypotheses
    (fun p => Submodule.smul_mem _ (-(2 * π)) (integral_remainder_mem _ _)) (fun _ _ => ⟨hasDerivAt_exp _, contDiff_exp.contDiffAt⟩)
    (fun _ => up one_le_two (tez_100 List.mem_cons_self)) univ.toList
  exact ⟨((number_field_valuation_condition_holds_10.1 _ _ _ 0).2.2.2.2.2.2.1 integer_ring_criterion_of_saturation.1).2.1 _ (by omega), integer_ring_criterion_of_saturation.2⟩

theorem card_indicator_decomposition_le (g : ℕ) : Fintype.card (IndicatorDecomposition g) ≤ g * g := (Fintype.card_subtype_le _).trans_eq (by simp)

theorem length_exponential_coordinates_le (g : ℕ) : (exponential_coordinate_list g).length ≤ 5 * (g * g) + g := by
  have := card_indicator_decomposition_le g
  simp only [exponential_coordinate_list, period_coordinate_list, nondegenerate_matrix_conditions, coefficientNorm_1, List.length_append, List.length_map, length_toList, card_univ, Fintype.card_sum,
    Fintype.card_fin, List.length_nil]
  omega

theorem weight_pow_le {D : ℕ} : W (nondegenerate_matrix_conditions g) ^ D ≤ W (exponential_coordinate_list g) ^ D :=
  fg_adjoin_and_is_transcendence_basis fun _ h => List.mem_append_right _ (List.mem_append_right _ h)

theorem derivation_index_injective_1 {t t' : BoundedCoefficientFamily g → ℝ} (hx : ∀ p, indexed_univariate_polynomial p t = indexed_univariate_polynomial p t') (hy : ∀ i j, i ≤ j → derivation_expansion_with_integral_remainder i j t = derivation_expansion_with_integral_remainder i j t') : t = t' := by
  have h1 := fun i j hij => (theta_entry_eq_scaled (exists_universal_support_polynomial t) (exists_uniform_section_bound t).pos (fun _ _ _ => rfl) i j hij).symm.trans
    (theta_entry_eq_scaled (exists_universal_support_polynomial t') (exists_uniform_section_bound t').pos hy i j hij)
  have h2 : ∀ i, exists_continuous_polynomial_divided_difference i t = exists_continuous_polynomial_divided_difference i t' := fun i => by simpa only [(exists_universal_support_polynomial t).one, (exists_universal_support_polynomial t').one, mul_one] using h1 i i le_rfl
  have h3 : ∀ k ≤ g, eval_product_coeff_relation k t = eval_product_coeff_relation k t' := fun k hk => by
    cases k with
    | zero => rfl
    | succ k => exact inv_injective (h2 ⟨k, hk⟩)
  funext l
  rcases l with p | ⟨⟨i, j⟩, hij⟩
  · exact parameter_injective (hx p)
  rcases hij.eq_or_lt with e | l
  · obtain rfl : i = j := e
    have h4 := h3 (i + 1) i.2
    rw [coefficient_product_succ, coefficient_product_succ, h3 i i.2.le, mul_right_inj' (eval_product_coeff_pos _ _).ne', commute_or_bounded_common_multiple, dif_pos i.2] at h4
    exact parameter_injective (by linarith)
  · have h4 := h1 i j hij
    rw [h2, mul_right_inj' ((exists_uniform_section_bound t').pos i).ne', exists_fixed_tripotent_of_idempotent, dif_pos (show i < j from l)] at h4
    exact parameter_injective h4

theorem reduced_matrix_estimate {ν Y : Fin g → Fin g → ℝ} {d : Fin g → ℝ} {η : ℝ} (X : IndicatorDecomposition g → ℝ) (hX : ∀ p, |X p| < 1)
    (n1 : ∀ i, ν i i = 1) (power_growth_estimate_of_le_pow : ∀ i j, i < j → |ν i j| ≤ 1 / 2) (d0 : ∀ i, 0 < d i)
    (d1 : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) (d2 : ∀ i : Fin g, (i : ℕ) = 0 → 1 / 2 ≤ d i)
    (hη : ∀ i, 8 * η ≤ d i) (h : ∀ i j, i ≤ j → |algebraic_dependence_over_tower Y i j - d i * ν i j| ≤ η) :
    ∃ t, (∀ p, indexed_univariate_polynomial p t = X p) ∧ (∀ i, exists_continuous_polynomial_divided_difference i t = algebraic_dependence_over_tower Y i i) ∧ ∀ i j, i ≤ j → derivation_expansion_with_integral_remainder i j t = Y i j := by
  have w : ∀ i, d i - η ≤ algebraic_dependence_over_tower Y i i ∧ algebraic_dependence_over_tower Y i i ≤ d i + η := fun i => by
    have := abs_le.1 (h i i le_rfl)
    rw [n1] at this
    constructor <;> linarith [this.1, this.2]
  have wei_121 : ∀ i, 0 < algebraic_dependence_over_tower Y i i := fun i => by linarith [(w i).1, hη i, d0 i]
  let D : ℕ → ℝ := fun k => k.casesOn 1 fun k => if h : k < g then algebraic_dependence_over_tower Y ⟨k, h⟩ ⟨k, h⟩ else 1
  have D1 : ∀ i : Fin g, D (i + 1) = algebraic_dependence_over_tower Y i i := fun i => dif_pos i.2
  have D2 : ∀ i : Fin g, 0 < D i ∧ D i < 4 * algebraic_dependence_over_tower Y i i := by
    rintro ⟨_ | k, hk⟩
    · exact ⟨one_pos, show (1 : ℝ) < _ by linarith [(w ⟨0, hk⟩).1, hη ⟨0, hk⟩, d2 ⟨0, hk⟩ rfl]⟩
    · have hk' := Nat.lt_of_succ_lt hk
      rw [show D (⟨k + 1, hk⟩ : Fin g) = _ from D1 ⟨k, hk'⟩]
      exact ⟨wei_121 _, by linarith [(w ⟨k, hk'⟩).2, (w ⟨k + 1, hk⟩).1, hη ⟨k + 1, hk⟩, d1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl, d0 ⟨k + 1, hk⟩]⟩
  let t : BoundedCoefficientFamily g → ℝ := fun l => tan (π / 2 * l.elim X fun p =>
    if p.1.1 = p.1.2 then D p.1.1 / algebraic_dependence_over_tower Y p.1.1 p.1.1 / 2 - 1 else algebraic_dependence_over_tower Y p.1.1 p.1.2 / algebraic_dependence_over_tower Y p.1.1 p.1.1)
  have r : ∀ i : Fin g, commute_or_bounded_common_multiple i t = D i / algebraic_dependence_over_tower Y i i := fun i => by
    have a := div_pos (D2 i).1 (wei_121 i)
    have b := (div_lt_iff₀ (wei_121 i)).2 (D2 i).2
    rw [commute_or_bounded_common_multiple, dif_pos i.2]
    simp only [t, Sum.elim_inr, if_true, Fin.eta]
    rw [normalized_arctan_scaled_tan (abs_lt.2 ⟨by linarith, by linarith⟩)]
    ring
  have e : ∀ k ≤ g, eval_product_coeff_relation k t = (D k)⁻¹ := fun k hk => by
    induction k with
    | zero => exact inv_one.symm
    | succ k ih =>
      rw [coefficient_product_succ, ih (Nat.le_of_succ_le hk), r ⟨k, hk⟩, D1 ⟨k, hk⟩, div_eq_mul_inv, inv_mul_cancel_left₀ (D2 ⟨k, hk⟩).1.ne']
  have e1 : ∀ i, exists_continuous_polynomial_divided_difference i t = algebraic_dependence_over_tower Y i i := fun i => by rw [exists_continuous_polynomial_divided_difference, e _ i.2, inv_inv, D1]
  have e2 : ∀ i j, i ≤ j → exists_fixed_tripotent_of_idempotent i j t = algebraic_dependence_over_tower Y i j / algebraic_dependence_over_tower Y i i := fun i j hij => by
    rcases hij.eq_or_lt with rfl | l
    · rw [div_self (wei_121 i).ne']; exact (exists_universal_support_polynomial t).one i
    · rw [exists_fixed_tripotent_of_idempotent, dif_pos l]
      simp only [t, Sum.elim_inr, if_neg l.ne]
      refine normalized_arctan_scaled_tan ?_
      have a := abs_sub_abs_le_abs_sub (algebraic_dependence_over_tower Y i j) (d i * ν i j)
      rw [abs_mul, abs_of_pos (d0 i)] at a
      rw [abs_div, abs_of_pos (wei_121 i), div_lt_one (wei_121 i)]
      linarith [h i j hij, (w i).1, hη i, d0 i, mul_le_mul_of_nonneg_left (power_growth_estimate_of_le_pow i j l) (d0 i).le]
  refine ⟨t, fun p => normalized_arctan_scaled_tan (hX p), e1, fun i j hij => ?_⟩
  rw [derivation_expansion_with_integral_remainder, triangular_matrix_entry (exists_universal_support_polynomial t), e1, e2 i j hij, mul_div_cancel₀ _ (wei_121 i).ne', schur_entry_recursion, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]
  refine sum_congr rfl fun k hk => ?_
  have hk := (mem_Iio.1 hk).le
  rw [e1, e2 k i hk, e2 k j (hk.trans hij), mul_div_cancel₀ _ (wei_121 k).ne', mul_div_assoc]

theorem fderiv_comparison_bound {t ξ : BoundedCoefficientFamily g → ℝ} {Λ : ℝ} (h1 : ∀ i j, |fderiv ℝ (exists_fixed_tripotent_of_idempotent i j) t ξ| ≤ Λ)
    (h2 : ∀ k : Fin g, |fderiv ℝ (eval_product_coeff_relation (k + 1)) t ξ| ≤ Λ) (i j : Fin g) :
    |fderiv ℝ (derivation_expansion_with_integral_remainder i j) t ξ| ≤ g * (3 * ((4 ^ g * exists_continuous_polynomial_divided_difference i t) ^ 2 * Λ)) := by
  have transfer_definable_iff_from_distinguished_model : ∀ {f : Mie_100 (BoundedCoefficientFamily g)} {D}, f ∈ W (exponential_coordinate_list g) ^ D → DifferentiableAt ℝ f t := fun h =>
    ((cont_diff_of_mem_word_power (exists_analytic_coordinate_list g).2 h).differentiable (by simp)) t
  have a := fun a b => transfer_definable_iff_from_distinguished_model (weight_pow_le (coordinate_mem_first_power a b))
  have b := fun k => transfer_definable_iff_from_distinguished_model (tez_100 (List.mem_append_right _ (mem_mapped_list_append exists_continuous_polynomial_divided_difference k)))
  have h_loc_11639 := (abs_nonneg _).trans (h1 i j)
  rw [spectral_entry_expansion, fderiv_sum fun k _ => ((b k).mul (a k i)).mul (a k j), ContinuousLinearMap.sum_apply]
  refine abs_sum_le_dim_mul _ (by positivity) fun k _ => ?_
  rcases le_or_gt k i with l | l
  · have e := fderiv_scalar_comp_apply (transfer_definable_iff_from_distinguished_model (weight_pow_le (rational_phase_mem_field (k + 1)))) (inverse_derivative_and_smoothness (eval_product_coeff_pos (k + 1) t).ne').1 ξ
    change fderiv ℝ (exists_continuous_polynomial_divided_difference k) t ξ = -(exists_continuous_polynomial_divided_difference k t * exists_continuous_polynomial_divided_difference k t) * _ at e
    rw [fderiv_mul ((b k).mul (a k i)) (a k j), fderiv_mul (b k) (a k i)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.mul_apply, e]
    have g1 := (exists_uniform_section_bound t).le k i l
    have g2 := (exists_uniform_section_bound t).one i
    have symmetric_shear_conjugation := (exists_uniform_section_bound t).pos k
    generalize 4 ^ g * exists_continuous_polynomial_divided_difference i t = A at g1 g2 ⊢
    have m : ∀ c u v, 0 ≤ c → c ≤ A ^ 2 → |u| ≤ 1 → |v| ≤ Λ → |c * u * v| ≤ A ^ 2 * Λ := fun c u v c0 hc hu wed_100 => by
      rw [abs_mul, abs_mul, abs_of_nonneg c0]
      exact mul_le_mul ((mul_le_of_le_one_right c0 hu).trans hc) wed_100 (abs_nonneg _) (sq_nonneg _)
    have m1 := abs_le.1 (m _ _ _ symmetric_shear_conjugation.le (by nlinarith) ((exists_universal_support_polynomial t).le k i) (h1 k j))
    have dot_product_singleton_words := abs_le.1 (m _ _ _ symmetric_shear_conjugation.le (by nlinarith) ((exists_universal_support_polynomial t).le k j) (h1 k i))
    have ad_cube_apply_eq_ad_apply := abs_le.1 (m (exists_continuous_polynomial_divided_difference k t * exists_continuous_polynomial_divided_difference k t) (exists_fixed_tripotent_of_idempotent k i t * exists_fixed_tripotent_of_idempotent k j t) _ (mul_self_nonneg _) (by nlinarith)
      ((abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) ((exists_universal_support_polynomial t).le k i)).trans ((exists_universal_support_polynomial t).le k j))) (h2 k))
    rw [abs_le]
    constructor <;> linarith [m1.1, m1.2, dot_product_singleton_words.1, dot_product_singleton_words.2, ad_cube_apply_eq_ad_apply.1, ad_cube_apply_eq_ad_apply.2]
  · rw [valuation_transform_zero l, show exists_continuous_polynomial_divided_difference k * (fun _ => 0) * exists_fixed_tripotent_of_idempotent k j = fun _ => 0 from funext fun _ => by simp]
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, abs_zero]
    positivity

open Complex in
theorem complex_exponential_factorization (u y : ℝ) : cexp (2 * π * I * (exists_rational_intertwiner_of_weight_vanishing u + y * I)) =
    ((1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ)) * ((1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ)) *
      (Real.exp (-(2 * π) * y) : ℝ) := by
  have h : cexp (2 * Real.arctan u * I) = (1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ) := by
    rw [mul_assoc, two_mul, Complex.exp_add, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan, ← sq u]
    conv_rhs => rw [← Real.sq_sqrt (show 0 ≤ 1 + u ^ 2 by positivity)]
    push_cast; ring
  rw [← h, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, exists_rational_intertwiner_of_weight_vanishing]
  generalize Real.arctan u = a
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  congr 1
  push_cast
  field_simp
  linear_combination (π * y) * I_sq

end PolynomialMatrix_4.AnalyticDegreeBounds
