import P.SemilinearDegreeTransfer_M10167
import P.MemWeightFiltrationMono_M04477
import P.EvalMonomialMemWeightFiltration_M48956
import P.WeightSingle_M81211

section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace multivariate_elimination_condition

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem mem_weight_filtration_of_bound {m N₀ D : ℕ} {P : Pol_101 K (exponent_vector 2 (m + 1))}
    (hP : P.IsWeightedHomogeneous (relation_term_weight_2 p (exponent_vector 2 (m + 1))) N₀) (hN : N₀ ≤ p ^ m * D) :
    P ∈ weight_filtration_1 p _ K 1 D := by
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  have hw : Finsupp.weight (relation_term_weight_2 p (exponent_vector 2 (m + 1))) a = N₀ := hP (mem_support_iff.1 ha)
  have hw' : (N₀ : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * (p : ℝ) ^ v.1.2 := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    push_cast
    simp [relation_term_weight_2, smul_eq_mul]
  have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [polynomial_substitution_condition.exponent_weight_eq_support_sum]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← hw', div_le_iff₀ projection_intertwines_matrix]
  have : ((N₀ : ℕ) : ℝ) ≤ ((p ^ m * D : ℕ) : ℝ) := Nat.cast_le.2 hN
  push_cast at this
  linarith

theorem mul_mem_mul_weight_filtration {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {I : Submodule K (Pol_101 K dep)} {A B : ℝ}
    {s t : Pol_101 K dep} (hs : s ∈ weight_filtration_1 p dep K ω B) (ht : t ∈ I * weight_filtration_1 p dep K ω A) :
    s * t ∈ I * weight_filtration_1 p dep K ω (A + B) := by
  induction ht using Submodule.mul_induction_on' with
  | mem_mul_mem i hi u hu =>
    rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [mul_comm]; exact mul_mem_weight_filtration_add_2 hu hs)
  | add x _ z _ hx hz =>
    rw [mul_add]
    exact add_mem hx hz

end multivariate_elimination_condition

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition

end

end

section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace witt_atlas_condition

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ)

def parameter_weight_filtration (m : ℕ) (ω : ι → ℝ) (lam : ℝ) : MultivariatePolynomial_2.Mri_100 (Pol_101 K dep) where
  F γ := (weight_filtration_1 p dep K ω (γ * lam / p ^ m)).toAddSubgroup
  one := by
    have h := pow_mem_weight_filtration_4 (p := p) (dep := dep) (K := K) (ω := ω) (Q := 0)
        (zero_mem (weight_filtration_1 p dep K ω 0)) 0
    simpa using h
  mul := fun {x y a b} ha hb => by
    have h := mul_mem_weight_filtration_add_2 (p := p) ha hb
    show a * b ∈ weight_filtration_1 p dep K ω (((x + y : ℤ) : ℝ) * lam / p ^ m)
    convert h using 2
    push_cast
    ring

def combine_selected_coordinates (u : RelationTerm dep) : MultivariatePolynomial_2.Mri_100 (Pol_101 K dep) where
  F _ :=
    { carrier := {P | u ∉ P.vars}
      add_mem' := fun {a b} ha hb h => by
        classical
        exact (Finset.mem_union.1 (vars_add_subset a b h)).elim ha hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa [vars_neg] using ha }
  one := by simp
  mul := fun {_ _ a b} ha hb h => by
    classical
    exact (Finset.mem_union.1 (vars_mul a b h)).elim ha hb

end witt_atlas_condition

theorem witt_atlas_criterion : witt_atlas_condition := by
  intro p _ K _ _ ι dep m y
  refine ⟨w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.witt_vector_shift (m + 1) y, ?_, ?_, ?_⟩
  · rw [w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.truncate_witt_shift_eq_teichmuller_pow]
    exact congrArg _ (map_pow _ _ _).symm
  · intro ω lam _ _ hy j hj
    have hI : MultivariatePolynomial_2.witt_coefficient_condition (witt_atlas_condition.parameter_weight_filtration p K dep m ω lam) 1 m y := fun i hi => by
      show y.coeff i ∈ weight_filtration_1 p dep K ω _
      convert hy i hi using 2
      push_cast
      ring
    have h := w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.witt_coeff_condition_shift (m + 1) hI j hj
    change _ ∈ weight_filtration_1 p dep K ω _ at h
    convert h using 2
    push_cast
    ring
  · intro u hu j hj
    exact w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.witt_coeff_condition_shift (Φ := witt_atlas_condition.combine_selected_coordinates K dep u) (m + 1) (D := y)
        (fun i hi => hu i hi) j hj

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition

end

end

section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.ridout_form_condition

namespace polynomial_elimination_reduction

section projective_valuation_matrix_condition
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem meb_100 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω γ) :
    Q ∈ weight_filtration_1 p dep K ω γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

theorem constant_mem_weight_filtration_zero (ω : ι → ℝ) (c : K) : algebraMap K (Pol_101 K dep) c ∈ weight_filtration_1 p dep K ω 0 := by
  have h := pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p dep K ω 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ h

theorem mul_weight_filtration_mono (N : Submodule K (Pol_101 K dep)) {c c' : ℝ} (h : c ≤ c') {x : Pol_101 K dep}
    (hx : x ∈ N * weight_filtration_1 p dep K 1 c) : x ∈ N * weight_filtration_1 p dep K 1 c' :=
  Submodule.mul_le.2 (fun _ hu _ wed_100 => Submodule.mul_mem_mul hu (meb_100 h wed_100)) hx

omit [Fact p.Prime] in
theorem mem_sup_mul_of_mem_right (N N' : Submodule K (Pol_101 K dep)) {c : ℝ} {x : Pol_101 K dep}
    (hx : x ∈ N * weight_filtration_1 p dep K 1 c) :
    x ∈ (N' ⊔ N) * weight_filtration_1 p dep K 1 c :=
  Submodule.mul_le.2 (fun _ hu _ wed_100 => Submodule.mul_mem_mul (Submodule.mem_sup_right hu) wed_100) hx

theorem mul_mem_mul_weight_filtration (N : Submodule K (Pol_101 K dep)) {c c' : ℝ} {x y : Pol_101 K dep}
    (hx : x ∈ N * weight_filtration_1 p dep K 1 c) (hy : y ∈ weight_filtration_1 p dep K 1 c') :
        x * y ∈ N * weight_filtration_1 p dep K 1 (c + c') := by
  have h : N * weight_filtration_1 p dep K 1 c * weight_filtration_1 p dep K 1 c' ≤ N * weight_filtration_1 p dep K 1 (c + c') := by
    rw [mul_assoc]
    exact Submodule.mul_le.2 fun u hu v wed_100 =>
      Submodule.mul_mem_mul hu (Submodule.mul_le.2 (fun f hf g hg => mul_mem_weight_filtration_add_2 hf hg) wed_100)
  exact h (Submodule.mul_mem_mul hx hy)

theorem mixed_powers_mem_filtration {x y : Pol_101 K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ weight_filtration_1 p dep K 1 c)
    (hy : y ∈ weight_filtration_1 p dep K 1 c) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) ∈ weight_filtration_1 p dep K 1 (n * c) := by
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  refine meb_100 ?_ (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hx i) (pow_mem_weight_filtration_4 hy (n - 1 - i)))
  have h : (i : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.2 (by omega)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h hc

end projective_valuation_matrix_condition

theorem le_polynomial_complexity_bound {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * scaled_arithmetic_degree_difference r s l m + arithmetic_growth_bound q m * number_field_size_bound_1 s l m +
        number_field_size_bound_1 s l m * (arithmetic_growth_bound q m + (r ^ 2 + 1) * r ^ 2 + 1) + κ ≤ polynomial_complexity_bound_1 q r s l m κ := by
  unfold polynomial_complexity_bound_1
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have hg : scaled_arithmetic_degree_difference r s l m ≤ cross_ratios_in_subfield m * (r * l) :=
    Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have hG : number_field_size_bound_1 s l m ≤ cross_ratios_in_subfield m * l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hC : 2 * (cross_ratios_in_subfield m * l) ≤ arithmetic_degree_bound_4 s l m := by
    unfold arithmetic_degree_bound_4 polynomial_index_count
    nlinarith [Nat.zero_le (cross_ratios_in_subfield m * s)]
  have h_loc_20398 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have h_le_1531 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hΨ : (r ^ 2 + 1) * r ^ 2 ≤ 2 * r ^ 4 := by nlinarith [Nat.one_le_pow 2 r (by omega)]
  have h1 : 2 * scaled_arithmetic_degree_difference r s l m ≤ r ^ 4 * arithmetic_degree_bound_4 s l m := by
    calc 2 * scaled_arithmetic_degree_difference r s l m ≤ r * (2 * (cross_ratios_in_subfield m * l)) := by nlinarith
      _ ≤ r ^ 4 * arithmetic_degree_bound_4 s l m := Nat.mul_le_mul h_loc_20398 hC
  have h2 : number_field_size_bound_1 s l m * ((r ^ 2 + 1) * r ^ 2) ≤ r ^ 4 * arithmetic_degree_bound_4 s l m := by
    calc number_field_size_bound_1 s l m * ((r ^ 2 + 1) * r ^ 2) ≤ cross_ratios_in_subfield m * l * (2 * r ^ 4) := Nat.mul_le_mul hG hΨ
      _ = r ^ 4 * (2 * (cross_ratios_in_subfield m * l)) := by ring
      _ ≤ r ^ 4 * arithmetic_degree_bound_4 s l m := Nat.mul_le_mul_left _ hC
  have h3 : number_field_size_bound_1 s l m ≤ r ^ 4 * arithmetic_degree_bound_4 s l m :=
    (hG.trans (by omega)).trans (Nat.le_mul_of_pos_left _ h_le_1531)
  set Y := arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound 1 q s l m κ (1 + 1) with hY
  have hY' : geometric_stage_bound 1 q s l m κ (1 + 1) = 64 * (lifting_degree_bound q s l m + κ + 1) := by
    simp [geometric_stage_bound, arithmetic_growth_bound_1]
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have h_le_6454 : r ^ 4 * arithmetic_degree_bound_4 s l m ≤ q * r ^ 4 * Y :=
    calc r ^ 4 * arithmetic_degree_bound_4 s l m ≤ q * r ^ 4 * arithmetic_degree_bound_4 s l m := by nlinarith
      _ ≤ q * r ^ 4 * Y := Nat.mul_le_mul_left _ (by omega)
  have h_le_5311 : lifting_degree_bound q s l m + κ ≤ q * r ^ 4 * Y :=
      (show lifting_degree_bound q s l m + κ ≤ Y by omega).trans (Nat.le_mul_of_pos_left _ hqr)
  have hA : arithmetic_growth_bound q m * number_field_size_bound_1 s l m = lifting_degree_bound q s l m := rfl
  have e : number_field_size_bound_1 s l m * (arithmetic_growth_bound q m + (r ^ 2 + 1) * r ^ 2 + 1) =
      lifting_degree_bound q s l m + number_field_size_bound_1 s l m * ((r ^ 2 + 1) * r ^ 2) + number_field_size_bound_1 s l m := by
    rw [← hA]; ring
  rw [hA, e, show theta_table_size 1 q r s l m κ = 100 * (q * r ^ 4 * Y) by unfold theta_table_size; ring]
  omega

end polynomial_elimination_reduction

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition

end

end

section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.ridout_form_condition

namespace place_polynomial_vanishing_condition

section projective_valuation_criterion
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem mem_binary_padic_weight_filtration_of_le {x y : ℝ} {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω x) (h : x ≤ y) :
    Q ∈ weight_filtration_1 p dep K ω y :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

theorem mem_mul_of_le_of_le {M M' N N' : Submodule K (Pol_101 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : Pol_101 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem mem_weight_filtration_mono_2 {x y : ℝ} (h : x ≤ y) : weight_filtration_1 p dep K ω x ≤ weight_filtration_1 p dep K ω y :=
  fun _ hQ => mem_binary_padic_weight_filtration_of_le hQ h

end projective_valuation_criterion

section weighted_product_bound_2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem lifted_variable_mem_weight_filtration_one {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (y : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X y) ∈ weight_filtration_1 p (fun _ : ι => m + 1) K 1 1 := by
  simpa using MultivariatePolynomials_1.mem_weight_filtration_of_mem_unit_submodule (homogeneous_transform_mem (p := p) (dep := fun _ : ι => m + 1) (K := K)
    (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X K y))

end weighted_product_bound_2

section exists_block_diagonal_embedding
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fact p.Prime] in
theorem weight_filtration_estimate_1 {ι κ φ : Type} {n k : ℕ} {rr : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → Pol_101 K fun _ : ι => n} {j : ℕ} {x : Pol_101 K fun _ : ι => n}
    (h1 : x ∈ weight_filtration_1 p (fun _ : ι => n) K 1 k) (h2 : x ∈ weight_filtration_1 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ associated_submodule_2 p K n k rr ⊔ w_arith.null p K n k rr τ γ U j) *
      weight_filtration_1 p (fun _ : ι => n) K 1 k) :
    x ∈ w_arith.null p K n k rr τ γ U (j + 1) := by
  rw [w_arith.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2
      ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

end exists_block_diagonal_embedding

theorem degree_bound_lower_estimates {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    d * theta_table_size 1 q r s l m κ ≤ theta_table_size d q r s l m κ ∧
    2 * polynomial_complexity_bound_1 q r s l m κ + scaled_arithmetic_degree_difference r s l m + κ + lifting_degree_bound q s l m ≤ theta_table_size 1 q r s l m κ / 2 ∧
    number_field_size_bound_1 s l m + 2 * polynomial_complexity_bound_1 q r s l m κ ≤ theta_table_size 1 q r s l m κ := by
  have hB : geometric_stage_bound 1 q s l m κ (1 + 1) ≤ geometric_stage_bound d q s l m κ (d + 1) := by
    simp only [geometric_stage_bound]
    refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by norm_num)
        (by omega : 1 + 1 ≤ d + 1)).trans
      (Nat.pow_le_pow_left (by omega) _))
  have hκ : κ ≤ geometric_stage_bound 1 q s l m κ (1 + 1) := by
    simp only [geometric_stage_bound, arithmetic_growth_bound_1]
    rw [show (8 * 1) ^ (1 + 1) = 64 by norm_num]; omega
  have hlead : number_field_size_bound_1 s l m ≤ lifting_degree_bound q s l m := by
    unfold lifting_degree_bound arithmetic_growth_bound; exact Nat.le_mul_of_pos_left _ (by positivity)
  have h_le_4699 : scaled_arithmetic_degree_difference r s l m ≤ r * arithmetic_degree_bound_4 s l m := by
    have h1 : scaled_arithmetic_degree_difference r s l m ≤ r * (cross_ratios_in_subfield m * l) := by
      unfold scaled_arithmetic_degree_difference
      calc cross_ratios_in_subfield m * ((r - 1) * l - (s + 1) * r) ≤ cross_ratios_in_subfield m * (r * l) :=
            Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
        _ = r * (cross_ratios_in_subfield m * l) := by ring
    have h2 : cross_ratios_in_subfield m * l ≤ arithmetic_degree_bound_4 s l m := by
      unfold arithmetic_degree_bound_4 polynomial_index_count
      have e : 2 * cross_ratios_in_subfield m * (l + s) = cross_ratios_in_subfield m * l + (cross_ratios_in_subfield m * l + 2 * cross_ratios_in_subfield m * s) := by ring
      calc cross_ratios_in_subfield m * l ≤ 2 * cross_ratios_in_subfield m * (l + s) := by rw [e]; exact Nat.le_add_right _ _
        _ ≤ (m + 1) * (2 * cross_ratios_in_subfield m * (l + s)) := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  set X₁ := arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound 1 q s l m κ (1 + 1) with hX₁
  have h_loc_20398 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have h_le_4639 : scaled_arithmetic_degree_difference r s l m ≤ r ^ 4 * X₁ := h_le_4699.trans (Nat.mul_le_mul h_loc_20398 (by omega))
  have h_le_8345 : X₁ ≤ r ^ 4 * X₁ := Nat.le_mul_of_pos_left _ (by positivity)
  have h_loc_3991 : r ^ 4 * X₁ ≤ q * (r ^ 4 * X₁) := Nat.le_mul_of_pos_left _ (by omega)
  have hS1 : theta_table_size 1 q r s l m κ = 100 * (q * (r ^ 4 * X₁)) := by
    simp only [theta_table_size, hX₁]; ring
  have hSd : theta_table_size d q r s l m κ = 100 * d * q * r ^ 4 *
      (arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound d q s l m κ (d + 1)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hS1, hSd]
    have : X₁ ≤ arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound d q s l m κ
        (d + 1) := by omega
    calc d * (100 * (q * (r ^ 4 * X₁))) = 100 * d * q * r ^ 4 * X₁ := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · unfold polynomial_complexity_bound_1; rw [hS1]; omega
  · unfold polynomial_complexity_bound_1; rw [hS1]; omega

end place_polynomial_vanishing_condition

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition

end

end
