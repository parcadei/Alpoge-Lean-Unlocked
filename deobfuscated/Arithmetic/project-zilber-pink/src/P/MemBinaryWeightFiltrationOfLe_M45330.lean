module
public import P.PlacePolynomialVanishingCondition_M46287
import P.MemBinaryPadicWeightFiltrationOfLe_M80524
import P.ExistsSIntegerToValuationSubring_M45463

public section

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
theorem mem_sup_mul_of_mem_right (N N' : Submodule K (Pol_101 K dep)) {c : ℝ} {x : Pol_101 K dep} (hx : x ∈ N * weight_filtration_1 p dep K 1 c) :
    x ∈ (N' ⊔ N) * weight_filtration_1 p dep K 1 c :=
  Submodule.mul_le.2 (fun _ hu _ wed_100 => Submodule.mul_mem_mul (Submodule.mem_sup_right hu) wed_100) hx

theorem mul_mem_mul_weight_filtration (N : Submodule K (Pol_101 K dep)) {c c' : ℝ} {x y : Pol_101 K dep}
    (hx : x ∈ N * weight_filtration_1 p dep K 1 c) (hy : y ∈ weight_filtration_1 p dep K 1 c') : x * y ∈ N * weight_filtration_1 p dep K 1 (c + c') := by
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

section WittPolynomialWitness_1
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem weight_filtration_product_bound {N : Submodule K (Pol_101 K dep)} {a z b φ ψ WittCoordinateLift E : Pol_101 K dep} {s : K} (hs : s ≠ 0)
    {K' G g : ℕ} {c Ψ : ℝ} (hΨ : 0 ≤ Ψ)
    (ha : a ∈ weight_filtration_1 p dep K 1 1) (hz : z ∈ weight_filtration_1 p dep K 1 1) (hb : b ∈ weight_filtration_1 p dep K 1 1)
    (hφ : φ ∈ weight_filtration_1 p dep K 1 1) (hψ : ψ ∈ weight_filtration_1 p dep K 1 Ψ) (h_loc_11712 : WittCoordinateLift ∈ weight_filtration_1 p dep K 1 c)
    (hzb : z * b - algebraMap K (Pol_101 K dep) s ∈ N) (hφψ : φ - a ^ K' * ψ ∈ N)
    (hx : a ^ (K' * G) * E - b ^ g * WittCoordinateLift ∈ N * weight_filtration_1 p dep K 1 c)
    (hE : E ∈ (Submodule.span K {ψ ^ G} ⊔ N) * weight_filtration_1 p dep K 1 c) :
    WittCoordinateLift ∈ (Submodule.span K {φ ^ G} ⊔ N) * weight_filtration_1 p dep K 1 (c + 2 * g + K' * G + G * (K' + Ψ + 1)) := by
  rw [Submodule.sup_mul] at hE
  obtain ⟨y, hy, e, he, rfl⟩ := Submodule.mem_sup.1 hE
  obtain ⟨d, hd, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  set x := algebraMap K (Pol_101 K dep) s with hxs
  set B : ℝ := c + 2 * g + K' * G + G * (K' + Ψ + 1) with hB
  have h_loc_1984 : (0 : ℝ) ≤ K' * G := by positivity
  have h_loc_10210 : (0 : ℝ) ≤ G * (K' + Ψ + 1) := by positivity
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have continuous_matrix_eq := geom_sum₂_mul x (z * b) g
  have differential_eq := geom_sum₂_mul (a ^ K' * ψ) φ G
  set S₁ := ∑ i ∈ Finset.range g, x ^ i * (z * b) ^ (g - 1 - i)
  set S₂ := ∑ i ∈ Finset.range G, (a ^ K' * ψ) ^ i * φ ^ (G - 1 - i)
  have hsplit : x ^ g * WittCoordinateLift = (z * b - x) * -(S₁ * WittCoordinateLift) + -((a ^ (K' * G) * (ψ ^ G * d + e) - b ^ g * WittCoordinateLift) * z ^ g) +
      e * (z ^ g * a ^ (K' * G)) + (φ - a ^ K' * ψ) * -(S₂ * (z ^ g * d)) + φ ^ G * (z ^ g * d) := by
    rw [pow_mul]
    linear_combination (-WittCoordinateLift) * continuous_matrix_eq - (z ^ g * d) * differential_eq
  have h_loc_7019 : WittCoordinateLift = (s ^ g)⁻¹ • (x ^ g * WittCoordinateLift) := by
    rw [Algebra.smul_def, ← mul_assoc, hxs, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero g hs), map_one,
      one_mul]
  have hx0 : x ∈ weight_filtration_1 p dep K 1 2 := meb_100 (by norm_num) (constant_mem_weight_filtration_zero 1 s)
  have h_mem_289 : z * b ∈ weight_filtration_1 p dep K 1 2 := by
    have := mul_mem_weight_filtration_add_2 hz hb
    norm_num at this
    exact this
  have h_mem_2380 : z ^ g ∈ weight_filtration_1 p dep K 1 g := by simpa using pow_mem_weight_filtration_4 hz g
  have haK : a ^ (K' * G) ∈ weight_filtration_1 p dep K 1 (K' * G) := by simpa using pow_mem_weight_filtration_4 ha (K' * G)
  have hC : (0 : ℝ) ≤ K' + Ψ + 1 := by positivity
  have h_mem_2496 : a ^ K' * ψ ∈ weight_filtration_1 p dep K 1 (K' + Ψ + 1) :=
    by
    have h1 : a ^ K' ∈ weight_filtration_1 p dep K 1 K' := by simpa using pow_mem_weight_filtration_4 ha K'
    exact meb_100 (by linarith) (mul_mem_weight_filtration_add_2 h1 hψ)
  have hφ' : φ ∈ weight_filtration_1 p dep K 1 (K' + Ψ + 1) := meb_100 (by linarith [Nat.cast_nonneg (α := ℝ) K']) hφ
  rw [h_loc_7019, hsplit]
  refine Submodule.smul_mem _ _ (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_)
  · refine mem_sup_mul_of_mem_right _ _ (Submodule.mul_mem_mul hzb (meb_100 ?_ (neg_mem (mul_mem_weight_filtration_add_2
      (mixed_powers_mem_filtration (by norm_num) hx0 h_mem_289 g) h_loc_11712))))
    linarith
  · exact mem_sup_mul_of_mem_right _ _ (neg_mem (mul_weight_filtration_mono _ (by linarith) (mul_mem_mul_weight_filtration _ hx h_mem_2380)))
  · exact mem_sup_mul_of_mem_right _ _ (mul_weight_filtration_mono _ (by linarith) (mul_mem_mul_weight_filtration _ he (mul_mem_weight_filtration_add_2 h_mem_2380 haK)))
  · refine mem_sup_mul_of_mem_right _ _ (Submodule.mul_mem_mul hφψ (meb_100 ?_ (neg_mem (mul_mem_weight_filtration_add_2
      (mixed_powers_mem_filtration hC h_mem_2496 hφ' G) (mul_mem_weight_filtration_add_2 h_mem_2380 hd)))))
    linarith
  · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (meb_100 (by linarith) (mul_mem_weight_filtration_add_2 h_mem_2380 hd))

end WittPolynomialWitness_1

section invariant_pair_family
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

omit [Fact p.Prime] in
theorem seven_index_substitution (h : MvPolynomial (Fin 2) K) :
    ev K _ (binary_witt_lift_1 p K r m) (disjoint_average_norm_dist_bounds p (exponent_vector 2 (m + 1)) K h) =
      disjoint_average_norm_dist_bounds p (block_index r m) K (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] h) := by
  have e : (ev K _ (binary_witt_lift_1 p K r m)).comp (disjoint_average_norm_dist_bounds p (exponent_vector 2 (m + 1)) K) =
      (disjoint_average_norm_dist_bounds p (block_index r m) K).comp (aeval ![(X SevenIndexConstraint.auxiliary_variable_polynomial_transform : MvPolynomial (SevenIndexConstraint r) K), X SevenIndexConstraint.exists_common_polynomial_denominator]) := by
    have hu : ∀ l : Fin 2, (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K l).coeff 0 = X ⟨(l, 0), Nat.succ_pos m⟩ := fun l => by
      simp only [exists_universal_support_polynomial, WittVector.coeff_mk, Nat.succ_pos, dite_true]
    refine algHom_ext fun i => ?_
    fin_cases i <;>
    · simp only [AlgHom.comp_apply, disjoint_average_norm_dist_bounds, aeval_X, map_pow, hu]
      rw [ev]
      erw [aeval_X, aeval_X]
      rfl
  exact DFunLike.congr_fun e h

theorem binary_witt_coeff_mem_filtration (i : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (binary_witt_lift_1 p K r m i).coeff j ∈ weight_filtration_1 p (block_index r m) K 1 (1 * (p : ℝ) ^ j / (p : ℝ) ^ m) := by
  have wed_100 : j < m + 1 := Nat.lt_succ_of_le hj
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (binary_witt_lift_1 p K r m i).coeff j =
      X (⟨(![SevenIndexConstraint.auxiliary_variable_polynomial_transform, SevenIndexConstraint.exists_common_polynomial_denominator] i, j), wed_100⟩ : RelationTerm (block_index r m)) := by
    fin_cases i <;> simp [binary_witt_lift_1, exists_universal_support_polynomial, hj] <;> rfl
  rw [e]
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  show finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single _ 1) ≤ _
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Pi.one_apply, one_mul]
  erw [Finsupp.sum_single_index (by simp)]
  simp only [exists_monic_division_degree_bound, one_smul, block_index, pow_succ]
  field_simp
  rfl

theorem binary_witt_eval_mem_filtration {γ : ℝ} {Q : Pol_101 K (exponent_vector 2 (m + 1))} (hQ : Q ∈ weight_filtration_1 p _ K 1 γ) :
    ev K _ (binary_witt_lift_1 p K r m) Q ∈ weight_filtration_1 p (block_index r m) K 1 γ := by
  simpa using polynomial_substitution_law p K (block_index r m) m 1 2 (binary_witt_lift_1 p K r m) 1 γ Q zero_le_one (fun _ => zero_le_one)
    (fun i j hj => binary_witt_coeff_mem_filtration i hj) hQ

theorem idempotent_block_mem_filtration (y : SevenIndexConstraint r) : idempotent_block_polynomial p K r m y ∈ weight_filtration_1 p (block_index r m) K 1 1 := by
  have h := is_polynomial_map_1.mem_weight_filtration_of_degree_le (p := p) (dep := block_index r m) (fun _ => Nat.succ_pos m)
    (X y : MvPolynomial (SevenIndexConstraint r) K) (n := 1) (totalDegree_X _).le
  rw [Nat.cast_one] at h
  exact h

theorem block_polynomial_mem_filtration :
    disjoint_average_norm_dist_bounds p (block_index r m) K (seven_index_polynomial K r) ∈ weight_filtration_1 p (block_index r m) K 1 (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) := by
  refine is_polynomial_map_1.mem_weight_filtration_of_degree_le (fun _ => Nat.succ_pos m) _ ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  have h : ∀ j : Fin (r ^ 2 + 1), (X (SevenIndexConstraint.weighted_sum_on_count_fibre j) ^ (Ari_102.Pri_101.PrimeSupport_2.ex r j - 1) :
      MvPolynomial (SevenIndexConstraint r) K).totalDegree ≤ r ^ 2 := by
    intro j
    rw [totalDegree_X_pow]
    have hj := j.2
    have hr : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num) r
    unfold Ari_102.Pri_101.PrimeSupport_2.ex
    split_ifs <;> omega
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  simp

end invariant_pair_family

section Relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {r m q : ℕ}

theorem idempotent_block_zeta_product (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    disjoint_average_norm_dist_bounds p (block_index r m) K (map (semilinear_degree_transfer p K m) (witt_constraint_polynomials_1 p K r K' g₀ θ s₀ n₀ M 2)) =
      idempotent_block_polynomial p K r m SevenIndexConstraint.zeta * idempotent_block_polynomial p K r m SevenIndexConstraint.beta - algebraMap K _ (semilinear_degree_transfer p K m s₀) := by
  simp [witt_constraint_polynomials_1, rational_shadow_estimate, idempotent_block_polynomial]

theorem idempotent_block_lead_difference (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    disjoint_average_norm_dist_bounds p (block_index r m) K (map (semilinear_degree_transfer p K m) (witt_constraint_polynomials_1 p K r K' g₀ θ s₀ n₀ M 3)) =
      idempotent_block_polynomial p K r m SevenIndexConstraint.lead - idempotent_block_polynomial p K r m SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ K' * disjoint_average_norm_dist_bounds p (block_index r m) K (seven_index_polynomial K r) := by
  simp [witt_constraint_polynomials_1, rational_shadow_estimate, idempotent_block_polynomial, seven_index_polynomial]

end Relations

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
  have h_le_5311 : lifting_degree_bound q s l m + κ ≤ q * r ^ 4 * Y := (show lifting_degree_bound q s l m + κ ≤ Y by omega).trans (Nat.le_mul_of_pos_left _ hqr)
  have hA : arithmetic_growth_bound q m * number_field_size_bound_1 s l m = lifting_degree_bound q s l m := rfl
  have e : number_field_size_bound_1 s l m * (arithmetic_growth_bound q m + (r ^ 2 + 1) * r ^ 2 + 1) =
      lifting_degree_bound q s l m + number_field_size_bound_1 s l m * ((r ^ 2 + 1) * r ^ 2) + number_field_size_bound_1 s l m := by
    rw [← hA]; ring
  rw [hA, e, show theta_table_size 1 q r s l m κ = 100 * (q * r ^ 4 * Y) by unfold theta_table_size; ring]
  omega

end polynomial_elimination_reduction

open polynomial_elimination_reduction in
theorem polynomial_elimination_theorem_1 : polynomial_elimination_reduction := by
  intro h_arg_7634 h_arg_9618 hRoot h_arg_4680 h_arg_11481 h_arg_3306 h_loc_15176 h_loc_22416 h_loc_16911 h_arg_10534 h_loc_15041 lattice_period_condition_holds q s l m κ r k hq hr hl hk
    p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ _ hδ hO
  classical
  set I := witt_relation_span p K r m k (witt_constraint_polynomials_1 p K r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M)
  set linear_independence_field_intersection := polynomial_complexity_bound_1 q r s l m κ
  set w := relation_term_weight_2 p (exponent_vector 2 (m + 1))
  have hcap := le_polynomial_complexity_bound (s := s) (l := l) (m := m) (κ := κ) hq hr
  have h_loc_3159 : (linear_independence_field_intersection : ℝ) + 2 * (scaled_arithmetic_degree_difference r s l m : ℕ) + (arithmetic_growth_bound q m : ℕ) * (number_field_size_bound_1 s l m : ℕ) +
      (number_field_size_bound_1 s l m : ℕ) * ((arithmetic_growth_bound q m : ℕ) + (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) + 1) + κ ≤ 2 * linear_independence_field_intersection := by
    have h := (Nat.cast_le (α := ℝ)).2 hcap
    push_cast at h ⊢
    linarith
  have val_151 : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold theta_table_size arithmetic_growth_bound
    exact Nat.one_le_iff_ne_zero.2 (by simp; omega)
  have hzb : idempotent_block_polynomial p K r m SevenIndexConstraint.zeta * idempotent_block_polynomial p K r m SevenIndexConstraint.beta - algebraMap K _ (semilinear_degree_transfer p K m s₀) ∈ I := by
    rw [← idempotent_block_zeta_product (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M]
    exact lattice_period_condition_holds p K r m k _ 2 val_151
  have hφψ : idempotent_block_polynomial p K r m SevenIndexConstraint.lead -
      idempotent_block_polynomial p K r m SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ arithmetic_growth_bound q m * disjoint_average_norm_dist_bounds p (block_index r m) K (seven_index_polynomial K r) ∈ I := by
    rw [← idempotent_block_lead_difference (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M]
    exact lattice_period_condition_holds p K r m k _ 3 val_151
  have hs : semilinear_degree_transfer p K m s₀ ≠ 0 := (hs₀.map (semilinear_degree_transfer p K m)).ne_zero
  have shear_error_le_max : ∀ P' : Pol_101 K (exponent_vector 2 (m + 1)), P' ∈ witt_family_submodule p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
      ∀ N₀, P'.IsWeightedHomogeneous w N₀ → ∃ WittCoordinateLift : Pol_101 K (block_index r m),
        idempotent_block_polynomial p K r m SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ lifting_degree_bound q s l m * ev K _ (binary_witt_lift_1 p K r m) P' -
            idempotent_block_polynomial p K r m SevenIndexConstraint.beta ^ scaled_arithmetic_degree_difference r s l m * WittCoordinateLift ∈ I * weight_filtration_1 p (block_index r m) K 1 (linear_independence_field_intersection : ℝ) ∧
          WittCoordinateLift ∈ weight_filtration_1 p (block_index r m) K 1 (2 * linear_independence_field_intersection : ℝ) ∧
          (∀ τ : SevenIndexConstraint r → ℝ, (∀ x, 0 ≤ τ x) →
            WittCoordinateLift ∈ weight_filtration_1 p (block_index r m) K τ
              ((lifting_degree_bound q s l m + polynomial_index_count s l m) * family_evaluation q r τ - scaled_arithmetic_degree_difference r s l m * τ SevenIndexConstraint.beta)) ∧
          WittCoordinateLift ∈ (Submodule.span K {idempotent_block_polynomial p K r m SevenIndexConstraint.lead ^ number_field_size_bound_1 s l m} ⊔ I) *
            weight_filtration_1 p (block_index r m) K 1 (2 * linear_independence_field_intersection : ℝ) := by
    intro P' hP' N₀ hN₀
    obtain ⟨WittCoordinateLift, hx, h_loc_11712, hτ⟩ := h_arg_10534 h_arg_7634 h_arg_9618 hRoot h_arg_4680 h_arg_11481 h_arg_3306 h_loc_22416 q s l m κ r k hq hr hl hk p K
      g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM P' N₀ hP' hN₀
    have hE := h_loc_15041 h_arg_7634 h_arg_9618 hRoot h_arg_4680 h_loc_15176 h_loc_22416 q s l m κ r k hq hr hl hk p K g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀
      hM P' N₀ hP' hN₀
    have hc0 : (0 : ℝ) ≤ linear_independence_field_intersection := Nat.cast_nonneg _
    refine ⟨WittCoordinateLift, hx, meb_100 (by linarith) h_loc_11712, hτ, ?_⟩
    exact mul_weight_filtration_mono _ (by linarith) (weight_filtration_product_bound (K' := arithmetic_growth_bound q m) (G := number_field_size_bound_1 s l m)
      (g := scaled_arithmetic_degree_difference r s l m) hs (Nat.cast_nonneg _) (idempotent_block_mem_filtration _) (idempotent_block_mem_filtration _) (idempotent_block_mem_filtration _) (idempotent_block_mem_filtration _)
      block_polynomial_mem_filtration h_loc_11712 hzb hφψ hx hE)
  obtain ⟨n, f, image_mem_span, hsum⟩ := Submodule.mem_span_set'.1 hO
  choose P hP A hA h_loc_6093 using fun i => (image_mem_span i).2
  set S : Finset ℕ := Finset.univ.biUnion fun i => (P i).support.image (Finsupp.weight w)
  have h_loc_14536 : ∀ i, ∑ N ∈ S, weightedHomogeneousComponent w N (P i) = P i := by
    intro i
    conv_rhs => rw [← finsum_weightedHomogeneousComponent w (P i)]
    refine (finsum_eq_sum_of_support_subset _ fun N hN => ?_).symm
    by_contra h_le_7064
    refine hN (weightedHomogeneousComponent_eq_zero_of_notMem w (P i) N fun h' => h_le_7064 ?_)
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h'⟩
  choose WittCoordinateLift h_loc_11712 using fun x : Fin n × S => shear_error_le_max _ (h_loc_16911 _ _ _ _ _ _ _ _ _ _ (x.2 : ℕ) (hP x.1)) _
    (weightedHomogeneousComponent_isWeightedHomogeneous (x.2 : ℕ) (P x.1))
  set A' : Fin n × S → Pol_101 K (block_index r m) := fun x => f x.1 • ev K _ (binary_witt_lift_1 p K r m) (A x.1) with h_arg_7708
  have hA' : ∀ x, A' x ∈ weight_filtration_1 p (block_index r m) K 1 κ := fun x =>
    Submodule.smul_mem _ _ (binary_witt_eval_mem_filtration (meb_100 (Nat.cast_le.2 hδ) (hA x.1)))
  have h_loc_16210 : idempotent_block_polynomial p K r m SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ lifting_degree_bound q s l m *
      disjoint_average_norm_dist_bounds p (block_index r m) K (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] h) =
      ∑ x : Fin n × S, idempotent_block_polynomial p K r m SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ lifting_degree_bound q s l m *
        ev K _ (binary_witt_lift_1 p K r m) (weightedHomogeneousComponent w (x.2 : ℕ) (P x.1)) * A' x := by
    rw [← seven_index_substitution, ← hsum, map_sum, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, h_loc_6093 i, map_mul]
    conv_lhs => rw [← h_loc_14536 i]
    rw [map_sum, Finset.sum_mul, Finset.smul_sum, Finset.mul_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun N _ => ?_
    simp only [h_arg_7708, Algebra.smul_def]
    ring
  have hdiff : idempotent_block_polynomial p K r m SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ lifting_degree_bound q s l m *
      disjoint_average_norm_dist_bounds p (block_index r m) K (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] h) -
      ∑ x : Fin n × S, idempotent_block_polynomial p K r m SevenIndexConstraint.beta ^ scaled_arithmetic_degree_difference r s l m * WittCoordinateLift x * A' x ∈
        I * weight_filtration_1 p (block_index r m) K 1 (2 * linear_independence_field_intersection : ℝ) := by
    rw [h_loc_16210, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [← sub_mul]
    have hκ := (Nat.cast_le (α := ℝ)).2 (le_trans (Nat.le_add_left κ _) hcap)
    exact mul_weight_filtration_mono _ (by linarith) (mul_mem_mul_weight_filtration _ (h_loc_11712 x).1 (hA' x))
  set e := (Fintype.equivFin (Fin n × S)).symm
  refine ⟨Fintype.card (Fin n × S), fun j => WittCoordinateLift (e j), fun j => A' (e j), ?_, fun j =>
    ⟨hA' (e j), (h_loc_11712 (e j)).2.1, (h_loc_11712 (e j)).2.2.1, (h_loc_11712 (e j)).2.2.2⟩⟩
  convert hdiff using 2
  exact Equiv.sum_comp e (fun x => idempotent_block_polynomial p K r m SevenIndexConstraint.beta ^ scaled_arithmetic_degree_difference r s l m * WittCoordinateLift x * A' x)

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition
