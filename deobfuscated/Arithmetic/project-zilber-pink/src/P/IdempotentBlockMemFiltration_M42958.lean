import P.SevenIndexPolynomial_M43128
import P.PolynomialPropertyOfMvPolynomial_M54426
import P.WittDenominatorRelation_M85552
import P.ExistsSubringSpecialization_M23202
import P.MultivariateDegreeOfBlockFactorization_M48412
import P.BlockPolynomialEvaluation_M02871
import P.WeightSinglePrimePow_M73381
import P.BlockPolynomialEqPow_M40074
import P.WittAtlasCriterion_M85772
import P.MemWeightFiltrationMono_M09450
import P.MemBinaryWeightFiltrationOfLe_M09082
import P.ExistsHomogeneousExtension_M10406
import P.MemBinaryPadicWeightFiltrationOfLe_M80524
import P.ExistsSIntegerToValuationSubring_M45463
import P.MemBinaryWeightFiltrationOfLe_M45330

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open w_arith.ridout_form_condition (witt_family_submodule witt_polynomial_submodule lifting_degree_bound scaled_arithmetic_degree_difference number_field_size_bound_1 arithmetic_growth_bound polynomial_index_count theta_table_size)
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (relation_term_weight_2 polynomial_complexity_bound_1 semilinear_degree_transfer)
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition.polynomial_elimination_reduction (meb_100 constant_mem_weight_filtration_zero mul_weight_filtration_mono mem_sup_mul_of_mem_right mul_mem_mul_weight_filtration
  mixed_powers_mem_filtration le_polynomial_complexity_bound)

namespace polynomial_relation_condition_7

section WittPolynomialWitness_1
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem pow_decomposition_mem_filtration {u v : Pol_101 K dep} {c : ℝ} (hu : u ∈ weight_filtration_1 p dep K 1 c) (wed_100 : v ∈ weight_filtration_1 p dep K 1 c) (g G : ℕ) :
    ∃ A B : Pol_101 K dep, (u + v) ^ (g + G) = u ^ g * A + v ^ G * B ∧ A ∈ weight_filtration_1 p dep K 1 (G * c) ∧
      B ∈ weight_filtration_1 p dep K 1 (g * c) := by
  set n := g + G with hn
  refine ⟨∑ i ∈ (Finset.range (n + 1)).filter (fun i => g ≤ i), (n.choose i) • (u ^ (i - g) * v ^ (n - i)),
    ∑ i ∈ (Finset.range (n + 1)).filter (fun i => ¬g ≤ i), (n.choose i) • (u ^ i * v ^ (n - i - G)), ?_, ?_, ?_⟩
  · rw [add_pow, ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun i => g ≤ i)]
    simp only [Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := (Finset.mem_filter.1 hi).2
      have e : u ^ i = u ^ g * u ^ (i - g) := by rw [← pow_add, Nat.add_sub_cancel' hi']
      rw [mul_smul_comm, nsmul_eq_mul, e]
      ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi1, norm_inv_two_mul_i_le_one⟩ := Finset.mem_filter.1 hi
      have h_le_6694 := Finset.mem_range.1 hi1
      have e : v ^ (n - i) = v ^ G * v ^ (n - i - G) := by rw [← pow_add]; congr 1; omega
      rw [mul_smul_comm, nsmul_eq_mul, e]
      ring
  · refine Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ (meb_100 (le_of_eq ?_)
      (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hu (i - g)) (pow_mem_weight_filtration_4 wed_100 (n - i))))
    have hi' := (Finset.mem_filter.1 hi).2
    have hi1 := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    rw [← add_mul, ← Nat.cast_add, show i - g + (n - i) = G by omega]
  · refine Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ (meb_100 (le_of_eq ?_)
      (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hu i) (pow_mem_weight_filtration_4 wed_100 (n - i - G))))
    have hi' := (Finset.mem_filter.1 hi).2
    rw [← add_mul, ← Nat.cast_add, show i + (n - i - G) = g by omega]

theorem weight_filtration_product_bound {N : Submodule K (Pol_101 K dep)} {a z b ρ φ ψ WittCoordinateLift E : Pol_101 K dep} {s : K} (hs : s ≠ 0)
    {K' G g : ℕ} {c Ψ : ℝ} (hΨ : 0 ≤ Ψ)
    (ha : a ∈ weight_filtration_1 p dep K 1 1) (hz : z ∈ weight_filtration_1 p dep K 1 1) (hb : b ∈ weight_filtration_1 p dep K 1 1)
    (hρ : ρ ∈ weight_filtration_1 p dep K 1 1) (hφ : φ ∈ weight_filtration_1 p dep K 1 1) (hψ : ψ ∈ weight_filtration_1 p dep K 1 Ψ) (h_loc_11712 : WittCoordinateLift ∈ weight_filtration_1 p dep K 1 c)
    (hzb : z * b + ρ * φ - algebraMap K (Pol_101 K dep) s ∈ N) (hφψ : φ - a ^ K' * ψ ∈ N)
    (hx : a ^ (K' * G) * E - b ^ g * WittCoordinateLift ∈ N * weight_filtration_1 p dep K 1 c)
    (hE : E ∈ (Submodule.span K {ψ ^ G} ⊔ N) * weight_filtration_1 p dep K 1 c) :
    WittCoordinateLift ∈ (Submodule.span K {φ ^ G} ⊔ N) *
      weight_filtration_1 p dep K 1 (c + 2 * g + 2 * G + K' * G + G * (K' + Ψ + 1)) := by
  rw [Submodule.sup_mul] at hE
  obtain ⟨y, hy, e, he, rfl⟩ := Submodule.mem_sup.1 hE
  obtain ⟨d, hd, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  set x := algebraMap K (Pol_101 K dep) s with hxs
  have h_loc_1984 : (0 : ℝ) ≤ K' * G := by positivity
  have h_loc_10210 : (0 : ℝ) ≤ G * (K' + Ψ + 1) := by positivity
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hne_106 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hu : z * b ∈ weight_filtration_1 p dep K 1 2 := by
    have := mul_mem_weight_filtration_add_2 hz hb
    norm_num at this
    exact this
  have wed_100 : ρ * φ ∈ weight_filtration_1 p dep K 1 2 := by
    have := mul_mem_weight_filtration_add_2 hρ hφ
    norm_num at this
    exact this
  obtain ⟨A, B, hAB, hA, hB⟩ := pow_decomposition_mem_filtration hu wed_100 g G
  have continuous_matrix_eq := geom_sum₂_mul x (z * b + ρ * φ) (g + G)
  have differential_eq := geom_sum₂_mul (a ^ K' * ψ) φ G
  set S₁ := ∑ i ∈ Finset.range (g + G), x ^ i * (z * b + ρ * φ) ^ (g + G - 1 - i)
  set S₂ := ∑ i ∈ Finset.range G, (a ^ K' * ψ) ^ i * φ ^ (G - 1 - i)
  have hsplit : x ^ (g + G) * WittCoordinateLift = (z * b + ρ * φ - x) * -(S₁ * WittCoordinateLift) +
      -((a ^ (K' * G) * (ψ ^ G * d + e) - b ^ g * WittCoordinateLift) * (z ^ g * A)) + e * (a ^ (K' * G) * (z ^ g * A)) +
      (φ - a ^ K' * ψ) * -(S₂ * (d * (z ^ g * A))) + φ ^ G * (d * (z ^ g * A) + ρ ^ G * (B * WittCoordinateLift)) := by
    rw [pow_mul]
    linear_combination (-WittCoordinateLift) * continuous_matrix_eq - (d * (z ^ g * A)) * differential_eq + WittCoordinateLift * hAB
  have h_loc_7019 : WittCoordinateLift = (s ^ (g + G))⁻¹ • (x ^ (g + G) * WittCoordinateLift) := by
    rw [Algebra.smul_def, ← mul_assoc, hxs, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hs), map_one,
      one_mul]
  have hx0 : x ∈ weight_filtration_1 p dep K 1 2 := meb_100 (by norm_num) (constant_mem_weight_filtration_zero 1 s)
  have hw : z * b + ρ * φ ∈ weight_filtration_1 p dep K 1 2 := add_mem hu wed_100
  have h_analytic_18 : z ^ g * A ∈ weight_filtration_1 p dep K 1 (g + G * 2) := by simpa using mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hz g) hA
  have haK : a ^ (K' * G) ∈ weight_filtration_1 p dep K 1 (K' * G) := by simpa using pow_mem_weight_filtration_4 ha (K' * G)
  have hC : (0 : ℝ) ≤ K' + Ψ + 1 := by positivity
  have h_mem_2496 : a ^ K' * ψ ∈ weight_filtration_1 p dep K 1 (K' + Ψ + 1) := by
    have h1 : a ^ K' ∈ weight_filtration_1 p dep K 1 K' := by simpa using pow_mem_weight_filtration_4 ha K'
    exact meb_100 (by linarith) (mul_mem_weight_filtration_add_2 h1 hψ)
  have hφ' : φ ∈ weight_filtration_1 p dep K 1 (K' + Ψ + 1) := meb_100 (by linarith [Nat.cast_nonneg (α := ℝ) K']) hφ
  have h_loc_19218 : ρ ^ G * (B * WittCoordinateLift) ∈ weight_filtration_1 p dep K 1 (G * 1 + (g * 2 + c)) := mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hρ G) (mul_mem_weight_filtration_add_2 hB h_loc_11712)
  rw [h_loc_7019, hsplit]
  refine Submodule.smul_mem _ _ (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_)
  · refine mem_sup_mul_of_mem_right _ _ (Submodule.mul_mem_mul hzb (meb_100 ?_ (neg_mem (mul_mem_weight_filtration_add_2
      (mixed_powers_mem_filtration (by norm_num) hx0 hw (g + G)) h_loc_11712))))
    push_cast
    linarith
  · exact mem_sup_mul_of_mem_right _ _ (neg_mem (mul_weight_filtration_mono _ (by linarith) (mul_mem_mul_weight_filtration _ hx h_analytic_18)))
  · exact mem_sup_mul_of_mem_right _ _ (mul_weight_filtration_mono _ (by linarith) (mul_mem_mul_weight_filtration _ he (mul_mem_weight_filtration_add_2 haK h_analytic_18)))
  · refine mem_sup_mul_of_mem_right _ _ (Submodule.mul_mem_mul hφψ (meb_100 ?_ (neg_mem (mul_mem_weight_filtration_add_2
      (mixed_powers_mem_filtration hC h_mem_2496 hφ' G) (mul_mem_weight_filtration_add_2 hd h_analytic_18)))))
    linarith
  · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (add_mem (meb_100 (by linarith) (mul_mem_weight_filtration_add_2 hd h_analytic_18)) (meb_100 (by linarith) h_loc_19218))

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
  simpa using w_arith.ridout_form_condition.NaturalScalarFamilyCondition.polynomial_substitution_law p K (block_index r m) m 1 2 (binary_witt_lift_1 p K r m) 1 γ Q zero_le_one
    (fun _ => zero_le_one) (fun i j hj => binary_witt_coeff_mem_filtration i hj) hQ

theorem idempotent_block_mem_filtration (y : SevenIndexConstraint r) : idempotent_block_polynomial p K r m y ∈ weight_filtration_1 p (block_index r m) K 1 1 := by
  have h := w_arith.ridout_form_condition.NaturalScalarFamilyCondition.is_polynomial_map_1.mem_weight_filtration_of_degree_le (p := p) (dep := block_index r m)
    (fun _ => Nat.succ_pos m) (X y : MvPolynomial (SevenIndexConstraint r) K) (n := 1) (totalDegree_X _).le
  rw [Nat.cast_one] at h
  exact h

theorem block_polynomial_mem_filtration :
    disjoint_average_norm_dist_bounds p (block_index r m) K (seven_index_polynomial K r) ∈ weight_filtration_1 p (block_index r m) K 1 (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) := by
  refine w_arith.ridout_form_condition.NaturalScalarFamilyCondition.is_polynomial_map_1.mem_weight_filtration_of_degree_le (fun _ => Nat.succ_pos m) _ ?_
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
      idempotent_block_polynomial p K r m SevenIndexConstraint.zeta * idempotent_block_polynomial p K r m SevenIndexConstraint.beta +
          idempotent_block_polynomial p K r m SevenIndexConstraint.complex_derivative_term * idempotent_block_polynomial p K r m SevenIndexConstraint.lead -
        algebraMap K _ (semilinear_degree_transfer p K m s₀) := by
  simp [witt_constraint_polynomials_1, witt_lift_of_bivariate_polynomial, idempotent_block_polynomial]

theorem idempotent_block_lead_difference (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    disjoint_average_norm_dist_bounds p (block_index r m) K (map (semilinear_degree_transfer p K m) (witt_constraint_polynomials_1 p K r K' g₀ θ s₀ n₀ M 3)) =
      idempotent_block_polynomial p K r m SevenIndexConstraint.lead - idempotent_block_polynomial p K r m SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ K' * disjoint_average_norm_dist_bounds p (block_index r m) K (seven_index_polynomial K r) := by
  simp [witt_constraint_polynomials_1, witt_lift_of_bivariate_polynomial, idempotent_block_polynomial, seven_index_polynomial]

end Relations

end polynomial_relation_condition_7

open polynomial_relation_condition_7 in
theorem witt_lift_mem_weighted_relation_span : polynomial_relation_condition_7 := by
  intro h_loc_16911 h_arg_10534 h_loc_15041 lattice_period_condition_holds q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ _ hδ hO
  classical
  set I := witt_relation_span p K r m k (witt_constraint_polynomials_1 p K r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M)
  set linear_independence_field_intersection := polynomial_complexity_bound_1 q r s l m κ
  set w := relation_term_weight_2 p (exponent_vector 2 (m + 1))
  have hcap := le_polynomial_complexity_bound (s := s) (l := l) (m := m) (κ := κ) hq hr
  have h_loc_3159 : (linear_independence_field_intersection : ℝ) + 2 * (scaled_arithmetic_degree_difference r s l m : ℕ) + 2 * (number_field_size_bound_1 s l m : ℕ) +
      (arithmetic_growth_bound q m : ℕ) * (number_field_size_bound_1 s l m : ℕ) +
      (number_field_size_bound_1 s l m : ℕ) * ((arithmetic_growth_bound q m : ℕ) + (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) + 1) ≤ 4 * linear_independence_field_intersection := by
    have h1 := (Nat.cast_le (α := ℝ)).2 hcap
    have h2 : (number_field_size_bound_1 s l m : ℝ) ≤ (number_field_size_bound_1 s l m : ℕ) * ((arithmetic_growth_bound q m : ℕ) + (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) + 1) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _)
        (by linarith [Nat.cast_nonneg (α := ℝ) (arithmetic_growth_bound q m), Nat.cast_nonneg (α := ℝ) ((r ^ 2 + 1) * r ^ 2)])
    push_cast at h1 h2 ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) κ, Nat.cast_nonneg (α := ℝ) (scaled_arithmetic_degree_difference r s l m),
      Nat.cast_nonneg (α := ℝ) (arithmetic_growth_bound q m * number_field_size_bound_1 s l m)]
  have val_151 : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold theta_table_size arithmetic_growth_bound
    exact Nat.one_le_iff_ne_zero.2 (by simp; omega)
  have hzb : idempotent_block_polynomial p K r m SevenIndexConstraint.zeta * idempotent_block_polynomial p K r m SevenIndexConstraint.beta +
      idempotent_block_polynomial p K r m SevenIndexConstraint.complex_derivative_term * idempotent_block_polynomial p K r m SevenIndexConstraint.lead - algebraMap K _ (semilinear_degree_transfer p K m s₀) ∈ I := by
    rw [← idempotent_block_zeta_product (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M]
    exact lattice_period_condition_holds p K r m k _ 2 val_151
  have hφψ : idempotent_block_polynomial p K r m SevenIndexConstraint.lead -
      idempotent_block_polynomial p K r m SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ arithmetic_growth_bound q m * disjoint_average_norm_dist_bounds p (block_index r m) K (seven_index_polynomial K r) ∈ I := by
    rw [← idempotent_block_lead_difference (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M]
    exact lattice_period_condition_holds p K r m k _ 3 val_151
  have hs : semilinear_degree_transfer p K m s₀ ≠ 0 := (hs₀.map (semilinear_degree_transfer p K m)).ne_zero
  have hRoot := polynomial_property_of_mv_polynomial polynomial_degree_bound_holds witt_component
  have h_le_2504 := multivariate_degree_of_block_factorization block_power_factorization_holds
  have shear_error_le_max : ∀ P' : Pol_101 K (exponent_vector 2 (m + 1)), P' ∈ witt_family_submodule p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
      ∀ N₀, P'.IsWeightedHomogeneous w N₀ → ∃ WittCoordinateLift : Pol_101 K (block_index r m),
        idempotent_block_polynomial p K r m SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ lifting_degree_bound q s l m * ev K _ (binary_witt_lift_1 p K r m) P' -
            idempotent_block_polynomial p K r m SevenIndexConstraint.beta ^ scaled_arithmetic_degree_difference r s l m * WittCoordinateLift ∈ I * weight_filtration_1 p (block_index r m) K 1 (linear_independence_field_intersection : ℝ) ∧
          WittCoordinateLift ∈ weight_filtration_1 p (block_index r m) K 1 (2 * linear_independence_field_intersection : ℝ) ∧
          (∀ τ : SevenIndexConstraint r → ℝ, (∀ x, 0 ≤ τ x) →
            WittCoordinateLift ∈ weight_filtration_1 p (block_index r m) K τ
              ((lifting_degree_bound q s l m + polynomial_index_count s l m) * family_evaluation q r τ - scaled_arithmetic_degree_difference r s l m * τ SevenIndexConstraint.beta)) ∧
          WittCoordinateLift ∈ (Submodule.span K {idempotent_block_polynomial p K r m SevenIndexConstraint.lead ^ number_field_size_bound_1 s l m} ⊔ I) *
            weight_filtration_1 p (block_index r m) K 1 (4 * linear_independence_field_intersection : ℝ) := by
    intro P' hP' N₀ hN₀
    obtain ⟨WittCoordinateLift, hx, h_loc_11712, hτ⟩ := h_arg_10534 w_arith.ridout_form_condition.NaturalScalarFamilyCondition.witt_atlas_criterion w_arith.ridout_form_condition.NaturalScalarFamilyCondition.weighted_polynomial_relation hRoot h_le_2504
      w_arith.ridout_form_condition.NaturalScalarFamilyCondition.polynomial_expansion_condition_holds_1 polynomial_coordinate_condition_holds w_arith.ridout_form_condition.polynomial_coprimality_property q s l m κ r k hq hr hl hk p K
      g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM P' N₀ hP' hN₀
    have hE := h_loc_15041 w_arith.ridout_form_condition.NaturalScalarFamilyCondition.witt_atlas_criterion w_arith.ridout_form_condition.NaturalScalarFamilyCondition.weighted_polynomial_relation hRoot h_le_2504 product_of_powers_divides
      w_arith.ridout_form_condition.polynomial_coprimality_property q s l m κ r k hq hr hl hk p K g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM P' N₀ hP' hN₀
    have hc0 : (0 : ℝ) ≤ linear_independence_field_intersection := Nat.cast_nonneg _
    refine ⟨WittCoordinateLift, hx, meb_100 (by linarith) h_loc_11712, hτ, ?_⟩
    exact mul_weight_filtration_mono _ (by linarith) (weight_filtration_product_bound (K' := arithmetic_growth_bound q m) (G := number_field_size_bound_1 s l m)
      (g := scaled_arithmetic_degree_difference r s l m) hs (Nat.cast_nonneg _) (idempotent_block_mem_filtration _) (idempotent_block_mem_filtration _) (idempotent_block_mem_filtration _) (idempotent_block_mem_filtration _)
      (idempotent_block_mem_filtration _) block_polynomial_mem_filtration h_loc_11712 hzb hφψ hx hE)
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

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
