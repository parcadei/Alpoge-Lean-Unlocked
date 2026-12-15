import P.ComapTrivialOrDiscrete_M85428
import P.ExistsUniversalSupportPolynomial_M76522

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1

namespace mv_polynomial_coordinate_condition

abbrev constant_arity_term (r m : ℕ) (y : SevenIndexConstraint r) : RelationTerm (block_index r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem block_polynomial_eq_pow (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : SevenIndexConstraint r) :
    idempotent_block_polynomial p K r m y = X (constant_arity_term r m y) ^ p ^ m := by
  simp [idempotent_block_polynomial, disjoint_average_norm_dist_bounds, exists_universal_support_polynomial, block_index, constant_arity_term]

theorem coordinate_pow_eq_monomial (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : SevenIndexConstraint r)
    (N : ℕ) :
    idempotent_block_polynomial p K r m y ^ N = monomial (Finsupp.single (constant_arity_term r m y) (p ^ m * N)) 1 := by
  rw [block_polynomial_eq_pow, ← pow_mul, X_pow_eq_monomial]

theorem weight_single_prime_pow (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : SevenIndexConstraint r) (N : ℕ)
    (ω : SevenIndexConstraint r → ℝ) :
    finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.single (constant_arity_term r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul]
  simp only [exists_monic_division_degree_bound, block_index]
  push_cast
  field_simp
  ring

end mv_polynomial_coordinate_condition

open mv_polynomial_coordinate_condition in
theorem polynomial_coordinate_condition_holds : mv_polynomial_coordinate_condition := by
  intro p _ K _ r m y N Q R ω γ hQ hmem
  rw [weight_filtration_1, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (constant_arity_term r m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, coordinate_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.single (constant_arity_term r m y) (p ^ m * N) + a) ≤ γ :=
      hmem (Finset.mem_coe.mpr hs)
  rw [support_partial_degree_add, weight_single_prime_pow] at exists_weighted_homogeneous_monic_relation
  show finrank_adjoin_le_card_of_galois_labels p ω a ≤ γ - N * ω y
  linarith

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (semilinear_degree_transfer)

namespace mapped_polynomial_mem_witt_relation_span

theorem witt_evaluation_transfer_coeff (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (SevenIndexConstraint r) (WittVector p K)) :
    disjoint_average_norm_dist_bounds p (block_index r m) K (map (semilinear_degree_transfer p K m) f) =
      (eval₂ (WittVector.map (C : K →+* Pol_101 K (block_index r m))) (exists_universal_support_polynomial p (block_index r m) K) f).coeff
          0 ^ p ^ m := by
  have : CharP (Pol_101 K (block_index r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (Pol_101 K (block_index r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (disjoint_average_norm_dist_bounds p (block_index r m) K).toRingHom.comp (map (semilinear_degree_transfer p K m)) =
      (iterateFrobenius (Pol_101 K (block_index r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (WittVector.map (C : K →+* Pol_101 K (block_index r m))) (exists_universal_support_polynomial p (block_index r m) K))) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun y => ?_)
    · simp [semilinear_degree_transfer, iterateFrobenius_def, WittVector.constantCoeff_apply, WittVector.map_coeff,
        MvPolynomial.algebraMap_eq]
    · simp [disjoint_average_norm_dist_bounds, iterateFrobenius_def, WittVector.constantCoeff_apply, block_index]
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      coe_eval₂Hom,
    iterateFrobenius_def, WittVector.constantCoeff_apply] at this
  exact this

theorem weight_single_prime_pow (p : ℕ) [Fact p.Prime] {ι : Type} (m : ℕ) (v : RelationTerm (fun _ : ι => m + 1))
    (wed_100 : v.1.2 = 0) : finrank_adjoin_le_card_of_galois_labels p (1 : ι → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [exists_monic_division_degree_bound, nsmul_eq_mul, Nat.cast_pow, wed_100, zero_add]
  field_simp
  ring

end mapped_polynomial_mem_witt_relation_span

open mapped_polynomial_mem_witt_relation_span in
theorem polynomial_coordinate_theorem : mapped_polynomial_mem_witt_relation_span := by
  intro p _ K _ _ r m k ρ j hk
  let v : RelationTerm (fun _ : Fin 5 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : Pol_101 K (fun _ : Fin 5 => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have exists_weighted_homogeneous_monic_relation := weight_single_prime_pow p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_filtration_iff_support (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact exists_weighted_homogeneous_monic_relation.ge
  · refine (mem_iff_support_weight_le (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [exists_weighted_homogeneous_monic_relation]
    exact_mod_cast hk
  · rw [witt_evaluation_transfer_coeff]
    simp only [AlgHom.toLinearMap_apply, map_pow, ev_variable]
    rfl

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open w_arith.ridout_form_condition (witt_family_submodule lifting_degree_bound scaled_arithmetic_degree_difference number_field_size_bound_1 arithmetic_growth_bound polynomial_index_count theta_table_size arithmetic_degree_bound_4 geometric_stage_bound
  witt_weight_submodule_1 polynomial_atlas_condition)
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (witt_atlas_condition polynomial_relation_hypothesis_3 polynomial_expansion_condition relation_term_weight_2 polynomial_complexity_bound_1 eval_polynomial_on_witt_lifts semilinear_degree_transfer)

namespace polynomial_relation_condition_2
open PolynomialSubstitution_16

section Misc
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem weight_eq_head_add_sum (a : Mat_100 (exponent_vector 2 (m + 1))) :
    finrank_adjoin_le_card_of_galois_labels p 1 a = (Finsupp.weight (relation_term_weight_2 p (exponent_vector 2 (m + 1))) a : ℝ) / p ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, relation_term_weight_2, exists_monic_division_degree_bound, Pi.one_apply, one_mul,
      smul_eq_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [exponent_vector]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
  ring

theorem exists_minimal_filtration_degree {P : Pol_101 K (exponent_vector 2 (m + 1))} {N₀ : ℕ}
    (hP : P.IsWeightedHomogeneous (relation_term_weight_2 p (exponent_vector 2 (m + 1))) N₀) :
    P ∈ weight_filtration_1 p _ K 1 ((N₀ : ℝ) / p ^ m) ∧
      ∀ D : ℕ, P ≠ 0 → P ∈ weight_filtration_1 p _ K 1 (D : ℝ) → N₀ ≤ p ^ m * D := by
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have exists_weighted_homogeneous_monic_relation : ∀ a ∈ P.support, finrank_adjoin_le_card_of_galois_labels p 1 a = (N₀ : ℝ) / p ^ m := fun a ha => by
    rw [weight_eq_head_add_sum, hP (mem_support_iff.1 ha)]
  refine ⟨mem_iff_support_weight_le.2 fun a ha => (exists_weighted_homogeneous_monic_relation a ha).le, fun D eva_108 hD => ?_⟩
  obtain ⟨a, ha⟩ : P.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.2 fun h => eva_108 (support_eq_empty.1 h)
  have h := mem_iff_support_weight_le.1 hD a ha
  rw [exists_weighted_homogeneous_monic_relation a ha, div_le_iff₀ hp0] at h
  exact_mod_cast (by linarith : (N₀ : ℝ) ≤ (p : ℝ) ^ m * D)

theorem generator_mem_weight_filtration_1 (ω : SevenIndexConstraint r → ℝ) (y : SevenIndexConstraint r) :
    idempotent_block_polynomial p K r m y ∈ weight_filtration_1 p (block_index r m) K ω (ω y) := by
  have h := mv_polynomial_coordinate_condition.coordinate_pow_eq_monomial p K r m y 1
  rw [pow_one] at h
  rw [h]
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), mv_polynomial_coordinate_condition.weight_single_prime_pow]
  simp

theorem evaluation_mem_weight_filtration {q : ℕ} {τ : SevenIndexConstraint r → ℝ} {h : MvPolynomial (Fin 2) K} {n : ℕ}
    (hh : h.IsHomogeneous n) :
    disjoint_average_norm_dist_bounds p (block_index r m) K (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] h) ∈
      weight_filtration_1 p (block_index r m) K τ (n * family_evaluation q r τ) := by
  rw [h.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := hh (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, map_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    AlgHom.commutes, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  refine mem_weight_filtration_mono_2 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (generator_mem_weight_filtration_1 τ SevenIndexConstraint.auxiliary_variable_polynomial_transform) (d 0))
    (pow_mem_weight_filtration_4 (generator_mem_weight_filtration_1 τ SevenIndexConstraint.exists_common_polynomial_denominator) (d 1))) ?_
  rw [← hw]
  push_cast
  nlinarith [auxiliary_value_le_family_evaluation (q := q) (τ := τ), denominator_le_family_evaluation (q := q) (τ := τ),
    (Nat.cast_nonneg (d 0) : (0 : ℝ) ≤ d 0), (Nat.cast_nonneg (d 1) : (0 : ℝ) ≤ d 1)]

theorem mul_mem_weight_filtration_add_1 {I : Submodule K (Pol_101 K (block_index r m))} {a b : ℝ} {x H : Pol_101 K (block_index r m)}
    (hx : x ∈ I * weight_filtration_1 p (block_index r m) K 1 a) (hH : H ∈ weight_filtration_1 p (block_index r m) K 1 b) :
    H * x ∈ I * weight_filtration_1 p (block_index r m) K 1 (a + b) := by
  refine Submodule.mul_induction_on hx (fun i hi n hn => ?_) (fun x y hx hy => ?_)
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [add_comm]; exact mul_mem_weight_filtration_add_2 hH hn)
  · rw [mul_add]
    exact add_mem hx hy

end Misc

section RankLevelSizeBounds

theorem mul_degree_le_lifting_degree {q s l m : ℕ} (hl : 5 * s + 2 ≤ l) : q * arithmetic_degree_bound_4 s l m ≤ lifting_degree_bound q s l m := by
  unfold arithmetic_degree_bound_4 polynomial_index_count lifting_degree_bound arithmetic_growth_bound number_field_size_bound_1
  have h : 2 * (l + s) ≤ 4 * (l - (2 * s + 1)) := by omega
  calc q * ((m + 1) * (2 * cross_ratios_in_subfield m * (l + s))) = q * (m + 1) * cross_ratios_in_subfield m * (2 * (l + s)) := by ring
    _ ≤ q * (m + 1) * cross_ratios_in_subfield m * (4 * (l - (2 * s + 1))) := Nat.mul_le_mul_left _ h
    _ = 4 * q * (m + 1) * (cross_ratios_in_subfield m * (l - (2 * s + 1))) := by ring

theorem arithmetic_margin_bound {r s l m : ℕ} (hr : 2 ≤ r) (hl : 5 * s + 2 ≤ l) :
    (scaled_arithmetic_degree_difference r s l m : ℝ) ≤
      ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * l - s * r) - (r + m + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  have h1 : (s + 1) * (r + 2) ≤ (r + 2 - 1) * l := by
    rw [show r + 2 - 1 = r + 1 by omega]
    nlinarith
  unfold scaled_arithmetic_degree_difference cross_ratios_in_subfield
  rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_mul, show r + 2 - 1 = r + 1 by omega]
  push_cast
  have key : (r : ℝ) + 2 + m + 1 ≤ 8 * ((m : ℝ) + 1) ^ 2 * ((r : ℝ) + 2) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      sq_nonneg (m : ℝ), mul_nonneg (sq_nonneg (m : ℝ)) (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      (Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  linarith [key]

theorem family_evaluation_one_le {q r : ℕ} (hq : 1 ≤ q) : family_evaluation q r 1 ≤ r + 1 := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  unfold family_evaluation
  simp only [Pi.one_apply, mul_one]
  refine max_le (by linarith) (max_le (by linarith) ?_)
  exact div_le_self (by linarith) hq'

theorem lifting_bound_le_complexity {q r s l m κ : ℕ} (hr : 2 ≤ r) :
    3 * q * (r + 1) * (arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m) ≤ polynomial_complexity_bound_1 q r s l m κ := by
  unfold polynomial_complexity_bound_1
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 48 * (r + 1) ≤ 100 * r ^ 4 := by nlinarith [pow_le_pow_left₀ (Nat.zero_le 2) hr 3]
  unfold theta_table_size
  have hle : arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m ≤
      arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound 1 q s l m κ (1 + 1) := by omega
  calc 3 * q * (r + 1) * (arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m) * 16
      = q * (48 * (r + 1)) * (arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m) := by ring
    _ ≤ q * (100 * r ^ 4) * (arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound 1 q s l m κ
        (1 + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) hle
    _ = 100 * 1 * q * r ^ 4 * (arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound 1 q s l m κ
        (1 + 1)) := by
      ring

end RankLevelSizeBounds

section absolute_valuation_condition_2

theorem lifting_degree_decomposition {q r s l m κ : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    (((m + 1) * ((q : ℝ) - 1) + 1) * family_evaluation q r 1 + m * (((q : ℝ) - 1) * family_evaluation q r 1) +
        (m + 1) * q) *
          (polynomial_index_count s l m : ℝ) +
        ((lifting_degree_bound q s l m - (q - 1) * arithmetic_degree_bound_4 s l m : ℕ) : ℝ) * family_evaluation q r 1 ≤
            polynomial_complexity_bound_1 q r s l m κ ∧
      (lifting_degree_bound q s l m + polynomial_index_count s l m : ℝ) * family_evaluation q r 1 ≤ polynomial_complexity_bound_1 q r s l m κ := by
  have hχ : family_evaluation q r 1 ≤ r + 1 := family_evaluation_one_le hq
  have h_le_4882 : 0 ≤ family_evaluation q r 1 := weight_bound_nonneg fun _ => zero_le_one
  have hcap : ((3 * q * (r + 1) * (arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m) : ℕ) : ℝ) ≤
      polynomial_complexity_bound_1 q r s l m κ := by
    exact_mod_cast lifting_bound_le_complexity hr
  have hK : ((lifting_degree_bound q s l m - (q - 1) * arithmetic_degree_bound_4 s l m : ℕ) : ℝ) ≤ lifting_degree_bound q s l m := by
    exact_mod_cast Nat.sub_le _ _
  have hC : (arithmetic_degree_bound_4 s l m : ℝ) = (m + 1) * polynomial_index_count s l m := by
    unfold arithmetic_degree_bound_4
    push_cast
    ring
  push_cast at hcap
  rw [hC] at hcap
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hD0 : (0 : ℝ) ≤ polynomial_index_count s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ lifting_degree_bound q s l m := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hX : (0 : ℝ) ≤ (m + 1) * q * (r + 1) := by positivity
  have e1 : ((m + 1) * ((q : ℝ) - 1) + 1) * family_evaluation q r 1 ≤ (m + 1) * q * (r + 1) := by
    have h : (m + 1) * ((q : ℝ) - 1) + 1 ≤ (m + 1) * q := by nlinarith
    calc _ ≤ ((m + 1) * q) * family_evaluation q r 1 := mul_le_mul_of_nonneg_right h h_le_4882
      _ ≤ (m + 1) * q * (r + 1) := mul_le_mul_of_nonneg_left hχ (by positivity)
  have e2 : m * (((q : ℝ) - 1) * family_evaluation q r 1) ≤ (m + 1) * q * (r + 1) := by
    have h : ((q : ℝ) - 1) * family_evaluation q r 1 ≤ q * (r + 1) := by nlinarith
    nlinarith
  have spe_100 : ((m : ℝ) + 1) * q ≤ (m + 1) * q * (r + 1) := by nlinarith
  have finite_prime_condition_of_max_valuation_diff : ((lifting_degree_bound q s l m - (q - 1) * arithmetic_degree_bound_4 s l m : ℕ) : ℝ) * family_evaluation q r 1 ≤
      lifting_degree_bound q s l m * (r + 1) :=
    mul_le_mul hK hχ h_le_4882 hK0
  constructor
  · calc _ ≤ (3 * ((m + 1) * q * (r + 1))) * (polynomial_index_count s l m : ℝ) + lifting_degree_bound q s l m * (r + 1) :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) hD0) finite_prime_condition_of_max_valuation_diff
      _ ≤ 3 * q * (r + 1) * ((m + 1) * polynomial_index_count s l m + lifting_degree_bound q s l m) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ r + 1))
              (by linarith : (0 : ℝ) ≤ 3 * q - 1)]
      _ ≤ polynomial_complexity_bound_1 q r s l m κ := hcap
  · calc (lifting_degree_bound q s l m + polynomial_index_count s l m : ℝ) * family_evaluation q r 1 ≤
          (lifting_degree_bound q s l m + polynomial_index_count s l m) * (r + 1) :=
          mul_le_mul_of_nonneg_left hχ (by positivity)
      _ ≤ 3 * q * (r + 1) * ((m + 1) * polynomial_index_count s l m + lifting_degree_bound q s l m) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ r + 1))
              (by linarith : (0 : ℝ) ≤ 3 * q - 1),
            mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) hm0,
            mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1))
                (by linarith : (0 : ℝ) ≤ 3 * q - 1),
            mul_nonneg (mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) hm0)
              (by linarith : (0 : ℝ) ≤ 3 * q - 1)]
      _ ≤ polynomial_complexity_bound_1 q r s l m κ := hcap

theorem index_count_le_of_table_size {q r s l m κ k : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r)
    (hk : theta_table_size 1 q r s l m κ ≤ k) :
    polynomial_index_count s l m ≤ k := by
  have h1 := lifting_bound_le_complexity (q := q) (s := s) (l := l) (m := m) (κ := κ) hr
  have h2 : polynomial_complexity_bound_1 q r s l m κ ≤ theta_table_size 1 q r s l m κ := Nat.div_le_self _ _
  have h3 : polynomial_index_count s l m ≤ arithmetic_degree_bound_4 s l m := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  have h4 : arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m ≤ 3 * q * (r + 1) * (arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega

end absolute_valuation_condition_2

end polynomial_relation_condition_2

open polynomial_relation_condition_2 PolynomialSubstitution_16 in
theorem polynomial_relation_condition_holds : polynomial_relation_condition_2 := by
  intro hInv hW hRoot h_le_2504 h_arg_2804 h_arg_661 h_loc_22416 q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀
      hn₀ hM P N₀
    hP hhom
  classical
  by_cases hP0 : P = 0
  · refine ⟨0, ?_, zero_mem _, fun τ _ => zero_mem _⟩
    simp [hP0]
  have hPdeg : P ∈ weight_filtration_1 p _ K 1 ((polynomial_index_count s l m : ℕ) : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + s))) = ((polynomial_index_count s l m : ℕ) : ℝ) := by
      unfold polynomial_index_count cross_ratios_in_subfield
      push_cast
      ring
    rwa [he] at h
  have hframe : ∀ v, P ∈ witt_weight_submodule_1 p K m (θ v) r
      (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * l - s * r)) := by
    intro v
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h v r (by omega) (by nlinarith)
  obtain ⟨h_loc_2631, h_loc_22298⟩ := exists_minimal_filtration_degree hhom
  have hN : N₀ ≤ p ^ m * polynomial_index_count s l m := h_loc_22298 _ hP0 hPdeg
  obtain ⟨c', hc'⟩ : ∃ c' : WittVector p K, c' * s₀ ^ r = 1 :=
    ⟨(↑hs₀.unit⁻¹ : WittVector p K) ^ r, by rw [← mul_pow, IsUnit.val_inv_mul, one_pow]⟩
  obtain ⟨Y, hY⟩ : ∃ Y : WittVector p (Pol_101 K (block_index r m)),
      Y = WittVector.map C c' * exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.beta ^ r * exists_universal_support_polynomial p
          (block_index r m) K SevenIndexConstraint.exists_quartic_duplication_matrix := ⟨_, rfl⟩
  have h_loc_16465 : ∀ τ : SevenIndexConstraint r → ℝ, (∀ x, 0 ≤ τ x) → witt_weight_bound p K r m τ (q * family_evaluation q r τ) Y :=
      fun τ hτ => by
    rw [hY]
    exact block_polynomial_weight_bound hW hτ hq c'
  have hsplit : eval_witt_bivariate p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C c' * witt_lift_of_constraints p K r m
          (witt_constraint_polynomials_1 p K r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M) 0 + Y := by
    have h1 : WittVector.map (C : K →+* Pol_101 K (block_index r m)) c' * WittVector.map C s₀ ^ r = 1 := by
      rw [← map_pow, ← map_mul, hc', map_one]
    rw [witt_bivariate_product_formula, hY]
    linear_combination (-eval_witt_bivariate p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) * h1
  choose w hw1 exists_norm_reduction h_le_4175 using fun v => exists_scaled_log_approximation (r := r) (m := m) hInv
      (witt_block_coordinate p K r m g₀ θ v)
  have h_mem_978 : ∀ v, witt_block_coordinate p K r m g₀ θ v ∈ block_witt_subring p K r m := fun v =>
    Subring.mul_mem _ (map_constant_mem_block_witt_subring g₀) (Subring.prod_mem _ fun u _ => Subring.sub_mem _
      (support_polynomial_mem_block_subring (by simp)) (Subring.mul_mem _ (map_constant_mem_block_witt_subring _) (support_polynomial_mem_block_subring (by simp))))
  have height_ratio_le : ∀ v, ∃ R, eval_polynomial_on_witt_lifts p K m P
      ![WittVector.teichmuller p ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) * exists_universal_support_polynomial p
          (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform,
        WittVector.map C (θ v) * (WittVector.teichmuller p
            ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform) + Y * w v]
      ![0, WittVector.map C c' * witt_lift_of_constraints p K r m
          (witt_constraint_polynomials_1 p K r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M) 0 * w v] =
        idempotent_block_polynomial p K r m SevenIndexConstraint.beta ^ scaled_arithmetic_degree_difference r s l m * R := by
    intro v
    have h_le_5722 : Y * w v = exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.beta ^ r *
        (WittVector.map C c' * exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.exists_quartic_duplication_matrix * w v) := by
      rw [hY]
      ring
    rw [h_le_5722]
    have hc : (witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        supported K {x : RelationTerm (block_index r m) | x ≠ block_relation_term_2 r m} :=
      Subalgebra.pow_mem _ (mem_block_witt_subring_iff.1 (h_mem_978 v) 0) _
    have hL := Subring.mul_mem _ (teichmuller_mem_block_witt_subring hc)
        (support_polynomial_mem_block_subring (p := p) (K := K) (r := r) (m := m)
      (l := SevenIndexConstraint.auxiliary_variable_polynomial_transform) (by simp))
    have hU := Subring.mul_mem _ (Subring.mul_mem _ (map_constant_mem_block_witt_subring c')
        (support_polynomial_mem_block_subring (p := p) (K := K)
      (r := r) (m := m) (l := SevenIndexConstraint.exists_quartic_duplication_matrix) (by simp))) (h_le_4175 v (h_mem_978 v))
    exact h_le_2504 p K r m (θ v) r _ P SevenIndexConstraint.beta _ _ _ (scaled_arithmetic_degree_difference r s l m) (hframe v) (arithmetic_margin_bound hr hl)
      fun j _ => ⟨distinguished_index_not_mem_vars hL j, distinguished_index_not_mem_vars hU j⟩
  choose R hR using height_ratio_le
  have tangent_size_one_of_height_axioms : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h_loc_23105 : ∀ τ : SevenIndexConstraint r → ℝ, (∀ x, 0 ≤ τ x) → ∀ v,
      ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * polynomial_index_count s l m - N₀) * R v ∈
        weight_filtration_1 p (block_index r m) K τ ((((q : ℝ) - 1) *
                ((m + 1) * (polynomial_index_count s l m : ℝ)) + polynomial_index_count s l m) *
          family_evaluation q r τ - scaled_arithmetic_degree_difference r s l m * τ SevenIndexConstraint.beta) := by
    intro τ hτ v
    have hy := witt_block_coordinate_weight (m := m) hW hτ hq g₀ θ v
    have exists_weighted_homogeneous_monic_relation := witt_weight_estimate hW h_arg_2804 hτ hq (θ v) hy
      (exists_norm_reduction v τ _ (mul_nonneg tangent_size_one_of_height_axioms (weight_bound_nonneg hτ)) hτ hy)
      (h_loc_16465 τ hτ) (witt_scalar_mul_weight hW hτ hq (arithmetic_growth_bound q m) c' g₀ θ s₀ n₀ M)
      P N₀ (polynomial_index_count s l m) h_loc_2631 hN
    refine h_arg_661 p K r m SevenIndexConstraint.beta (scaled_arithmetic_degree_difference r s l m) _ _ τ _ ?_ exists_weighted_homogeneous_monic_relation
    rw [hR v]
    ring
  have hg' : semilinear_degree_transfer p K m g₀ ≠ 0 := (hg₀.map (semilinear_degree_transfer p K m)).ne_zero
  have h_loc_10794 : Function.Injective fun v => semilinear_degree_transfer p K m (θ v) :=
      fun a b h => hθ (iterateFrobenius_inj K p m h)
  obtain ⟨hh, h_loc_12741, hsum⟩ := h_loc_22416 K q (arithmetic_degree_bound_4 s l m) (lifting_degree_bound q s l m) (semilinear_degree_transfer p K m g₀)
    (fun v => semilinear_degree_transfer p K m (θ v)) hq hg' h_loc_10794 (mul_degree_le_lifting_degree hl) (X 0 ^ lifting_degree_bound q s l m)
        (isHomogeneous_X_pow _ _)
  have h_loc_16210 : idempotent_block_polynomial p K r m SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ lifting_degree_bound q s l m = ∑ v, disjoint_average_norm_dist_bounds p (block_index r m) K
      (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] (hh v)) *
        (witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * polynomial_index_count s l m)) := by
    have h := congrArg (fun f => disjoint_average_norm_dist_bounds p (block_index r m) K
        (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] f)) hsum
    simp only [map_pow, map_sum, map_mul, aeval_X, Matrix.cons_val_zero, witt_semilinear_transfer] at h
    rw [idempotent_block_polynomial, h]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← pow_mul, arithmetic_degree_bound_4]
  obtain ⟨h_le_3987, h_le_4256⟩ := lifting_degree_decomposition (s := s) (l := l) (m := m) (κ := κ) hq hr
  have hKC : (q - 1) * arithmetic_degree_bound_4 s l m ≤ lifting_degree_bound q s l m :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (mul_degree_le_lifting_degree hl)
  have h_loc_10851 : ((lifting_degree_bound q s l m - (q - 1) * arithmetic_degree_bound_4 s l m : ℕ) : ℝ) =
      lifting_degree_bound q s l m - ((q : ℝ) - 1) * ((m + 1) * polynomial_index_count s l m) := by
    rw [Nat.cast_sub hKC, Nat.cast_mul, Nat.cast_sub hq]
    unfold arithmetic_degree_bound_4
    push_cast
    ring
  have h_loc_19114 : ∀ τ : SevenIndexConstraint r → ℝ, (∀ x, 0 ≤ τ x) →
      ∑ v, disjoint_average_norm_dist_bounds p (block_index r m) K (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] (hh v)) *
          (((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * polynomial_index_count s l
              m - N₀) * R v) ∈
        weight_filtration_1 p (block_index r m) K τ ((lifting_degree_bound q s l m + polynomial_index_count s l m) * family_evaluation q r τ -
          scaled_arithmetic_degree_difference r s l m * τ SevenIndexConstraint.beta) := by
    intro τ hτ
    refine Submodule.sum_mem _ fun v _ =>
        mem_weight_filtration_mono_2 (mul_mem_weight_filtration_add_2 (evaluation_mem_weight_filtration (q := q) (h_loc_12741 v)) (h_loc_23105 τ hτ v)) ?_
    rw [h_loc_10851]
    nlinarith
  refine ⟨_, ?_, mem_weight_filtration_mono_2 (h_loc_19114 1 fun _ => zero_le_one) ?_, h_loc_19114⟩
  · rw [h_loc_16210, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun v _ => ?_
    have hτ1 : ∀ l : SevenIndexConstraint r, (0 : ℝ) ≤ (1 : SevenIndexConstraint r → ℝ) l := fun _ => zero_le_one
    have hy := witt_block_coordinate_weight (m := m) hW hτ1 hq g₀ θ v
    have hw := exists_norm_reduction v 1 _ (mul_nonneg tangent_size_one_of_height_axioms (weight_bound_nonneg hτ1)) hτ1 hy
    obtain ⟨-, hL, hx1, -⟩ := witt_product_weight_bound hW hτ1 hq (θ v) hy hw (h_loc_16465 1 hτ1)
      (witt_scalar_mul_weight hW hτ1 hq (arithmetic_growth_bound q m) c' g₀ θ s₀ n₀ M)
    have h1 := hRoot p K r m k q g₀ θ v (witt_constraint_polynomials_1 p K r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M) 0 c' Y
        (w v) P N₀
      (polynomial_index_count s l m) _ _ (hw1 v) hsplit hhom hN (by exact_mod_cast index_count_le_of_table_size hq hr hk)
      (mul_nonneg (by nlinarith) (weight_bound_nonneg hτ1)) (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg tangent_size_one_of_height_axioms (weight_bound_nonneg hτ1))) hL hx1 hw
    have h2 := mul_mem_weight_filtration_add_1 h1 (evaluation_mem_weight_filtration (q := q) (τ := 1) (h_loc_12741 v))
    have h3 : disjoint_average_norm_dist_bounds p (block_index r m) K (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] (hh v)) *
        (witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * polynomial_index_count s l m)) *
          ev K (exponent_vector 2 (m + 1)) (binary_witt_lift_1 p K r m) P -
        idempotent_block_polynomial p K r m SevenIndexConstraint.beta ^ scaled_arithmetic_degree_difference r s l m *
          (disjoint_average_norm_dist_bounds p (block_index r m) K (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] (hh v)) *
            (((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * polynomial_index_count s l
                m - N₀) * R v)) =
        disjoint_average_norm_dist_bounds p (block_index r m) K (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] (hh v)) *
          ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * polynomial_index_count s l m)) *
            ev K (exponent_vector 2 (m + 1)) (binary_witt_lift_1 p K r m) P -
          ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * polynomial_index_count s l m - N₀) *
            eval_polynomial_on_witt_lifts p K m P
              ![WittVector.teichmuller p ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                  exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform,
                WittVector.map C (θ v) *
                    (WittVector.teichmuller p ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                  exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform) + Y * w v]
              ![0, WittVector.map C c' * witt_lift_of_constraints p K r m
                  (witt_constraint_polynomials_1 p K r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M) 0 *
                w v]) := by
      rw [hR v]
      ring
    rw [h3]
    refine SetLike.le_def.1 (mul_le_mul' le_rfl ?_) h2
    exact fun x hx => mem_weight_filtration_mono_2 hx h_le_3987
  · simp only [Pi.one_apply, mul_one]
    have : (0 : ℝ) ≤ scaled_arithmetic_degree_difference r s l m := Nat.cast_nonneg _
    linarith

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition

end
