module

public import P.LieWordFunctionalOfFiniteExtension_M74485

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateField Polynomial
open scoped WithZero

namespace IntermediateFieldArithmetic

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

omit [IsAlgClosed k] [Mie_100 k F] in
theorem linear_pow_dvd_of_valuation {Q : PadicComplexValuation k F} {y : F} {c : k}
    (hy : Q.1 (y - algebraMap k F c) = WithZero.exp (-1)) {p : k[X]} (hp : p ≠ 0) {e : ℕ}
    (he : Q.1 (aeval y p) ≤ WithZero.exp (-(e : ℤ))) : (X - C c) ^ e ∣ p := by
  obtain ⟨q, hpq, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp c
  rw [← le_rootMultiplicity_iff hp]
  have hlt : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have hy1 : Q.1 y ≤ 1 := by
    rw [← sub_add_cancel y (algebraMap k F c)]
    exact Q.1.map_add_le (hy ▸ hlt.le) (valuation_algebra_map_le_one_3 Q c)
  have hqc : q.eval c ≠ 0 := fun h => hq (dvd_iff_isRoot.2 h)
  have tangent_size_one_of_height_axioms : Q.1 (aeval y q) = 1 := by
    obtain ⟨r, hr⟩ : X - C c ∣ q - C (q.eval c) := dvd_iff_isRoot.2 (by simp)
    have e1 : aeval y q = algebraMap k F (q.eval c) + (y - algebraMap k F c) * aeval y r := by
      have := congrArg (aeval y) hr
      simp only [map_sub, map_mul, aeval_X, aeval_C] at this
      linear_combination this
    have hc1 : Q.1 (algebraMap k F (q.eval c)) = 1 := Q.2.2 _ hqc
    have hyr : Q.1 ((y - algebraMap k F c) * aeval y r) < 1 := by
      rw [map_mul, hy]
      exact mul_lt_one_of_lt_of_le hlt (valuation_aeval_le_one_of_le_one_1 Q hy1 r)
    rw [e1, Q.1.map_add_eq_of_lt_left (hc1.symm ▸ hyr), hc1]
  have wed_100 : Q.1 (aeval y p) = WithZero.exp (-(rootMultiplicity c p : ℤ)) := by
    conv_lhs => rw [hpq]
    rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_pow, hy, tangent_size_one_of_height_axioms, mul_one,
      ← WithZero.exp_nsmul]
    congr 1
    simp
  rw [wed_100, WithZero.exp_le_exp] at he
  omega

omit [IsAlgClosed k] [Mie_100 k F] in
theorem finite_valuation_polynomial_bound (S : Finset (PadicComplexValuation k F)) {y : F} {c : PadicComplexValuation k F → k}
    (hc : Set.InjOn c S) (hy : ∀ Q ∈ S, Q.1 (y - algebraMap k F (c Q)) = WithZero.exp (-1))
    (e : PadicComplexValuation k F → ℕ) {p : k[X]} (hp : p ≠ 0)
    (he : ∀ Q ∈ S, Q.1 (aeval y p) ≤ WithZero.exp (-(e Q : ℤ))) :
    ∑ Q ∈ S, e Q ≤ p.natDegree := by
  have hd : ∏ Q ∈ S, (X - C (c Q)) ^ e Q ∣ p :=
    Finset.prod_dvd_of_coprime (fun Q hQ Q' hQ' eva_108 =>
      (pairwise_coprime_X_sub_C (s := id) Function.injective_id
        fun h => eva_108 (hc hQ hQ' h)).pow)
      fun Q hQ => linear_pow_dvd_of_valuation (hy Q hQ) hp (he Q hQ)
  have := natDegree_le_of_dvd hd hp
  rw [natDegree_prod_of_monic _ _ fun Q _ => (monic_X_sub_C _).pow _] at this
  simpa using this

omit [IsAlgClosed k] [Mie_100 k F] in
theorem valuation_le_exp_neg_one_1 (P : PadicComplexValuation k F) {f : F} (hf : P.1 f < 1) :
    P.1 f ≤ WithZero.exp (-1) := by
  rcases eq_or_ne f 0 with rfl | pair_eq_code_of_equality
  · simp
  have := (P.valuation_factor_pos_of_finite pair_eq_code_of_equality).2 hf
  rw [P.valuation_eq_exp_neg_valuation_exponent pair_eq_code_of_equality, WithZero.exp_le_exp]
  omega

theorem exists_polynomial_approximation (b : PadicComplexValuation k F) {w : F} (hw : b.valuation_pow_degree_le_of_total_degree_le w = 1) (N : ℕ) {a : F}
    (ha : b.1 a ≤ 1) : ∃ (p : k[X]) (a' : F), b.1 a' ≤ 1 ∧ a = aeval w p + w ^ N * a' := by
  induction N with
  | zero => exact ⟨0, a, ha, by simp⟩
  | succ N ih =>
    obtain ⟨p, a', ha', e⟩ := ih
    have wei_121 : w ≠ 0 := fun h => by simp [h, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at hw
    refine ⟨p + C (b.ev a') * X ^ N, (a' - algebraMap k F (b.ev a')) / w, ?_, ?_⟩
    · have h1 := valuation_le_exp_neg_one_1 b (b.from_spec_eval_of_is_affine_open ha')
      rw [map_div₀, b.valuation_eq_exp_neg_valuation_exponent wei_121, hw]
      exact div_le_one_of_le₀ h1 zero_le
    · rw [e, map_add, map_mul, aeval_C, map_pow, aeval_X, pow_succ]
      field_simp
      ring

def descend_polynomial (b : PadicComplexValuation k F) (p : F[X]) : k[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), C (b.ev (p.coeff i)) * X ^ i

omit [IsAlgClosed k] [Mie_100 k F] in
theorem coeff_specialization (b : PadicComplexValuation k F) (p : F[X]) {i : ℕ} (hi : i ≤ p.natDegree) :
    (descend_polynomial b p).coeff i = b.ev (p.coeff i) := by
  simp only [descend_polynomial, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range, show i < p.natDegree + 1 by omega, ite_true]

omit [IsAlgClosed k] [Mie_100 k F] in
theorem reduction_nat_degree_le (b : PadicComplexValuation k F) (p : F[X]) :
    (descend_polynomial b p).natDegree ≤ p.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_X_pow_le _ _).trans (by simp at hi; omega)

section h_arg_14777

variable {x : F} [Mie_100 k k⟮x⟯]

theorem valuation_le_exp_neg_ramification (Q : PadicComplexValuation k F) {a : k⟮x⟯}
    (ha : ((adjoin_differential_lie_comparison x).exists_residue_specialization Q).1 a < 1) :
    Q.1 (a : F) ≤ WithZero.exp (-(adjoin_differential_lie_comparison x).e Q) := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  have h1 := (((adjoin_differential_lie_comparison x).exists_residue_specialization Q).valuation_factor_pos_of_finite a0).2 ha
  have h2 := (adjoin_differential_lie_comparison x).subgroup_invariant_map_injective Q a
  have he := (adjoin_differential_lie_comparison x).ramification_index_pos Q
  have h_ne_zero_369 : (adjoin_differential_lie_comparison x).φ a ≠ 0 := (_root_.map_ne_zero _).2 a0
  change Q.1 ((adjoin_differential_lie_comparison x).φ a) ≤ _
  rw [Q.valuation_eq_exp_neg_valuation_exponent h_ne_zero_369, WithZero.exp_le_exp, h2]
  nlinarith

theorem valuation_le_one_of_restriction (Q : PadicComplexValuation k F) {a : k⟮x⟯} (ha : ((adjoin_differential_lie_comparison x).exists_residue_specialization Q).1 a ≤ 1) :
    Q.1 (a : F) ≤ 1 :=
  (((adjoin_differential_lie_comparison x).spec_stalk_over_iff Q _).2 rfl a).2 ha

theorem valuation_reduction_error_le (Q : PadicComplexValuation k F) {p : k⟮x⟯[X]}
    (hp : ∀ i, ((adjoin_differential_lie_comparison x).exists_residue_specialization Q).1 (p.coeff i) ≤ 1) {y : F} (hy : Q.1 y ≤ 1) :
    Q.1 (aeval y p - aeval y (descend_polynomial ((adjoin_differential_lie_comparison x).exists_residue_specialization Q) p)) ≤
      WithZero.exp (-(adjoin_differential_lie_comparison x).e Q) := by
  set b := (adjoin_differential_lie_comparison x).exists_residue_specialization Q
  have e : aeval y p - aeval y (descend_polynomial b p) = ∑ i ∈ Finset.range (p.natDegree + 1),
      ((p.coeff i - algebraMap k k⟮x⟯ (b.ev (p.coeff i)) : k⟮x⟯) : F) * y ^ i := by
    rw [aeval_eq_sum_range, descend_polynomial, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def, ← sub_mul, AddSubgroupClass.coe_sub]
    rfl
  rw [e]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact (mul_le_mul' (valuation_le_exp_neg_ramification Q (b.from_spec_eval_of_is_affine_open (hp i))) (pow_le_one' hy _)).trans_eq
    (mul_one _)

variable (b : PadicComplexValuation k k⟮x⟯) {y : F} {c : PadicComplexValuation k F → k}
  (hc : Set.InjOn c ((adjoin_differential_lie_comparison x).exists_finite_field_parameters b).toFinset)
  (hy : ∀ Q, (adjoin_differential_lie_comparison x).exists_residue_specialization Q = b → Q.1 (y - algebraMap k F (c Q)) = WithZero.exp (-1))
include hc hy

omit [Mie_100 k F] hc in
theorem valuation_le_one_of_specialization (Q : PadicComplexValuation k F) (hQ : (adjoin_differential_lie_comparison x).exists_residue_specialization Q = b) : Q.1 y ≤ 1 := by
  rw [← sub_add_cancel y (algebraMap k F (c Q))]
  refine Q.1.map_add_le ?_ (valuation_algebra_map_le_one_3 Q _)
  rw [hy Q hQ, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

theorem specialization_order_bound {p : k⟮x⟯[X]} (hp : ∀ i, b.1 (p.coeff i) ≤ 1)
    (hr : descend_polynomial b p ≠ 0) (wed_100 : ∀ Q, (adjoin_differential_lie_comparison x).exists_residue_specialization Q = b →
      Q.1 (aeval y p) ≤ WithZero.exp (-(adjoin_differential_lie_comparison x).e Q)) :
    ((adjoin_differential_lie_comparison (k := k) x).finrank_adjoin_le_card_of_galois_labels : ℤ) ≤ p.natDegree := by
  set m := adjoin_differential_lie_comparison (k := k) x
  set S := (m.exists_finite_field_parameters b).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.exists_residue_specialization Q = b := (m.exists_finite_field_parameters b).mem_toFinset
  have key := finite_valuation_polynomial_bound S hc (fun Q hQ => hy Q (hS.1 hQ))
    (fun Q => (m.e Q).toNat) hr fun Q hQ => by
      have h1 := wed_100 Q (hS.1 hQ)
      have h2 := valuation_reduction_error_le Q (p := p) (by rw [hS.1 hQ]; exact hp)
        (valuation_le_one_of_specialization b hy Q (hS.1 hQ))
      rw [hS.1 hQ] at h2
      rw [Int.toNat_of_nonneg (m.ramification_index_pos Q).le]
      have := Valuation.map_sub_le Q.1 h1 h2
      rwa [sub_sub_cancel] at this
  rw [← ramification_index_eq_1 m b]
  have h3 := reduction_nat_degree_le b p
  calc ∑ Q ∈ S, m.e Q = ((∑ Q ∈ S, (m.e Q).toNat : ℕ) : ℤ) := by
        push_cast
        exact Finset.sum_congr rfl fun Q _ => (Int.toNat_of_nonneg (m.ramification_index_pos Q).le).symm
    _ ≤ p.natDegree := by exact_mod_cast key.trans h3

theorem order_of_degree_lt {p : k⟮x⟯[X]}
    (exists_weighted_homogeneous_monic_relation : (p.natDegree : ℤ) < (adjoin_differential_lie_comparison (k := k) x).finrank_adjoin_le_card_of_galois_labels)
    (wed_100 : ∀ Q, (adjoin_differential_lie_comparison x).exists_residue_specialization Q = b → Q.1 (aeval y p) ≤ 1) (i : ℕ) :
    b.1 (p.coeff i) ≤ 1 := by
  by_contra hi
  push Not at hi
  obtain ⟨j, h_loc_17545, hj⟩ := (Finset.range (p.natDegree + 1)).exists_max_image
    (fun i => b.1 (p.coeff i)) ⟨0, by simp⟩
  have hmax : ∀ i, b.1 (p.coeff i) ≤ b.1 (p.coeff j) := fun i => by
    by_cases h : i ≤ p.natDegree
    · exact hj i (Finset.mem_range.2 (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      exact zero_le
  set a := p.coeff j
  have harnack_imaginary_part : 1 < b.1 a := hi.trans_le (hmax i)
  have a0 : a ≠ 0 := fun h => by
    rw [h, map_zero] at harnack_imaginary_part
    exact not_lt_of_ge zero_le harnack_imaginary_part
  set p' := C a⁻¹ * p
  have hp' : ∀ i, b.1 (p'.coeff i) ≤ 1 := fun i => by
    rw [coeff_C_mul, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hmax i) zero_le
  have h_le_2070 : p'.natDegree = p.natDegree := natDegree_C_mul (inv_ne_zero a0)
  have hr : descend_polynomial b p' ≠ 0 := by
    intro h
    have := coeff_specialization b p' (i := j) (by rw [h_le_2070]; simp at h_loc_17545; omega)
    rw [h, coeff_zero, coeff_C_mul, inv_mul_cancel₀ a0, b.eval_eq_quadratic_remainder (a := 1) (by simp)] at this
    exact zero_ne_one this
  have hv' : ∀ Q, (adjoin_differential_lie_comparison x).exists_residue_specialization Q = b →
      Q.1 (aeval y p') ≤ WithZero.exp (-(adjoin_differential_lie_comparison x).e Q) := fun Q hQ => by
    have hlt : ((adjoin_differential_lie_comparison x).exists_residue_specialization Q).1 a⁻¹ < 1 := by
      rw [hQ, map_inv₀]
      exact inv_lt_one_of_one_lt₀ harnack_imaginary_part
    rw [map_mul, aeval_C, map_mul]
    exact (mul_le_mul' (valuation_le_exp_neg_ramification Q hlt) (wed_100 Q hQ)).trans_eq (mul_one _)
  have := specialization_order_bound b hc hy hp' hr hv'
  rw [h_le_2070] at this
  omega

end h_arg_14777

section Generator

variable {x : F} [Mie_100 k k⟮x⟯] (b : PadicComplexValuation k k⟮x⟯) {y : F} {c : PadicComplexValuation k F → k}
  (hc : Set.InjOn c ((adjoin_differential_lie_comparison x).exists_finite_field_parameters b).toFinset)
  (hy : ∀ Q, (adjoin_differential_lie_comparison x).exists_residue_specialization Q = b → Q.1 (y - algebraMap k F (c Q)) = WithZero.exp (-1))
include hc hy

theorem minpoly_integral_coeff_and_degree :
    (∀ i, b.1 ((minpoly k⟮x⟯ y).coeff i) ≤ 1) ∧
      ((minpoly k⟮x⟯ y).natDegree : ℤ) = (adjoin_differential_lie_comparison (k := k) x).finrank_adjoin_le_card_of_galois_labels := by
  set m := adjoin_differential_lie_comparison (k := k) x
  have : FiniteDimensional k⟮x⟯ F := valuation_field_identity_1 m
  have hyi : IsIntegral k⟮x⟯ y := .of_finite _ _
  set G := minpoly k⟮x⟯ y
  have h_measurable_43 : G.Monic := minpoly.monic hyi
  have has_matrix_derivative_at_ratio : 0 < G.natDegree := minpoly.natDegree_pos hyi
  have h_le_4336 : (G.natDegree : ℤ) ≤ m.finrank_adjoin_le_card_of_galois_labels := by
    have h1 : G.natDegree ≤ Module.finrank k⟮x⟯ F := minpoly.natDegree_le y
    have h2 : Module.finrank k⟮x⟯ F = m.finrank_adjoin_le_card_of_galois_labels := local_valuation_comparison_1 m
    omega
  have hp0 : (X ^ G.natDegree - G).natDegree < G.natDegree := by
    rcases eq_or_ne (X ^ G.natDegree - G) 0 with h | h
    · rw [h, natDegree_zero]
      exact has_matrix_derivative_at_ratio
    · rw [natDegree_lt_iff_degree_lt h]
      calc (X ^ G.natDegree - G).degree < (X ^ G.natDegree : k⟮x⟯[X]).degree :=
            degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree h_measurable_43.ne_zero])
              (pow_ne_zero _ X_ne_zero) (by rw [leadingCoeff_X_pow, h_measurable_43.leadingCoeff])
        _ = G.natDegree := degree_X_pow _
  have hc0 := order_of_degree_lt b hc hy (p := X ^ G.natDegree - G)
    (lt_of_lt_of_le (by exact_mod_cast hp0) h_le_4336)
    fun Q hQ => by
      rw [map_sub, minpoly.aeval, sub_zero, map_pow, aeval_X, map_pow]
      exact pow_le_one' (valuation_le_one_of_specialization b hy Q hQ) _
  have hG : ∀ i, b.1 (G.coeff i) ≤ 1 := fun i => by
    have e : G.coeff i = (X ^ G.natDegree : k⟮x⟯[X]).coeff i - (X ^ G.natDegree - G).coeff i := by
      rw [coeff_sub]
      ring
    rw [e]
    refine Valuation.map_sub_le _ ?_ (hc0 i)
    rw [coeff_X_pow]
    split_ifs <;> simp
  refine ⟨hG, le_antisymm h_le_4336 (specialization_order_bound b hc hy hG ?_ fun Q _ => ?_)⟩
  · intro h
    have := coeff_specialization b G (i := G.natDegree) le_rfl
    rw [h, coeff_zero, h_measurable_43.coeff_natDegree, b.eval_eq_quadratic_remainder (a := 1) (by simp)] at this
    exact zero_ne_one this
  · rw [minpoly.aeval, map_zero]
    exact zero_le

theorem adjoin_singleton_eq_top_2 : Algebra.adjoin k⟮x⟯ {y} = ⊤ := by
  have : FiniteDimensional k⟮x⟯ F := valuation_field_identity_1 (adjoin_differential_lie_comparison (k := k) x)
  have hyi : IsIntegral k⟮x⟯ y := .of_finite _ _
  have h1 : k⟮x⟯⟮y⟯ = ⊤ := IntermediateField.eq_of_le_of_finrank_eq le_top (by
    rw [IntermediateField.adjoin.finrank hyi, IntermediateField.finrank_top']
    have := (minpoly_integral_coeff_and_degree b hc hy).2
    have h2 : Module.finrank k⟮x⟯ F = (adjoin_differential_lie_comparison (k := k) x).finrank_adjoin_le_card_of_galois_labels :=
      local_valuation_comparison_1 (adjoin_differential_lie_comparison (k := k) x)
    omega)
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hyi.isAlgebraic, h1]
  rfl

end Generator

section Derivative

variable {x : F} [Mie_100 k k⟮x⟯]

theorem derivation_valuation_le {w : k⟮x⟯} (h_loc_15996 : valuation_tuple_condition k (w : F)) (Q : PadicComplexValuation k F)
    (hb : ((adjoin_differential_lie_comparison x).exists_residue_specialization Q).valuation_pow_degree_le_of_total_degree_le w = 1) {a : k⟮x⟯}
    (ha : ((adjoin_differential_lie_comparison x).exists_residue_specialization Q).1 a ≤ 1) :
    Q.1 (rat_func_derivation k Q.u (a : F)) ≤ Q.1 (rat_func_derivation k Q.u (w : F)) := by
  set δ := rat_func_derivation k Q.u
  set b := (adjoin_differential_lie_comparison x).exists_residue_specialization Q
  have h_loc_6396 : δ (w : F) ≠ 0 := (parameter_iff_derivation_ne_zero (padic_complex_valuation_bound Q)).1 h_loc_15996
  obtain ⟨p, a', ha', e⟩ := exists_polynomial_approximation b hb (Q.valuation_pow_degree_le_of_total_degree_le (δ (w : F))).toNat ha
  set N := (Q.valuation_pow_degree_le_of_total_degree_le (δ (w : F))).toNat
  have hcoe : (a : F) = aeval (w : F) p + (w : F) ^ N * (a' : F) := by
    have := congrArg (IntermediateField.val k⟮x⟯) e
    rwa [map_add, map_mul, map_pow, ← aeval_algHom_apply] at this
  have hreg : Q.1 (a' : F) ≤ 1 := valuation_le_one_of_restriction Q ha'
  have wei_121 : w ≠ 0 := fun h => by simp [h, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at hb
  have hw1 : Q.1 (w : F) ≤ WithZero.exp (-1) :=
    (valuation_le_exp_neg_ramification Q ((b.valuation_factor_pos_of_finite wei_121).1 (by omega))).trans
      (WithZero.exp_le_exp.2 (by have := (adjoin_differential_lie_comparison x).ramification_index_pos Q; omega))
  have h_loc_3062 : Q.1 (w : F) ≤ 1 :=
    hw1.trans (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
  have h_le_5601 : Q.1 ((w : F) ^ N) ≤ Q.1 (δ (w : F)) := by
    rw [map_pow, Q.valuation_eq_exp_neg_valuation_exponent h_loc_6396]
    calc Q.1 (w : F) ^ N ≤ WithZero.exp (-1) ^ N := pow_le_pow_left₀ zero_le hw1 N
      _ = WithZero.exp (-(N : ℤ)) := by rw [← WithZero.exp_nsmul]; simp
      _ ≤ WithZero.exp (-Q.valuation_pow_degree_le_of_total_degree_le (δ (w : F))) :=
        WithZero.exp_le_exp.2 (by have := Int.self_le_toNat (Q.valuation_pow_degree_le_of_total_degree_le (δ (w : F))); omega)
  have hN : Q.1 (N : F) ≤ 1 := by
    rw [← map_natCast (algebraMap k F)]
    exact valuation_algebra_map_le_one_3 Q _
  rw [hcoe, map_add, Derivation.leibniz, Derivation.map_aeval, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  refine Q.1.map_add_le ?_ (Q.1.map_add_le ?_ ?_)
  · rw [map_mul]
    exact (mul_le_mul' (valuation_aeval_le_one_of_le_one_1 Q h_loc_3062 _) le_rfl).trans_eq (one_mul _)
  · rw [map_mul]
    exact (mul_le_mul' h_le_5601 (valuation_derivation_le_one Q hreg)).trans_eq (mul_one _)
  · rw [map_mul, map_mul, map_mul, map_pow]
    calc _ ≤ 1 * (1 * (1 * Q.1 (δ (w : F)))) :=
          mul_le_mul' hreg (mul_le_mul' hN (mul_le_mul' (pow_le_one' h_loc_3062 _) le_rfl))
      _ = _ := by simp

omit [IsAlgClosed k] [Mie_100 k F] [Mie_100 k k⟮x⟯] in
theorem derivation_aeval_relation_1 (δ : Derivation k F F) (p : k⟮x⟯[X]) (y : F) :
    δ (aeval y p) - aeval y (derivative p) * δ y =
      ∑ i ∈ Finset.range (p.natDegree + 1), y ^ i * δ ((p.coeff i : k⟮x⟯) : F) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [map_sum, map_sum, derivative_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_C_mul_X_pow, map_mul (aeval y), map_mul (aeval y), aeval_C, aeval_C,
    map_pow (aeval y), aeval_X, Derivation.leibniz,
    Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, IntermediateField.algebraMap_apply,
    map_pow, aeval_X]
  ring

theorem integral_root_derivation_bound {w : k⟮x⟯} (h_loc_15996 : valuation_tuple_condition k (w : F)) (Q : PadicComplexValuation k F)
    (hb : ((adjoin_differential_lie_comparison x).exists_residue_specialization Q).valuation_pow_degree_le_of_total_degree_le w = 1) {p : k⟮x⟯[X]}
    (hp : ∀ i, ((adjoin_differential_lie_comparison x).exists_residue_specialization Q).1 (p.coeff i) ≤ 1) {y : F} (hy : Q.1 y ≤ 1)
    (hpy : aeval y p = 0) :
    Q.1 (aeval y (derivative p) * rat_func_derivation k Q.u y) ≤ Q.1 (rat_func_derivation k Q.u (w : F)) := by
  have e := derivation_aeval_relation_1 (rat_func_derivation k Q.u) p y
  rw [hpy, map_zero, zero_sub] at e
  rw [← Valuation.map_neg, e]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact (mul_le_mul' (pow_le_one' hy _) (derivation_valuation_le h_loc_15996 Q hb (hp i))).trans_eq
    (one_mul _)

end Derivative

end IntermediateFieldArithmetic
