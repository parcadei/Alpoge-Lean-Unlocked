module
public import P.DyadicScaleBounds_M53251

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

theorem local_pair_weighted_homogeneous_1 {a b d : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (w_arith.Roth_1.wt a b) Φ d) :
    (local_pair_of_polynomial p Φ).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) d := by
  intro m hm
  apply hΦ
  intro h0
  apply hm
  rw [local_pair_of_polynomial, coeff_map, h0, map_zero]

theorem weighted_homogeneous_kernel (a b : ℕ) (x : Fin 2 → ℤ) :
    IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (mem_span_bounded_kernel_vectors a b x) (a * b) := by
  have h1 : IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (C (x 1 ^ a) * X 0 ^ b : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (w_arith.Roth_1.wt a b) (x 1 ^ a)).mul
      ((isWeightedHomogeneous_X ℤ (w_arith.Roth_1.wt a b) (0 : Fin 2)).pow b)
    convert this using 1
    simp [w_arith.Roth_1.wt, mul_comm]
  have h2 : IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (C (x 0 ^ b) * X 1 ^ a : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (w_arith.Roth_1.wt a b) (x 0 ^ b)).mul
      ((isWeightedHomogeneous_X ℤ (w_arith.Roth_1.wt a b) (1 : Fin 2)).pow a)
    convert this using 1
    simp [w_arith.Roth_1.wt]
  rw [mem_span_bounded_kernel_vectors, ← mem_weightedHomogeneousSubmodule] at *
  exact Submodule.sub_mem _ h1 h2

theorem weighted_bound_const_mul {a b E w : ℕ} {g : local_pair_relation p} {f : auxiliary_coefficient_polynomial p}
    (hg : g.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) w) (hf : auxiliary_degree_condition p a b E f) :
    auxiliary_degree_condition p a b (E + w) (Polynomial.C g * f) := by
  intro j
  rw [Polynomial.coeff_C_mul]
  obtain ⟨h1, h2⟩ := hf j
  by_cases hj : E < p * (a + b) * j
  · rw [h2 hj, mul_zero]
    exact ⟨fun d hd => (hd (by simp)).elim, fun _ => rfl⟩
  · refine ⟨?_, fun h => by omega⟩
    have := hg.mul h1
    convert this using 1
    omega

theorem aux_transform_eq_zero {a b E : ℕ} (ha : 0 < a) {f : auxiliary_coefficient_polynomial p} (hf : auxiliary_degree_condition p a b E f) (hE : E < a) :
    auxiliary_polynomial_transform_3 p b f = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hc : ∀ j, j ≠ 0 → f.coeff j = 0 := by
    intro j hj
    apply (hf j).2
    have h1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    have h2 : a + b ≤ p * (a + b) := Nat.le_mul_of_pos_left _ hp
    have h3 : p * (a + b) ≤ p * (a + b) * j := Nat.le_mul_of_pos_right _ h1
    omega
  have hfC : f = Polynomial.C (f.coeff 0) := by
    ext j : 1
    rw [Polynomial.coeff_C]
    split_ifs with h
    · subst h; rfl
    · exact hc j h
  have hq := (hf 0).1
  have hd : pderiv 0 (f.coeff 0) = 0 := by
    rw [(f.coeff 0).as_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [pderiv_monomial]
    have hw := hq (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hw
    simp only [w_arith.Roth_1.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul,
      mul_zero, Nat.sub_zero] at hw
    have h0 : m 0 = 0 := by
      rcases Nat.eq_zero_or_pos (m 0) with h | h
      · exact h
      · exfalso
        have : a ≤ m 0 * a := Nat.le_mul_of_pos_left a h
        omega
    simp [h0]
  have key : ∀ q : local_pair_relation p, pderiv 0 q = 0 → auxiliary_polynomial_transform_3 p b (Polynomial.C q) = 0 := by
    intro q tan_101
    rw [auxiliary_polynomial_transform_3, Polynomial.sum_C_index (by simp), tan_101, Polynomial.derivative_C, mul_zero, sub_zero,
      Polynomial.monomial_zero_right]
  rw [hfC]
  exact key _ hd

private theorem iterate_auxiliary_transform (hN : polynomial_elimination_hypothesis_3) {a b E : ℕ} {f : auxiliary_coefficient_polynomial p} (hf : auxiliary_degree_condition p a b E f) (k : ℕ) :
    auxiliary_degree_condition p a b (E - k * a) ((auxiliary_polynomial_transform_3 p b)^[k] f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have e : E - (k + 1) * a = E - k * a - a := by rw [add_mul, one_mul, Nat.sub_sub]
    rw [e]
    exact (hN p a b (E - k * a) _ 0).1 ih

theorem degree_iterate_aux_transform_le (hN : polynomial_elimination_hypothesis_3) (b : ℕ) (f : auxiliary_coefficient_polynomial p) (k : ℕ) :
    ((auxiliary_polynomial_transform_3 p b)^[k] f).natDegree ≤ f.natDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ((hN p 0 b 0 _ 0).2.1) ih

theorem relation_iterate_aux_transform (hI : weighted_form_condition) {a b r : ℕ} {h : local_pair_relation p} {om Q : auxiliary_coefficient_polynomial p} (hom : local_pair_polynomial_condition p a b h om)
    (hQ : auxiliary_polynomial_relation p a b h om r Q) (k : ℕ) : auxiliary_polynomial_relation p a b h om (r - k) ((auxiliary_polynomial_transform_3 p b)^[k] Q) := by
  induction k with
  | zero => simpa using hQ
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← Nat.sub_sub]
    exact hI p a b (r - k) h om _ hom ih

theorem eval_local_pair (Φ : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ) :
    eval (fun j => (x j : preserves_product_and_polynomial p)) (local_pair_of_polynomial p Φ) = ((eval x Φ : ℤ) : preserves_product_and_polynomial p) := by
  rw [local_pair_of_polynomial, eval_map]
  have := eval₂_comp_left (Int.castRingHom (preserves_product_and_polynomial p)) (RingHom.id ℤ) x Φ
  simpa [Function.comp_def] using this.symm

end

theorem polynomial_estimate_of_prime_bounds (h_arg_13538 : binary_polynomial_condition_1) (h_arg_8628 : DyadicScaleBounds) (h_arg_7857 : polynomial_dimension_condition_8) (h_arg_4037 : polynomial_coefficient_condition_40)
    (h_arg_2348 : polynomial_substitution_condition_28) (h_arg_13422 : weighted_form_condition) (h_arg_2695 : multivariate_polynomial_estimate_9) (h_arg_9933 : polynomial_reduction_condition_39) (h_arg_6422 : polynomial_elimination_hypothesis_3)
    (h_arg_12420 : local_pair_condition_of_weighted_homogeneous) (h_arg_12911 : polynomial_elimination_condition_38) (h_arg_13567 : weighted_polynomial_condition_4) (h_arg_3800 : mvpoly_elimination_condition) (h_arg_10062 : constant_coeff_eq_lo_condition) : mvpoly_degree_condition := by
  intro p _ a b δ ν l m Φ x hΦ hlo_168 hν five_le_prime_1 hrel hdir hx
  have ha : 0 < a := hΦ.pos
  have hb : 0 < b := lt_of_lt_of_le hΦ.pos hΦ.le
  have hdvd : a * b ∣ δ := h_arg_13538 a b δ Φ hΦ
  have h_mem_1783 : δ < p := by
    have h1 : δ + ν + 2 ≤ (δ + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have polynomial_estimate_of_embedding_weights : b < p := by have := hΦ.exi_138; omega
  have h_lt_1110 : a * b < p := lt_of_le_of_lt (Nat.le_of_dvd (by have := hΦ.exi_138; omega) hdvd) h_mem_1783
  have h_ne_zero_926 : ¬ (p : ℤ) ∣ x 0 * x 1 := fun h => hx (h.mul_right _)
  have h_loc_3015 : local_pair_of_polynomial p Φ ≠ 0 := hlo_168.1.ne_zero
  obtain ⟨T, E, h_loc_16901, h_loc_18314, h_le_5862⟩ := h_arg_8628 a b δ ν p ha hΦ.le hΦ.eventually_distance_bound_of_rationality hΦ.exi_138 hdvd hν five_le_prime_1
  obtain ⟨Q₁, hQ₁, h_arg_11801, h_loc_10892, h_loc_15116⟩ :=
    h_arg_7857 p a b δ E T ν l m Φ ha hb hΦ.eventually_distance_bound_of_rationality hdvd h_mem_1783 hΦ.iso h_loc_3015 hrel hdir h_loc_18314
  have h_loc_2418 := h_arg_12420 p a b δ Φ l m hΦ.iso hrel hdir
  have h_loc_23870 := h_arg_12911 p a b x ha hb hΦ.eventually_distance_bound_of_rationality h_lt_1110 h_ne_zero_926
  have h_loc_22150 := h_arg_13567 p a b δ Φ x hΦ hlo_168 h_mem_1783 hx
  obtain ⟨i, exp_factor_le_scale_sq, h_mem_676, h_arg_8424⟩ : ∃ i, i ≤ p - 1 ∧
      auxiliary_polynomial_relation p a b (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) (auxiliary_coeff_poly p b (mem_span_bounded_kernel_vectors a b x)) i Q₁ ∧
      ∀ k, i < k → k ≤ p - 1 → ¬ auxiliary_polynomial_relation p a b (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) (auxiliary_coeff_poly p b (mem_span_bounded_kernel_vectors a b x)) k Q₁ := by
    classical
    let P : ℕ → Prop := fun k => auxiliary_polynomial_relation p a b (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) (auxiliary_coeff_poly p b (mem_span_bounded_kernel_vectors a b x)) k Q₁
    exact ⟨Nat.findGreatest P (p - 1), Nat.findGreatest_le _,
      Nat.findGreatest_spec (P := P) (Nat.zero_le _) (h_arg_2348 p a b _ _ Q₁ h_loc_23870),
      fun k hk analytic_bound_of_normalizer_reduction => Nat.findGreatest_is_greatest (P := P) hk analytic_bound_of_normalizer_reduction⟩
  have h_le_3913 : T ≤ (δ + ν + 2) ^ 3 := by
    have : T ≤ 2 * δ * T := Nat.le_mul_of_pos_left T (by have := hΦ.exi_138; omega)
    omega
  have h_mem_894 : Q₁.natDegree < p := by
    have : (δ + ν + 2) ^ 3 ≤ (δ + ν + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hlo_117 := h_arg_4037 p a b E Q₁.natDegree 2 ![local_pair_of_polynomial p Φ, local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)]
    ![residue_auxiliary_polynomial_1 p a b l m Φ, auxiliary_coeff_poly p b (mem_span_bounded_kernel_vectors a b x)] ![δ, a * b] ![p * ν, i] Q₁ ha hb polynomial_estimate_of_embedding_weights hQ₁ rfl h_mem_894 h_arg_11801
    (Fin.forall_fin_two.mpr ⟨⟨local_pair_weighted_homogeneous_1 hΦ.iso, h_loc_2418, h_loc_15116⟩,
      ⟨local_pair_weighted_homogeneous_1 (weighted_homogeneous_kernel a b x), h_loc_23870, h_mem_676⟩⟩)
    (by
      intro s t hst
      fin_cases s <;> fin_cases t
      · exact absurd rfl hst
      · exact h_loc_22150.symm
      · exact h_loc_22150
      · exact absurd rfl hst)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hlo_117
  obtain ⟨hi1, h_loc_3752⟩ := h_le_5862 Q₁.natDegree i h_loc_10892 hlo_117
  have hnot : ¬ auxiliary_polynomial_relation p a b (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) (auxiliary_coeff_poly p b (mem_span_bounded_kernel_vectors a b x)) (i + 1) Q₁ :=
    h_arg_8424 (i + 1) (Nat.lt_succ_self i) (by omega)
  have hz := h_arg_9933 p a b E i x Q₁ ha hb hΦ.eventually_distance_bound_of_rationality h_lt_1110 h_ne_zero_926 h_arg_11801 hi1 h_mem_676 hnot
  have house_zero_2 : ∀ f : auxiliary_coefficient_polynomial p, f = 0 → aeval_mem_and_val_eq p a b x f = 0 := by
    intro f hf
    have := h_arg_3800 p a b x 0
    rw [map_zero, map_zero] at this
    rw [hf, this]
  have h_le_1169 : i * a ≤ E := by
    by_contra hlt
    push_neg at hlt
    have hk : E / a < i := (Nat.div_lt_iff_lt_mul ha).mpr hlt
    have orbit_height : E - E / a * a < a := by
      have h1 := Nat.div_add_mod E a
      have h2 := Nat.mod_lt E ha
      rw [mul_comm] at h1
      omega
    have h0 : (auxiliary_polynomial_transform_3 p b)^[E / a + 1] Q₁ = 0 := by
      rw [Function.iterate_succ_apply']
      exact aux_transform_eq_zero ha (iterate_auxiliary_transform h_arg_6422 h_arg_11801 (E / a)) orbit_height
    have h_loc_6589 : auxiliary_polynomial_transform_3 p b 0 = 0 := by
      have h := (h_arg_6422 p a b 0 0 0).2.2.2
      simpa using h
    have : (auxiliary_polynomial_transform_3 p b)^[i] Q₁ = 0 := by
      have e : i = (i - (E / a + 1)) + (E / a + 1) := by omega
      rw [e, Function.iterate_add_apply, h0]
      exact Function.iterate_fixed h_loc_6589 _
    exact hz (house_zero_2 _ this)
  refine ⟨Polynomial.C (local_pair_of_polynomial p Φ ^ i) * (auxiliary_polynomial_transform_3 p b)^[i] Q₁, E - i * a + i * δ, T, ?_, h_loc_16901, ?_, ?_, ?_, ?_⟩
  · exact le_trans (Polynomial.natDegree_C_mul_le _ _)
      (le_trans (degree_iterate_aux_transform_le h_arg_6422 b Q₁ i) h_loc_10892)
  · have hw := (local_pair_weighted_homogeneous_1 (p := p) hΦ.iso).pow i
    rw [smul_eq_mul] at hw
    exact weighted_bound_const_mul hw (iterate_auxiliary_transform h_arg_6422 h_arg_11801 i)
  · have e1 : i * (δ - a) + i * a = i * δ := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by have := hΦ.exi_138; omega)]
    have e : E - i * a + i * δ = E + i * (δ - a) := by omega
    rw [e]
    exact h_loc_3752
  · have hip : i ≤ p * ν := le_trans (by omega) (Nat.le_mul_of_pos_right p hν)
    have h1 := relation_iterate_aux_transform h_arg_13422 h_loc_2418 h_loc_15116 i
    have h2 := h_arg_2695 p a b (p * ν - i) i (local_pair_of_polynomial p Φ) 1 _ _ h1
    rwa [mul_one, Nat.sub_add_cancel hip] at h2
  · have hC : aeval_mem_and_val_eq p a b x (Polynomial.C (local_pair_of_polynomial p Φ ^ i)) ≠ 0 := by
      rw [h_arg_3800, map_pow, eval_local_pair]
      refine pow_ne_zero _ ?_
      rw [Ne, CharP.intCast_eq_zero_iff (preserves_product_and_polynomial p) p]
      exact fun h => hx (Dvd.dvd.mul_left h _)
    have hmul : aeval_mem_and_val_eq p a b x (Polynomial.C (local_pair_of_polynomial p Φ ^ i) * (auxiliary_polynomial_transform_3 p b)^[i] Q₁) =
        aeval_mem_and_val_eq p a b x (Polynomial.C (local_pair_of_polynomial p Φ ^ i)) * aeval_mem_and_val_eq p a b x ((auxiliary_polynomial_transform_3 p b)^[i] Q₁) := by
      simp only [aeval_mem_and_val_eq, map_mul]
    rw [hmul]
    exact mul_ne_zero hC hz

end w_arith.Roth_1.NaturalScalarFamilyCondition
