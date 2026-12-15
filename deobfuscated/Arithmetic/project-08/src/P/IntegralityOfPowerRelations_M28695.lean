module
public import P.RatfuncPoleExpansion_M92800

@[expose] public section

namespace Corollaries_1

open WithZero

variable {L : Type} [Field L]

private def cubic_expression {R : Type} [CommRing R] (t s s1 a b v w : R) : R :=
  - t ^ 8 * s ^ 3 - 3 * t ^ 7 * s ^ 2 * w + t ^ 7 * s1 ^ 2 * b - 3 * t ^ 6 * s ^ 2 * v
    - 3 * t ^ 6 * s * w ^ 2 + t ^ 6 * s1 ^ 2 * a - 4 * t ^ 6 * s1 * b * w
    - 6 * t ^ 5 * s * v * w - 4 * t ^ 5 * s1 * a * w - 2 * t ^ 5 * s1 * b * v
    + 4 * t ^ 5 * b * w ^ 2 - t ^ 5 * w ^ 3 - 3 * t ^ 4 * s ^ 2 - 3 * t ^ 4 * s * v ^ 2
    + t ^ 4 * s1 ^ 2 - 2 * t ^ 4 * s1 * a * v + 4 * t ^ 4 * a * w ^ 2 + 4 * t ^ 4 * b * v * w
    - 3 * t ^ 4 * v * w ^ 2 - 6 * t ^ 3 * s * w + 2 * t ^ 3 * s1 * b - 4 * t ^ 3 * s1 * w
    + 4 * t ^ 3 * a * v * w + t ^ 3 * b * v ^ 2 - 3 * t ^ 3 * v ^ 2 * w - t ^ 2 * s * a
    - t ^ 2 * s * v + 2 * t ^ 2 * s1 * a - 2 * t ^ 2 * s1 * v + t ^ 2 * a * v ^ 2
    - 4 * t ^ 2 * b * w - t ^ 2 * v ^ 3 + t ^ 2 * w ^ 2 - 5 * t * a * w - 2 * t * b * v
    + 3 * t * v * w - 3 * s + 2 * s1 - 3 * a * v + 3 * v ^ 2

private lemma map_velu_expression {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (t s s1 a b v w : R) :
    φ (cubic_expression t s s1 a b v w) =
      cubic_expression (φ t) (φ s) (φ s1) (φ a) (φ b) (φ v) (φ w) := by
  simp only [cubic_expression, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]

private lemma ratfunc_x_sub_const_ne_zero (e : L) : (RatFunc.X - RatFunc.C e : RatFunc L) ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
  exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr (Polynomial.X_sub_C_ne_zero e)

open Classical in
private lemma infty_valuation_sub_const (e : L) :
    RatFunc.inftyValuation L (RatFunc.X - RatFunc.C e) = exp 1 := by
  have h : (RatFunc.X - RatFunc.C e : RatFunc L) =
      algebraMap (Polynomial L) (RatFunc L) (Polynomial.X - Polynomial.C e) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [h, RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation.polynomial _ (Polynomial.X_sub_C_ne_zero e),
    Polynomial.natDegree_X_sub_C]
  rfl

open Classical in
private lemma integrality_of_power_relations (e : L) :
    RatFunc.X / (RatFunc.X - RatFunc.C e) ∈ (RatFunc.inftyValuation L).integer := by
  rw [Valuation.mem_integer_iff, map_div₀, RatFunc.inftyValuation.X, infty_valuation_sub_const,
    div_self exp_ne_zero]

open Classical in
private lemma constant_mem_weighted_space (c : L) : RatFunc.C c ∈ (RatFunc.inftyValuation L).integer := by
  rw [Valuation.mem_integer_iff]
  by_cases hc : c = 0
  · simp [hc]
  · rw [RatFunc.inftyValuation.C _ hc]

open Classical in
private lemma inv_x_integral_at_infty : (RatFunc.X : RatFunc L)⁻¹ ∈ (RatFunc.inftyValuation L).integer := by
  rw [Valuation.mem_integer_iff, map_inv₀, RatFunc.inftyValuation.X, ← exp_neg]
  exact exp_le_exp.mpr (by norm_num)

private noncomputable def rational_coordinate_function (A B e : L) : RatFunc L :=
  RatFunc.C ((3 * e ^ 2 + A) * e ^ 2) * (RatFunc.X / (RatFunc.X - RatFunc.C e)) +
    RatFunc.C (2 * (e ^ 3 + A * e + B) * e) * (RatFunc.X / (RatFunc.X - RatFunc.C e)) *
      (RatFunc.X / (RatFunc.X - RatFunc.C e) + 1)

private noncomputable def rational_auxiliary_function (A B e : L) : RatFunc L :=
  -(RatFunc.C ((3 * e ^ 2 + A) * e ^ 2) * (RatFunc.X / (RatFunc.X - RatFunc.C e)) *
      (2 + RatFunc.X / (RatFunc.X - RatFunc.C e))) -
    RatFunc.C (4 * (e ^ 3 + A * e + B) * e) * (RatFunc.X / (RatFunc.X - RatFunc.C e)) *
      (1 + RatFunc.X / (RatFunc.X - RatFunc.C e) + (RatFunc.X / (RatFunc.X - RatFunc.C e)) ^ 2)

open Classical in
private lemma velu_remainder_integral (A B e : L) : rational_coordinate_function A B e ∈ (RatFunc.inftyValuation L).integer := by
  have hu := integrality_of_power_relations e
  unfold rational_coordinate_function
  exact Subring.add_mem _ (Subring.mul_mem _ (constant_mem_weighted_space _) hu)
    (Subring.mul_mem _ (Subring.mul_mem _ (constant_mem_weighted_space _) hu) (Subring.add_mem _ hu (Subring.one_mem _)))

open Classical in
private lemma velu_derivative_remainder_integral (A B e : L) :
    rational_auxiliary_function A B e ∈ (RatFunc.inftyValuation L).integer := by
  have hu := integrality_of_power_relations e
  have h2 : (2 : RatFunc L) ∈ (RatFunc.inftyValuation L).integer := by
    simp [Valuation.mem_integer_iff] at *
  unfold rational_auxiliary_function
  refine Subring.sub_mem _ (Subring.neg_mem _ ?_) ?_
  · exact Subring.mul_mem _ (Subring.mul_mem _ (constant_mem_weighted_space _) hu) (Subring.add_mem _ h2 hu)
  · exact Subring.mul_mem _ (Subring.mul_mem _ (constant_mem_weighted_space _) hu)
      (Subring.add_mem _ (Subring.add_mem _ (Subring.one_mem _) hu) (Subring.pow_mem _ hu 2))

private lemma velu_term_expansion (A B e : L) :
    RatFunc.C (3 * e ^ 2 + A) / (RatFunc.X - RatFunc.C e) +
        2 * RatFunc.C (e ^ 3 + A * e + B) / (RatFunc.X - RatFunc.C e) ^ 2 =
      RatFunc.C (3 * e ^ 2 + A) * RatFunc.X⁻¹ +
        RatFunc.C (5 * e ^ 3 + 3 * A * e + 2 * B) * RatFunc.X⁻¹ ^ 2 +
          RatFunc.X⁻¹ ^ 3 * rational_coordinate_function A B e := by
  have h1 : (RatFunc.X : RatFunc L) ≠ 0 := RatFunc.X_ne_zero
  have h2 := ratfunc_x_sub_const_ne_zero (L := L) e
  simp only [rational_coordinate_function, map_add, map_mul, map_pow, map_ofNat]
  field_simp
  ring

private lemma velu_derivative_expansion (A B e : L) :
    -RatFunc.C (3 * e ^ 2 + A) / (RatFunc.X - RatFunc.C e) ^ 2 -
        4 * RatFunc.C (e ^ 3 + A * e + B) / (RatFunc.X - RatFunc.C e) ^ 3 =
      -(RatFunc.C (3 * e ^ 2 + A) * RatFunc.X⁻¹ ^ 2) -
        2 * RatFunc.C (5 * e ^ 3 + 3 * A * e + 2 * B) * RatFunc.X⁻¹ ^ 3 +
          RatFunc.X⁻¹ ^ 4 * rational_auxiliary_function A B e := by
  have h1 : (RatFunc.X : RatFunc L) ≠ 0 := RatFunc.X_ne_zero
  have h2 := ratfunc_x_sub_const_ne_zero (L := L) e
  simp only [rational_auxiliary_function, map_add, map_mul, map_pow, map_ofNat]
  field_simp
  ring

private lemma velu_sum_expansion (A B : L) (p : ℕ) (x : ℕ → L) :
    weierstrass_rational_function A B p x = RatFunc.X +
      RatFunc.C (∑ k ∈ Finset.Ico 1 p, (3 * x k ^ 2 + A)) * RatFunc.X⁻¹ +
        RatFunc.C (∑ k ∈ Finset.Ico 1 p, (5 * x k ^ 3 + 3 * A * x k + 2 * B)) * RatFunc.X⁻¹ ^ 2 +
          RatFunc.X⁻¹ ^ 3 * ∑ k ∈ Finset.Ico 1 p, rational_coordinate_function A B (x k) := by
  unfold weierstrass_rational_function
  rw [map_sum, map_sum]
  rw [Finset.sum_congr rfl (fun k _ => velu_term_expansion A B (x k))]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma velu_derivative_sum_expansion (A B : L) (p : ℕ) (x : ℕ → L) :
    weierstrass_transform (weierstrass_rational_function A B p x) = 1 -
      RatFunc.C (∑ k ∈ Finset.Ico 1 p, (3 * x k ^ 2 + A)) * RatFunc.X⁻¹ ^ 2 -
        2 * RatFunc.C (∑ k ∈ Finset.Ico 1 p, (5 * x k ^ 3 + 3 * A * x k + 2 * B)) *
          RatFunc.X⁻¹ ^ 3 +
          RatFunc.X⁻¹ ^ 4 * ∑ k ∈ Finset.Ico 1 p, rational_auxiliary_function A B (x k) := by
  rw [ratfunc_pole_expansion, map_sum, map_sum]
  rw [Finset.sum_congr rfl (fun k _ => velu_derivative_expansion A B (x k))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma velu_error_identity (A B : L) (p : ℕ) (x : ℕ → L) :
    sequence_rational_function A B p x * RatFunc.X =
      cubic_expression RatFunc.X⁻¹ (∑ k ∈ Finset.Ico 1 p, rational_coordinate_function A B (x k))
        (∑ k ∈ Finset.Ico 1 p, rational_auxiliary_function A B (x k)) (RatFunc.C A) (RatFunc.C B)
        (RatFunc.C (∑ k ∈ Finset.Ico 1 p, (3 * x k ^ 2 + A)))
        (RatFunc.C (∑ k ∈ Finset.Ico 1 p, (5 * x k ^ 3 + 3 * A * x k + 2 * B))) := by
  have hA : RatFunc.C (weierstrass_a_expression A p x) =
      RatFunc.C A - 5 * RatFunc.C (∑ k ∈ Finset.Ico 1 p, (3 * x k ^ 2 + A)) := by
    simp only [weierstrass_a_expression, map_sub, map_mul, map_ofNat]
  have hB : RatFunc.C (weierstrass_ab_expression A B p x) =
      RatFunc.C B - 7 * RatFunc.C (∑ k ∈ Finset.Ico 1 p, (5 * x k ^ 3 + 3 * A * x k + 2 * B)) := by
    simp only [weierstrass_ab_expression, map_sub, map_mul, map_ofNat]
  rw [sequence_rational_function, hA, hB, velu_derivative_sum_expansion, velu_sum_expansion, weierstrass_rational_function_2]
  generalize ∑ k ∈ Finset.Ico 1 p, rational_coordinate_function A B (x k) = s
  generalize ∑ k ∈ Finset.Ico 1 p, rational_auxiliary_function A B (x k) = s1
  generalize RatFunc.C (∑ k ∈ Finset.Ico 1 p, (3 * x k ^ 2 + A)) = v
  generalize RatFunc.C (∑ k ∈ Finset.Ico 1 p, (5 * x k ^ 3 + 3 * A * x k + 2 * B)) = w
  have h1 : (RatFunc.X : RatFunc L) ≠ 0 := RatFunc.X_ne_zero
  unfold cubic_expression
  field_simp
  ring

open Classical in
private lemma velu_error_valuation_lt_one (A B : L) (p : ℕ) (x : ℕ → L) :
    RatFunc.inftyValuation L (sequence_rational_function A B p x) < 1 := by
  set O := (RatFunc.inftyValuation L).integer
  have hs : (∑ k ∈ Finset.Ico 1 p, rational_coordinate_function A B (x k)) ∈ O :=
    Subring.sum_mem _ (fun k _ => velu_remainder_integral A B (x k))
  have hs1 : (∑ k ∈ Finset.Ico 1 p, rational_auxiliary_function A B (x k)) ∈ O :=
    Subring.sum_mem _ (fun k _ => velu_derivative_remainder_integral A B (x k))
  have hH := map_velu_expression O.subtype ⟨_, inv_x_integral_at_infty⟩ ⟨_, hs⟩ ⟨_, hs1⟩ ⟨_, constant_mem_weighted_space A⟩ ⟨_, constant_mem_weighted_space B⟩
    ⟨_, constant_mem_weighted_space (∑ k ∈ Finset.Ico 1 p, (3 * x k ^ 2 + A))⟩
    ⟨_, constant_mem_weighted_space (∑ k ∈ Finset.Ico 1 p, (5 * x k ^ 3 + 3 * A * x k + 2 * B))⟩
  simp only [Subring.coe_subtype] at hH
  have hmem := (cubic_expression (R := O) ⟨_, inv_x_integral_at_infty⟩ ⟨_, hs⟩ ⟨_, hs1⟩ ⟨_, constant_mem_weighted_space A⟩ ⟨_, constant_mem_weighted_space B⟩
    ⟨_, constant_mem_weighted_space (∑ k ∈ Finset.Ico 1 p, (3 * x k ^ 2 + A))⟩
    ⟨_, constant_mem_weighted_space (∑ k ∈ Finset.Ico 1 p, (5 * x k ^ 3 + 3 * A * x k + 2 * B))⟩).2
  rw [hH, ← velu_error_identity, Valuation.mem_integer_iff, map_mul,
    RatFunc.inftyValuation.X] at hmem
  have hpos : (1 : ℤᵐ⁰) < exp 1 := by
    rw [← exp_zero]
    exact exp_lt_exp.mpr (by norm_num)
  by_contra has_independent_restrictions
  replace has_independent_restrictions := not_lt.mp has_independent_restrictions
  have := mul_le_mul' has_independent_restrictions (le_refl (exp (1 : ℤ)))
  rw [one_mul] at this
  exact absurd (lt_of_lt_of_le hpos (this.trans hmem)) (lt_irrefl _)

theorem num_degree_lt_denom_degree (A B : L) (p : ℕ) (x : ℕ → L) :
    (sequence_rational_function A B p x).num.degree < (sequence_rational_function A B p x).denom.degree := by
  classical
  have wed_100 := velu_error_valuation_lt_one A B p x
  by_cases h0 : sequence_rational_function A B p x = 0
  · rw [h0, RatFunc.num_zero, RatFunc.denom_zero, Polynomial.degree_zero, Polynomial.degree_one]
    exact WithBot.bot_lt_coe 0
  · rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero _ h0, exp_lt_one_iff,
      RatFunc.intDegree] at wed_100
    apply Polynomial.degree_lt_degree
    omega

end Corollaries_1
