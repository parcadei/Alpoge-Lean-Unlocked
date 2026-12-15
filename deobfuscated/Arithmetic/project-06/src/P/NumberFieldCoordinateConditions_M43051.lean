module
public import P.NumberFieldPolynomialHypothesis_M09399

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith
namespace NumberFieldMvPolynomial_2
open Ari_102 MvPolynomial NumberField

section House
variable {F : Type} [Field F] [NumberField F]

theorem mul_comp_group_hom (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem house_nonneg_1 (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _

theorem sum_mul_pow_eq_pow_mul_sum {α : Type} (s : Finset α) (f : α → F) : house (∑ a ∈ s, f a) ≤ ∑ a ∈ s, house (f a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _

theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp

theorem house_zero_2 : house (0 : F) = 0 := by
  unfold house
  simp

theorem bounded_field_representation_one : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this

theorem ten_101 (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using bounded_field_representation_one
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (mul_comp_group_hom _ _).trans (mul_le_mul_of_nonneg_right ih (house_nonneg_1 _))

end House

section Poly
variable {F : Type} [Field F] [NumberField F]

theorem integers_coe_eq_algebra_map (x : 𝓞 F) : (x : F) = algebraMap (𝓞 F) F x := rfl

def power_basis_variable (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)

def prime_family_weight (ι : Type) (d : ℕ) : ι × Fin d → (ι →₀ ℕ) := fun q => Finsupp.single q.1 1

theorem linear_form_weighted_homogeneous (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) :
    IsWeightedHomogeneous (prime_family_weight ι d) (power_basis_variable θ d l) (Finsupp.single l 1) := by
  unfold power_basis_variable
  apply IsWeightedHomogeneous.sum
  intro a _
  have := (isWeightedHomogeneous_C (prime_family_weight ι d) (θ ^ (a : ℕ))).mul (isWeightedHomogeneous_X (𝓞 F) (prime_family_weight ι d) (l, a))
  simpa [prime_family_weight] using this

theorem linear_form_homogeneous (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) : IsHomogeneous (power_basis_variable θ d l) 1 := by
  unfold power_basis_variable
  apply IsHomogeneous.sum
  intro a _
  exact isHomogeneous_C_mul_X _ _

theorem house_coeff_mul_linear_form_le (θ : 𝓞 F) (d : ℕ) {ι : Type} (P : MvPolynomial (ι × Fin d) (𝓞 F)) (H M : ℝ)
    (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M) (hP : ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H) (l : ι) (n : ι × Fin d →₀ ℕ) :
    house (((P * power_basis_variable θ d l).coeff n : 𝓞 F) : F) ≤ ((d : ℝ) * M ^ d) * H := by
  classical
  have hH : 0 ≤ H := (house_nonneg_1 _).trans (hP 0)
  have key : ∀ a : Fin d, house ((((P * (C (θ ^ (a : ℕ)) * X (l, a))).coeff n : 𝓞 F) : F)) ≤ M ^ d * H := by
    intro a
    rw [show P * (C (θ ^ (a : ℕ)) * X (l, a)) = C (θ ^ (a : ℕ)) * (P * X (l, a)) by ring, coeff_C_mul, coeff_mul_X']
    split_ifs with h
    · rw [integers_coe_eq_algebra_map, map_mul, map_pow, ← integers_coe_eq_algebra_map, ← integers_coe_eq_algebra_map]
      refine (mul_comp_group_hom _ _).trans (mul_le_mul ?_ (hP _) (house_nonneg_1 _) (by positivity))
      refine (ten_101 _ _).trans ((pow_le_pow_left₀ (house_nonneg_1 _) hM _).trans ?_)
      exact pow_le_pow_right₀ hM1 (le_of_lt a.isLt)
    · rw [mul_zero, integers_coe_eq_algebra_map, map_zero, house_zero_2]
      positivity
  unfold power_basis_variable
  rw [Finset.mul_sum, coeff_sum, integers_coe_eq_algebra_map, map_sum]
  refine (sum_mul_pow_eq_pow_mul_sum _ _).trans ?_
  refine (Finset.sum_le_sum (fun a _ => key a)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf
  exact le_refl _

end Poly

section Mono
variable {F : Type} [Field F] [NumberField F]

def power_basis_monomial (θ : 𝓞 F) (d : ℕ) {ι : Type} (m : ι →₀ ℕ) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  aeval (fun l : ι => power_basis_variable θ d l) (monomial m 1)

theorem substituted_monomial_zero (θ : 𝓞 F) (d : ℕ) {ι : Type} : power_basis_monomial θ d (0 : ι →₀ ℕ) = 1 := by
  unfold power_basis_monomial
  rw [aeval_monomial, Finsupp.prod_zero_index, map_one, one_mul]

theorem substituted_monomial_single_add (θ : 𝓞 F) (d : ℕ) {ι : Type} (a : ι) (b : ℕ) (f : ι →₀ ℕ) :
    power_basis_monomial θ d (Finsupp.single a b + f) = power_basis_variable θ d a ^ b * power_basis_monomial θ d f := by
  unfold power_basis_monomial
  rw [aeval_monomial, aeval_monomial, map_one, one_mul, one_mul,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 1
  exact Finsupp.prod_single_index (pow_zero _)

def Num_100 (θ : 𝓞 F) (d : ℕ) {ι : Type} (P : MvPolynomial (ι × Fin d) (𝓞 F)) (v : ι →₀ ℕ) (e : ℕ) (H : ℝ) : Prop :=
  IsWeightedHomogeneous (prime_family_weight ι d) P v ∧ IsHomogeneous P e ∧ ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H

theorem exponential_term_dominance (θ : 𝓞 F) (d : ℕ) {ι : Type} (M : ℝ) (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M)
    (P : MvPolynomial (ι × Fin d) (𝓞 F)) (v : ι →₀ ℕ) (e : ℕ) (H : ℝ) (hP : Num_100 θ d P v e H) (a : ι) (b : ℕ) :
    Num_100 θ d (power_basis_variable θ d a ^ b * P) (b • Finsupp.single a 1 + v) (b + e) (((d : ℝ) * M ^ d) ^ b * H) := by
  induction b with
  | zero => simpa using hP
  | succ b ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have e1 : power_basis_variable θ d a ^ (b + 1) * P = (power_basis_variable θ d a ^ b * P) * power_basis_variable θ d a := by ring
    rw [e1]
    refine ⟨?_, ?_, ?_⟩
    · have := h1.mul (linear_form_weighted_homogeneous θ d a)
      convert this using 1
      rw [succ_nsmul]
      abel
    · have := h2.mul (linear_form_homogeneous θ d a)
      convert this using 1
      omega
    · intro n
      have := house_coeff_mul_linear_form_le θ d _ _ M hM hM1 h3 a n
      refine this.trans (le_of_eq ?_)
      ring

theorem monomial_window_bound (θ : 𝓞 F) (d : ℕ) {ι : Type} (M : ℝ) (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M) (m : ι →₀ ℕ) :
    Num_100 θ d (power_basis_monomial θ d m) m (m.sum fun _ t => t) (((d : ℝ) * M ^ d) ^ (m.sum fun _ t => t)) := by
  classical
  induction m using Finsupp.induction with
  | zero =>
    rw [substituted_monomial_zero]
    refine ⟨isWeightedHomogeneous_one (𝓞 F) _, ?_, ?_⟩
    · simpa using (isHomogeneous_one (σ := ι × Fin d) (R := 𝓞 F))
    · intro n
      rw [coeff_one]
      split_ifs
      · simpa using bounded_field_representation_one
      · rw [integers_coe_eq_algebra_map, map_zero, house_zero_2]
        simp
  | single_add a b f ha hb ih =>
    rw [substituted_monomial_single_add]
    have := exponential_term_dominance θ d M hM hM1 _ _ _ _ ih a b
    have eval_sum_smul_basis : (Finsupp.single a b + f).sum (fun _ t => t) = b + f.sum (fun _ t => t) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    rw [eval_sum_smul_basis]
    refine ⟨?_, this.2.1, ?_⟩
    · convert this.1 using 1
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    · intro n
      refine (this.2.2 n).trans (le_of_eq ?_)
      ring

end Mono

section Main
variable {F : Type} [Field F] [NumberField F]

def integral_polynomial_coordinate_transform (θ : 𝓞 F) (d : ℕ) (Δ : ℤ) (k : ℕ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  aeval (fun l : ι => power_basis_variable θ d l) (exists_homogeneous_substitution (Δ : 𝓞 F) k P)

theorem homogeneous_substitution_succ {ι : Type} (Δ : 𝓞 F) (k : ℕ) (P : MvPolynomial ι (𝓞 F)) (hP : P.totalDegree ≤ k) :
    exists_homogeneous_substitution Δ (k + 1) P = C Δ * exists_homogeneous_substitution Δ k P := by
  unfold exists_homogeneous_substitution
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [C_mul_monomial]
  congr 1
  have h := (le_totalDegree hm).trans hP
  rw [show k + 1 - m.sum (fun _ t => t) = (k - m.sum (fun _ t => t)) + 1 by omega, pow_succ]
  ring

theorem substituted_monomial_weighted_homogeneous (θ : 𝓞 F) (d : ℕ) {ι : Type} (m : ι →₀ ℕ) : IsWeightedHomogeneous (prime_family_weight ι d) (power_basis_monomial θ d m) m :=
  (monomial_window_bound θ d (max 1 (house (θ : F))) (le_max_right _ _) (le_max_left _ _) m).1

theorem weighted_coefficient_identity (θ : 𝓞 F) (d : ℕ) (Δ : ℤ) (k : ℕ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) (n : ι × Fin d →₀ ℕ) :
    (integral_polynomial_coordinate_transform θ d Δ k P).coeff n = P.coeff (Finsupp.weight (prime_family_weight ι d) n) * (Δ : 𝓞 F) ^ (k - (Finsupp.weight (prime_family_weight ι d) n).sum fun _ t => t) *
      (power_basis_monomial θ d (Finsupp.weight (prime_family_weight ι d) n)).coeff n := by
  classical
  have h_loc_5629 : ∀ (m : ι →₀ ℕ) (c : 𝓞 F), aeval (fun l : ι => power_basis_variable θ d l) (monomial m c) = C c * power_basis_monomial θ d m := by
    intro m c
    unfold power_basis_monomial
    rw [aeval_monomial, aeval_monomial, map_one, one_mul, algebraMap_eq]
  unfold integral_polynomial_coordinate_transform exists_homogeneous_substitution
  rw [map_sum, coeff_sum]
  simp_rw [h_loc_5629, coeff_C_mul]
  have hz : ∀ m : ι →₀ ℕ, m ≠ Finsupp.weight (prime_family_weight ι d) n → (power_basis_monomial θ d m).coeff n = 0 := by
    intro m eva_108
    by_contra hc
    exact eva_108 (substituted_monomial_weighted_homogeneous θ d m hc).symm
  by_cases h0 : Finsupp.weight (prime_family_weight ι d) n ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.weight (prime_family_weight ι d) n)]
    · intro m _ eva_108
      rw [hz m eva_108, mul_zero]
    · intro h
      exact absurd h0 h
  · rw [Finset.sum_eq_zero]
    · rw [mem_support_iff, not_not] at h0
      rw [h0, zero_mul, zero_mul]
    · intro m hm
      have eva_108 : m ≠ Finsupp.weight (prime_family_weight ι d) n := by
        rintro rfl
        exact h0 hm
      rw [hz m eva_108, mul_zero]

theorem coeff_coordinate_sum {d : ℕ} {σ : Type} (T : MvPolynomial σ (𝓞 F)) (co : 𝓞 F →+ (Fin d → ℤ)) (b : Fin d) (n : σ →₀ ℕ) :
    (∑ n' ∈ T.support, monomial n' (co (T.coeff n') b)).coeff n = co (T.coeff n) b := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, map_zero, Pi.zero_apply]

theorem lift_growth_le (d k : ℕ) : k * primitiveElementConstant_1 d + k * d + k * d * primitiveElementConstant_1 d + primitiveElementConstant_1 d ≤ packing_polynomial_degree_bound_1 d k := by
  have hk : k ≤ (k + 2) ^ 2 := by nlinarith
  have val_151 : 1 ≤ (k + 2) ^ 2 := by nlinarith
  have hlo_173 : (d + 1) ^ 3 ≤ (d + 2) ^ 5 :=
    (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have exists_normalized_moment_derivative : d ≤ (d + 2) ^ 5 := by
    calc d ≤ d + 2 := by omega
      _ = (d + 2) ^ 1 := (pow_one _).symm
      _ ≤ (d + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have h_loc_19758 : d * (d + 1) ^ 3 ≤ (d + 2) ^ 5 := by
    calc d * (d + 1) ^ 3 ≤ (d + 2) * (d + 2) ^ 3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3)
      _ = (d + 2) ^ 4 := by ring
      _ ≤ (d + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have A1 : k * primitiveElementConstant_1 d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold primitiveElementConstant_1
    rw [show k * (16 * (d + 1) ^ 3) = 16 * (k * (d + 1) ^ 3) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk hlo_173)
  have A2 : k * d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) :=
    (Nat.mul_le_mul hk exists_normalized_moment_derivative).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have root_pairing_trichotomy_2 : k * d * primitiveElementConstant_1 d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold primitiveElementConstant_1
    rw [show k * d * (16 * (d + 1) ^ 3) = 16 * (k * (d * (d + 1) ^ 3)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk h_loc_19758)
  have derivative_independence : primitiveElementConstant_1 d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold primitiveElementConstant_1
    exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.mul_le_mul val_151 hlo_173))
  have E : packing_polynomial_degree_bound_1 d k = 128 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold packing_polynomial_degree_bound_1
    ring
  rw [E]
  generalize (k + 2) ^ 2 * (d + 2) ^ 5 = P at A1 A2 root_pairing_trichotomy_2 derivative_independence
  omega

end Main

section Final
variable {F : Type} [Field F] [NumberField F]

theorem log_house_substitution_coeff_le (d : ℕ) (k : ℕ) (θ : 𝓞 F) (Δ : ℤ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) (B : ℝ) (hB0 : 0 ≤ B)
    (exists_weighted_homogeneous_monic_relation : P.totalDegree ≤ k) (hB : ∀ a, Real.log (max 1 (house ((P.coeff a : 𝓞 F) : F))) ≤ B)
    (n : ι × Fin d →₀ ℕ) :
    Real.log (max 1 (house (((integral_polynomial_coordinate_transform θ d Δ k P).coeff n : 𝓞 F) : F))) ≤
      B + (k : ℝ) * derivation_finset_prod Δ + (k : ℝ) * (d + d * Real.log (max 1 (house (θ : F)))) := by
  set M := max 1 (house (θ : F)) with h_arg_5284
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : house (θ : F) ≤ M := le_max_right _ _
  have h_le_2254 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have mul_map_div_of_fixed : 0 ≤ derivation_finset_prod Δ := Real.log_nonneg (le_max_left _ _)
  by_cases hz : (integral_polynomial_coordinate_transform θ d Δ k P).coeff n = 0
  · rw [hz, integers_coe_eq_algebra_map, map_zero, house_zero_2, max_eq_left zero_le_one, Real.log_one]
    have : 0 ≤ (k : ℝ) * derivation_finset_prod Δ := mul_nonneg (Nat.cast_nonneg _) mul_map_div_of_fixed
    have : 0 ≤ (k : ℝ) * (d + d * Real.log M) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) h_le_2254))
    linarith
  set m := Finsupp.weight (prime_family_weight ι d) n with hm
  have hc := weighted_coefficient_identity θ d Δ k P n
  rw [← hm] at hc
  rw [hc] at hz ⊢
  have hρ : P.coeff m ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have uniform_intermediate_valuation_condition_1 : (m.sum fun _ t => t) ≤ k := (le_totalDegree (mem_support_iff.2 hρ)).trans exists_weighted_homogeneous_monic_relation
  set A := max 1 (house ((P.coeff m : 𝓞 F) : F)) with hA
  set D := max 1 |(Δ : ℝ)| with hD
  set E := ((d : ℝ) + 1) * M ^ d with hE
  have hA1 : 1 ≤ A := le_max_left _ _
  have hD1 : 1 ≤ D := le_max_left _ _
  have number_field_polynomial_4 : 1 ≤ E := by
    have : 1 ≤ M ^ d := one_le_pow₀ hM1
    have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    nlinarith
  have h1 : house ((P.coeff m : 𝓞 F) : F) ≤ A := le_max_right _ _
  have h2 : house (((Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) : 𝓞 F) : F) ≤ D ^ k := by
    rw [integers_coe_eq_algebra_map, map_pow, map_intCast]
    refine (ten_101 _ _).trans ((pow_le_pow_left₀ (house_nonneg_1 _) ((hint Δ).trans (le_max_right (1 : ℝ) _)) _).trans ?_)
    exact pow_le_pow_right₀ hD1 (Nat.sub_le _ _)
  have h3 : house (((power_basis_monomial θ d m).coeff n : 𝓞 F) : F) ≤ E ^ k := by
    refine ((monomial_window_bound θ d M hM hM1 m).2.2 n).trans ?_
    refine (pow_le_pow_left₀ (by positivity) ?_ _).trans (pow_le_pow_right₀ number_field_polynomial_4 uniform_intermediate_valuation_condition_1)
    have : (0 : ℝ) ≤ M ^ d := by positivity
    rw [hE]
    nlinarith
  have height_bound_prod : house (((P.coeff m * (Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) * (power_basis_monomial θ d m).coeff n : 𝓞 F)) : F) ≤
      A * D ^ k * E ^ k := by
    rw [integers_coe_eq_algebra_map, map_mul, map_mul, ← integers_coe_eq_algebra_map, ← integers_coe_eq_algebra_map, ← integers_coe_eq_algebra_map]
    refine (mul_comp_group_hom _ _).trans ?_
    refine mul_le_mul ?_ h3 (house_nonneg_1 _) (by positivity)
    refine (mul_comp_group_hom _ _).trans ?_
    exact mul_le_mul h1 h2 (house_nonneg_1 _) (by positivity)
  have exh_100 : Real.log (max 1 (house (((P.coeff m * (Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) * (power_basis_monomial θ d m).coeff n : 𝓞 F)) : F))) ≤
      Real.log A + k * Real.log D + k * Real.log E := by
    have hpos : 0 < A * D ^ k * E ^ k := by positivity
    refine (Real.log_le_log (by positivity) (max_le (by nlinarith [one_le_pow₀ (n := k) hD1, one_le_pow₀ (n := k) number_field_polynomial_4, mul_le_mul hA1 (one_le_pow₀ (n := k) hD1) zero_le_one (by linarith)]) height_bound_prod)).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
  have h_loc_10252 : Real.log A ≤ B := hB m
  have h_loc_1640 : Real.log E ≤ d + d * Real.log M := by
    rw [hE, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (d : ℝ) + 1 by positivity)
    linarith
  have h_le_8600 : Real.log D = derivation_finset_prod Δ := rfl
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left h_loc_1640 matrix_comparison_of_local_data
  rw [h_le_8600] at exh_100
  linarith

end Final

theorem prime_specialization_of_uniformizer : integral_polynomial_power_basis_expansion := by
  intro F _ _ d k θ f Δ co hT ι κ ρ B exists_weighted_homogeneous_monic_relation hB
  classical
  let T : κ → MvPolynomial (ι × Fin d) (𝓞 F) := fun i => integral_polynomial_coordinate_transform θ d Δ k (ρ i)
  refine ⟨fun q => ∑ n ∈ (T q.1).support, monomial n (co ((T q.1).coeff n) q.2), ?_, ?_, ?_⟩
  · intro q
    unfold totalDegree
    apply Finset.sup_le
    intro n hn
    rw [mem_support_iff, coeff_coordinate_sum] at hn
    have h_loc_13634 : (T q.1).coeff n ≠ 0 := fun h => hn (by rw [h, map_zero, Pi.zero_apply])
    have hc := weighted_coefficient_identity θ d Δ k (ρ q.1) n
    change (integral_polynomial_coordinate_transform θ d Δ k (ρ q.1)).coeff n ≠ 0 at h_loc_13634
    rw [hc] at h_loc_13634
    have hρ := left_ne_zero_of_mul (left_ne_zero_of_mul h_loc_13634)
    have hS := right_ne_zero_of_mul h_loc_13634
    have hh := (monomial_window_bound θ d (max 1 (house (θ : F))) (le_max_right _ _) (le_max_left _ _)
      (Finsupp.weight (prime_family_weight ι d) n)).2.1 hS
    have e1 : (n.sum fun _ e => e) = Finsupp.weight 1 n := by
      simp [Finsupp.weight_apply]
    rw [e1, hh]
    exact (le_totalDegree (mem_support_iff.2 hρ)).trans (exists_weighted_homogeneous_monic_relation q.1)
  · intro q n
    rw [coeff_coordinate_sum]
    refine (hT.coeff_le_log_house_add _ _).trans ?_
    have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB q.1 0)
    have h := log_house_substitution_coeff_le d k θ Δ (ρ q.1) B hB0 (exists_weighted_homogeneous_monic_relation q.1) (hB q.1) n
    have hX := one_le_fueter_polya_constant F
    have hc0 : (0 : ℝ) ≤ primitiveElementConstant_1 d := Nat.cast_nonneg _
    have hΔ := hT.derivation_prod_le_log_bound
    have hθ := hT.hθ
    have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hN : ((k * primitiveElementConstant_1 d + k * d + k * d * primitiveElementConstant_1 d + primitiveElementConstant_1 d : ℕ) : ℝ) ≤ (packing_polynomial_degree_bound_1 d k : ℝ) := by
      exact_mod_cast lift_growth_le d k
    push_cast at hN
    have ist_101 : (k : ℝ) * derivation_finset_prod Δ ≤ k * (primitiveElementConstant_1 d * fueter_polya_constant_1 F) := mul_le_mul_of_nonneg_left hΔ matrix_comparison_of_local_data
    have ite_101 : (k : ℝ) * (d * Real.log (max 1 (house (θ : F)))) ≤ k * (d * (primitiveElementConstant_1 d * fueter_polya_constant_1 F)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ has_matrix_derivative_at_ratio) matrix_comparison_of_local_data
    have ite_102 : (k : ℝ) * d ≤ k * d * fueter_polya_constant_1 F := by nlinarith [mul_nonneg matrix_comparison_of_local_data has_matrix_derivative_at_ratio]
    have fou_104 := mul_le_mul_of_nonneg_right hN (show (0 : ℝ) ≤ fueter_polya_constant_1 F by linarith)
    change Real.log (max 1 (house (((integral_polynomial_coordinate_transform θ d Δ k (ρ q.1)).coeff n : 𝓞 F) : F))) + primitiveElementConstant_1 d * fueter_polya_constant_1 F ≤ B + packing_polynomial_degree_bound_1 d k * fueter_polya_constant_1 F
    nlinarith
  · intro i
    rw [homogeneous_substitution_succ _ _ _ (exists_weighted_homogeneous_monic_relation i), map_mul, aeval_C, algebraMap_eq]
    change _ = C (Δ : 𝓞 F) * integral_polynomial_coordinate_transform θ d Δ k (ρ i)
    refine MvPolynomial.ext _ _ (fun n => ?_)
    rw [coeff_C_mul, hT.coord, coeff_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    show (C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F))
      (∑ n' ∈ (integral_polynomial_coordinate_transform θ d Δ k (ρ i)).support, monomial n' (co ((integral_polynomial_coordinate_transform θ d Δ k (ρ i)).coeff n') b))).coeff n = _
    rw [coeff_C_mul, coeff_map, coeff_coordinate_sum, eq_intCast, zsmul_eq_mul]
    ring

end NumberFieldMvPolynomial_2

theorem bounded_polynomial_family_estimate_1 : integral_polynomial_power_basis_expansion := NumberFieldMvPolynomial_2.prime_specialization_of_uniformizer

end w_arith
