import P.ExistsHomogeneousExtension_M82765

section

noncomputable section

namespace ExplicitBounds_1.ArithmeticCoefficients

open NumberField

open MvPolynomial

section Substitution

variable {F : Type} [Field F] {d : ℕ} {ι : Type}

private def power_basis_polynomial (θ : 𝓞 F) (d : ℕ) (l : ι) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)

private def relation_term_int_weight (ι : Type) (d : ℕ) (q : ι × Fin d) : ι →₀ ℕ := Finsupp.single q.1 1

private theorem weighted_homogeneous_coordinate (θ : 𝓞 F) (l : ι) :
    IsWeightedHomogeneous (relation_term_int_weight ι d) (power_basis_polynomial θ d l) (Finsupp.single l 1) :=
  IsWeightedHomogeneous.sum _ _ _ fun a _ =>
    (isWeightedHomogeneous_X (𝓞 F) _ (l, a)).C_mul _

private theorem aeval_monomial_weighted_homogeneous (θ : 𝓞 F) (m : ι →₀ ℕ) :
    IsWeightedHomogeneous (relation_term_int_weight ι d)
      (aeval (power_basis_polynomial θ d) (monomial m (1 : 𝓞 F))) m := by
  classical
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod]
  convert IsWeightedHomogeneous.prod m.support _ (fun l => m l • Finsupp.single l 1)
    fun l _ => (weighted_homogeneous_coordinate θ l).pow (m l)
  simp_rw [Finsupp.smul_single_one]
  exact (Finsupp.sum_single m).symm

private theorem homogeneous_extension_succ (Δ : 𝓞 F) {k : ℕ} {P : MvPolynomial ι (𝓞 F)}
    (hP : P.totalDegree ≤ k) : exists_homogeneous_extension Δ (k + 1) P = C Δ * exists_homogeneous_extension Δ k P := by
  unfold exists_homogeneous_extension
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [C_mul_monomial, Nat.sub_add_comm ((le_totalDegree hm).trans hP), pow_succ]
  ring_nf

private theorem scaled_polynomial_coeff_formula (θ Δ : 𝓞 F) (e : ℕ) (P : MvPolynomial ι (𝓞 F))
    (n : ι × Fin d →₀ ℕ) :
    (aeval (power_basis_polynomial θ d) (exists_homogeneous_extension Δ e P)).coeff n =
      P.coeff (n.weight (relation_term_int_weight ι d)) *
        Δ ^ (e - (n.weight (relation_term_int_weight ι d)).degree) *
        (aeval (power_basis_polynomial θ d)
          (monomial (n.weight (relation_term_int_weight ι d)) (1 : 𝓞 F))).coeff n := by
  classical
  have h_loc_5629 (m : ι →₀ ℕ) (c : 𝓞 F) : aeval (power_basis_polynomial θ d) (monomial m c) =
      C c * aeval (power_basis_polynomial θ d) (monomial m (1 : 𝓞 F)) := by
    rw [aeval_monomial, aeval_monomial, map_one, one_mul, algebraMap_eq]
  unfold exists_homogeneous_extension
  rw [map_sum, coeff_sum, Finset.sum_eq_single (n.weight (relation_term_int_weight ι d))]
  · rw [h_loc_5629, coeff_C_mul]
    rfl
  · intro m _ hm
    rw [h_loc_5629, coeff_C_mul]
    exact mul_eq_zero_of_right _
      ((aeval_monomial_weighted_homogeneous θ m).coeff_eq_zero n (Ne.symm hm))
  · intro hm
    rw [h_loc_5629, coeff_C_mul, notMem_support_iff.1 hm, zero_mul, zero_mul]

private theorem coordinate_weight_degree (n : ι × Fin d →₀ ℕ) :
    (n.weight (relation_term_int_weight ι d)).degree = n.degree := by
  induction n using Finsupp.induction_linear with
  | zero => simp
  | add => simp_all
  | single => simp [Finsupp.weight_apply, relation_term_int_weight]

variable [NumberField F]

private def integral_element_height (θ : 𝓞 F) (d : ℕ) : ℝ := (d + 1) * max 1 (house (θ : F)) ^ d

private theorem one_le_house_bound (θ : 𝓞 F) : 1 ≤ integral_element_height θ d :=
  one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (le_max_left _ _))

private theorem house_coordinate_mul_le (θ : 𝓞 F) {P : MvPolynomial (ι × Fin d) (𝓞 F)}
    {H : ℝ} (hP : ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H) (l : ι) (n : ι × Fin d →₀ ℕ) :
    house (((P * power_basis_polynomial θ d l).coeff n : 𝓞 F) : F) ≤ integral_element_height θ d * H := by
  classical
  have hH : 0 ≤ H := (house_nonneg _).trans (hP 0)
  have h_loc_5629 (a : Fin d) : house ((((P * (C (θ ^ (a : ℕ)) * X (l, a))).coeff n : 𝓞 F) : F)) ≤
      max 1 (house (θ : F)) ^ d * H := by
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X']
    split_ifs
    · push_cast
      refine (house_mul_le _ _).trans (mul_le_mul ?_ (hP _) (house_nonneg _) (by positivity))
      rw [house_pow]
      exact (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) a.isLt.le)
    · simpa [house] using by positivity
  unfold power_basis_polynomial integral_element_height
  rw [Finset.mul_sum, coeff_sum]
  push_cast
  refine (house_sum_le_sum_house _ _).trans ((Finset.sum_le_sum fun a _ => h_loc_5629 a).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (0 : ℝ) ≤ max 1 (house (θ : F)) ^ d * H := by positivity
  nlinarith

private theorem house_coordinate_pow_mul_le (θ : 𝓞 F) {P : MvPolynomial (ι × Fin d) (𝓞 F)}
    {H : ℝ} (hP : ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H) (l : ι) (b : ℕ) (n : ι × Fin d →₀ ℕ) :
    house (((power_basis_polynomial θ d l ^ b * P).coeff n : 𝓞 F) : F) ≤ integral_element_height θ d ^ b * H := by
  induction b generalizing n with
  | zero => simpa using hP n
  | succ b ih =>
    rw [pow_succ, mul_right_comm, pow_succ', mul_assoc (integral_element_height θ d)]
    exact house_coordinate_mul_le θ ih l n

private theorem house_monomial_le (θ : 𝓞 F) (m : ι →₀ ℕ) (n : ι × Fin d →₀ ℕ) :
    house (((aeval (power_basis_polynomial θ d) (monomial m (1 : 𝓞 F))).coeff n : 𝓞 F) : F) ≤
      integral_element_height θ d ^ m.degree := by
  classical
  induction m using Finsupp.induction generalizing n with
  | zero => simpa [coeff_one, house] using by split_ifs <;> simp
  | single_add l b m _ _ ih =>
    rw [← one_mul (1 : 𝓞 F), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow,
      aeval_X, map_add, Finsupp.degree_single, pow_add]
    exact house_coordinate_pow_mul_le θ ih l b n

private theorem log_house_aeval_le (θ : 𝓞 F) (Δ : ℤ) {k : ℕ}
    {P : MvPolynomial ι (𝓞 F)} {B : ℝ} (exists_weighted_homogeneous_monic_relation : P.totalDegree ≤ k)
    (hB : ∀ a, Real.log (max 1 (house ((P.coeff a : 𝓞 F) : F))) ≤ B) (n : ι × Fin d →₀ ℕ) :
    Real.log (max 1 (house
        (((aeval (power_basis_polynomial θ d) (exists_homogeneous_extension (Δ : 𝓞 F) k P)).coeff n : 𝓞 F) : F))) ≤
      B + k * (w_arith.derivation_finset_prod Δ + Real.log (integral_element_height θ d)) := by
  obtain ⟨m, hm⟩ : ∃ m, n.weight (relation_term_int_weight ι d) = m := ⟨_, rfl⟩
  set A := max 1 (house ((P.coeff m : 𝓞 F) : F))
  set D := max 1 |(Δ : ℝ)|
  have hA : 1 ≤ A := le_max_left _ _
  have hD : 1 ≤ D := le_max_left _ _
  have hE : 1 ≤ integral_element_height θ d := one_le_house_bound θ
  have hbound : house (((aeval (power_basis_polynomial θ d) (exists_homogeneous_extension (Δ : 𝓞 F) k P)).coeff n : 𝓞 F) :
      F) ≤ A * D ^ k * integral_element_height θ d ^ k := by
    rw [scaled_polynomial_coeff_formula, hm]
    rcases eq_or_ne (P.coeff m) 0 with h | h
    · simp only [h, zero_mul]
      simpa [house] using by positivity
    have uniform_intermediate_valuation_condition_1 : m.degree ≤ k := (le_totalDegree (mem_support_iff.2 h)).trans exists_weighted_homogeneous_monic_relation
    push_cast
    refine (house_mul_le _ _).trans (mul_le_mul ((house_mul_le _ _).trans
      (mul_le_mul (le_max_right _ _) ?_ (house_nonneg _) (by positivity)))
      ((house_monomial_le θ m n).trans (pow_le_pow_right₀ hE uniform_intermediate_valuation_condition_1))
      (house_nonneg _) (by positivity))
    rw [house_pow]
    exact (pow_le_pow_left₀ (house_nonneg _) (by simp [D]) _).trans
      (pow_le_pow_right₀ hD (Nat.sub_le _ _))
  calc Real.log (max 1 _) ≤ Real.log (A * D ^ k * integral_element_height θ d ^ k) :=
        Real.log_le_log (by positivity) (max_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hD)) (one_le_pow₀ hE)) hbound)
    _ = Real.log A + k * w_arith.derivation_finset_prod Δ + k * Real.log (integral_element_height θ d) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_pow, Real.log_pow, w_arith.derivation_finset_prod]
    _ ≤ B + k * (w_arith.derivation_finset_prod Δ + Real.log (integral_element_height θ d)) := by linarith [hB m]

end Substitution

theorem bounded_polynomial_family_estimate_1 {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F}
    {f : Polynomial ℤ} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} (hT : NumberFieldPresentation F d θ f Δ co)
    (k : ℕ) {ι κ : Type} (ρ : κ → MvPolynomial ι (𝓞 F)) (B : ℝ)
    (exists_weighted_homogeneous_monic_relation : ∀ i, (ρ i).totalDegree ≤ k)
    (hcoeff : ∀ i a, Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ B) :
    ∃ ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ, (∀ q, (ρ' q).totalDegree ≤ k) ∧
      (∀ q a, w_arith.derivation_finset_prod ((ρ' q).coeff a) ≤ B + homogeneous_extension_degree_bound d k * w_arith.translated_modular_norm.number_field_log_bound F) ∧
      ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
          (exists_homogeneous_extension (Δ : 𝓞 F) (k + 1) (ρ i)) := by
  classical
  have hL : 1 ≤ w_arith.translated_modular_norm.number_field_log_bound F := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this, show w_arith.translated_modular_norm.number_field_log_bound F = 1 + Real.log |(discr F : ℝ)| from
        rfl]
  have hC : (k * pairing_degree_bound d + k * d + k * d * pairing_degree_bound d +
      pairing_degree_bound d : ℝ) ≤ homogeneous_extension_degree_bound d k := by
    unfold pairing_degree_bound homogeneous_extension_degree_bound
    exact_mod_cast (by ring_nf; omega)
  have hE : Real.log (integral_element_height θ d) ≤ d + d * (pairing_degree_bound d *
      w_arith.translated_modular_norm.number_field_log_bound F) := by
    unfold integral_element_height
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < d + 1 by positivity),
      mul_le_mul_of_nonneg_left hT.log_height_le_of_place_bound (Nat.cast_nonneg d)]
  let T (i : κ) := aeval (power_basis_polynomial θ d) (exists_homogeneous_extension (Δ : 𝓞 F) k (ρ i))
  obtain ⟨ρ', h_loc_17569⟩ : ∃ ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ,
      ∀ q n, (ρ' q).coeff n = co ((T q.1).coeff n) q.2 :=
    ⟨fun q => ∑ n ∈ (T q.1).support, monomial n (co ((T q.1).coeff n) q.2), fun q n => by
      by_cases h : (T q.1).coeff n = 0 <;> simp [coeff_monomial, h]⟩
  refine ⟨ρ', fun q => ?_, fun q n => ?_, fun i => ?_⟩
  · refine Finset.sup_le fun n hn => ?_
    have h_loc_13634 : (T q.1).coeff n ≠ 0 := fun h => mem_support_iff.1 hn (by simp [h_loc_17569, h])
    rw [scaled_polynomial_coeff_formula] at h_loc_13634
    change n.degree ≤ k
    rw [← coordinate_weight_degree]
    exact (le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul (left_ne_zero_of_mul h_loc_13634)))).trans
      (exists_weighted_homogeneous_monic_relation q.1)
  · rw [h_loc_17569]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc w_arith.derivation_finset_prod (co ((T q.1).coeff n) q.2)
        ≤ B + k * (w_arith.derivation_finset_prod Δ + Real.log (integral_element_height θ d)) + pairing_degree_bound d *
            w_arith.translated_modular_norm.number_field_log_bound F :=
          by linarith [hT.integral_power_basis_relation ((T q.1).coeff n) q.2,
            log_house_aeval_le θ Δ (exists_weighted_homogeneous_monic_relation q.1) (hcoeff q.1) n]
      _ ≤ B + (k * pairing_degree_bound d + k * d + k * d * pairing_degree_bound d +
          pairing_degree_bound d) * w_arith.translated_modular_norm.number_field_log_bound F := by
          nlinarith [mul_le_mul_of_nonneg_left (add_le_add hT.bound_trans hE) hk,
            mul_le_mul_of_nonneg_left hL (mul_nonneg hk (Nat.cast_nonneg d))]
      _ ≤ B + homogeneous_extension_degree_bound d k * w_arith.translated_modular_norm.number_field_log_bound F := by gcongr
  · change _ = aeval (power_basis_polynomial θ d) _
    rw [homogeneous_extension_succ _ (exists_weighted_homogeneous_monic_relation i), map_mul, aeval_C, algebraMap_eq]
    refine MvPolynomial.ext _ _ fun n => ?_
    rw [coeff_C_mul, hT.mul_eq_sum_support_product, coeff_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [coeff_C_mul, coeff_map, h_loc_17569, eq_intCast, zsmul_eq_mul, mul_comm]

end ExplicitBounds_1.ArithmeticCoefficients
