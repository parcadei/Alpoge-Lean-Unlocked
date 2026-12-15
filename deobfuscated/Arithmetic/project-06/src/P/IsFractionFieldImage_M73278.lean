import P.NormKroneckerEqMul_M89961
import P.FgAdjoinAndIsTranscendenceBasis_M80410

noncomputable section
namespace w_arith.IntegralPoints_1
open Polynomial
open D (block_matrix_data block_matrix_eval DifferentialHeightData aeval_section_eq_inv_smul det_eq_vandermonde_sum)

namespace eval_ne_zero_char_prime

section
variable {K : Type} [Field K]

theorem finsupp_weight_bound {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : DifferentialHeightData a n u) {i j : ℕ} (hi : i ∈ u.support)
    (hj : j ∈ (u.coeff i).support) : ((j + a * i : ℕ) : ℤ) ≤ n := by
  have h1 := hu i (Polynomial.mem_support_iff.mp hi)
  have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast Polynomial.le_natDegree_of_mem_supp j hj
  push_cast
  linarith

theorem norm_integral_kernel_le {a N e d : ℕ} {n : ℤ} {u : K[X][X]} (hu : DifferentialHeightData a n u) (he : 2 * (N : ℤ) * n + d ≤ e) {i j : ℕ}
    (hi : i ∈ u.support) (hj : j ∈ (u.coeff i).support) : 2 * N * (j + a * i) + d ≤ e := by
  have h3 := finsupp_weight_bound hu hi hj
  have h4 : (2 * N : ℤ) * ((j + a * i : ℕ) : ℤ) ≤ 2 * N * n := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : ((2 * N * (j + a * i) + d : ℕ) : ℤ) ≤ e := by push_cast at h4 ⊢; linarith
  exact_mod_cast h5

theorem map_homogenization_eq_pow_mul {L : Type} [Field L] (f : block_matrix_data K →+* L) {a N e : ℕ} {n : ℤ} {u : K[X][X]} (hu : DifferentialHeightData a n u)
    (he : 2 * (N : ℤ) * n ≤ e) (hw : f (MvPolynomial.X (2, 0)) ≠ 0) :
    f (hom a N e u) = f (MvPolynomial.X (2, 0)) ^ e *
      aeval_section_eq_inv_smul (u.map (mapRingHom (f.comp MvPolynomial.C))) (f (MvPolynomial.X (0, 0)) / f (MvPolynomial.X (2, 0)) ^ (2 * N))
        (f (MvPolynomial.X (1, 0)) / f (MvPolynomial.X (2, 0)) ^ (2 * N * a)) := by
  rw [aeval_section_eq_inv_smul, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.eval_finset_sum,
    Finset.mul_sum, hom, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Polynomial.sum_def, map_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.coe_mapRingHom, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle := norm_integral_kernel_le (d := 0) hu (by simpa using he) hi hj
  obtain ⟨m, hm⟩ : ∃ m, e = m + 2 * N * (j + a * i) := ⟨e - 2 * N * (j + a * i), by omega⟩
  rw [hm, Nat.add_sub_cancel]
  simp only [map_mul, map_pow, RingHom.coe_comp, Function.comp_apply]
  rw [div_pow, div_pow, ← pow_mul, ← pow_mul]
  field_simp
  ring

theorem eval_split_polynomial_substitution {a N e : ℕ} {n : ℤ} {u : K[X][X]} (hu : DifferentialHeightData a n u) (he : 2 * (N : ℤ) * n ≤ e)
    (ξ : Fin 3 × Fin 2 → K) (hw : ξ (2, 0) ≠ 0) :
    MvPolynomial.eval ξ (hom a N e u) =
      ξ (2, 0) ^ e * aeval_section_eq_inv_smul u (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) := by
  have h := map_homogenization_eq_pow_mul (MvPolynomial.eval ξ) hu he (by simpa using hw)
  have hc : (MvPolynomial.eval ξ).comp MvPolynomial.C = RingHom.id K := by ext; simp
  rw [hc, Polynomial.mapRingHom_id, Polynomial.map_id] at h
  simpa using h

theorem weighted_homogeneous_extended_weights (p : ℕ) {a N e : ℕ} {n : ℤ} {u : K[X][X]} (hu : DifferentialHeightData a n u)
    (he : 2 * (N : ℤ) * n ≤ e) : (hom a N e u).IsWeightedHomogeneous (norm_kronecker_eq_mul (exponent_triple a N) p) e := by
  rw [hom, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have hle := norm_integral_kernel_le (d := 0) hu (by simpa using he) hi hj
  obtain ⟨m, hm⟩ : ∃ m, e = m + 2 * N * (j + a * i) := ⟨e - 2 * N * (j + a * i), by omega⟩
  have hx : ∀ (v : Fin 3 × Fin 2) (k : ℕ),
      ((MvPolynomial.X v : block_matrix_data K) ^ k).IsWeightedHomogeneous (norm_kronecker_eq_mul (exponent_triple a N) p) (k * norm_kronecker_eq_mul (exponent_triple a N) p v) :=
    fun v k => (MvPolynomial.isWeightedHomogeneous_X K _ v).pow k
  have := (((MvPolynomial.isWeightedHomogeneous_C (norm_kronecker_eq_mul (exponent_triple a N) p) ((u.coeff i).coeff j)).mul
    (hx (0, 0) j)).mul (hx (1, 0) i)).mul (hx (2, 0) m)
  rw [hm, Nat.add_sub_cancel]
  convert this using 1
  simp only [norm_kronecker_eq_mul, exponent_triple]
  simp
  ring

theorem variable_pow_dvd_hom {a N e d : ℕ} {n : ℤ} {u : K[X][X]} (hu : DifferentialHeightData a n u) (he : 2 * (N : ℤ) * n + d ≤ e) :
    (MvPolynomial.X (2, 0) : block_matrix_data K) ^ d ∣ hom a N e u := by
  rw [hom, Polynomial.sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  rw [Polynomial.sum_def]
  refine Finset.dvd_sum fun j hj => ?_
  have hle := norm_integral_kernel_le hu he hi hj
  exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _

theorem eq_zero_of_eventually_val_zero (a N e : ℕ) : hom a N e (0 : K[X][X]) = 0 := by simp [hom]

theorem hom_add_1 (a N e : ℕ) (u v : K[X][X]) : hom a N e (u + v) = hom a N e u + hom a N e v := by
  unfold hom
  refine Polynomial.sum_add_index _ _ _ (fun i => by simp) fun i c₁ c₂ => ?_
  exact Polynomial.sum_add_index _ _ _ (fun j => by simp) fun j k₁ k₂ => by simp [add_mul]

theorem paired_variable_monomial_expansion (a N e i j : ℕ) (k : K) :
    hom a N e (monomial i (monomial j k)) = (MvPolynomial.C k : block_matrix_data K) * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ j *
      MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i * MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ (e - 2 * N * (j + a * i)) := by
  unfold hom
  rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_monomial_index _ _ (by simp)]

theorem ternary_polynomial_lift_add (a N : ℕ) (G H : K[X][X]) : ternary_polynomial_lift a N (G + H) = ternary_polynomial_lift a N G + ternary_polynomial_lift a N H := by
  unfold ternary_polynomial_lift
  refine Polynomial.sum_add_index _ _ _ (fun i => by simp) fun i c₁ c₂ => ?_
  exact Polynomial.sum_add_index _ _ _ (fun j => by simp) fun j k₁ k₂ => by simp [add_mul]

theorem ternary_monomial_expansion (a N i j : ℕ) (k : K) :
    ternary_polynomial_lift a N (monomial i (monomial j k)) = MvPolynomial.C k * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i *
      MvPolynomial.X 2 ^ (2 * N * (a * N - a * i - j)) := by
  unfold ternary_polynomial_lift
  rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_monomial_index _ _ (by simp)]

theorem vandermonde_sum_additive (u v : K[X][X]) : det_eq_vandermonde_sum (u + v) = det_eq_vandermonde_sum u + det_eq_vandermonde_sum v := by
  unfold det_eq_vandermonde_sum
  exact Polynomial.sum_add_index _ _ _ (fun i => by simp) fun i c₁ c₂ => by simp

theorem coeff_derivative_monomial_3 (i : ℕ) (c : K[X]) : det_eq_vandermonde_sum (monomial i c) = monomial i (derivative c) := by
  unfold det_eq_vandermonde_sum
  rw [Polynomial.sum_monomial_index _ _ (by simp)]

theorem block_eval_ternary_lift (a N : ℕ) (G : K[X][X]) : block_matrix_eval K (ternary_polynomial_lift a N G) = hom a N (2 * N * (a * N)) G := by
  rw [ternary_polynomial_lift, hom, Polynomial.sum_def, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.sum_def, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_pow, D.block_matrix_eval, MvPolynomial.rename_X, MvPolynomial.rename_C]
  rw [Nat.sub_sub, Nat.mul_sub, add_comm (a * i) j]

theorem block_eval_partial_lift_derivative (a N : ℕ) (G : K[X][X]) :
    block_matrix_eval K (MvPolynomial.pderiv 1 (ternary_polynomial_lift a N G)) = hom a N (2 * N * (a * N) - 2 * N * a) (derivative G) := by
  induction G using Polynomial.induction_on' with
  | add G H hG hH => rw [ternary_polynomial_lift_add, map_add, map_add, hG, hH, derivative_add, hom_add_1]
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add c d hc hd => rw [map_add (monomial n) c d, ternary_polynomial_lift_add, map_add, map_add, hc, hd, derivative_add, hom_add_1]
    | monomial j k =>
      have uniform_intermediate_valuation_condition_1 : (monomial j k : K[X]) * (n : K[X]) = monomial j (k * n) := by
        rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, C_mul, ← map_natCast (C : K →+* K[X]) n]
        ring
      rw [ternary_monomial_expansion, derivative_monomial, uniform_intermediate_valuation_condition_1]
      rcases n with _ | n
      · simp [eq_zero_of_eventually_val_zero]
      · rw [Nat.add_sub_cancel, paired_variable_monomial_expansion]
        have hE : 2 * N * (a * N - a * (n + 1) - j) = 2 * N * (a * N) - 2 * N * a - 2 * N * (j + a * n) := by
          rw [Nat.sub_sub, Nat.mul_sub, Nat.sub_sub]
          congr 1
          ring
        rw [hE]
        simp [D.block_matrix_eval, MvPolynomial.pderiv_X, Derivation.leibniz, Derivation.leibniz_pow, Pi.single_apply]
        ring

theorem block_eval_partial_lift_coeff_derivation (a N : ℕ) (G : K[X][X]) :
    block_matrix_eval K (MvPolynomial.pderiv 0 (ternary_polynomial_lift a N G)) = hom a N (2 * N * (a * N) - 2 * N) (det_eq_vandermonde_sum G) := by
  induction G using Polynomial.induction_on' with
  | add G H hG hH => rw [ternary_polynomial_lift_add, map_add, map_add, hG, hH, vandermonde_sum_additive, hom_add_1]
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add c d hc hd => rw [map_add (monomial n) c d, ternary_polynomial_lift_add, map_add, map_add, hc, hd, ← hom_add_1, ← vandermonde_sum_additive]
    | monomial j k =>
      rw [ternary_monomial_expansion, coeff_derivative_monomial_3, derivative_monomial]
      rcases j with _ | j
      · simp [eq_zero_of_eventually_val_zero]
      · rw [Nat.add_sub_cancel, paired_variable_monomial_expansion]
        have hE : 2 * N * (a * N - a * n - (j + 1)) = 2 * N * (a * N) - 2 * N - 2 * N * (j + a * n) := by
          rw [Nat.sub_sub, Nat.mul_sub, Nat.sub_sub]
          congr 1
          ring
        rw [hE]
        simp [D.block_matrix_eval, MvPolynomial.pderiv_X, Derivation.leibniz, Derivation.leibniz_pow, Pi.single_apply]
        ring

theorem weighted_homogeneous_ternary_lift {a N : ℕ} {G : K[X][X]} (hG : DifferentialHeightData a (a * N : ℕ) G) :
    (ternary_polynomial_lift a N G).IsWeightedHomogeneous (exponent_triple a N) (2 * N * (a * N)) := by
  rw [ternary_polynomial_lift, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have hle : j + a * i ≤ a * N := by exact_mod_cast finsupp_weight_bound hG hi hj
  obtain ⟨m, hm⟩ : ∃ m, a * N = j + a * i + m := ⟨a * N - (j + a * i), by omega⟩
  have hx : ∀ (v : Fin 3) (k : ℕ),
      ((MvPolynomial.X v : MvPolynomial (Fin 3) K) ^ k).IsWeightedHomogeneous (exponent_triple a N) (k * exponent_triple a N v) :=
    fun v k => (MvPolynomial.isWeightedHomogeneous_X K _ v).pow k
  have := (((MvPolynomial.isWeightedHomogeneous_C (exponent_triple a N) ((G.coeff i).coeff j)).mul
    (hx 0 j)).mul (hx 1 i)).mul (hx 2 (2 * N * m))
  rw [show a * N - a * i - j = m by omega]
  convert this using 1
  simp only [exponent_triple]
  simp
  rw [hm]
  ring

theorem map_block_matrix_eval {L : Type} [CommRing L] (f : block_matrix_data K →+* L) (C0 : MvPolynomial (Fin 3) K) :
    f (block_matrix_eval K C0) = MvPolynomial.eval₂ (f.comp MvPolynomial.C) (fun j => f (MvPolynomial.X (j, 0))) C0 := by
  induction C0 using MvPolynomial.induction_on with
  | C k => simp [D.block_matrix_eval]
  | add p q hp hq => rw [map_add, map_add, hp, hq, MvPolynomial.eval₂_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    simp [D.block_matrix_eval]

theorem eval_dehomogenized_map {L : Type} [Field L] (φ : K →+* L) (C0 : MvPolynomial (Fin 3) K) (τ σ : L) :
    aeval_section_eq_inv_smul ((dehomogenized_polynomial C0).map (mapRingHom φ)) τ σ = MvPolynomial.eval₂ φ ![τ, σ, 1] C0 := by
  induction C0 using MvPolynomial.induction_on with
  | C k => simp [dehomogenized_polynomial, aeval_section_eq_inv_smul]
  | add p q hp hq =>
    rw [dehomogenized_polynomial, map_add, Polynomial.map_add, ← dehomogenized_polynomial, ← dehomogenized_polynomial, MvPolynomial.eval₂_add, ← hp, ← hq]
    simp [aeval_section_eq_inv_smul]
  | mul_X p j hp =>
    rw [dehomogenized_polynomial, map_mul, Polynomial.map_mul, ← dehomogenized_polynomial, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ← hp]
    simp only [aeval_section_eq_inv_smul, Polynomial.eval_mul]
    congr 1
    fin_cases j <;> simp

theorem eval_weighted_homogeneous_smul_2 {σ R L : Type} [CommSemiring R] [CommSemiring L] (g : R →+* L) {w : σ → ℕ} {n : ℕ}
    {F : MvPolynomial σ R} (hF : F.IsWeightedHomogeneous w n) (c : L) (x : σ → L) :
    MvPolynomial.eval₂ g (fun i => c ^ w i * x i) F = c ^ n * MvPolynomial.eval₂ g x F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = n := hF (MvPolynomial.mem_support_iff.mp hm)
  have hc : (m.prod fun i e => (c ^ w i) ^ e) = c ^ Finsupp.weight w m := by
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  rw [hw] at hc
  simp only [MvPolynomial.eval₂_monomial, mul_pow, Finsupp.prod_mul, hc]
  ring

abbrev IsFractionFieldImage (K : Type) [Field K] := FractionRing (block_matrix_data K)

theorem block_algebra_map_injective : Function.Injective (algebraMap (block_matrix_data K) (IsFractionFieldImage K)) := IsFractionRing.injective _ _

theorem fraction_field_variable_ne_zero (v : Fin 3 × Fin 2) : algebraMap (block_matrix_data K) (IsFractionFieldImage K) (MvPolynomial.X v) ≠ 0 := by
  rw [Ne, ← map_zero (algebraMap (block_matrix_data K) (IsFractionFieldImage K)), block_algebra_map_injective.eq_iff]
  exact MvPolynomial.X_ne_zero _

theorem block_eval_eq_hom_dehomogenization {a N e : ℕ} {n : ℤ} {C0 : MvPolynomial (Fin 3) K} (hC : C0.IsWeightedHomogeneous (exponent_triple a N) e)
    (hw : DifferentialHeightData a n (dehomogenized_polynomial C0)) (he : 2 * (N : ℤ) * n ≤ e) : block_matrix_eval K C0 = hom a N e (dehomogenized_polynomial C0) := by
  apply block_algebra_map_injective
  have hX := fraction_field_variable_ne_zero (K := K) (2, 0)
  rw [map_homogenization_eq_pow_mul _ hw he hX, eval_dehomogenized_map, map_block_matrix_eval]
  set W := algebraMap (block_matrix_data K) (IsFractionFieldImage K) (MvPolynomial.X (2, 0))
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun j : Fin 3 => algebraMap (block_matrix_data K) (IsFractionFieldImage K) (MvPolynomial.X (j, 0))) = fun j =>
      W ^ exponent_triple a N j * ![algebraMap (block_matrix_data K) (IsFractionFieldImage K) (MvPolynomial.X (0, 0)) / W ^ (2 * N),
        algebraMap (block_matrix_data K) (IsFractionFieldImage K) (MvPolynomial.X (1, 0)) / W ^ (2 * N * a), 1] j := by
    funext j
    fin_cases j <;> simp [exponent_triple, W] <;> field_simp
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings, eval_weighted_homogeneous_smul_2 _ hC]

theorem homogenize_mul_2 {a N e e' : ℕ} {n n' : ℤ} {u v : K[X][X]} (hu : DifferentialHeightData a n u) (wed_100 : DifferentialHeightData a n' v)
    (he : 2 * (N : ℤ) * n ≤ e) (lie_bracket_eq_zero_of_ne : 2 * (N : ℤ) * n' ≤ e') :
    hom a N (e + e') (u * v) = hom a N e u * hom a N e' v := by
  have huv : DifferentialHeightData a (n + n') (u * v) := (D.number_field_polynomial_hypothesis_holds_3 K a).1 _ _ _ _ hu wed_100
  apply block_algebra_map_injective
  have hX := fraction_field_variable_ne_zero (K := K) (2, 0)
  rw [map_mul, map_homogenization_eq_pow_mul _ huv (by push_cast; linarith) hX, map_homogenization_eq_pow_mul _ hu he hX, map_homogenization_eq_pow_mul _ wed_100 lie_bracket_eq_zero_of_ne hX,
    Polynomial.map_mul]
  simp only [aeval_section_eq_inv_smul, Polynomial.eval_mul]
  ring

theorem hom_add_degree {a N e d : ℕ} {n : ℤ} {u : K[X][X]} (hu : DifferentialHeightData a n u) (he : 2 * (N : ℤ) * n ≤ e) :
    hom a N (e + d) u = MvPolynomial.X (2, 0) ^ d * hom a N e u := by
  apply block_algebra_map_injective
  have hX := fraction_field_variable_ne_zero (K := K) (2, 0)
  rw [map_mul, map_homogenization_eq_pow_mul _ hu (by push_cast; linarith) hX, map_homogenization_eq_pow_mul _ hu he hX, map_pow]
  ring

theorem block_matrix_derivative_identity {p : ℕ} [Fact p.Prime] [CharP K p] {a N e : ℕ} {W : MvPolynomial (Fin 3) K}
    (C0 : MvPolynomial (Fin 3) K) (hW : W.IsWeightedHomogeneous (exponent_triple a N) e) :
    MvPolynomial.X (2, 0) ^ p *
        (∑ j, block_matrix_eval K (MvPolynomial.pderiv j W ^ p) * MvPolynomial.X (j, 1) + block_matrix_eval K C0) -
      (e : block_matrix_data K) * MvPolynomial.X (2, 1) * block_matrix_eval K W ^ p =
      MvPolynomial.X (2, 0) ^ p * block_matrix_eval K C0 + block_matrix_eval K (MvPolynomial.pderiv 1 W) ^ p * lead p (2 * N * a) 1 +
        block_matrix_eval K (MvPolynomial.pderiv 0 W) ^ p * lead p (2 * N) 0 := by
  have log_height_nat_cast_le_finrank_mul : ∀ n : ℕ, ((n : block_matrix_data K)) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have h_loc_1940 := hW.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_three, exponent_triple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, one_smul, nsmul_eq_mul] at h_loc_1940
  have hE := congrArg (block_matrix_eval K) h_loc_1940
  simp only [map_add, map_mul, map_natCast, D.block_matrix_eval, MvPolynomial.rename_X] at hE
  have hP := congrArg (· ^ p) hE
  simp only [add_pow_char, mul_pow, log_height_nat_cast_le_finrank_mul] at hP
  simp only [map_pow, Fin.sum_univ_three, lead, D.block_matrix_eval]
  linear_combination MvPolynomial.X ((2 : Fin 3), (1 : Fin 2)) * hP

end

end eval_ne_zero_char_prime

end w_arith.IntegralPoints_1
