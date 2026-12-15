import P.WeightedNormMulLe_M80082

open scoped BigOperators
noncomputable section
namespace w_arith.Flat.LieFactorIsomorphism.logarithmic_height_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S]

theorem coeff_zero_mul_of_nonnegative (x y : WittVector p S) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 :=
  WittVector.mul_coeff_zero x y

theorem pow_coeff_zero (x : WittVector p S) (e : ℕ) : (x ^ e).coeff 0 = x.coeff 0 ^ e :=
  map_pow (WittVector.constantCoeff (p := p) (R := S)) x e

theorem witt_neg_first_coeff (x : WittVector p S) : (-x).coeff 0 = -x.coeff 0 :=
  map_neg (WittVector.constantCoeff (p := p) (R := S)) x

theorem witt_sub_coeff_zero (x y : WittVector p S) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 :=
  map_sub (WittVector.constantCoeff (p := p) (R := S)) x y

variable (hs : polynomial_relation_condition_84) (hp : p ≠ 2)
include hs hp

theorem witt_constant_coeff_eval (x y : WittVector p S) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (compare_local_sections p) :=
  ((hs p hp).2 S x y).1

theorem coeff_one_mul_1 (x y : WittVector p S) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 :=
  ((hs p hp).2 S x y).2.1

theorem witt_sub_first_coeff (x y : WittVector p S) :
    (x - y).coeff 1 = x.coeff 1 - y.coeff 1 + aeval ![x.coeff 0, -y.coeff 0] (compare_local_sections p) := by
  rw [sub_eq_add_neg, witt_constant_coeff_eval hs hp, ((hs p hp).2 S y y).2.2, witt_neg_first_coeff, ← sub_eq_add_neg]

theorem coeff_one_pow_1 (x : WittVector p S) (e : ℕ) :
    (x ^ (e + 1)).coeff 1 = ((e + 1 : ℕ) : S) * (x.coeff 0 ^ p) ^ e * x.coeff 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, coeff_one_mul_1 hs hp, ih, pow_coeff_zero, ← pow_mul, mul_comm (e + 1) p, pow_mul]
    push_cast; ring

theorem derivation_eval_quotient [CharP S p] (u v L m : WittVector p S) (e : ℕ) :
    ((e + 1 : ℕ) : S) * u.coeff 0 ^ p * (L.coeff 0 ^ p) ^ e * linear_independence_of_constants_field L m =
      ((e + 1 : ℕ) : S) * (u * L ^ (e + 1) - v * m ^ (e + 1)).coeff 0 ^ p * m.coeff 1 -
        m.coeff 0 ^ p * (u * L ^ (e + 1) - v * m ^ (e + 1)).coeff 1 +
        m.coeff 0 ^ p * (L.coeff 0 ^ p) ^ (e + 1) * u.coeff 1 - (m.coeff 0 ^ p) ^ (e + 2) * v.coeff 1 +
        m.coeff 0 ^ p * aeval ![u.coeff 0 * L.coeff 0 ^ (e + 1), -(v.coeff 0 * m.coeff 0 ^ (e + 1))] (compare_local_sections p) := by
  have ten_101 : ∀ (z : S) (k : ℕ), (z ^ k) ^ p = (z ^ p) ^ k := fun z k => by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [witt_sub_first_coeff hs hp, coeff_one_mul_1 hs hp, coeff_one_mul_1 hs hp, coeff_one_pow_1 hs hp, coeff_one_pow_1 hs hp]
  simp only [witt_sub_coeff_zero, coeff_zero_mul_of_nonnegative, pow_coeff_zero]
  rw [sub_pow_char, mul_pow, mul_pow, ten_101, ten_101]
  simp only [linear_independence_of_constants_field]
  ring

section NormalizedMomentBounds
variable {ι : Type}
omit hs hp

instance char_p_normalized_moments : CharP (NormalizedMomentBounds p 2 ι) p := inferInstance

theorem symbol_variable_constant_coeff (l : ι) :
    (symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 0 = X (⟨(l, 0), by norm_num⟩ : RelationTerm fun _ : ι => 2) := by
  simp [symbol, exists_universal_support_polynomial]; rfl

theorem coeff_one_symbol_variable (l : ι) :
    (symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 1 = X (⟨(l, 1), by norm_num⟩ : RelationTerm fun _ : ι => 2) := by
  simp [symbol, exists_universal_support_polynomial]; rfl

theorem padic_support_coefficient_identity (f : MvPolynomial ι ℤ) : padic_polynomial_hom p 2 f = (symbol p 2 f).coeff 0 ^ p := by
  induction f using MvPolynomial.induction_on with
  | C z =>
    have h1 : ZMod.castHom (dvd_refl p) (NormalizedMomentBounds p 2 ι) (z : ZMod p) ^ p =
        ZMod.castHom (dvd_refl p) (NormalizedMomentBounds p 2 ι) (z : ZMod p) := by
      rw [← map_pow, ZMod.pow_card]
    rw [map_intCast] at h1
    have hw : (symbol p 2 (C z : MvPolynomial ι ℤ)).coeff 0 = (z : NormalizedMomentBounds p 2 ι) := by
      rw [symbol, eval₂_C, Int.coe_castRingHom]
      exact map_intCast (WittVector.constantCoeff (p := p) (R := NormalizedMomentBounds p 2 ι)) z
    rw [hw, h1]
    simp [padic_polynomial_hom, disjoint_average_norm_dist_bounds]
  | add f g hf hg =>
    have hs : symbol p 2 (f + g) = symbol p 2 f + symbol p 2 g := eval₂_add _ _
    rw [padic_polynomial_hom, map_add, map_add, ← padic_polynomial_hom, ← padic_polynomial_hom, hf, hg, hs, WittVector.add_coeff_zero, add_pow_char]
  | mul_X f l hf =>
    have hs : symbol p 2 (f * X l) = symbol p 2 f * symbol p 2 (X l) := eval₂_mul _ _
    rw [padic_polynomial_hom, map_mul, map_mul, ← padic_polynomial_hom, hf, hs, coeff_zero_mul_of_nonnegative, mul_pow, symbol_variable_constant_coeff]
    congr 1
    rw [map_X, disjoint_average_norm_dist_bounds, aeval_X]
    simp [exists_universal_support_polynomial]
    rfl

theorem weight_single_1 (ω : ι → ℝ) (v : RelationTerm fun _ : ι => 2) (k : ℕ) :
    finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.single v k) = k * (ω v.1.1 * exists_monic_division_degree_bound p v) := by
  simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem frobenius_pow_mem_weight_filtration {ω : ι → ℝ} {γ : ℝ} (v : RelationTerm fun _ : ι => 2) (k : ℕ) (h : k * (ω v.1.1 * exists_monic_division_degree_bound p v) ≤ γ) :
    (X v ^ k : NormalizedMomentBounds p 2 ι) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω γ := by
  rw [mem_iff_support_weight_le]; intro a ha
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), weight_single_1]; exact h

theorem moment_mem_weighted_submodule {ω : ι → ℝ} {γ : ℝ} (v : RelationTerm fun _ : ι => 2) (k : ℕ) (h : γ ≤ k * (ω v.1.1 * exists_monic_division_degree_bound p v)) :
    (X v ^ k : NormalizedMomentBounds p 2 ι) ∈ weighted_polynomial_submodule_1 p _ (padic_matrix_set_transform p) ω γ := by
  rw [mem_filtration_iff_support]; intro a ha
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), weight_single_1]; exact h

theorem relation_weight_eq_inv_prime (v : RelationTerm fun _ : ι => 2) (h : v.1.2 = 0) : exists_monic_division_degree_bound p v = 1 / p := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [exists_monic_division_degree_bound, h]; field_simp; ring

theorem relation_degree_eq_one (v : RelationTerm fun _ : ι => 2) (h : v.1.2 = 1) : exists_monic_division_degree_bound p v = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [exists_monic_division_degree_bound, h]; field_simp

end NormalizedMomentBounds

section Rel
variable {ι κ : Type}
omit hs hp

theorem first_coeff_pow_mul_mem_witt_span {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (i : κ) {Q : NormalizedMomentBounds p 2 ι}
    (hQ : Q ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 k) : (symbol p 2 (ρ i)).coeff 0 ^ p * Q ∈ witt_coordinate_span_1 p 2 k ρ := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let v : RelationTerm fun _ : κ => 2 := ⟨(i, 0), by norm_num⟩
  have hd : (p : ℝ) * ((1 : κ → ℝ) v.1.1 * exists_monic_division_degree_bound p v) = 1 := by
    rw [relation_weight_eq_inv_prime v rfl]; simp [hp]
  refine Submodule.mul_mem_mul ⟨X v ^ p, ⟨moment_mem_weighted_submodule v p hd.ge, frobenius_pow_mem_weight_filtration v p (hd.le.trans (by exact_mod_cast hk))⟩,
    ?_⟩ hQ
  simp only [ev, AlgHom.toLinearMap_apply, map_pow]
  exact congrArg (· ^ p) (aeval_X _ _)

theorem second_coeff_mul_mem_witt_span {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (i : κ) {Q : NormalizedMomentBounds p 2 ι}
    (hQ : Q ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 k) : (symbol p 2 (ρ i)).coeff 1 * Q ∈ witt_coordinate_span_1 p 2 k ρ := by
  let v : RelationTerm fun _ : κ => 2 := ⟨(i, 1), by norm_num⟩
  have hd : ((1 : ℕ) : ℝ) * ((1 : κ → ℝ) v.1.1 * exists_monic_division_degree_bound p v) = 1 := by rw [relation_degree_eq_one v rfl]; simp
  refine Submodule.mul_mem_mul ⟨X v ^ 1, ⟨moment_mem_weighted_submodule v 1 hd.ge, frobenius_pow_mem_weight_filtration v 1 (hd.le.trans (by exact_mod_cast hk))⟩,
    ?_⟩ hQ
  simp only [ev, AlgHom.toLinearMap_apply, map_pow, pow_one]
  exact aeval_X _ _
end Rel

end w_arith.Flat.LieFactorIsomorphism.logarithmic_height_condition
