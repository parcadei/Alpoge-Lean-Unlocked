import Mathlib
import P.EquivariantDomainMap_M94474

set_option autoImplicit false
noncomputable section

namespace finite_scale_index.valuation_matrix_subring
open Matrix

section h_arg_1208
variable {M : Type} [AddCommGroup M]

theorem eq_zero_of_infinite_three_divisibility (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0)
    (P : M → Prop) (h : ∀ x, P x → ∃ x', x = (3 : ℤ) • x' ∧ P x') : ∀ x, P x → x = 0 := by
  intro x hx
  apply sep
  intro k
  induction k generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ k ih =>
    obtain ⟨x', rfl, hx'⟩ := h x hx
    obtain ⟨y, rfl⟩ := ih x' hx'
    exact ⟨y, by rw [smul_smul, ← pow_succ']⟩

variable (T : Module.End ℤ M) (hT : ∀ x, ∃ y, T x = x + (3 : ℤ) • y)
include hT

theorem pow_congruent_identity_mod_three (i : ℕ) : ∀ x, ∃ y, (T ^ i) x = x + (3 : ℤ) • y := by
  induction i with
  | zero => intro x; exact ⟨0, by simp⟩
  | succ i ih =>
    intro x
    obtain ⟨y, hy⟩ := hT x
    obtain ⟨z, hz⟩ := ih x
    refine ⟨z + (T ^ i) y, ?_⟩
    rw [pow_succ, Module.End.mul_apply, hy, map_add, map_zsmul, hz]
    module
omit hT

def indexed_endomorphism (m : ℕ) : Module.End ℤ M := ∑ i ∈ Finset.range m, T ^ i

theorem geometric_sum_apply_sub (m : ℕ) (x : M) : indexed_endomorphism T m (T x - x) = (T ^ m) x - x := by
  induction m with
  | zero => simp [indexed_endomorphism]
  | succ m ih =>
    rw [indexed_endomorphism, Finset.sum_range_succ, LinearMap.add_apply, ← indexed_endomorphism, ih, map_sub, pow_succ,
      Module.End.mul_apply]
    abel
include hT

theorem geometric_sum_injective_of_coprime_three (aeval_mem_span_of_quotient_span : ∀ x : M, (3 : ℤ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0)
    (m : ℕ) (hm : ¬ 3 ∣ m) : ∀ x, indexed_endomorphism T m x = 0 → x = 0 := by
  apply eq_zero_of_infinite_three_divisibility sep
  intro x hx
  choose y hy using pow_congruent_identity_mod_three T hT
  have e : indexed_endomorphism T m x = (m : ℤ) • x + (3 : ℤ) • ∑ i ∈ Finset.range m, y i x := by
    rw [indexed_endomorphism, LinearMap.sum_apply]
    simp only [hy, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.smul_sum,
      natCast_zsmul]
  rw [hx] at e
  have eventually_distance_bound_of_rationality : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hm
  have g : Int.gcd (m : ℤ) 3 = 1 := by
    have := Int.gcd_natCast_natCast m 3
    rw [Nat.Coprime.gcd_eq_one eventually_distance_bound_of_rationality.symm] at this
    exact_mod_cast this
  have pow_mem_span_of_homogeneous := Int.gcd_eq_gcd_ab (m : ℤ) 3
  rw [g] at pow_mem_span_of_homogeneous
  set z := ∑ i ∈ Finset.range m, y i x
  have hx' : x = (3 : ℤ) • (Int.gcdB (m : ℤ) 3 • x - Int.gcdA (m : ℤ) 3 • z) := by
    have h2 : (m : ℤ) • x = -((3 : ℤ) • z) := by rw [eq_neg_iff_add_eq_zero]; exact e.symm
    calc x = ((m : ℤ) * Int.gcdA (m : ℤ) 3 + 3 * Int.gcdB (m : ℤ) 3 : ℤ) • x := by rw [← pow_mem_span_of_homogeneous]; simp
      _ = Int.gcdA (m : ℤ) 3 • ((m : ℤ) • x) + (3 * Int.gcdB (m : ℤ) 3) • x := by
        rw [add_smul, mul_comm (m : ℤ), mul_smul]
      _ = _ := by rw [h2]; module
  refine ⟨_, hx', ?_⟩
  apply aeval_mem_span_of_quotient_span
  rw [← map_zsmul, ← hx', hx]

theorem geometric_sum_three_injective (aeval_mem_span_of_quotient_span : ∀ x : M, (3 : ℤ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0) :
    ∀ x, indexed_endomorphism T 3 x = 0 → x = 0 := by
  apply eq_zero_of_infinite_three_divisibility sep
  intro x hx
  obtain ⟨y, hy⟩ := hT x
  obtain ⟨w, hw⟩ := hT y
  have e : indexed_endomorphism T 3 x = (3 : ℤ) • (x + (3 : ℤ) • y + (3 : ℤ) • w) := by
    simp only [indexed_endomorphism, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, LinearMap.add_apply,
      pow_zero, pow_one, pow_two, Module.End.mul_apply, Module.End.one_apply]
    rw [hy, map_add, map_zsmul, hy, hw]
    module
  rw [hx] at e
  have h0 := aeval_mem_span_of_quotient_span _ e.symm
  refine ⟨-(y + w), ?_, ?_⟩
  · rw [← sub_eq_zero]; rw [← h0]; module
  · apply aeval_mem_span_of_quotient_span
    rw [← map_zsmul]
    have : (3 : ℤ) • -(y + w) = x := by rw [← sub_eq_zero, ← neg_eq_zero, ← h0]; module
    rw [this, hx]
omit hT

theorem fixed_of_periodic_mod_three (aeval_mem_span_of_quotient_span : ∀ x : M, (3 : ℤ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0)
    (j : ℕ) (hj : 0 < j) (T : Module.End ℤ M) (hT : ∀ x, ∃ y, T x = x + (3 : ℤ) • y)
    (x : M) (hx : (T ^ j) x = x) : T x = x := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hj.ne' 3 (by norm_num)
  clear hj
  induction e generalizing T with
  | zero =>
    rw [pow_zero, one_mul] at hx
    have := geometric_sum_injective_of_coprime_three T hT aeval_mem_span_of_quotient_span sep m hm (T x - x) (by rw [geometric_sum_apply_sub, hx, sub_self])
    exact sub_eq_zero.mp this
  | succ e ih =>
    have h3 : ((T ^ 3) ^ (3 ^ e * m)) x = x := by
      rw [← pow_mul]; convert hx using 3; ring
    have combined_bound_eq := ih (T ^ 3) (pow_congruent_identity_mod_three T hT 3) h3
    have := geometric_sum_three_injective T hT aeval_mem_span_of_quotient_span sep (T x - x) (by rw [geometric_sum_apply_sub, combined_bound_eq, sub_self])
    exact sub_eq_zero.mp this

end h_arg_1208

section h_arg_13878
open MvPolynomial
variable {n : ℕ}

def integral_matrix_substitution (R : Type) [CommRing R] (g : Matrix (Fin n) (Fin n) ℤ) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval fun i => ∑ j, C ((g i j : ℤ) : R) * X j

theorem map_integral_matrix_substitution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : Matrix (Fin n) (Fin n) ℤ)
    (p : MvPolynomial (Fin n) R) : map f (integral_matrix_substitution R g p) = integral_matrix_substitution S g (map f p) := by
  have : (map f).comp (integral_matrix_substitution R g).toRingHom = (integral_matrix_substitution S g).toRingHom.comp (map f) := by
    apply ringHom_ext
    · intro r; simp [integral_matrix_substitution]
    · intro i; simp [integral_matrix_substitution, map_sum]
  exact RingHom.congr_fun this p

theorem map_iterate_integral_matrix_substitution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : Matrix (Fin n) (Fin n) ℤ)
    (k : ℕ) (p : MvPolynomial (Fin n) R) : map f ((integral_matrix_substitution R g)^[k] p) = (integral_matrix_substitution S g)^[k] (map f p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, map_integral_matrix_substitution]

theorem integral_substitution_const {R : Type} [CommRing R] (g : Matrix (Fin n) (Fin n) ℤ) (a : R) :
    integral_matrix_substitution R g (C a) = C a := by simp [integral_matrix_substitution]

theorem integral_substitution_fixed_of_periodic (γ : Matrix (Fin n) (Fin n) ℤ) (h3 : ∀ i j, (3 : ℤ) ∣ (γ - 1) i j) (j : ℕ) (hj : 0 < j)
    (p : MvPolynomial (Fin n) ℤ) (hp : (integral_matrix_substitution ℤ γ)^[j] p = p) : integral_matrix_substitution ℤ γ p = p := by
  choose c hc using h3
  have e : ∀ i k, γ i k = (if i = k then 1 else 0) + 3 * c i k := by
    intro i k; have := hc i k; rw [Matrix.sub_apply, Matrix.one_apply] at this; linarith
  have hX : ∀ i, integral_matrix_substitution ℤ γ (X i) = X i + (3 : ℤ) • ∑ k, C (c i k) * X k := by
    intro i
    simp only [integral_matrix_substitution, aeval_X, e, Int.cast_id, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      apply_ite C, map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, zsmul_eq_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_assoc]
  have hT : ∀ p : MvPolynomial (Fin n) ℤ, ∃ q, integral_matrix_substitution ℤ γ p = p + (3 : ℤ) • q := by
    intro p
    refine MvPolynomial.induction_on (motive := fun p => ∃ q, integral_matrix_substitution ℤ γ p = p + (3 : ℤ) • q) p ?_ ?_ ?_
    · intro a; exact ⟨0, by simp [integral_substitution_const]⟩
    · intro p q hp hq
      obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [map_add, ha, hb]; module⟩
    · intro p i hp
      obtain ⟨a, ha⟩ := hp
      refine ⟨a * X i + p * ∑ k, C (c i k) * X k + (3 : ℤ) • (a * ∑ k, C (c i k) * X k), ?_⟩
      rw [map_mul, ha, hX]
      simp only [zsmul_eq_mul]
      push_cast
      ring
  have aeval_mem_span_of_quotient_span : ∀ x : MvPolynomial (Fin n) ℤ, (3 : ℤ) • x = 0 → x = 0 := by
    intro x hx; ext m
    have h := congrArg (fun p => p.coeff m) hx
    simp only [coeff_smul, smul_eq_mul, MvPolynomial.coeff_zero] at h
    rw [MvPolynomial.coeff_zero]
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have sep : ∀ x : MvPolynomial (Fin n) ℤ, (∀ k : ℕ, ∃ y, x = ((3 : ℤ) ^ k) • y) → x = 0 := by
    intro x hx; ext m
    rw [MvPolynomial.coeff_zero]
    by_contra eva_108
    have key : ∀ k : ℕ, (3 : ℤ) ^ k ∣ x.coeff m := fun k => by
      obtain ⟨y, hy⟩ := hx k
      exact ⟨y.coeff m, by rw [hy, coeff_smul, smul_eq_mul]⟩
    have h1 := Int.natAbs_dvd_natAbs.mpr (key (x.coeff m).natAbs)
    rw [Int.natAbs_pow] at h1
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr eva_108) h1
    have h4 : (x.coeff m).natAbs < 3 ^ (x.coeff m).natAbs := Nat.lt_pow_self (by norm_num)
    exact absurd h2 (not_le.mpr (by simpa using h4))
  have := fixed_of_periodic_mod_three aeval_mem_span_of_quotient_span sep j hj (integral_matrix_substitution ℤ γ).toLinearMap
    (fun x => by obtain ⟨q, hq⟩ := hT x; exact ⟨q, by simpa using hq⟩) p
    (by rw [Module.End.pow_apply]; simpa using hp)
  simpa using this

theorem exists_integral_multiple_of_rational_polynomial (p : MvPolynomial (Fin n) ℚ) : ∃ N : ℕ, 0 < N ∧ ∃ q : MvPolynomial (Fin n) ℤ,
    map (Int.castRingHom ℚ) q = C (N : ℚ) * p := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    exact ⟨a.den, a.den_pos, monomial u a.num, by
      rw [map_monomial, C_mul_monomial, eq_intCast, mul_comm, Rat.mul_den_eq_num]⟩
  | add p q hp hq =>
    obtain ⟨exists_symplectic_action_with_shift, h1, bracket_quadratic_form_le, e1⟩ := hp
    obtain ⟨N2, h2, definable_formula_exists_arrays, e2⟩ := hq
    refine ⟨exists_symplectic_action_with_shift * N2, Nat.mul_pos h1 h2, C (N2 : ℤ) * bracket_quadratic_form_le + C (exists_symplectic_action_with_shift : ℤ) * definable_formula_exists_arrays, ?_⟩
    rw [map_add, map_mul, map_mul, e1, e2]
    simp only [map_C, map_mul, map_natCast, Nat.cast_mul]
    ring

theorem rational_substitution_fixed_of_periodic (γ : Matrix (Fin n) (Fin n) ℤ) (h3 : ∀ i j, (3 : ℤ) ∣ (γ - 1) i j) (j : ℕ) (hj : 0 < j)
    (p : MvPolynomial (Fin n) ℚ) (hp : (integral_matrix_substitution ℚ γ)^[j] p = p) : integral_matrix_substitution ℚ γ p = p := by
  obtain ⟨N, hN, q, hq⟩ := exists_integral_multiple_of_rational_polynomial p
  have hC : ∀ k (r : MvPolynomial (Fin n) ℚ),
      (integral_matrix_substitution ℚ γ)^[k] (C (N : ℚ) * r) = C (N : ℚ) * (integral_matrix_substitution ℚ γ)^[k] r := by
    intro k; induction k with
    | zero => intro r; rfl
    | succ k ih =>
      intro r
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, map_mul, integral_substitution_const, ih]
  have hq' : (integral_matrix_substitution ℤ γ)^[j] q = q := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_iterate_integral_matrix_substitution, hq, hC, hp]
  have e2 := congrArg (map (Int.castRingHom ℚ)) (integral_substitution_fixed_of_periodic γ h3 j hj q hq')
  rw [map_integral_matrix_substitution, hq, map_mul, integral_substitution_const] at e2
  exact mul_left_cancel₀ (by simp [hN.ne'] : (C (N : ℚ) : MvPolynomial (Fin n) ℚ) ≠ 0) e2

noncomputable def apply_coefficient_functional (analytic_at_of_local_condition : Module.Dual ℚ ℂ) (P : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℚ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange analytic_at_of_local_condition (map_zero analytic_at_of_local_condition) P.coeff)

theorem coeff_map_analytic (analytic_at_of_local_condition : Module.Dual ℚ ℂ) (P : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ) :
    (apply_coefficient_functional analytic_at_of_local_condition P).coeff m = analytic_at_of_local_condition (P.coeff m) := rfl

theorem polynomial_transform_add_1 (analytic_at_of_local_condition : Module.Dual ℚ ℂ) (P Q : MvPolynomial (Fin n) ℂ) :
    apply_coefficient_functional analytic_at_of_local_condition (P + Q) = apply_coefficient_functional analytic_at_of_local_condition P + apply_coefficient_functional analytic_at_of_local_condition Q := by
  ext m; rw [coeff_map_analytic, MvPolynomial.coeff_add, MvPolynomial.coeff_add, coeff_map_analytic, coeff_map_analytic, map_add]

theorem polynomial_transform_substitution (analytic_at_of_local_condition : Module.Dual ℚ ℂ) (γ : Matrix (Fin n) (Fin n) ℤ) (P : MvPolynomial (Fin n) ℂ) :
    apply_coefficient_functional analytic_at_of_local_condition (integral_matrix_substitution ℂ γ P) = integral_matrix_substitution ℚ γ (apply_coefficient_functional analytic_at_of_local_condition P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    have key : ∀ (R : Type) [CommRing R] (b : R), integral_matrix_substitution R γ (monomial u b) =
        C b * map (Int.castRingHom R) (integral_matrix_substitution ℤ γ (monomial u 1)) := by
      intro R _ b
      rw [map_integral_matrix_substitution, map_monomial, map_one, ← integral_substitution_const γ b, ← map_mul, C_mul_monomial, mul_one]
    have hm : apply_coefficient_functional analytic_at_of_local_condition (monomial u a) = monomial u (analytic_at_of_local_condition a) := by
      ext m; rw [coeff_map_analytic, coeff_monomial, coeff_monomial]; split_ifs <;> simp
    rw [hm, key ℂ, key ℚ]
    ext m
    rw [coeff_map_analytic, coeff_C_mul, coeff_C_mul, coeff_map, coeff_map]
    simp only [eq_intCast]
    rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  | add p q hp hq => rw [map_add, polynomial_transform_add_1, polynomial_transform_add_1, hp, hq, map_add]

theorem complex_substitution_fixed_of_periodic (γ : Matrix (Fin n) (Fin n) ℤ) (h3 : ∀ i j, (3 : ℤ) ∣ (γ - 1) i j) (j : ℕ) (hj : 0 < j)
    (P : MvPolynomial (Fin n) ℂ) (hP : (integral_matrix_substitution ℂ γ)^[j] P = P) : integral_matrix_substitution ℂ γ P = P := by
  have hi : ∀ (analytic_at_of_local_condition : Module.Dual ℚ ℂ) (k : ℕ) (P : MvPolynomial (Fin n) ℂ),
      apply_coefficient_functional analytic_at_of_local_condition ((integral_matrix_substitution ℂ γ)^[k] P) = (integral_matrix_substitution ℚ γ)^[k] (apply_coefficient_functional analytic_at_of_local_condition P) := by
    intro analytic_at_of_local_condition k; induction k with
    | zero => intro P; rfl
    | succ k ih => intro P; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, polynomial_transform_substitution]
  ext m
  rw [← sub_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro analytic_at_of_local_condition
  have h1 := rational_substitution_fixed_of_periodic γ h3 j hj (apply_coefficient_functional analytic_at_of_local_condition P) (by rw [← hi, hP])
  rw [← polynomial_transform_substitution] at h1
  have h2 := congrArg (fun p => p.coeff m) h1
  simp only [coeff_map_analytic] at h2
  rw [map_sub, h2, sub_self]

end h_arg_13878

section h_arg_7563
open MvPolynomial
variable {n : ℕ}

def matrix_substitution_2 {a b : ℕ} (g : Matrix (Fin a) (Fin b) ℂ) :
    MvPolynomial (Fin a) ℂ →ₐ[ℂ] MvPolynomial (Fin b) ℂ :=
  aeval fun i => ∑ j, C (g i j) * X j

theorem map_int_matrix_substitution_complex {a b : ℕ} (g : Matrix (Fin a) (Fin b) ℂ) (Q : MvPolynomial (Fin a) ℤ) :
    exists_subst_hom_preserving_constant (Int.castRingHom ℂ) g Q = matrix_substitution_2 g (map (Int.castRingHom ℂ) Q) := by
  unfold exists_subst_hom_preserving_constant
  rw [matrix_substitution_2, aeval_def, eval₂_map, algebraMap_eq]
  congr 1

theorem matrix_substitution_mul {a b c : ℕ} (g : Matrix (Fin a) (Fin b) ℂ) (h : Matrix (Fin b) (Fin c) ℂ)
    (p : MvPolynomial (Fin a) ℂ) : matrix_substitution_2 (g * h) p = matrix_substitution_2 h (matrix_substitution_2 g p) := by
  have : matrix_substitution_2 (g * h) = (matrix_substitution_2 h).comp (matrix_substitution_2 g) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [matrix_substitution_2, aeval_X, AlgHom.comp_apply, map_sum, map_mul, aeval_C, algebraMap_eq,
      Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [this, AlgHom.comp_apply]

theorem matrix_substitution_one {a : ℕ} (p : MvPolynomial (Fin a) ℂ) : matrix_substitution_2 (1 : Matrix (Fin a) (Fin a) ℂ) p = p := by
  have : matrix_substitution_2 (1 : Matrix (Fin a) (Fin a) ℂ) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext; intro i
    simp [matrix_substitution_2, Matrix.one_apply]
  rw [this, AlgHom.id_apply]

theorem iterate_matrix_substitution_eq_pow {a : ℕ} (A : Matrix (Fin a) (Fin a) ℂ) (j : ℕ) (p : MvPolynomial (Fin a) ℂ) :
    (matrix_substitution_2 A)^[j] p = matrix_substitution_2 (A ^ j) p := by
  induction j with
  | zero => rw [pow_zero, matrix_substitution_one]; rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ, matrix_substitution_mul]

theorem matrix_substitution_injective {a : ℕ} (M : Matrix (Fin a) (Fin a) ℂ) (hM : IsUnit M) {p p' : MvPolynomial (Fin a) ℂ}
    (h : matrix_substitution_2 M p = matrix_substitution_2 M p') : p = p' := by
  have e : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have := congrArg (matrix_substitution_2 M⁻¹) h
  rwa [← matrix_substitution_mul, ← matrix_substitution_mul, e, matrix_substitution_one, matrix_substitution_one] at this

theorem exists_right_inverse_of_full_row_rank {N m : ℕ} {E : Matrix (Fin N) (Fin m) ℂ} (h : E.rank = N) :
    ∃ F : Matrix (Fin m) (Fin N) ℂ, E * F = 1 := by
  have hs : LinearMap.range E.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, h, Module.finrank_fin_fun]
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective E.mulVecLin hs
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one, Matrix.toLin'_apply', hg]

theorem ad_int_cast_complex {m : ℕ} (L : IntegralLieBracket m) (v : complex_coordinate_condition m ℤ) :
    ad L ℂ (fun k => (v k : ℂ)) = (ad L ℤ v).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp only [finite_scale_index.ad, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_id]

def complex_adjoint_linear_map {m : ℕ} (L : IntegralLieBracket m) : complex_coordinate_condition m ℂ →ₗ[ℂ] transform_compatible m ℂ where
  toFun := ad L ℂ
  map_add' x y := by simp [finite_scale_index.ad, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [finite_scale_index.ad, Finset.smul_sum, smul_smul]

theorem complex_cast_intertwines_ad {m : ℕ} (L : IntegralLieBracket m) (γ : Matrix (Fin m) (Fin m) ℤ)
    (h : ∀ x, γ * ad L ℤ x = ad L ℤ (γ *ᵥ x) * γ) (x : complex_coordinate_condition m ℂ) :
    γ.map (Int.cast : ℤ → ℂ) * ad L ℂ x = ad L ℂ (γ.map (Int.cast : ℤ → ℂ) *ᵥ x) * γ.map (Int.cast : ℤ → ℂ) := by
  set A := γ.map (Int.cast : ℤ → ℂ)
  have key : (LinearMap.mulLeft ℂ A).comp (complex_adjoint_linear_map L) =
      (LinearMap.mulRight ℂ A).comp ((complex_adjoint_linear_map L).comp A.mulVecLin) := by
    apply (Pi.basisFun ℂ (Fin m)).ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.mulVecLin_apply, Pi.basisFun_apply]
    have e1 : (Pi.single i (1 : ℂ) : complex_coordinate_condition m ℂ) = fun k => ((Pi.single i (1 : ℤ) : complex_coordinate_condition m ℤ) k : ℂ) := by
      funext k; by_cases hk : k = i <;> simp [Pi.single_apply, hk]
    have e2 : A *ᵥ (fun k => ((Pi.single i (1 : ℤ) : complex_coordinate_condition m ℤ) k : ℂ)) =
        fun k => ((γ *ᵥ (Pi.single i (1 : ℤ))) k : ℂ) := by
      funext k; simp [A, Matrix.mulVec, dotProduct]
    show A * ad L ℂ _ = ad L ℂ (A *ᵥ _) * A
    rw [e1, e2, ad_int_cast_complex, ad_int_cast_complex]
    have spe_100 : ∀ M N : Matrix (Fin m) (Fin m) ℤ, (M * N).map (Int.cast : ℤ → ℂ) = M.map Int.cast * N.map Int.cast :=
      fun M N => Matrix.map_mul (f := Int.castRingHom ℂ)
    show γ.map (Int.cast : ℤ → ℂ) * _ = _ * γ.map (Int.cast : ℤ → ℂ)
    rw [← spe_100, ← spe_100, h]
  exact LinearMap.congr_fun key x

end h_arg_7563

section h_arg_8820
open MvPolynomial
open integral_matrix_polynomial_bound (ValuativeRankOneBounds Frame)

theorem local_parameter_mul_1 (D : IsHypersurfacePresentation) (g h : matrix_transformation_group D.n) : analytic_on_complex_ball.local_parameter D (g * h) = analytic_on_complex_ball.local_parameter D g * analytic_on_complex_ball.local_parameter D h := by
  ext i j; simp [analytic_on_complex_ball.local_parameter, Matrix.mul_apply]

theorem local_parameter_one (D : IsHypersurfacePresentation) : analytic_on_complex_ball.local_parameter D 1 = 1 := by
  ext i j; by_cases h : i = j <;> simp [analytic_on_complex_ball.local_parameter, Matrix.one_apply, h]

theorem block_embedding_equivariant (D : IsHypersurfacePresentation) (γ : matrix_transformation_group D.n) (y : complex_coordinate_condition D.n ℝ) : block_mem_lie_algebra_iff (arithmeticAction_1 γ y) = analytic_on_complex_ball.local_parameter D γ *ᵥ block_mem_lie_algebra_iff y := by
  funext i; simp [block_mem_lie_algebra_iff, arithmeticAction_1, analytic_on_complex_ball.local_parameter, Matrix.mulVec, dotProduct]

theorem polynomial_frame_bound_of_positive_involution {D : IsHypersurfacePresentation} {s : ValuativeRankOneBounds} {l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)}
    {E₀ : Matrix (Fin s.N) (Fin D.n) ℂ} (hL : s.L = H.L) (hInv : PositiveTraceInvolution H 𝒬) (h_le_5518 : Frame s D.y₀ E₀)
    {Q : MvPolynomial (Fin s.N) ℤ} (hQ : Q ∈ 𝒬) (γ : matrix_transformation_group D.n) (hA : real_matrix_condition D.L D.y₀ γ) (h3 : ConjugatePeriodLattice 3 γ.1 1) :
    matrix_substitution_2 (analytic_on_complex_ball.local_parameter D γ) (matrix_substitution_2 E₀ (map (Int.castRingHom ℂ) Q)) = matrix_substitution_2 E₀ (map (Int.castRingHom ℂ) Q) := by
  obtain ⟨hrk, h_linIndep_16, exists_det_difference_representation, -⟩ := h_le_5518
  obtain ⟨⟨c, hc⟩, ⟨S, hS⟩, -⟩ := hInv
  obtain ⟨F, hEF⟩ := exists_right_inverse_of_full_row_rank hrk
  set q := map (Int.castRingHom ℂ) Q
  set A := analytic_on_complex_ball.local_parameter D γ with h_arg_14139
  set A' := analytic_on_complex_ball.local_parameter D γ⁻¹
  have h_mem_503 : A * A' = 1 := by rw [← local_parameter_mul_1, mul_inv_cancel, local_parameter_one]
  have valuation_test_element : ∀ x, A * ad D.L ℂ x = ad D.L ℂ (A *ᵥ x) * A := complex_cast_intertwines_ad D.L γ.1 hA.1
  have h_loc_22971 : ∀ y, E₀ *ᵥ (F *ᵥ y) = y := fun y => by
    rw [Matrix.mulVec_mulVec, hEF, Matrix.one_mulVec]
  have h_loc_1231 : ∀ x, E₀ *ᵥ x = 0 → E₀ *ᵥ (A *ᵥ x) = 0 := by
    intro x hx
    rw [exists_det_difference_representation] at hx ⊢
    intro y' hy'
    have hm : y' ∈ arithmeticAction_1 γ '' prime_quotient_substitution_relations D.L D.y₀ := by rw [hA.2]; exact hy'
    obtain ⟨y'', h_loc_10606, rfl⟩ := hm
    have e : ad D.L ℂ (block_mem_lie_algebra_iff (arithmeticAction_1 γ y'')) * A = A * ad D.L ℂ (block_mem_lie_algebra_iff y'') := by
      rw [block_embedding_equivariant]; exact (valuation_test_element _).symm
    show ad D.L ℂ (block_mem_lie_algebra_iff (arithmeticAction_1 γ y'')) *ᵥ (A *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec]
    have := hx y'' h_loc_10606
    show A *ᵥ (ad D.L ℂ (block_mem_lie_algebra_iff y'') *ᵥ x) = 0
    rw [show ad D.L ℂ (block_mem_lie_algebra_iff y'') *ᵥ x = 0 from this, Matrix.mulVec_zero]
  set G := E₀ * A * F with hG
  have hGE : G * E₀ = E₀ * A := by
    apply Matrix.toLin'.injective; apply LinearMap.ext; intro x
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    have h0 : E₀ *ᵥ (F *ᵥ (E₀ *ᵥ x) - x) = 0 := by rw [Matrix.mulVec_sub, h_loc_22971, sub_self]
    have h1 := h_loc_1231 _ h0
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, sub_eq_zero] at h1
    rw [hG]; simp only [← Matrix.mulVec_mulVec]; exact h1
  have ten_101 : ∀ i : ℕ, G ^ i * E₀ = E₀ * A ^ i := by
    intro i; induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, Matrix.mul_assoc, hGE, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  have h_loc_12436 : ∀ y, G * ad s.L ℂ y = ad s.L ℂ (G *ᵥ y) * G := by
    intro y
    have hy := h_loc_22971 y
    have wed_100 : E₀ *ᵥ (A *ᵥ (F *ᵥ y)) = G *ᵥ y := by
      rw [Matrix.mulVec_mulVec, ← hGE, ← Matrix.mulVec_mulVec, hy]
    have e : (G * ad s.L ℂ y) * E₀ = (ad s.L ℂ (G *ᵥ y) * G) * E₀ := by
      calc (G * ad s.L ℂ y) * E₀ = G * (ad s.L ℂ (E₀ *ᵥ (F *ᵥ y)) * E₀) := by rw [hy, Matrix.mul_assoc]
        _ = G * E₀ * ad D.L ℂ (F *ᵥ y) := by rw [← h_linIndep_16, ← Matrix.mul_assoc]
        _ = E₀ * (ad D.L ℂ (A *ᵥ (F *ᵥ y)) * A) := by rw [hGE, Matrix.mul_assoc, valuation_test_element]
        _ = ad s.L ℂ (E₀ *ᵥ (A *ᵥ (F *ᵥ y))) * (E₀ * A) := by
          rw [← Matrix.mul_assoc, h_linIndep_16, Matrix.mul_assoc]
        _ = (ad s.L ℂ (G *ᵥ y) * G) * E₀ := by rw [wed_100, ← hGE]; exact (Matrix.mul_assoc _ _ _).symm
    have := congrArg (fun M => M * F) e
    simp only [Matrix.mul_assoc, hEF, Matrix.mul_one] at this
    exact this
  have h_loc_17460 : IsUnit G := by
    have h1 : G * (E₀ * A' * F) = 1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGE, Matrix.mul_assoc E₀ A A', h_mem_503, Matrix.mul_one, hEF]
    exact (Matrix.isUnit_iff_isUnit_det G).mpr (Matrix.isUnit_det_of_right_inverse h1)
  have h_loc_20291 : ∀ i : ℕ, Lie.ProductFieldAutomorphism H.L (G ^ i) := by
    intro i
    refine ⟨h_loc_17460.pow i, ?_⟩
    rw [← hL]
    induction i with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      rw [pow_succ, Matrix.mul_assoc, h_loc_12436, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  have h_loc_852 : growth_subalgebra.AffineRelationSystem c (⊤ : Subring ℂ) :=
    ⟨(c.factorial : ℂ)⁻¹, trivial, inv_mul_cancel₀ (by exact_mod_cast c.factorial_ne_zero)⟩
  have h_mem_48 : ∀ k ∈ growth_subalgebra.G H ⊤ (⊤ : Subring ℂ), matrix_substitution_2 k q = q := by
    intro k hk
    have := (((hc ℂ h_loc_852 k).1).mp hk).2 Q hQ
    rwa [map_int_matrix_substitution_complex] at this
  choose δ h_le_3439 k h_loc_213 h_loc_3674 using fun i : ℕ => hS (G ^ i) (h_loc_20291 i)
  have h_loc_7251 : ∀ a b : ℕ, a < b → matrix_substitution_2 (G ^ a) q = matrix_substitution_2 (G ^ b) q → ∃ j, 0 < j ∧ matrix_substitution_2 (G ^ j) q = q := by
    intro a b hlt e
    refine ⟨b - a, by omega, ?_⟩
    have hb : G ^ b = G ^ (b - a) * G ^ a := by rw [← pow_add, Nat.sub_add_cancel hlt.le]
    rw [hb, matrix_substitution_mul] at e
    exact (matrix_substitution_injective _ (h_loc_17460.pow a) e).symm
  obtain ⟨a, b, eva_108, hf⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => (⟨δ i, h_le_3439 i⟩ : S))
  have hδ : δ a = δ b := congrArg Subtype.val hf
  have h_loc_9455 : matrix_substitution_2 (G ^ a) q = matrix_substitution_2 (G ^ b) q := by
    rw [h_loc_3674 a, h_loc_3674 b, matrix_substitution_mul, matrix_substitution_mul, h_mem_48 _ (h_loc_213 a), h_mem_48 _ (h_loc_213 b), hδ]
  obtain ⟨j, hj, h_mem_1544⟩ : ∃ j, 0 < j ∧ matrix_substitution_2 (G ^ j) q = q := by
    rcases lt_or_gt_of_ne eva_108 with h | h
    · exact h_loc_7251 a b h h_loc_9455
    · exact h_loc_7251 b a h h_loc_9455.symm
  have h_loc_24669 : ∀ i j, (3 : ℤ) ∣ (γ.1 - 1) i j := fun i j => by exact_mod_cast h3 i j
  have hsub : integral_matrix_substitution ℂ γ.1 = matrix_substitution_2 A := rfl
  have exists_strip_exp_power : (integral_matrix_substitution ℂ γ.1)^[j] (matrix_substitution_2 E₀ q) = matrix_substitution_2 E₀ q := by
    rw [hsub, iterate_matrix_substitution_eq_pow, ← matrix_substitution_mul, ← ten_101, matrix_substitution_mul, h_mem_1544]
  have := complex_substitution_fixed_of_periodic γ.1 h_loc_24669 j hj _ exists_strip_exp_power
  rwa [hsub] at this

theorem differential_integrality : differential_integrality_property := by
  intro D s l H ν 𝒬 E₀ h_loc_24376 hBf γ hγ Q hQ
  rw [map_int_matrix_substitution_complex, map_int_matrix_substitution_complex, matrix_substitution_mul]
  set P := matrix_substitution_2 E₀ (map (Int.castRingHom ℂ) Q)
  let ThetaLevelHypotheses : Subgroup (matrix_transformation_group D.n) :=
    { carrier := {g | matrix_substitution_2 (analytic_on_complex_ball.local_parameter D g) P = P}
      mul_mem' := fun {g h} hg hh => by
        have hg' : matrix_substitution_2 (analytic_on_complex_ball.local_parameter D g) P = P := hg
        have hh' : matrix_substitution_2 (analytic_on_complex_ball.local_parameter D h) P = P := hh
        show matrix_substitution_2 (analytic_on_complex_ball.local_parameter D (g * h)) P = P
        rw [local_parameter_mul_1, matrix_substitution_mul, hg', hh']
      one_mem' := by
        show matrix_substitution_2 (analytic_on_complex_ball.local_parameter D 1) P = P
        rw [local_parameter_one, matrix_substitution_one]
      inv_mem' := fun {g} hg => by
        have hg' : matrix_substitution_2 (analytic_on_complex_ball.local_parameter D g) P = P := hg
        show matrix_substitution_2 (analytic_on_complex_ball.local_parameter D g⁻¹) P = P
        calc matrix_substitution_2 (analytic_on_complex_ball.local_parameter D g⁻¹) P = matrix_substitution_2 (analytic_on_complex_ball.local_parameter D g⁻¹) (matrix_substitution_2 (analytic_on_complex_ball.local_parameter D g) P) := by rw [hg']
          _ = P := by rw [← matrix_substitution_mul, ← local_parameter_mul_1, mul_inv_cancel, local_parameter_one, matrix_substitution_one]                                         }
  have hle : D.norm_kronecker_eq_mul 3 ≤ ThetaLevelHypotheses := by
    show Subgroup.closure _ ≤ ThetaLevelHypotheses
    rw [Subgroup.closure_le]
    rintro g ⟨hA, h3⟩
    exact polynomial_frame_bound_of_positive_involution h_loc_24376.exists_uniformization_lattice.1 h_loc_24376.inv hBf.2.1 hQ g hA h3
  exact hle hγ

end h_arg_8820

end finite_scale_index.valuation_matrix_subring
