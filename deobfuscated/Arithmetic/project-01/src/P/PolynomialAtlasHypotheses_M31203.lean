import Mathlib
import P.SmoothHomogeneousPresentation_M77948

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.M.PolynomialValuation_7

open Matrix

section Val

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))

def Pol_101 : Subring K where
  carrier := {x | 0 ≤ v x}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, AddValuation.map_mul] at *
    exact add_nonneg ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (v.map_add a b)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [Set.mem_ofPred_eq, AddValuation.map_neg] using ha

def I : Ideal (Pol_101 v) where
  carrier := {x | 1 ≤ v (x : K)}
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (v.map_add _ _)
  zero_mem' := by simp
  smul_mem' c x hx := by
    show 1 ≤ v ((c : K) * x)
    rw [AddValuation.map_mul]
    calc (1 : WithTop ℤ) = 0 + 1 := by simp
      _ ≤ v c + v x := add_le_add c.2 hx

noncomputable def dist_le_of_rare_residue_error (x : K) : Pol_101 v ⧸ I v :=
  if h : 0 ≤ v x then Ideal.Quotient.mk _ ⟨x, h⟩ else 0

variable {v}

theorem matrix_reduction_of_height_bounds {x : K} (h : 0 ≤ v x) : dist_le_of_rare_residue_error v x = Ideal.Quotient.mk _ ⟨x, h⟩ := dif_pos h

theorem integral_add_eq_integral_sum {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) : 0 ≤ v (x + y) :=
  le_trans (le_min hx hy) (v.map_add x y)

theorem den_mul_matrix_eq_one {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) : 0 ≤ v (x * y) := by
  rw [AddValuation.map_mul]; exact add_nonneg hx hy

theorem valuation_neg_nonneg {x : K} (hx : 0 ≤ v x) : 0 ≤ v (-x) := by rwa [AddValuation.map_neg]

theorem residue_reduction_add {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) :
    dist_le_of_rare_residue_error v (x + y) = dist_le_of_rare_residue_error v x + dist_le_of_rare_residue_error v y := by
  rw [matrix_reduction_of_height_bounds hx, matrix_reduction_of_height_bounds hy, matrix_reduction_of_height_bounds (integral_add_eq_integral_sum hx hy), ← map_add]; rfl

theorem reduce_prime_pow_mul {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) :
    dist_le_of_rare_residue_error v (x * y) = dist_le_of_rare_residue_error v x * dist_le_of_rare_residue_error v y := by
  rw [matrix_reduction_of_height_bounds hx, matrix_reduction_of_height_bounds hy, matrix_reduction_of_height_bounds (den_mul_matrix_eq_one hx hy), ← map_mul]; rfl

theorem reduction_neg {x : K} (hx : 0 ≤ v x) : dist_le_of_rare_residue_error v (-x) = -dist_le_of_rare_residue_error v x := by
  rw [matrix_reduction_of_height_bounds hx, matrix_reduction_of_height_bounds (valuation_neg_nonneg hx), ← map_neg]; rfl

theorem pow_succ_le_sup : dist_le_of_rare_residue_error v (1 : K) = 1 := by
  rw [matrix_reduction_of_height_bounds (by simp), ← map_one (Ideal.Quotient.mk (I v))]; rfl

theorem dist_le_of_rare_residue_error_eq_zero_iff {x : K} (hx : 0 ≤ v x) : dist_le_of_rare_residue_error v x = 0 ↔ 1 ≤ v x := by
  rw [matrix_reduction_of_height_bounds hx, Ideal.Quotient.eq_zero_iff_mem]; rfl

theorem local_error_eq_zero_of_one_le {x : K} (hx : 1 ≤ v x) : dist_le_of_rare_residue_error v x = 0 :=
  (dist_le_of_rare_residue_error_eq_zero_iff (le_trans zero_le_one hx)).2 hx

theorem residue_error_distance_eq {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) (h : 1 ≤ v (x - y)) :
    dist_le_of_rare_residue_error v x = dist_le_of_rare_residue_error v y := by
  have : dist_le_of_rare_residue_error v (x - y) = 0 := local_error_eq_zero_of_one_le h
  rw [sub_eq_add_neg, residue_reduction_add hx (valuation_neg_nonneg hy), reduction_neg hy] at this
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this)

def admissible_matrix (A : Matrix (Fin 3) (Fin 3) K) : Prop := ∀ i j, 0 ≤ v (A i j)

theorem admissible_matrix_composition {A B : Matrix (Fin 3) (Fin 3) K} (hA : admissible_matrix (v := v) A) (hB : admissible_matrix (v := v) B) :
    (A * B).map (dist_le_of_rare_residue_error v) = A.map (dist_le_of_rare_residue_error v) * B.map (dist_le_of_rare_residue_error v) := by
  ext i j
  simp only [map_apply, mul_apply, Fin.sum_univ_three]
  have h0 := den_mul_matrix_eq_one (hA i 0) (hB 0 j)
  have h1 := den_mul_matrix_eq_one (hA i 1) (hB 1 j)
  have h2 := den_mul_matrix_eq_one (hA i 2) (hB 2 j)
  rw [residue_reduction_add (integral_add_eq_integral_sum h0 h1) h2, residue_reduction_add h0 h1, reduce_prime_pow_mul (hA i 0) (hB 0 j),
    reduce_prime_pow_mul (hA i 1) (hB 1 j), reduce_prime_pow_mul (hA i 2) (hB 2 j)]

theorem admissible_matrix_comparison {A B : Matrix (Fin 3) (Fin 3) K} (hA : admissible_matrix (v := v) A) (hB : admissible_matrix (v := v) B) :
    admissible_matrix (v := v) (A * B) := by
  intro i j
  simp only [mul_apply, Fin.sum_univ_three]
  exact integral_add_eq_integral_sum (integral_add_eq_integral_sum (den_mul_matrix_eq_one (hA i 0) (hB 0 j)) (den_mul_matrix_eq_one (hA i 1) (hB 1 j)))
    (den_mul_matrix_eq_one (hA i 2) (hB 2 j))

end Val

theorem eq_zero_of_nilpotent_commutator {R : Type*} [CommRing R] (A B Z : Matrix (Fin 3) (Fin 3) R)
    (c : R) (hc : IsUnit c) (hA : A ^ 3 = 0) (hB : B ^ 3 = 0)
    (h : c • Z = A * Z - Z * B) : Z = 0 := by
  obtain ⟨u, rfl⟩ := hc
  open Polynomial in
  set p : R[X] := X + C (u : R)
  set q : R[X] := C (↑u⁻¹ : R) - C (↑u⁻¹ : R) ^ 2 * X + C (↑u⁻¹ : R) ^ 3 * X ^ 2
  have hp : aeval B p = B + (u : R) • 1 := by
    simp [p, Algebra.algebraMap_eq_smul_one]
  have h1 : A * Z = Z * aeval B p := by
    rw [hp, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, h]; abel
  have h3 : A ^ 3 * Z = Z * aeval B (p ^ 3) := by
    rw [map_pow, pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
    simp only [Matrix.mul_assoc, h1]
    rw [← Matrix.mul_assoc A Z, h1, Matrix.mul_assoc, ← Matrix.mul_assoc A Z, h1, Matrix.mul_assoc]
  have huv : C (u : R) * C (↑u⁻¹ : R) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hpq : p * q = 1 + C (↑u⁻¹ : R) ^ 3 * X ^ 3 := by
    simp only [p, q]
    linear_combination (1 - X * C (↑u⁻¹ : R) + X ^ 2 * C (↑u⁻¹ : R) ^ 2) * huv
  have bounded_field_representation_one : aeval B ((p * q) ^ 3) = 1 := by
    rw [hpq]; simp only [map_pow, map_add, map_mul, map_one, aeval_X, hB, mul_zero, add_zero, one_pow]
  calc Z = Z * aeval B ((p * q) ^ 3) := by rw [bounded_field_representation_one, Matrix.mul_one]
    _ = (A ^ 3 * Z) * aeval B (q ^ 3) := by
      rw [h3, mul_pow, map_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hA, Matrix.zero_mul, Matrix.zero_mul]

end residue_matrix_condition_6.M.PolynomialValuation_7

namespace residue_matrix_condition_6.M.PolynomialValuation_7

open Matrix

section residue_derivation_compatible

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}

theorem admissible_matrix_pair_bound {A B : Matrix (Fin 3) (Fin 3) K} (hA : admissible_matrix (v := v) A) (hB : admissible_matrix (v := v) B) :
    (A + B).map (dist_le_of_rare_residue_error v) = A.map (dist_le_of_rare_residue_error v) + B.map (dist_le_of_rare_residue_error v) := by
  ext i j; simp only [map_apply, Matrix.add_apply]; exact residue_reduction_add (hA i j) (hB i j)

theorem admissible_matrix_pair_relation {A B : Matrix (Fin 3) (Fin 3) K} (hA : admissible_matrix (v := v) A) (hB : admissible_matrix (v := v) B) :
    (A - B).map (dist_le_of_rare_residue_error v) = A.map (dist_le_of_rare_residue_error v) - B.map (dist_le_of_rare_residue_error v) := by
  ext i j; simp only [map_apply, Matrix.sub_apply]
  rw [sub_eq_add_neg, residue_reduction_add (hA i j) (valuation_neg_nonneg (hB i j)), reduction_neg (hB i j), ← sub_eq_add_neg]

theorem admissible_scalar_bound {c : K} (hc : 0 ≤ v c) {A : Matrix (Fin 3) (Fin 3) K} (hA : admissible_matrix (v := v) A) :
    (c • A).map (dist_le_of_rare_residue_error v) = dist_le_of_rare_residue_error v c • A.map (dist_le_of_rare_residue_error v) := by
  ext i j; simp only [map_apply, Matrix.smul_apply, smul_eq_mul]; exact reduce_prime_pow_mul hc (hA i j)

theorem admissible_matrix_comparison_1 {A B : Matrix (Fin 3) (Fin 3) K} (hA : admissible_matrix (v := v) A) (hB : admissible_matrix (v := v) B) :
    admissible_matrix (v := v) (A + B) := fun i j => integral_add_eq_integral_sum (hA i j) (hB i j)

theorem admissible_matrix_comparison_2 {A B : Matrix (Fin 3) (Fin 3) K} (hA : admissible_matrix (v := v) A) (hB : admissible_matrix (v := v) B) :
    admissible_matrix (v := v) (A - B) := fun i j => by
  simp only [Matrix.sub_apply, sub_eq_add_neg]; exact integral_add_eq_integral_sum (hA i j) (valuation_neg_nonneg (hB i j))

theorem admissible_scalar_compatibility {c : K} (hc : 0 ≤ v c) {A : Matrix (Fin 3) (Fin 3) K} (hA : admissible_matrix (v := v) A) :
    admissible_matrix (v := v) (c • A) := fun i j => den_mul_matrix_eq_one hc (hA i j)

variable (θ : Derivation R K K)

theorem derivation_matrix_mul_1 (A B : Matrix (Fin 3) (Fin 3) K) :
    (A * B).map θ = A.map θ * B + A * B.map θ := by
  ext i j
  simp only [map_apply, mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

variable {π : K}

theorem product_coordinate_ne_zero (uniformizer_valuation_lt_one : v π = 1) : π ≠ 0 := by
  rintro rfl; simp at uniformizer_valuation_lt_one

theorem integral_log_derivative_matrix (hπ : θ π = π) (uniformizer_valuation_lt_one : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g)) {y : K}
    (hy : y ≠ 0) : 0 ≤ v (θ y / y) := by
  have uniformizer_ne_zero_1 := product_coordinate_ne_zero uniformizer_valuation_lt_one
  have key : ∀ m : ℕ, ∀ y : K, v y = ((m : ℤ) : WithTop ℤ) → 0 ≤ v (θ y / y) := by
    intro m
    induction m with
    | zero =>
      intro y hy
      rw [AddValuation.map_div, hy]
      simp only [Nat.cast_zero, WithTop.coe_zero, sub_zero]
      exact le_trans zero_le_one (hO y (by rw [hy]; simp))
    | succ m ih =>
      intro y hy
      have hy0 : y ≠ 0 := by
        rintro rfl; rw [AddValuation.map_zero] at hy; exact WithTop.top_ne_coe hy
      have h1 : v (y / π) = ((m : ℤ) : WithTop ℤ) := by
        rw [AddValuation.map_div, hy, uniformizer_valuation_lt_one, ← WithTop.coe_one, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
        congr 1; push_cast; ring
      have h2 := ih (y / π) h1
      have : θ y / y = θ (y / π) / (y / π) + 1 := by
        rw [Derivation.leibniz_div, hπ]
        simp only [smul_eq_mul]
        field_simp
        ring
      rw [this]
      exact integral_add_eq_integral_sum h2 (by simp)
  have eva_108 : v y ≠ ⊤ := fun h => hy ((AddValuation.top_iff v).1 h)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 eva_108
  rcases le_or_gt 0 n with h | h
  · exact key n.toNat y (by rw [← hn]; congr 1; omega)
  · have hi : v y⁻¹ = (((-n).toNat : ℤ) : WithTop ℤ) := by
      rw [AddValuation.map_inv, ← hn, ← WithTop.LinearOrderedAddCommGroup.coe_neg]
      congr 1; omega
    have := key _ _ hi
    have e : θ y⁻¹ / y⁻¹ = -(θ y / y) := by
      rw [Derivation.leibniz_inv]; simp only [smul_eq_mul]; field_simp
    rwa [e, AddValuation.map_neg] at this

theorem uniformizer_matrix_estimate_1 (hπ : θ π = π) (uniformizer_valuation_lt_one : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 0)
    (A B Y : Matrix (Fin 3) (Fin 3) K) (hA : admissible_matrix (v := v) A) (hB : admissible_matrix (v := v) B)
    (complex_derivative_eq : (A.map (dist_le_of_rare_residue_error v)) ^ 3 = 0) (finite_module_eq : (B.map (dist_le_of_rare_residue_error v)) ^ 3 = 0)
    (hY : Y.map θ = A * Y - Y * B) : admissible_matrix (v := v) Y := by
  have uniformizer_ne_zero_1 := product_coordinate_ne_zero uniformizer_valuation_lt_one
  have h_loc_17489 : ∀ k : ℕ, v (π ^ k) = ((k : ℤ) : WithTop ℤ) := by
    intro k; rw [AddValuation.map_pow, uniformizer_valuation_lt_one]; simp
  have step : ∀ k : ℕ, admissible_matrix (v := v) (π ^ (k + 1) • Y) → admissible_matrix (v := v) (π ^ k • Y) := by
    intro k int_109
    set Z := π ^ (k + 1) • Y with h_arg_7554
    have hc : v ((k + 1 : ℕ) : K) = 0 := hn _ (by omega)
    have hc' : v ((k + 1 : ℕ) : K)⁻¹ = 0 := by rw [AddValuation.map_inv, hc]; simp
    have h_le_1240 : A * Z - Z * B = π ^ (k + 1) • Y.map θ := by
      rw [hY, h_arg_7554, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    have h_loc_6514 : Z.map θ = ((k + 1 : ℕ) : K) • Z + (A * Z - Z * B) := by
      rw [h_le_1240]
      ext i j
      simp only [h_arg_7554, map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Derivation.leibniz,
        Derivation.leibniz_pow, hπ]
      simp only [smul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    have hc0 : (0 : WithTop ℤ) ≤ v ((k + 1 : ℕ) : K) := hc.symm.le
    have h_loc_10644 : ((Z.map θ).map (dist_le_of_rare_residue_error v)) = 0 := by
      ext i j; exact local_error_eq_zero_of_one_le (hO _ (int_109 i j))
    rw [h_loc_6514, admissible_matrix_pair_bound (admissible_scalar_compatibility hc0 int_109) (admissible_matrix_comparison_2 (admissible_matrix_comparison hA int_109) (admissible_matrix_comparison int_109 hB)),
      admissible_matrix_pair_relation (admissible_matrix_comparison hA int_109) (admissible_matrix_comparison int_109 hB), admissible_matrix_composition hA int_109, admissible_matrix_composition int_109 hB,
      admissible_scalar_bound hc0 int_109] at h_loc_10644
    have hu : IsUnit (dist_le_of_rare_residue_error v ((k + 1 : ℕ) : K)) := by
      refine IsUnit.of_mul_eq_one (dist_le_of_rare_residue_error v ((k + 1 : ℕ) : K)⁻¹) ?_
      rw [← reduce_prime_pow_mul hc0 hc'.symm.le, mul_inv_cancel₀ (by intro h; rw [h, AddValuation.map_zero] at hc; exact absurd hc WithTop.top_ne_zero),
        pow_succ_le_sup]
    have h0 := eq_zero_of_nilpotent_commutator (A.map (dist_le_of_rare_residue_error v)) (B.map (dist_le_of_rare_residue_error v)) (Z.map (dist_le_of_rare_residue_error v))
      (-dist_le_of_rare_residue_error v ((k + 1 : ℕ) : K)) hu.neg complex_derivative_eq finite_module_eq (by rw [neg_smul]; exact (neg_eq_of_add_eq_zero_left h_loc_10644).symm ▸ by abel)
    intro i j
    have h1 : 1 ≤ v (Z i j) := by
      have := congrFun (congrFun h0 i) j
      simp only [map_apply, Matrix.zero_apply] at this
      exact (dist_le_of_rare_residue_error_eq_zero_iff (int_109 i j)).1 this
    have h2 : Z i j = π * (π ^ k • Y) i j := by simp [h_arg_7554, pow_succ]; ring
    rw [h2, AddValuation.map_mul, uniformizer_valuation_lt_one] at h1
    have : (1 : WithTop ℤ) + 0 ≤ 1 + v ((π ^ k • Y) i j) := by simpa using h1
    exact (WithTop.add_le_add_iff_left WithTop.one_ne_top).1 this
  have desc : ∀ j k : ℕ, admissible_matrix (v := v) (π ^ (k + j) • Y) → admissible_matrix (v := v) (π ^ k • Y) := by
    intro j
    induction j with
    | zero => intro k h; simpa using h
    | succ j ih => intro k h; exact ih k (step (k + j) (by rwa [← add_assoc] at h))
  have exists_uniform_residue_bound : ∀ i j, ∀ᶠ k in Filter.atTop, 0 ≤ v ((π ^ k • Y) i j) := by
    intro i j
    by_cases hy : Y i j = 0
    · exact Filter.Eventually.of_forall fun k => by simp [hy]
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 fun h => hy ((AddValuation.top_iff v).1 h)
      refine Filter.eventually_atTop.2 ⟨n.natAbs, fun k hk => ?_⟩
      rw [Matrix.smul_apply, smul_eq_mul, AddValuation.map_mul, h_loc_17489, ← hn, ← WithTop.coe_add]
      exact WithTop.coe_nonneg.2 (by omega)
  have ev : ∀ᶠ k in Filter.atTop, admissible_matrix (v := v) (π ^ k • Y) := by
    simp only [admissible_matrix]
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; exact exists_uniform_residue_bound i
  obtain ⟨k, hk⟩ := ev.exists
  have := desc k 0 (by simpa using hk)
  simpa using this

end residue_derivation_compatible

end residue_matrix_condition_6.M.PolynomialValuation_7

namespace residue_matrix_condition_6.M.PolynomialValuation_7

open Matrix

section Conj

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] (v : AddValuation K (WithTop ℤ))
  (θ : Derivation R K K)

noncomputable def recursive_weight_bound (x : K) : Fin 3 → K := if v x < 0 then ![x, 1, x⁻¹] else ![1, 1, 1]

noncomputable def ternary_parameter_matrix_1 (x : K) : Matrix (Fin 3) (Fin 3) K :=
  θ x • (diagonal (recursive_weight_bound v x) * parameter_matrix_3 x * diagonal (fun i => (recursive_weight_bound v x i)⁻¹)) +
    diagonal (fun i => θ (recursive_weight_bound v x i) / recursive_weight_bound v x i)

variable {v}

theorem weight_ne_top_of_coordinate_bounds {x : K} (hx : x ≠ 0) (i : Fin 3) : recursive_weight_bound v x i ≠ 0 := by
  unfold recursive_weight_bound; split_ifs <;> fin_cases i <;> simp [hx]

theorem diagonal_conjugation_under_map (g' g : Fin 3 → K) (hg' : ∀ i, g' i ≠ 0) (hg : ∀ i, g i ≠ 0)
    (Ψ B' B : Matrix (Fin 3) (Fin 3) K) (c' c : K)
    (hΨ : Ψ.map θ = c' • (B' * Ψ) - c • (Ψ * B)) :
    (diagonal g' * Ψ * diagonal (fun i => (g i)⁻¹)).map θ =
      (c' • (diagonal g' * B' * diagonal (fun i => (g' i)⁻¹)) +
          diagonal (fun i => θ (g' i) / g' i)) * (diagonal g' * Ψ * diagonal (fun i => (g i)⁻¹)) -
        (diagonal g' * Ψ * diagonal (fun i => (g i)⁻¹)) *
          (c • (diagonal g * B * diagonal (fun i => (g i)⁻¹)) +
            diagonal (fun i => θ (g i) / g i)) := by
  have e : ∀ i j, θ (Ψ i j) = c' * ∑ k, B' i k * Ψ k j - c * ∑ k, Ψ i k * B k j := by
    intro i j
    have := congrFun (congrFun hΨ i) j
    simpa [Matrix.mul_apply] using this
  have h_loc_14425 := hg' 0
  have h_loc_8753 := hg' 1
  have h_loc_16025 := hg' 2
  have hg0 := hg 0
  have hg1 := hg 1
  have hg2 := hg 2
  ext i j
  simp only [map_apply, diagonal_mul, mul_diagonal, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three, diagonal_apply,
    Derivation.leibniz, Derivation.leibniz_inv, e]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, e, Derivation.leibniz_inv] <;> field_simp <;> ring

end Conj

end residue_matrix_condition_6.M.PolynomialValuation_7

namespace residue_matrix_condition_6.M.PolynomialValuation_7

open Matrix

section polynomial_ideal_degree_condition

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}
  (θ : Derivation R K K) {π : K}

theorem ad_mul_vec_eq_zero_map : dist_le_of_rare_residue_error v (0 : K) = 0 := local_error_eq_zero_of_one_le (by simp)

theorem residue_two : dist_le_of_rare_residue_error v (2 : K) = 2 := by
  rw [show (2 : K) = 1 + 1 by norm_num, residue_reduction_add (by simp) (by simp), pow_succ_le_sup]; norm_num

theorem admissible_matrix_of_unit_two (hπ : θ π = π) (uniformizer_valuation_lt_one : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (h2 : v (2 : K) = 0) {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    admissible_matrix (v := v) (ternary_parameter_matrix_1 v θ x) ∧ ((ternary_parameter_matrix_1 v θ x).map (dist_le_of_rare_residue_error v)) ^ 3 = 0 := by
  have h_loc_3325 : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have h2' : (0 : WithTop ℤ) ≤ v (2 : K) := h2.symm.le
  have h_le_6587 : (2 : K) ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero] at h2; exact WithTop.top_ne_zero h2
  have norm_inv_two_mul_i_le_one : 0 ≤ v (2 : K)⁻¹ := by rw [AddValuation.map_inv, h2]; simp
  have hsub : θ (x - 1) = θ x := by simp
  have lx := integral_log_derivative_matrix θ hπ uniformizer_valuation_lt_one hO hx0
  have h_loc_20105 := integral_log_derivative_matrix θ hπ uniformizer_valuation_lt_one hO h_loc_3325
  by_cases hx : v x < 0
  · set lm := θ x / x with hlm
    set mu := θ x / (x - 1) with h_loc_24055
    have hN : ternary_parameter_matrix_1 v θ x = !![lm, mu, 0; -(lm * 2⁻¹), 0, mu * 2⁻¹; 0, -lm, -lm] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ternary_parameter_matrix_1, recursive_weight_bound, hx, parameter_matrix_3, ternary_matrix_1, residue_matrix_condition_6.a, Matrix.mul_apply, Fin.sum_univ_three,
          Derivation.leibniz_inv, hlm, h_loc_24055] <;> field_simp <;> ring
    have h_le_3802 : 0 ≤ v lm := lx
    have h_le_3245 : 0 ≤ v mu := by rw [h_loc_24055, ← hsub]; exact h_loc_20105
    have hinv : 1 ≤ v (x - 1)⁻¹ := by
      rw [AddValuation.map_inv, v.map_sub_eq_of_lt_left (by rw [v.map_one]; exact hx)]
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hx)
      rw [← hn] at hx ⊢
      rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_one, WithTop.coe_le_coe]
      have : n < 0 := by exact_mod_cast hx
      omega
    have hdiff : 1 ≤ v (lm - mu) := by
      have e : lm - mu = -(lm * (x - 1)⁻¹) := by
        rw [hlm, h_loc_24055]; field_simp; ring
      rw [e, AddValuation.map_neg, AddValuation.map_mul]
      calc (1 : WithTop ℤ) = 0 + 1 := by simp
        _ ≤ _ := add_le_add h_le_3802 hinv
    set h := dist_le_of_rare_residue_error v (lm * 2⁻¹) with hh
    have hl : dist_le_of_rare_residue_error v lm = 2 * h := by
      rw [hh, show lm = 2 * (lm * 2⁻¹) by field_simp, reduce_prime_pow_mul h2' (den_mul_matrix_eq_one h_le_3802 norm_inv_two_mul_i_le_one), residue_two]
      congr 1
      rw [show 2 * (lm * 2⁻¹) * 2⁻¹ = lm * 2⁻¹ by field_simp]
    have h_loc_11166 : dist_le_of_rare_residue_error v lm = dist_le_of_rare_residue_error v mu := residue_error_distance_eq h_le_3802 h_le_3245 hdiff
    have hm : dist_le_of_rare_residue_error v mu = 2 * h := h_loc_11166 ▸ hl
    have h_le_3312 : dist_le_of_rare_residue_error v (mu * 2⁻¹) = h := by
      rw [reduce_prime_pow_mul h_le_3245 norm_inv_two_mul_i_le_one, hh, reduce_prime_pow_mul h_le_3802 norm_inv_two_mul_i_le_one, h_loc_11166]
    have e1 : dist_le_of_rare_residue_error v (-(lm * 2⁻¹)) = -h := reduction_neg (den_mul_matrix_eq_one h_le_3802 norm_inv_two_mul_i_le_one)
    have e2 : dist_le_of_rare_residue_error v (-lm) = -(2 * h) := by rw [reduction_neg h_le_3802, hl]
    have hR : (ternary_parameter_matrix_1 v θ x).map (dist_le_of_rare_residue_error v) = !![2 * h, 2 * h, 0; -h, 0, h; 0, -(2 * h), -(2 * h)] := by
      rw [hN]; ext i j
      fin_cases i <;> fin_cases j <;> simp [hl, hm, h_le_3312, e1, e2, ad_mul_vec_eq_zero_map]
    refine ⟨?_, ?_⟩
    · intro i j
      rw [hN]
      fin_cases i <;> fin_cases j <;>
        first | exact h_le_3802 | exact h_le_3245 | exact valuation_neg_nonneg (den_mul_matrix_eq_one h_le_3802 norm_inv_two_mul_i_le_one) | exact den_mul_matrix_eq_one h_le_3245 norm_inv_two_mul_i_le_one | exact valuation_neg_nonneg h_le_3802 | simp
    · rw [hR]; ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · set nu := θ x * residue_matrix_condition_6.a x with h_loc_6260
    have hN : ternary_parameter_matrix_1 v θ x = !![0, 2 * nu, 0; -(θ x * 2⁻¹), 0, nu; 0, -θ x, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ternary_parameter_matrix_1, recursive_weight_bound, hx, parameter_matrix_3, ternary_matrix_1, Matrix.mul_apply, Fin.sum_univ_three, h_loc_6260] <;>
        first | ring1 | simp [h_le_6587]
    have h_le_4905 : 1 ≤ v (θ x) := hO x (not_lt.1 hx)
    have h_le_2556 : 0 ≤ v (θ x) := le_trans zero_le_one h_le_4905
    have h_le_8425 : 0 ≤ v nu := by
      have e : nu = 2⁻¹ * (θ (x - 1) / (x - 1) - θ x / x) := by
        rw [hsub, h_loc_6260]; unfold residue_matrix_condition_6.a; field_simp; ring
      rw [e, sub_eq_add_neg]
      exact den_mul_matrix_eq_one norm_inv_two_mul_i_le_one (integral_add_eq_integral_sum h_loc_20105 (valuation_neg_nonneg lx))
    have e1 : dist_le_of_rare_residue_error v (-(θ x * 2⁻¹)) = 0 := by
      refine local_error_eq_zero_of_one_le ?_
      rw [AddValuation.map_neg, AddValuation.map_mul]
      calc (1 : WithTop ℤ) = 1 + 0 := by simp
        _ ≤ _ := add_le_add h_le_4905 norm_inv_two_mul_i_le_one
    have e2 : dist_le_of_rare_residue_error v (-θ x) = 0 := local_error_eq_zero_of_one_le (by rwa [AddValuation.map_neg])
    have spe_100 : dist_le_of_rare_residue_error v (2 * nu) = 2 * dist_le_of_rare_residue_error v nu := by rw [reduce_prime_pow_mul h2' h_le_8425, residue_two]
    have hR : (ternary_parameter_matrix_1 v θ x).map (dist_le_of_rare_residue_error v) = !![0, 2 * dist_le_of_rare_residue_error v nu, 0; 0, 0, dist_le_of_rare_residue_error v nu; 0, 0, 0] := by
      rw [hN]; ext i j
      fin_cases i <;> fin_cases j <;> simp [e1, e2, spe_100, ad_mul_vec_eq_zero_map]
    refine ⟨?_, ?_⟩
    · intro i j
      rw [hN]
      fin_cases i <;> fin_cases j <;>
        first | exact h_le_8425 | exact den_mul_matrix_eq_one h2' h_le_8425 | exact valuation_neg_nonneg h_le_2556 | exact valuation_neg_nonneg (den_mul_matrix_eq_one h_le_2556 norm_inv_two_mul_i_le_one) | simp
    · rw [hR]; ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

end polynomial_ideal_degree_condition

end residue_matrix_condition_6.M.PolynomialValuation_7

namespace residue_matrix_condition_6.M.PolynomialValuation_7

open Matrix

section Loc

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}
  (θ : Derivation R K K) {π : K}

theorem uniformizer_matrix_estimate (hπ : θ π = π) (uniformizer_valuation_lt_one : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 0) {l l' : K} (hlo_200 : l ≠ 0) (level_ne_one : l ≠ 1)
    (h_ne_89 : l' ≠ 0) (h_arg_10871 : l' ≠ 1) (Ψ : Matrix (Fin 3) (Fin 3) K)
    (hΨ : Ψ.map θ = θ l' • (parameter_matrix_3 l' * Ψ) - θ l • (Ψ * parameter_matrix_3 l)) :
    0 ≤ v (recursive_weight_bound v l' 0 * Ψ 0 2 * (recursive_weight_bound v l 2)⁻¹) := by
  have h2 : v (2 : K) = 0 := by simpa using hn 2 (by norm_num)
  obtain ⟨hA, complex_derivative_eq⟩ := admissible_matrix_of_unit_two θ hπ uniformizer_valuation_lt_one hO h2 h_ne_89 h_arg_10871
  obtain ⟨hB, finite_module_eq⟩ := admissible_matrix_of_unit_two θ hπ uniformizer_valuation_lt_one hO h2 hlo_200 level_ne_one
  have heq := diagonal_conjugation_under_map θ (recursive_weight_bound v l') (recursive_weight_bound v l) (weight_ne_top_of_coordinate_bounds h_ne_89) (weight_ne_top_of_coordinate_bounds hlo_200) Ψ (parameter_matrix_3 l') (parameter_matrix_3 l)
    (θ l') (θ l) hΨ
  have hY := uniformizer_matrix_estimate_1 θ hπ uniformizer_valuation_lt_one hO hn _ _ _ hA hB complex_derivative_eq finite_module_eq
    (show _ = ternary_parameter_matrix_1 v θ l' * _ - _ * ternary_parameter_matrix_1 v θ l from heq) 0 2
  simpa [diagonal_mul, mul_diagonal] using hY

end Loc

end residue_matrix_condition_6.M.PolynomialValuation_7
