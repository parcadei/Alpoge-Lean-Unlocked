import Mathlib
import P.ExistsBoundedIntegerKernelGenerators_M39599
import P.ArithmeticAction_M86749

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis
open Matrix

section h_arg_4059
variable {V : Type} [AddCommGroup V] [Module ℚ V] (Λ : AddSubgroup V) (f : V →ₗ[ℚ] V)

theorem pow_preserves_lattice (hf : ∀ x ∈ Λ, f x ∈ Λ) (j : ℕ) : ∀ x ∈ Λ, (f ^ j) x ∈ Λ := by
  induction j with
  | zero => intro x hx; simpa using hx
  | succ j ih => intro x hx; rw [pow_succ', Module.End.mul_apply]; exact hf _ (ih x hx)

theorem pow_sub_id_div_three_mem (hf : ∀ x ∈ Λ, f x ∈ Λ) (h1 : ∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ) (j : ℕ) :
    ∀ x ∈ Λ, (3 : ℚ)⁻¹ • ((f ^ j) x - x) ∈ Λ := by
  induction j with
  | zero => intro x _; simpa using Λ.zero_mem
  | succ j ih =>
    intro x hx
    have e : (f ^ (j + 1)) x - x = f ((f ^ j) x - x) + (f x - x) := by
      rw [pow_succ', Module.End.mul_apply, map_sub]; abel
    rw [e, smul_add, ← map_smul]
    exact add_mem (hf _ (ih x hx)) (h1 x hx)

theorem map_smul_sub_smul (c : ℚ) (y : V) : f (c • y) - c • y = c • (f y - y) := by rw [map_smul, smul_sub]

theorem int_smul_mem_lattice (a : ℤ) {w : V} (h : w ∈ Λ) : (a : ℚ) • w ∈ Λ := by
  rw [Int.cast_smul_eq_zsmul]; exact Λ.zsmul_mem h a

theorem fixed_of_order_coprime_three (sep : ∀ x, (∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • x ∈ Λ) → x = 0)
    (hf : ∀ x ∈ Λ, f x ∈ Λ) (h1 : ∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ)
    (k : ℕ) (hk : ¬ 3 ∣ k) (h_inj_122 : ∀ x ∈ Λ, (f ^ k) x = x) : ∀ x ∈ Λ, f x = x := by
  obtain ⟨a, b, hab⟩ : IsCoprime (k : ℤ) 3 :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hk).symm
  have hab' : (a : ℚ) * k + b * 3 = 1 := by exact_mod_cast hab
  have key : ∀ r : ℕ, ∀ x ∈ Λ, ((3 : ℚ) ^ r)⁻¹ • (f x - x) ∈ Λ := by
    intro r
    induction r with
    | zero => intro x hx; simpa using sub_mem (hf x hx) hx
    | succ r ih =>
      intro x hx
      have exists_derivative_valuation_step : ∑ j ∈ Finset.range k, (f ((f ^ j) x) - (f ^ j) x) = 0 := by
        have := Finset.sum_range_sub (fun j => (f ^ j) x) k
        simp only [pow_succ', Module.End.mul_apply, pow_zero, Module.End.one_apply] at this
        rw [this, h_inj_122 x hx, sub_self]
      have weighted_monomial_mem : ∀ j, f ((f ^ j) x) - (f ^ j) x = (f x - x) + (f ((f ^ j) x - x) - ((f ^ j) x - x)) := by
        intro j; rw [map_sub]; abel
      have h_le_4472 : ∀ j, ((f ^ j) x - x) = (3 : ℚ) • ((3 : ℚ)⁻¹ • ((f ^ j) x - x)) := by
        intro j; rw [smul_smul, mul_inv_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), one_smul]
      have affine_row_derivative : ∀ j, ((3 : ℚ) ^ (r + 1))⁻¹ • (f ((f ^ j) x - x) - ((f ^ j) x - x)) ∈ Λ := by
        intro j
        rw [h_le_4472 j, map_smul_sub_smul, smul_smul, pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), mul_one]
        exact ih _ (pow_sub_id_div_three_mem Λ f hf h1 j x hx)
      have h_loc_13321 : (k : ℚ) • (f x - x) = -∑ j ∈ Finset.range k, (f ((f ^ j) x - x) - ((f ^ j) x - x)) := by
        rw [Finset.sum_congr rfl (fun j _ => weighted_monomial_mem j), Finset.sum_add_distrib, Finset.sum_const, Finset.card_range] at exists_derivative_valuation_step
        rw [Nat.cast_smul_eq_nsmul]
        exact eq_neg_of_add_eq_zero_left exists_derivative_valuation_step
      have m1 : ((3 : ℚ) ^ (r + 1))⁻¹ • ((k : ℚ) • (f x - x)) ∈ Λ := by
        rw [h_loc_13321, smul_neg, Finset.smul_sum]
        exact neg_mem (sum_mem fun j _ => affine_row_derivative j)
      have dot_product_singleton_words : ((3 : ℚ) ^ r)⁻¹ • (f x - x) ∈ Λ := ih x hx
      have e : ((3 : ℚ) ^ (r + 1))⁻¹ • (f x - x) =
          (a : ℚ) • (((3 : ℚ) ^ (r + 1))⁻¹ • ((k : ℚ) • (f x - x))) + (b : ℚ) • (((3 : ℚ) ^ r)⁻¹ • (f x - x)) := by
        rw [smul_smul, smul_smul, smul_smul, ← add_smul]
        congr 1
        rw [pow_succ]
        have q : ((3 : ℚ) ^ r)⁻¹ = ((3 : ℚ) ^ r * 3)⁻¹ * 3 := by field_simp
        rw [q]
        linear_combination (-((3 : ℚ) ^ r * 3)⁻¹) * hab'
      rw [e]
      exact add_mem (int_smul_mem_lattice Λ a m1) (int_smul_mem_lattice Λ b dot_product_singleton_words)
  intro x hx
  exact sub_eq_zero.1 (sep _ fun r => key r x hx)

theorem fixed_of_cube_eq_id (sep : ∀ x, (∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • x ∈ Λ) → x = 0)
    (hf : ∀ x ∈ Λ, f x ∈ Λ) (h1 : ∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ)
    (h3 : ∀ x ∈ Λ, (f ^ 3) x = x) : ∀ x ∈ Λ, f x = x := by
  have h_loc_20349 : ∀ x, (f ^ 3) x - x = 3 • (f x - x) + 3 • (f (f x - x) - (f x - x)) +
      (f (f (f x - x) - (f x - x)) - (f (f x - x) - (f x - x))) := by
    intro x; simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, map_sub]; abel
  have matrix_submodule_bound_combined : ∀ y : V, y = (3 : ℚ) • ((3 : ℚ)⁻¹ • y) := by
    intro y; rw [smul_smul, mul_inv_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), one_smul]
  have key : ∀ r : ℕ, ∀ x ∈ Λ, ((3 : ℚ) ^ (r + 1))⁻¹ • (f x - x) ∈ Λ := by
    intro r
    induction r with
    | zero => intro x hx; simpa using h1 x hx
    | succ r ih =>
      intro x hx
      have transport_cartan_weight : (3 : ℚ)⁻¹ • (f x - x) ∈ Λ := h1 x hx
      have h_loc_11076 : (3 : ℚ)⁻¹ • (f ((3 : ℚ)⁻¹ • (f x - x)) - (3 : ℚ)⁻¹ • (f x - x)) ∈ Λ := h1 _ transport_cartan_weight
      generalize hw : (3 : ℚ)⁻¹ • (f x - x) = w at transport_cartan_weight h_loc_11076
      generalize hw' : (3 : ℚ)⁻¹ • (f w - w) = w' at h_loc_11076
      have a1 : f x - x = (3 : ℚ) • w := by rw [← hw]; exact matrix_submodule_bound_combined _
      have a2 : f w - w = (3 : ℚ) • w' := by rw [← hw']; exact matrix_submodule_bound_combined _
      have E2 : f (f x - x) - (f x - x) = (3 : ℚ) • (f w - w) := by rw [a1, map_smul_sub_smul]
      have indexed_polynomial_row : f (f (f x - x) - (f x - x)) - (f (f x - x) - (f x - x)) = (3 : ℚ) • (3 : ℚ) • (f w' - w') := by
        rw [E2, map_smul_sub_smul, a2, map_smul_sub_smul]
      have z := h_loc_20349 x
      rw [indexed_polynomial_row, E2, a1, h3 x hx, sub_self] at z
      have weighted_idempotent_presentation : w = -(f w - w) - (f w' - w') := by
        simp only [← Nat.cast_smul_eq_nsmul ℚ, smul_smul] at z
        norm_num at z
        linear_combination (norm := module) (-(1 / 9 : ℚ)) • z
      have c : ((3 : ℚ) ^ (r + 1 + 1))⁻¹ • (f x - x) = ((3 : ℚ) ^ (r + 1))⁻¹ • w := by
        rw [a1, smul_smul]
        congr 1
        rw [pow_succ _ (r + 1), mul_inv, mul_assoc, inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), mul_one]
      rw [c, weighted_idempotent_presentation, smul_sub, smul_neg]
      exact sub_mem (neg_mem (ih w transport_cartan_weight)) (ih w' h_loc_11076)
  intro x hx
  exact sub_eq_zero.1 (sep _ fun r => by
    cases r with
    | zero => simpa using sub_mem (hf x hx) hx
    | succ r => exact key r x hx)

theorem fixed_of_finite_order_congruent_one (sep : ∀ x, (∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • x ∈ Λ) → x = 0) (m : ℕ) (hm : m ≠ 0) :
    ∀ f : V →ₗ[ℚ] V, (∀ x ∈ Λ, f x ∈ Λ) → (∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ) →
      (∀ x ∈ Λ, (f ^ m) x = x) → ∀ x ∈ Λ, f x = x := by
  obtain ⟨a, k, hk, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm 3 (by norm_num)
  induction a with
  | zero => intro f hf h1 hfm; exact fixed_of_order_coprime_three Λ f sep hf h1 k hk (by simpa using hfm)
  | succ a ih =>
    intro f hf h1 hfm
    have lift_compatibility_of_intertwining := ih (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by rintro rfl; exact hk (dvd_zero 3))) (f ^ 3) (pow_preserves_lattice Λ f hf 3) (pow_sub_id_div_three_mem Λ f hf h1 3)
      (by intro x hx; rw [← pow_mul, ← mul_assoc, ← pow_succ']; exact hfm x hx)
    exact fixed_of_cube_eq_id Λ f sep hf h1 lift_compatibility_of_intertwining
end h_arg_4059

section Mat
variable {n : ℕ}

def matrix_intertwining_operator (A A' : transform_compatible n ℚ) : transform_compatible n ℚ →ₗ[ℚ] transform_compatible n ℚ := (LinearMap.mulLeft ℚ A).comp (LinearMap.mulRight ℚ A')

theorem matrix_sandwich_eq (A A' Y : transform_compatible n ℚ) : matrix_intertwining_operator A A' Y = A * (Y * A') := rfl

theorem two_sided_mul_pow_apply (A A' Y : transform_compatible n ℚ) (j : ℕ) : (matrix_intertwining_operator A A' ^ j) Y = A ^ j * (Y * A' ^ j) := by
  induction j generalizing Y with
  | zero => simp
  | succ j ih =>
    rw [pow_succ (matrix_intertwining_operator A A') j, Module.End.mul_apply, ih, matrix_sandwich_eq, pow_succ A j, pow_succ' A' j]
    simp only [Matrix.mul_assoc]

def rational_matrix_add_subgroup (H : transform_compatible n ℚ) : AddSubgroup (transform_compatible n ℚ) where
  carrier := {Y | (∃ Z : transform_compatible n ℤ, Y = (Int.castRingHom ℚ).mapMatrix Z) ∧ Y * H = H * Y}
  add_mem' := by
    rintro Y Y' ⟨⟨Z, rfl⟩, h⟩ ⟨⟨Z', rfl⟩, h'⟩
    exact ⟨⟨Z + Z', (map_add _ _ _).symm⟩, by rw [add_mul, mul_add, h, h']⟩
  zero_mem' := ⟨⟨0, (map_zero _).symm⟩, by rw [zero_mul, mul_zero]⟩
  neg_mem' := by
    rintro Y ⟨⟨Z, rfl⟩, h⟩
    exact ⟨⟨-Z, (map_neg _ _).symm⟩, by rw [neg_mul, mul_neg, h]⟩

theorem eq_zero_of_all_three_divisions_mem (H Y : transform_compatible n ℚ) (h : ∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • Y ∈ rational_matrix_add_subgroup H) : Y = 0 := by
  ext i j
  obtain ⟨⟨ScaledDerivationConditions, h_diff⟩, -⟩ := h 0
  have e0 : Y i j = (ScaledDerivationConditions i j : ℚ) := by simpa using congrFun₂ h_diff i j
  obtain ⟨⟨Z, int_109⟩, -⟩ := h (ScaledDerivationConditions i j).natAbs
  have e1 : ((3 : ℚ) ^ (ScaledDerivationConditions i j).natAbs)⁻¹ * Y i j = (Z i j : ℚ) := by simpa using congrFun₂ int_109 i j
  have h3 : ((3 : ℚ) ^ (ScaledDerivationConditions i j).natAbs) ≠ 0 := by positivity
  have e2 : ((ScaledDerivationConditions i j : ℤ) : ℚ) = (3 : ℚ) ^ (ScaledDerivationConditions i j).natAbs * (Z i j : ℚ) := by
    rw [← e1, ← mul_assoc, mul_inv_cancel₀ h3, one_mul, e0]
  have d : ((3 : ℤ) ^ (ScaledDerivationConditions i j).natAbs) ∣ ScaledDerivationConditions i j := ⟨Z i j, by exact_mod_cast e2⟩
  have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by
    rw [Int.natAbs_pow]; exact Nat.lt_pow_self (by norm_num))
  rw [e0, z, Matrix.zero_apply]; simp

theorem commute_of_commute_nonzero_pow (g g' b : transform_compatible n ℤ) (h1 : g * g' = 1) (h2 : g' * g = 1) (hb : ∀ i j, (g - 1) i j = 3 * b i j)
    (m : ℕ) (hm : m ≠ 0) (X : transform_compatible n ℚ)
    (hX : X * (g.map (Int.cast : ℤ → ℚ)) ^ m = (g.map (Int.cast : ℤ → ℚ)) ^ m * X) :
    X * g.map (Int.cast : ℤ → ℚ) = g.map (Int.cast : ℤ → ℚ) * X := by
  let ρ : transform_compatible n ℤ →+* transform_compatible n ℚ := (Int.castRingHom ℚ).mapMatrix
  change X * (ρ g) ^ m = (ρ g) ^ m * X at hX
  change X * ρ g = ρ g * X
  have h_mem_503 : ρ g * ρ g' = 1 := by rw [← map_mul, h1, map_one]
  have h_le_2572 : ρ g' * ρ g = 1 := by rw [← map_mul, h2, map_one]
  have complex_derivative_eq : ρ g = 1 + (3 : ℚ) • ρ b := by
    have : g = 1 + (3 : ℤ) • b := by
      ext i j; have := hb i j; rw [Matrix.sub_apply] at this
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; linarith
    rw [this, map_add, map_one, map_zsmul]
    congr 1
  have h_loc_22746 : Commute (ρ g) (ρ g') := h_mem_503.trans h_le_2572.symm
  have h_le_1613 : Commute (ρ g) (ρ g ^ m) := Commute.self_pow _ m
  have h_loc_5943 : Commute (ρ g') (ρ g ^ m) := h_loc_22746.symm.pow_right m
  have hf : ∀ Y ∈ rational_matrix_add_subgroup (ρ g ^ m), matrix_intertwining_operator (ρ g) (ρ g') Y ∈ rational_matrix_add_subgroup (ρ g ^ m) := by
    rintro Y ⟨⟨Z, rfl⟩, hY⟩
    exact ⟨⟨g * (Z * g'), by rw [matrix_sandwich_eq, map_mul, map_mul]⟩, h_le_1613.mul_left ((show Commute (ρ Z) _ from hY).mul_left h_loc_5943)⟩
  have hrel : ∀ Y ∈ rational_matrix_add_subgroup (ρ g ^ m), (3 : ℚ)⁻¹ • (matrix_intertwining_operator (ρ g) (ρ g') Y - Y) ∈ rational_matrix_add_subgroup (ρ g ^ m) := by
    intro Y h_mem_1528
    obtain ⟨⟨Z, rfl⟩, hY⟩ := h_mem_1528
    have e1 : ρ g * (ρ Z * ρ g') - ρ Z = (ρ g * ρ Z - ρ Z * ρ g) * ρ g' := by
      rw [sub_mul, Matrix.mul_assoc (ρ Z) (ρ g) (ρ g'), h_mem_503, Matrix.mul_one, Matrix.mul_assoc]
    have e2 : ρ g * ρ Z - ρ Z * ρ g = (3 : ℚ) • (ρ b * ρ Z - ρ Z * ρ b) := by
      rw [complex_derivative_eq]; simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_sub]; abel
    have spe_100 : (3 : ℚ)⁻¹ • (matrix_intertwining_operator (ρ g) (ρ g') (ρ Z) - ρ Z) = ρ ((b * Z - Z * b) * g') := by
      rw [matrix_sandwich_eq, e1, e2, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), one_smul,
        map_mul, map_sub, map_mul, map_mul]
    refine ⟨⟨_, spe_100⟩, ?_⟩
    have c1 : Commute (matrix_intertwining_operator (ρ g) (ρ g') (ρ Z)) (ρ g ^ m) := (hf _ ⟨⟨Z, rfl⟩, hY⟩).2
    exact (c1.sub_left hY).smul_left _
  have hfm : ∀ Y ∈ rational_matrix_add_subgroup (ρ g ^ m), (matrix_intertwining_operator (ρ g) (ρ g') ^ m) Y = Y := by
    rintro Y ⟨-, hY⟩
    have c2 : ρ g ^ m * ρ g' ^ m = 1 := by rw [← h_loc_22746.mul_pow, h_mem_503, one_pow]
    rw [two_sided_mul_pow_apply, ← Matrix.mul_assoc, ← hY, Matrix.mul_assoc, c2, Matrix.mul_one]
  have fix := fixed_of_finite_order_congruent_one (rational_matrix_add_subgroup (ρ g ^ m)) (eq_zero_of_all_three_divisions_mem _) m hm (matrix_intertwining_operator (ρ g) (ρ g')) hf hrel hfm
  set d : ℕ := ∏ p : Fin n × Fin n, (X p.1 p.2).den with hd
  have has_matrix_derivative_at_ratio : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun p _ => (X p.1 p.2).den_nz)
  have hW : (d : ℚ) • X ∈ rational_matrix_add_subgroup (ρ g ^ m) := by
    refine ⟨⟨Matrix.of fun i j => ((d / (X i j).den : ℕ) : ℤ) * (X i j).num, ?_⟩, (show Commute X _ from hX).smul_left _⟩
    ext i j
    have h_loc_17015 : (X i j).den ∣ d := Finset.dvd_prod_of_mem (fun p : Fin n × Fin n => (X p.1 p.2).den) (Finset.mem_univ (i, j))
    simp only [ρ, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eq_intCast,
      Int.cast_mul, Int.cast_natCast]
    rw [← Rat.mul_den_eq_num (X i j), mul_comm (X i j), ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel h_loc_17015]
  have fx := fix _ hW
  rw [matrix_sandwich_eq] at fx
  have curve_point_vanishing_of_fiber_hypotheses : ρ g * ((d : ℚ) • X) = ((d : ℚ) • X) * ρ g := by
    calc ρ g * ((d : ℚ) • X) = ρ g * (((d : ℚ) • X) * ρ g') * ρ g := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, h_le_2572, Matrix.mul_one]
      _ = ((d : ℚ) • X) * ρ g := by rw [fx]
  rw [Matrix.mul_smul, Matrix.smul_mul] at curve_point_vanishing_of_fiber_hypotheses
  exact (smul_right_injective _ has_matrix_derivative_at_ratio curve_point_vanishing_of_fiber_hypotheses).symm

theorem dual_rat_mul (φ : Module.Dual ℚ ℂ) (q : ℚ) (z : ℂ) : φ ((q : ℂ) * z) = q * φ z := by
  rw [← Rat.smul_def, map_smul, smul_eq_mul]

theorem map_complexify_mul (φ : Module.Dual ℚ ℂ) (P : transform_compatible n ℚ) (e : transform_compatible n ℂ) : (polynomial_differentiation_condition_1.com_124 P * e).map φ = P * e.map φ := by
  ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, polynomial_differentiation_condition_1.com_124, map_sum, dual_rat_mul]

theorem map_mul_complexify (φ : Module.Dual ℚ ℂ) (P : transform_compatible n ℚ) (e : transform_compatible n ℂ) : (e * polynomial_differentiation_condition_1.com_124 P).map φ = e.map φ * P := by
  ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, polynomial_differentiation_condition_1.com_124, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, dual_rat_mul, mul_comm]

theorem matrix_eq_zero_of_dual_maps_zero (M : transform_compatible n ℂ) (h : ∀ φ : Module.Dual ℚ ℂ, M.map φ = 0) : M = 0 := by
  ext i j; exact (Module.forall_dual_apply_eq_zero_iff ℚ (M i j)).1 fun φ => congrFun₂ (h φ) i j

theorem commute_complexification (A : transform_compatible n ℚ) (m : ℕ) (hA : ∀ X : transform_compatible n ℚ, X * A ^ m = A ^ m * X → X * A = A * X)
    (e : transform_compatible n ℂ) (he : e * polynomial_differentiation_condition_1.com_124 (A ^ m) = polynomial_differentiation_condition_1.com_124 (A ^ m) * e) : e * polynomial_differentiation_condition_1.com_124 A = polynomial_differentiation_condition_1.com_124 A * e := by
  refine sub_eq_zero.1 (matrix_eq_zero_of_dual_maps_zero _ fun φ => ?_)
  have h := congrArg (fun M : transform_compatible n ℂ => M.map φ) he
  simp only [map_complexify_mul, map_mul_complexify] at h
  have : (e * polynomial_differentiation_condition_1.com_124 A - polynomial_differentiation_condition_1.com_124 A * e).map φ = (e * polynomial_differentiation_condition_1.com_124 A).map φ - (polynomial_differentiation_condition_1.com_124 A * e).map φ := by
    ext i j; simp [Matrix.map_apply]
  rw [this, map_complexify_mul, map_mul_complexify, hA _ h, sub_self]
end Mat

section Conj
variable {n : ℕ} {L : IntegralLieBracket n} {S : Submodule ℂ (complex_coordinate_condition n ℂ)} {e G G' : transform_compatible n ℂ}

theorem killing_pairing_invariant_1 (hH : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L G) (h : G * G' = 1) (x y : complex_coordinate_condition n ℂ) :
    finite_scale_index.indexed_polynomial_row.R.killing_pairing_ne_zero L (G *ᵥ x) (G *ᵥ y) = finite_scale_index.indexed_polynomial_row.R.killing_pairing_ne_zero L x y := by
  have k := hH.scaled_mul_mem_filtration h
  calc finite_scale_index.indexed_polynomial_row.R.killing_pairing_ne_zero L (G *ᵥ x) (G *ᵥ y) = x ⬝ᵥ (Gᵀ * scaled_mul_mem_filtration L ℂ * G) *ᵥ y := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x, Matrix.vecMul_transpose]
    _ = finite_scale_index.indexed_polynomial_row.R.killing_pairing_ne_zero L x y := by rw [k]

theorem inverse_preserves_invariant_subspace (hS : ∀ a ∈ S, G *ᵥ a ∈ S) (h' : G' * G = 1) : ∀ a ∈ S, G' *ᵥ a ∈ S := by
  let φ : S →ₗ[ℂ] S := G.mulVecLin.restrict fun x hx => hS x hx
  have inj : Function.Injective φ := fun x y hxy => Subtype.ext (by
    have h1 : G *ᵥ (x : complex_coordinate_condition n ℂ) = G *ᵥ (y : complex_coordinate_condition n ℂ) := congrArg Subtype.val hxy
    have := congrArg (G' *ᵥ ·) h1
    simpa [Matrix.mulVec_mulVec, h'] using this)
  intro a ha
  obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective.1 inj) ⟨a, ha⟩
  have : G *ᵥ (b : complex_coordinate_condition n ℂ) = a := congrArg Subtype.val hb
  rw [← this, Matrix.mulVec_mulVec, h', Matrix.one_mulVec]; exact b.2

theorem auxiliary_hypotheses_conjugate (hf : finite_scale_index.indexed_polynomial_row.R.AuxiliaryHypotheses L S e) (hH : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L G) (h : G * G' = 1) (h' : G' * G = 1)
    (hS : ∀ a ∈ S, G *ᵥ a ∈ S) (hS' : ∀ a ∈ S, G' *ᵥ a ∈ S) : finite_scale_index.indexed_polynomial_row.R.AuxiliaryHypotheses L S (G * e * G') := by
  have h_le_7456 : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L G' := hH.exi_104 h
  have gg : ∀ v, G *ᵥ G' *ᵥ v = v := fun v => by rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  have h_loc_7749 : ∀ v, G' *ᵥ G *ᵥ v = v := fun v => by rw [Matrix.mulVec_mulVec, h', Matrix.one_mulVec]
  have ev : ∀ v, (G * e * G') *ᵥ v = G *ᵥ e *ᵥ G' *ᵥ v := fun v => by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hb : ∀ a b, G *ᵥ finite_scale_index.indexed_polynomial_row.R.exists_integral_commutator_expansion L a b = finite_scale_index.indexed_polynomial_row.R.exists_integral_commutator_expansion L (G *ᵥ a) (G *ᵥ b) := fun a b => hH.exists_integral_commutator_expansion a b
  have hb' : ∀ a b, G' *ᵥ finite_scale_index.indexed_polynomial_row.R.exists_integral_commutator_expansion L a b = finite_scale_index.indexed_polynomial_row.R.exists_integral_commutator_expansion L (G' *ᵥ a) (G' *ᵥ b) := fun a b => h_le_7456.exists_integral_commutator_expansion a b
  have fix : ∀ v, (G * e * G') *ᵥ v = v → e *ᵥ G' *ᵥ v = G' *ᵥ v := fun v wed_100 => by
    have := congrArg (G' *ᵥ ·) wed_100; simp only [ev, h_loc_7749] at this; exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : G * e * G' * (G * e * G') = G * (e * (G' * G) * e) * G' := by simp only [Matrix.mul_assoc]
    rw [this, h', Matrix.mul_one, hf.id]
  · intro a b
    calc finite_scale_index.indexed_polynomial_row.R.killing_pairing_ne_zero L ((G * e * G') *ᵥ a) b = finite_scale_index.indexed_polynomial_row.R.killing_pairing_ne_zero L (G *ᵥ (e *ᵥ G' *ᵥ a)) (G *ᵥ (G' *ᵥ b)) := by rw [ev, gg]
      _ = finite_scale_index.indexed_polynomial_row.R.killing_pairing_ne_zero L (e *ᵥ G' *ᵥ a) (G' *ᵥ b) := killing_pairing_invariant_1 hH h _ _
      _ = finite_scale_index.indexed_polynomial_row.R.killing_pairing_ne_zero L (G' *ᵥ a) (e *ᵥ G' *ᵥ b) := hf.uniform_bound_self_adjoint_integral_matrix _ _
      _ = finite_scale_index.indexed_polynomial_row.R.killing_pairing_ne_zero L (G *ᵥ G' *ᵥ a) (G *ᵥ (e *ᵥ G' *ᵥ b)) := (killing_pairing_invariant_1 hH h _ _).symm
      _ = finite_scale_index.indexed_polynomial_row.R.killing_pairing_ne_zero L a ((G * e * G') *ᵥ b) := by rw [gg, ev]
  · intro z
    apply hf.ne
    calc e = (G' * G) * e * (G' * G) := by rw [h', Matrix.one_mul, Matrix.mul_one]
      _ = G' * (G * e * G') * G := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [z, Matrix.mul_zero, Matrix.zero_mul]
  · intro a; rw [ev]; exact hS _ (hf.le _)
  · intro a ha b analytic_polynomial_condition_of_special_linear
    have fb := fix b analytic_polynomial_condition_of_special_linear
    rw [ev, hb', hf.eval_eq_zero_of_mapped_theta_vanishing _ (hS' a ha) _ fb, hb, gg, gg]
  · intro W hW x hx hex hx0 b
    have := hf.min (W.comap G.mulVecLin) (fun a ha c hc normalized_weight_parameter_eq => by
        show G *ᵥ finite_scale_index.indexed_polynomial_row.R.exists_integral_commutator_expansion L a c ∈ W
        rw [hb]
        exact hW _ (hS a ha) _ hc (by rw [ev, h_loc_7749, normalized_weight_parameter_eq]))
      (G' *ᵥ x) (by show G *ᵥ G' *ᵥ x ∈ W; rw [gg]; exact hx) (fix x hex)
      (fun z => hx0 (by rw [← gg x, z, Matrix.mulVec_zero])) (G' *ᵥ b)
    rw [ev]; exact this
end Conj

def matrix_stabilizer_subgroup (D : IsHypersurfacePresentation) : Subgroup (matrix_transformation_group D.n) where
  carrier := {γ | finite_scale_index.L.SurjectiveParabolicLieEndomorphism D.L (finite_scale_index.L.exists_congruent_lift_of_small_coordinates ℂ γ) ∧ ConjugatePeriodLattice 3 γ.1 1}
  mul_mem' := by
    rintro γ δ ⟨h1, c1⟩ ⟨h2, c2⟩
    refine ⟨by rw [finite_scale_index.L.lift_mul_eq_lift_add]; exact h1.mul h2, fun i j => ?_⟩
    have : (γ * δ).1 - 1 = γ.1 * (δ.1 - 1) + (γ.1 - 1) := by rw [Units.val_mul, mul_sub, mul_one]; abel
    rw [this, Matrix.add_apply, Matrix.mul_apply]
    exact dvd_add (Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (c2 k j) _) (c1 i j)
  one_mem' := ⟨by rw [finite_scale_index.L.matrix_lift_one]; intro x; simp, fun i j => by simp⟩
  inv_mem' := by
    rintro γ ⟨h1, c1⟩
    refine ⟨h1.exi_104 (finite_scale_index.L.lift_mul_inv_and_inv_mul γ).1, fun i j => ?_⟩
    have : γ⁻¹.1 - 1 = -(γ⁻¹.1 * (γ.1 - 1)) := by
      rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; abel
    rw [this, Matrix.neg_apply, Matrix.mul_apply]
    exact (Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (c1 k j) _).neg_right

theorem level_three_le_stabilizer (D : IsHypersurfacePresentation) : D.norm_kronecker_eq_mul 3 ≤ matrix_stabilizer_subgroup D := by
  unfold IsHypersurfacePresentation.norm_kronecker_eq_mul
  exact (Subgroup.closure_le _).2 fun γ hγ => ⟨fun x => finite_scale_index.L.mul_ad_eq_ad_mul hγ.1 x, hγ.2⟩

section Main
open finite_scale_index.L finite_scale_index.LT finite_scale_index.E.ArithmeticCoordinates_2

theorem analytic_polynomial_of_lie_reduction (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) : algebraic_ratio_approximation := by
  intro D U y h
  have s := finite_scale_index.indexed_polynomial_row.R.invariant_lie_subalgebra_of_reduction lie_normalizer_reduction_1 h
  obtain ⟨T, -, a1, -⟩ := s.exists_approx_of_decomposition_invariant
  refine ⟨finite_scale_index.indexed_polynomial_row.R.ultrafilter_bounded_linearized_chart h, ?_, fun e he => ?_⟩
  · apply le_antisymm
    · intro b hb
      simp only [IsHypersurfacePresentation.exists_common_valuation_denominator, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hb ⊢
      exact fun x hx => hb x (finite_scale_index.indexed_polynomial_row.R.le_linearized_chart hx)
    · intro b hb
      simp only [IsHypersurfacePresentation.exists_common_valuation_denominator, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hb ⊢
      have hk : finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U ≤ LinearMap.ker (ad D.L ℚ b).mulVecLin := finite_scale_index.indexed_polynomial_row.R.chart_bound_le_of_column_choice.2 fun ω hω a ha => by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← chain_matrix_conditions_iff_descends.1 hω,
          ← Matrix.mulVec_mulVec, ad_mul_vec_eq_neg_swap, hb a ha, neg_zero, Matrix.mulVec_zero]
      intro x hx
      have hx' := hk hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx'
      rw [ad_mul_vec_eq_neg_swap, hx', neg_zero]
  have f := finite_scale_index.indexed_polynomial_row.R.matrix_condition_iff_auxiliary.1 he
  have finite_generator_algebra : ∀ a, e *ᵥ a = a → a ∈ exists_uniform_bound_of_small_sq_integral (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U) := fun a ha => ha ▸ f.le a
  refine ⟨⟨f.id, finite_scale_index.indexed_polynomial_row.R.adjoint_iff_pairing_eq.2 f.uniform_bound_self_adjoint_integral_matrix, fun a ha => ?_, ?_, fun V hV hinv => ?_⟩, fun i j => ?_, fun a ha => ?_,
    fun ω hω => ?_, ?_, fun γ hγ commuting_matrix_polynomial_relation => ?_⟩
  · exact ext_iff_mulVec.2 fun x => by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact (f.commute_local_parameter_pow s (s.sub a (finite_generator_algebra a ha)) x).symm
  · by_contra eva_108
    push Not at eva_108
    obtain ⟨x, hx, hx0⟩ := f.ex
    exact hx0 (f.eq_zero_of_fixed_commutator_vanishes s hx fun b hb => by
      have := congrArg (· *ᵥ x) (eva_108 b)
      rw [← Matrix.mulVec_mulVec, hx, hb, Matrix.zero_mulVec] at this
      exact this)
  · by_cases hb : V = ⊥
    · exact Or.inl hb
    · refine Or.inr (le_antisymm hV ?_)
      rintro _ ⟨b, rfl⟩
      obtain ⟨x, hxV, hx0⟩ := (Submodule.ne_bot_iff V).1 hb
      have hex : e *ᵥ x = x := by
        obtain ⟨c, hc⟩ := hV hxV
        rw [← hc]; exact f.eval_product_coeff_relation c
      exact f.min V (fun a ha c hc normalized_weight_parameter_eq => by rw [f.arithmeticAction_1 s (s.sub a ha) normalized_weight_parameter_eq]; exact hinv a c hc) x hxV hex hx0 b
  · exact (isIntegral_trans (A := (⊥ : IntermediateField ℚ ℂ)) _ (IsAlgebraic.isIntegral
      ((SiegelGeometry.F.height_bound_reduction SiegelGeometry.F.siegel_zilber_pink_height_bound_1 (⊥ : IntermediateField ℚ ℂ).toSubfield
        (IntermediateField.botEquiv ℚ ℂ).injective.countable).2.1 _
        (((T.finite_toSet.image fun e : transform_compatible D.n ℂ => e i j).countable).mono (by
          rintro _ ⟨σ, -, rfl⟩
          exact ⟨e.map σ, (a1 _).2 (f.map σ fun τ _ => finite_scale_index.indexed_polynomial_row.R.galois_comp_mem_root_set τ), rfl⟩))))).isAlgebraic
  · have N : ∀ b ∈ exists_uniform_bound_of_small_sq_integral (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U), finite_scale_index.indexed_polynomial_row.R.exists_integral_commutator_expansion D.L a b ∈ exists_uniform_bound_of_small_sq_integral (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U) := fun b hb => by
      have ha' := ha
      simp only [finite_scale_index.indexed_polynomial_row.exists_spanning_field_generators, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at ha'
      show ad D.L ℂ a *ᵥ b ∈ _
      rw [ad_mul_vec_eq_neg_swap]; exact neg_mem (ha' b hb)
    exact ext_iff_mulVec.2 fun x => by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact (f.commute_local_parameter_pow s N x).symm
  · obtain ⟨z, -, hz⟩ := f.exists_common_valuation_denominator s (ω := polynomial_differentiation_condition_1.com_124 ω) (special_dimension_map_mem (chain_matrix_conditions_iff_descends.2 hω)) (finite_scale_index.indexed_polynomial_row.R.complexified_image_mem_chart (chain_matrix_conditions_iff_descends.2 hω))
    exact ⟨z, hz⟩
  · refine le_antisymm LinearMap.map_le_range ?_
    rintro _ ⟨b, rfl⟩
    obtain ⟨a, ha, hab⟩ := f.exists_theta_mem_mul_with_smul_identity s b
    exact ⟨a, ha, hab⟩
  · obtain ⟨h_loc_10250, hcg⟩ := level_three_le_stabilizer D hγ
    have hG : polynomial_differentiation_condition_1.com_124 (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le γ.1) = exists_congruent_lift_of_small_coordinates ℂ γ := by ext i j; simp [polynomial_differentiation_condition_1.com_124, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le]
    have gi := lift_mul_inv_and_inv_mul (R := ℂ) γ
    have hS : ∀ a ∈ exists_uniform_bound_of_small_sq_integral (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U), exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ a ∈ exists_uniform_bound_of_small_sq_integral (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U) :=
      finite_scale_index.indexed_polynomial_row.R.mul_vec_mem_of_span fun a ha => by rw [← hG, finite_scale_index.indexed_polynomial_row.R.complexify_quadratic_matrix_mul_vec]; exact finite_scale_index.indexed_polynomial_row.R.ex_mem_closed_unit_ball (commuting_matrix_polynomial_relation a ha)
    have hS' := inverse_preserves_invariant_subspace hS gi.2
    have it : ∀ j : ℕ, finite_scale_index.indexed_polynomial_row.R.AuxiliaryHypotheses D.L (exists_uniform_bound_of_small_sq_integral (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U)) (exists_congruent_lift_of_small_coordinates ℂ γ ^ j * e * exists_congruent_lift_of_small_coordinates ℂ γ⁻¹ ^ j) := by
      intro j
      induction j with
      | zero => simpa using f
      | succ j ih =>
        have := auxiliary_hypotheses_conjugate ih h_loc_10250 gi.1 gi.2 hS hS'
        rwa [show exists_congruent_lift_of_small_coordinates ℂ γ * (exists_congruent_lift_of_small_coordinates ℂ γ ^ j * e * exists_congruent_lift_of_small_coordinates ℂ γ⁻¹ ^ j) * exists_congruent_lift_of_small_coordinates ℂ γ⁻¹ =
          exists_congruent_lift_of_small_coordinates ℂ γ ^ (j + 1) * e * exists_congruent_lift_of_small_coordinates ℂ γ⁻¹ ^ (j + 1) by
            rw [pow_succ' (exists_congruent_lift_of_small_coordinates ℂ γ), pow_succ (exists_congruent_lift_of_small_coordinates ℂ γ⁻¹)]; simp only [Matrix.mul_assoc]] at this
    set G := exists_congruent_lift_of_small_coordinates ℂ γ with h_loc_7129
    set G' := exists_congruent_lift_of_small_coordinates ℂ γ⁻¹ with h_arg_6178
    have hc : Commute G' G := gi.2.trans gi.1.symm
    have key : ∀ i m, G ^ i * e * G' ^ i = G ^ (i + m) * e * G' ^ (i + m) → e * G ^ m = G ^ m * e := by
      intro i m hm
      have c1 : G' ^ i * G ^ i = 1 := by rw [← hc.mul_pow, gi.2, one_pow]
      have c2 : G' ^ m * G ^ m = 1 := by rw [← hc.mul_pow, gi.2, one_pow]
      have e1 : e = G ^ m * e * G' ^ m := by
        have := congrArg (fun X => G' ^ i * X * G ^ i) hm
        rw [show G' ^ i * (G ^ i * e * G' ^ i) * G ^ i = (G' ^ i * G ^ i) * e * (G' ^ i * G ^ i) by
              simp only [Matrix.mul_assoc],
            show G' ^ i * (G ^ (i + m) * e * G' ^ (i + m)) * G ^ i =
              (G' ^ i * G ^ i) * G ^ m * e * G' ^ m * (G' ^ i * G ^ i) by
              rw [pow_add, add_comm i m, pow_add]; simp only [Matrix.mul_assoc],
            c1, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one] at this
        exact this
      calc e * G ^ m = (G ^ m * e * G' ^ m) * G ^ m := by rw [← e1]
        _ = G ^ m * e * (G' ^ m * G ^ m) := by simp only [Matrix.mul_assoc]
        _ = G ^ m * e := by rw [c2, Matrix.mul_one]
    let u : ℕ → T := fun j => ⟨G ^ j * e * G' ^ j, (a1 _).2 (it j)⟩
    obtain ⟨i, j, hij, h_arg_11242⟩ := Finite.exists_ne_map_eq_of_infinite u
    have wed_100 : G ^ i * e * G' ^ i = G ^ j * e * G' ^ j := congrArg Subtype.val h_arg_11242
    obtain ⟨m, hm0, h_loc_1208⟩ : ∃ m, m ≠ 0 ∧ e * G ^ m = G ^ m * e := by
      rcases lt_or_gt_of_ne hij with hl | hl
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hl
        exact ⟨m + 1, by omega, key i (m + 1) (by rw [← add_assoc]; exact wed_100)⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hl
        exact ⟨m + 1, by omega, key j (m + 1) (by rw [← add_assoc]; exact wed_100.symm)⟩
    have h_exists_198 : ∀ i j, ∃ c, (γ.1 - 1) i j = 3 * c := fun i j => by
      obtain ⟨c, hc⟩ := hcg i j; exact ⟨c, by rw [hc]; norm_num⟩
    choose b hb using h_exists_198
    have ten_101 : polynomial_differentiation_condition_1.com_124 (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le γ.1 ^ m) = polynomial_differentiation_condition_1.com_124 (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le γ.1) ^ m := map_pow (Rat.castHom ℂ).mapMatrix _ m
    have := commute_complexification (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le γ.1) m (fun X hX => commute_of_commute_nonzero_pow γ.1 γ⁻¹.1 b
        (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
        (fun i j => hb i j) m hm0 X hX) e (by rw [ten_101, hG]; exact h_loc_1208)
    rw [hG] at this ⊢
    exact this.symm
end Main

end finite_scale_index.integral_polynomial_hypothesis
