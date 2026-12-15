import Mathlib
import P.ContainsSpecialLinear_M29524

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1

theorem map_polynomial_map (a b x : ℕ) : exists_ring_maps_with_nilpotent_images a (exists_ring_maps_with_nilpotent_images b x) = exists_ring_maps_with_nilpotent_images (a + b) x := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [refinement_succ_eq_mul, ih, show a + 1 + b = (a + b) + 1 by omega, refinement_succ_eq_mul]

theorem approximation_mono_step (k x : ℕ) : exists_ring_maps_with_nilpotent_images k x ≤ exists_ring_maps_with_nilpotent_images (k + 1) x := by
  rw [refinement_succ_eq_mul]; exact Nat.lt_two_pow_self.le

theorem refinement_mono_left {a b : ℕ} (h : a ≤ b) (x : ℕ) : exists_ring_maps_with_nilpotent_images a x ≤ exists_ring_maps_with_nilpotent_images b x :=
  monotone_nat_of_le_succ (f := fun k => exists_ring_maps_with_nilpotent_images k x) (fun k => approximation_mono_step k x) h

theorem term_le_fibre_bound (k x : ℕ) : x ≤ exists_ring_maps_with_nilpotent_images k x := refinement_mono_left (Nat.zero_le k) x

theorem matrix_diff_mono (k : ℕ) {x y : ℕ} (h : x ≤ y) : exists_ring_maps_with_nilpotent_images k x ≤ exists_ring_maps_with_nilpotent_images k y := by
  induction k with
  | zero => exact h
  | succ k ih => rw [refinement_succ_eq_mul, refinement_succ_eq_mul]; exact Nat.pow_le_pow_right (by norm_num) ih

theorem ContainsSpecialLinear_1.mono {M M' : ℕ} (h : ContainsSpecialLinear_1 M) (h' : M ≤ M') : ContainsSpecialLinear_1 M' := le_trans h h'

theorem ContainsSpecialLinear_1.exists_ring_maps_with_nilpotent_images {M : ℕ} (h : ContainsSpecialLinear_1 M) (k : ℕ) : ContainsSpecialLinear_1 (exists_ring_maps_with_nilpotent_images k M) := h.mono (term_le_fibre_bound k M)

theorem ContainsSpecialLinear_1.logarithmic_size_estimate {M : ℕ} (h : ContainsSpecialLinear_1 M) : (65536 : ℝ) ≤ M := by exact_mod_cast (show 65536 ≤ M from h)

theorem ContainsSpecialLinear_1.pow_le_span_bounded_monomials {M : ℕ} (h : ContainsSpecialLinear_1 M) {c : ℕ} (hc : c ≤ 1000) : M ^ c ≤ 2 ^ M := by
  have h' : 65536 ≤ M := h
  obtain ⟨q, hq⟩ : ∃ q, q = M / 1000 := ⟨_, rfl⟩
  have h_le_5694 : 65 ≤ q := by omega
  have key : ∀ q, 65 ≤ q → 1000 * (q + 1) ≤ 2 ^ q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => norm_num
    | succ q hq ih => rw [pow_succ]; omega
  have h1 : M ≤ 2 ^ q := le_trans (by omega) (key q h_le_5694)
  calc M ^ c ≤ (2 ^ q) ^ c := Nat.pow_le_pow_left h1 c
    _ = 2 ^ (q * c) := by rw [← pow_mul]
    _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.div_mul_le_self M 1000])

theorem up {M k c a : ℕ} (h : ContainsSpecialLinear_1 M) (hc : c ≤ 1000) (ha : a ≤ exists_ring_maps_with_nilpotent_images k M ^ c) : a ≤ exists_ring_maps_with_nilpotent_images (k + 1) M :=
  le_trans ha (by rw [refinement_succ_eq_mul]; exact (h.exists_ring_maps_with_nilpotent_images k).pow_le_span_bounded_monomials hc)

theorem pow_le_next_growth {M k c a b : ℕ} (h : ContainsSpecialLinear_1 M) (hc : c ≤ 999) (ha : a ≤ exists_ring_maps_with_nilpotent_images (k + 1) M)
    (hb : b ≤ exists_ring_maps_with_nilpotent_images k M ^ c) : a ^ b ≤ exists_ring_maps_with_nilpotent_images (k + 2) M := by
  rw [refinement_succ_eq_mul] at ha
  calc a ^ b ≤ (2 ^ exists_ring_maps_with_nilpotent_images k M) ^ b := Nat.pow_le_pow_left ha b
    _ = 2 ^ (exists_ring_maps_with_nilpotent_images k M * b) := by rw [← pow_mul]
    _ ≤ 2 ^ exists_ring_maps_with_nilpotent_images (k + 1) M := Nat.pow_le_pow_right (by norm_num)
        (up h (c := c + 1) (by omega) (by rw [pow_succ']; exact Nat.mul_le_mul_left _ hb))
    _ = exists_ring_maps_with_nilpotent_images (k + 2) M := (refinement_succ_eq_mul _ _).symm

theorem term_eq_zero_of_ge (M : ℕ) : T 0 M = M := rfl
theorem tower_add (a b M : ℕ) : T a (exists_ring_maps_with_nilpotent_images b M) = T (a + b) M := by unfold T; rw [map_polynomial_map]
theorem coordinate_ratio_succ (k M : ℕ) : T (k + 1) M = 2 ^ exists_ring_maps_with_nilpotent_images k M := by unfold T; rw [refinement_succ_eq_mul]; push_cast; rfl
theorem mul_le_family_bound {M : ℕ} (h : ContainsSpecialLinear_1 M) (k : ℕ) : (65536 : ℝ) ≤ T k M := (h.exists_ring_maps_with_nilpotent_images k).logarithmic_size_estimate
theorem tower_mono {a b : ℕ} (h : a ≤ b) (M : ℕ) : T a M ≤ T b M := by
  unfold T; exact_mod_cast refinement_mono_left h M
theorem transform_mono (k : ℕ) {x y : ℕ} (h : x ≤ y) : T k x ≤ T k y := by
  unfold T; exact_mod_cast matrix_diff_mono k h
theorem pow_le_tower_succ {M k c : ℕ} (h : ContainsSpecialLinear_1 M) (hc : c ≤ 1000) : T k M ^ c ≤ T (k + 1) M := by
  unfold T; exact_mod_cast up h hc le_rfl

theorem exp_le_tower_add_two {M k c : ℕ} {x : ℝ} (h : ContainsSpecialLinear_1 M) (hc : c ≤ 999) (hx : x ≤ T k M ^ c) :
    Real.exp x ≤ T (k + 2) M := by
  have h3 : (3 : ℕ) ≤ exists_ring_maps_with_nilpotent_images (k + 1) M := le_trans (by norm_num) (show 65536 ≤ _ from h.exists_ring_maps_with_nilpotent_images (k + 1))
  have h1 : 3 ^ (exists_ring_maps_with_nilpotent_images k M ^ c) ≤ exists_ring_maps_with_nilpotent_images (k + 2) M := pow_le_next_growth h hc h3 le_rfl
  have h2 : Real.exp x ≤ Real.exp 1 ^ (exists_ring_maps_with_nilpotent_images k M ^ c) := by
    rw [← Real.exp_nat_mul, mul_one]
    apply Real.exp_le_exp.2
    unfold T at hx
    exact_mod_cast hx
  have h4 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  calc Real.exp x ≤ Real.exp 1 ^ (exists_ring_maps_with_nilpotent_images k M ^ c) := h2
    _ ≤ 3 ^ (exists_ring_maps_with_nilpotent_images k M ^ c) := pow_le_pow_left₀ (Real.exp_pos 1).le h4 _
    _ ≤ T (k + 2) M := by unfold T; exact_mod_cast h1

end ContinuousDifferentiability_1
