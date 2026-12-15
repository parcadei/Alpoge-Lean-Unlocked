module
public import P.SieveCountBound_M28414

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial

namespace polynomial_root_mod_prime

theorem dvd_eval_mod_of_dvd_eval {f : ℤ[X]} {p x : ℕ} (h : (p : ℤ) ∣ f.eval (x : ℤ)) :
    (p : ℤ) ∣ f.eval ((x % p : ℕ) : ℤ) := by
  have hx : (p : ℤ) ∣ (x : ℤ) - ((x % p : ℕ) : ℤ) := by
    refine ⟨((x / p : ℕ) : ℤ), ?_⟩
    have h := congrArg (fun n : ℕ => (n : ℤ)) (Nat.div_add_mod x p)
    simp only [Nat.cast_add, Nat.cast_mul] at h
    linarith
  have h2 := (hx.trans (Polynomial.sub_dvd_eval_sub (x : ℤ) ((x % p : ℕ) : ℤ) f))
  have h3 := (dvd_sub h h2)
  simpa using h3

theorem unique_root_lift_of_bezout {f u w : ℤ[X]} {D : ℤ} (hD : u * f + w * derivative f = C D) {p : ℕ} (hp : p.Prime)
    (h_loc_2611 : ¬ (p : ℤ) ∣ D) {j : ℕ} (hj : 1 ≤ j) {x y : ℤ} (hx : (p : ℤ) ^ j ∣ f.eval x)
    (hy : (p : ℤ) ^ j ∣ f.eval y) (hxy : (p : ℤ) ∣ y - x) : (p : ℤ) ^ j ∣ y - x := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion f x (y - x)
  have hfy : f.eval y - f.eval x = (y - x) * ((derivative f).eval x + k * (y - x)) := by
    have : x + (y - x) = y := by ring
    rw [this] at hk
    rw [hk]; ring
  have h_loc_22705 : (p : ℤ) ∣ f.eval x := (dvd_pow_self (p : ℤ) (by omega)).trans hx
  have hnd : ¬ (p : ℤ) ∣ (derivative f).eval x + k * (y - x) := by
    intro h
    have h1 : (p : ℤ) ∣ (derivative f).eval x := by
      have := dvd_sub h (Dvd.dvd.mul_left hxy k)
      simpa using this
    apply h_loc_2611
    have exi_115 := congrArg (Polynomial.eval x) hD
    simp only [eval_add, eval_mul, eval_C] at exi_115
    rw [← exi_115]
    exact dvd_add (Dvd.dvd.mul_left h_loc_22705 _) (Dvd.dvd.mul_left h1 _)
  have hcop : IsCoprime ((p : ℤ) ^ j) ((derivative f).eval x + k * (y - x)) :=
    IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpz).mpr hnd)
  have height_ratio_le : (p : ℤ) ^ j ∣ (y - x) * ((derivative f).eval x + k * (y - x)) := by
    rw [← hfy]; exact dvd_sub hy hx
  exact hcop.dvd_of_dvd_mul_right height_ratio_le

end polynomial_root_mod_prime

open polynomial_root_mod_prime in
theorem polynomial_root_mod_prime_holds : polynomial_root_mod_prime := by
  intro f u w D hD p hp h_loc_2611 j hj
  have hp0 : 0 < p := hp.pos
  unfold polynomial_complexity
  apply Finset.card_le_card_of_injOn (fun x => x % p)
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx ⊢
    refine ⟨Nat.mod_lt _ hp0, ?_⟩
    apply dvd_eval_mod_of_dvd_eval
    have h1 : (p : ℤ) ∣ ((p ^ j : ℕ) : ℤ) := by
      push_cast; exact dvd_pow_self (p : ℤ) (by omega)
    exact h1.trans hx.2
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx hy
    have hxy' : (p : ℤ) ∣ (y : ℤ) - x := (Nat.modEq_iff_dvd).mp hxy
    push_cast at hx hy
    have h := unique_root_lift_of_bezout hD hp h_loc_2611 hj hx.2 hy.2 hxy'
    have hx1 : ((x : ℕ) : ℤ) < (p : ℤ) ^ j := by exact_mod_cast hx.1
    have hy1 : ((y : ℕ) : ℤ) < (p : ℤ) ^ j := by exact_mod_cast hy.1
    have h0 : (y : ℤ) - x = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd h
      rw [abs_lt]; constructor <;> omega
    omega

end w_arith.FinitePolynomialEstimates
