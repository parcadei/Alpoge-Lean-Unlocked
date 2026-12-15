import P.PolynomialSizeBounds_M30886
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Truncated

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 w_arith.V

namespace PrimeReduction_5
open SeparatingFormFamily

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private theorem boa_100 (hL : polynomial_elimination_condition_70) {c c' : ℝ} {a : WittVector p S} (h : bounded_adjoin_representation p K n x c a)
    (hc : c ≤ c') : bounded_adjoin_representation p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

private theorem bounded_adjoin_representation_mono (hL : polynomial_elimination_condition_70) {c c' : ℕ} {a : WittVector p S} (h : bounded_adjoin_representation p K n x c a)
    (hc : c ≤ c') : bounded_adjoin_representation p K n x c' a :=
  boa_100 hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
private theorem bounded_adjoin_zero (c : ℝ) : bounded_adjoin_representation p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

private theorem bounded_adjoin_int_cast_1 (hL : polynomial_elimination_condition_70) (c : ℕ) (m : ℤ) : bounded_adjoin_representation p K n x c (m : WittVector p S) :=
  boa_100 hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

private theorem bounded_adjoin_representation_add (hL : polynomial_elimination_condition_70) {c : ℕ} {a b : WittVector p S} (ha : bounded_adjoin_representation p K n x c a)
    (hb : bounded_adjoin_representation p K n x c b) : bounded_adjoin_representation p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

private theorem bounded_adjoin_neg (hL : polynomial_elimination_condition_70) {c : ℕ} {a : WittVector p S} (ha : bounded_adjoin_representation p K n x c a) :
    bounded_adjoin_representation p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2

private theorem bounded_adjoin_representation_mul (hL : polynomial_elimination_condition_70) {c c' : ℕ} {a b : WittVector p S} (ha : bounded_adjoin_representation p K n x c a)
    (hb : bounded_adjoin_representation p K n x c' b) : bounded_adjoin_representation p K n x (c + c' : ℕ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

private theorem bounded_adjoin_sum (hL : polynomial_elimination_condition_70) {c : ℕ} {ι : Type} (s : Finset ι) (f : ι → WittVector p S)
    (h : ∀ i ∈ s, bounded_adjoin_representation p K n x c (f i)) : bounded_adjoin_representation p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (bounded_adjoin_representation p K n x c) (fun _ _ => bounded_adjoin_representation_add hL) (bounded_adjoin_zero _) h

private theorem bounded_adjoin_representation_pow (hL : polynomial_elimination_condition_70) {c : ℕ} {a : WittVector p S} (ha : bounded_adjoin_representation p K n x c a) (m : ℕ) :
    bounded_adjoin_representation p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using bounded_adjoin_int_cast_1 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact bounded_adjoin_representation_mul hL ih ha

end Laws

section Verschiebung
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem coeff_add_iterate_verschiebung (b z : WittVector p R) {n j : ℕ} (hj : j < n) :
    (b + WittVector.verschiebung^[n] z).coeff j = b.coeff j := by
  have h0 : WittVector.truncate n (WittVector.verschiebung^[n] z) = 0 := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.iterate_verschiebung_coeff_eq_zero _ i.2,
      TruncatedWittVector.coeff_zero]
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩)
    (show WittVector.truncate n (b + WittVector.verschiebung^[n] z) = WittVector.truncate n b by
      rw [map_add, h0, add_zero])
  simpa only [WittVector.coeff_truncate] using h

private theorem pow_eq_iterate_verschiebung [CharP R p] {d : WittVector p R} (hd : d.coeff 0 = 0) (m : ℕ) :
    ∃ z, d ^ m = WittVector.verschiebung^[m] z := by
  have he : d = WittVector.verschiebung^[1] (d.shift 1) :=
    WittVector.eq_iterate_verschiebung fun i hi => by rwa [Nat.lt_one_iff.1 hi]
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih
    exact ⟨_, by rw [pow_succ, hz, he, WittVector.iterate_verschiebung_mul]⟩

end Verschiebung
end PrimeReduction_5

open PrimeReduction_5 in
theorem bounded_witt_adjoin_stability (hL : SeparatingFormFamily.polynomial_elimination_condition_70) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) {c c₀ : ℕ} {u a : WittVector p S}
    (hu : SeparatingFormFamily.bounded_adjoin_representation p K n x c u) (ha : a.coeff 0 ∈ SeparatingFormFamily.witt_evaluation_submodule p K n x ((c₀ : ℝ) * p / p ^ n))
    (hua : u * a = 1) : SeparatingFormFamily.bounded_adjoin_representation p K n x ((n * (c + c₀) : ℕ) : ℝ) a := by
  intro j hj
  rcases subsingleton_or_nontrivial S with hS | hS
  · rw [Subsingleton.elim (a.coeff j) 0]; exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = WittVector.teichmuller p (a.coeff 0) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - u * τ := ⟨_, rfl⟩
  have has_matrix_derivative_at_ratio : d.coeff 0 = 0 := by
    have h0 : d.coeff 0 = WittVector.constantCoeff d := rfl
    rw [h0, hd, map_sub, map_one, map_mul]
    change 1 - u.coeff 0 * τ.coeff 0 = 0
    rw [hτ, WittVector.teichmuller_coeff_zero, ← WittVector.mul_coeff_zero, hua, WittVector.one_coeff_zero,
      sub_self]
  have key : a = τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by
    have hud : u * τ = 1 - d := by rw [hd]; ring
    calc a = a * ((1 - d) * ∑ i ∈ Finset.range (m + 1), d ^ i) + a * d ^ (m + 1) := by
          rw [mul_neg_geom_sum]; ring
      _ = (u * a) * τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by rw [← hud]; ring
      _ = τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by rw [hua]; ring
  obtain ⟨z, hz⟩ := pow_eq_iterate_verschiebung has_matrix_derivative_at_ratio (m + 1)
  rw [key, hz, mul_comm a, WittVector.iterate_verschiebung_mul_left, coeff_add_iterate_verschiebung _ _ hj]
  have h_mem_2368 : SeparatingFormFamily.bounded_adjoin_representation p K (m + 1) x (c₀ : ℕ) τ := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | mul_vec_mem_kernel
    · rw [hτ, WittVector.teichmuller_coeff_zero]; simpa using ha
    · rw [hτ, WittVector.teichmuller_coeff_pos _ _ _ mul_vec_mem_kernel]; exact Submodule.zero_mem _
  have hds : SeparatingFormFamily.bounded_adjoin_representation p K (m + 1) x (c + c₀ : ℕ) d := by
    have h1 := bounded_adjoin_int_cast_1 hL (K := K) (x := x) (n := m + 1) (c + c₀) 1
    rw [Int.cast_one] at h1
    rw [hd, sub_eq_add_neg]
    exact bounded_adjoin_representation_add hL h1 (bounded_adjoin_neg hL (bounded_adjoin_representation_mul hL hu h_mem_2368))
  have hsum : SeparatingFormFamily.bounded_adjoin_representation p K (m + 1) x (m * (c + c₀) : ℕ) (∑ i ∈ Finset.range (m + 1), d ^ i) :=
    bounded_adjoin_sum hL _ _ fun i hi => bounded_adjoin_representation_mono hL (bounded_adjoin_representation_pow hL hds i)
      (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  have hle : c₀ + m * (c + c₀) ≤ (m + 1) * (c + c₀) := by
    rw [Nat.succ_mul, Nat.add_comm c₀]; exact Nat.add_le_add_left (Nat.le_add_left _ _) _
  exact bounded_adjoin_representation_mono hL (bounded_adjoin_representation_mul hL h_mem_2368 hsum) hle j hj

end w_arith.FixedDegree_1
