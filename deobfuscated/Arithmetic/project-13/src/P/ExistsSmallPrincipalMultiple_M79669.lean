import P.Bounded_M85888
import P.FgAdjoinAndIsTranscendenceBasis_M11848

noncomputable section
namespace w_arith.F
open NumberField Module w_arith.translated_modular_norm
open Ari_102.Pri_101.PrimeSupport_2 (ex)

section PolynomialLocus
variable {F : Type} [Field F] [NumberField F]

theorem log_residue_norm_eq (x : 𝓞 F) : log_residue_norm x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  unfold log_residue_norm
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]

theorem abs_norm_span_prod_pow {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) :
    Ideal.absNorm (Ideal.span {∏ j, u j ^ k j}) = ∏ j, Ideal.absNorm (Ideal.span {u j}) ^ k j := by
  rw [← Ideal.prod_span_singleton, map_prod]
  simp only [← Ideal.span_singleton_pow, map_pow]

theorem log_residue_norm_prod_pow_1 {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) (hu : ∀ j, u j ≠ 0) :
    log_residue_norm (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * log_residue_norm (u j) := by
  have hn : ∀ j, (Ideal.absNorm (Ideal.span {u j}) : ℝ) ≠ 0 := fun j => by
    rw [Nat.cast_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hu j
  rw [log_residue_norm_eq, abs_norm_span_prod_pow]
  push_cast
  rw [Real.log_prod (fun j _ => pow_ne_zero _ (hn j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_pow, log_residue_norm_eq]

theorem twice_sum_successors (n : ℕ) : (∑ i ∈ Finset.range n, (i + 1)) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

theorem sum_exponents_le_fourth_power {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have h1 : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2)]
  have h2 := twice_sum_successors (r ^ 2)
  have h3 : 4 ≤ r ^ 2 := by nlinarith
  have h4 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h5 : 4 * r ^ 2 ≤ r ^ 4 := by rw [h4]; exact Nat.mul_le_mul_right _ h3
  have abv_100 : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

theorem commutator_weight_one_nonpos (hL : arithmetic_point_stability) : lie_hom_of_commutator (1 : 𝓞 F) ≤ 0 := by
  have h := ((hL F 0 0).2.2.2.2.2.2.2 1).1
  rw [Int.cast_one] at h
  rw [h]; simp [derivation_finset_prod]

theorem height_pow_le_3 (hL : arithmetic_point_stability) (x : 𝓞 F) (k : ℕ) : lie_hom_of_commutator (x ^ k) ≤ k * lie_hom_of_commutator x := by
  induction k with
  | zero => simpa using commutator_weight_one_nonpos hL
  | succ k ih => rw [pow_succ]; push_cast; linarith [(hL F (x ^ k) x).1]

theorem height_prod_pow_le_sum (hL : arithmetic_point_stability) {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    lie_hom_of_commutator (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s, (k j : ℝ) * lie_hom_of_commutator (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using commutator_weight_one_nonpos hL
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [(hL F (u a ^ k a) (∏ j ∈ s, u j ^ k j)).1, height_pow_le_3 hL (u a) (k a)]

end PolynomialLocus

end w_arith.F
