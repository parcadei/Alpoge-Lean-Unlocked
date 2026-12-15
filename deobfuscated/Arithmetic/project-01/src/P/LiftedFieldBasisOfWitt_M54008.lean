import P.IsNonzeroModPrime_M82881
import Mathlib.RingTheory.WittVector.TeichmullerSeries

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace is_square_mod_prime

variable {p : ℕ} [Fact p.Prime]

theorem inverse_frobenius_iterate_cancels_power (j : ℕ) (s : padic_matrix_set_transform p) : (frobeniusEquiv (padic_matrix_set_transform p) p).symm^[j] (s ^ p ^ j) = s := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, ih, ← frobenius_def, frobeniusEquiv_symm_apply_frobenius]

theorem coeff_iterate_frobenius_1 (k j : ℕ) (x : witt_vector_ring p) :
    ((WittVector.frobenius : witt_vector_ring p →+* witt_vector_ring p)^[k] x).coeff j = x.coeff j ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, ← pow_succ]

theorem inverse_frobenius_coefficient_formula {m D j : ℕ} (hj : j ≤ m) {x z : witt_vector_ring p}
    (hx : (WittVector.frobenius : witt_vector_ring p →+* witt_vector_ring p)^[D + m] x = z) :
    pam_100 D ((frobeniusEquiv (padic_matrix_set_transform p) p).symm^[j] (z.coeff j)) = x.coeff j ^ p ^ (m - j) := by
  rw [pam_100, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← hx,
    coeff_iterate_frobenius_1, ← pow_mul, ← pow_add,
    show D + m = m - j + D + j by omega, pow_add, pow_mul, inverse_frobenius_iterate_cancels_power]

theorem cast_residue_prime_power {n j : ℕ} (hj : j < n) : (((p : ZMod (p ^ n)) ^ j).val : witt_vector_ring p) = (p : witt_vector_ring p) ^ j := by
  rw [← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hj),
    Nat.cast_pow]

theorem lifted_field_basis_of_witt [NeZero p] (y : witt_vector_ring p) : IntegralDifferentialBasis (residue_basis_matrix y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h0 := congrFun h false
  simp [residue_basis_matrix] at h0

variable [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ξ : local_measure_index W n} {V : Bool → characteristic_locus → ZMod (p ^ n)}
  {L : ZMod (p ^ n) → Sig_100 W.M}

theorem residue_basis_product_pairing (hU : signed_level_realization_condition_1 ξ V L) (a : Unit × Fin n → ℝ≥0) (l : List (ZMod (p ^ n) × padic_matrix_set_transform p)) (y : witt_vector_ring p) :
    ∃ c : ℝ, ∀ᶠ D in atTop, SquareCornerBounds (unit_action_hom (l.map fun q => residue_unit L D q.1 (pam_100 D q.2)).prod • ξ V (residue_basis_matrix y) a)
      (ξ V (residue_basis_matrix (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : witt_vector_ring p)).sum)) a) (c / (p : ℝ) ^ D) := by
  induction l generalizing y with
  | nil => exact ⟨0, .of_forall fun D => by simpa using SquareCornerBounds.exists_root_reflection_matrix _ le_rfl⟩
  | cons q l ih =>
    obtain ⟨c₁, h₁⟩ := ih y
    obtain ⟨c₂, h₂⟩ := hU q.1 q.2 (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : witt_vector_ring p)).sum) a
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [h₁, h₂] with D h_le_6526 h_loc_679
    rw [List.map_cons, List.prod_cons, map_mul, mul_smul, List.map_cons, List.sum_cons, add_div,
      show ∀ u v : witt_vector_ring p, y + (u + v) = y + v + u from fun u v => by ring]
    exact (h_le_6526.smul _).trans h_loc_679

end is_square_mod_prime

open is_square_mod_prime in
theorem square_mod_prime : is_square_mod_prime := by
  intro p _ _ W m ζ ξ V L hT hV hU z y a
  set t : ℕ → padic_matrix_set_transform p := fun j => (frobeniusEquiv (padic_matrix_set_transform p) p).symm^[j] (z.coeff j) with ht
  obtain ⟨c, hc⟩ := residue_basis_product_pairing hU a (List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)) y
  have sum_eq : ((List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)).map
      fun q => WittVector.teichmuller p q.2 * (q.1.val : witt_vector_ring p)).sum =
      ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : witt_vector_ring p) ^ i := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    rw [Finset.sum_congr rfl fun (j : Fin (m + 1)) _ => by rw [cast_residue_prime_power j.2],
      Fin.sum_univ_eq_sum_range (fun i => WittVector.teichmuller p (t i) * (p : witt_vector_ring p) ^ i)]
    exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  have matrix_vector_perturbation_expansion : ξ V (residue_basis_matrix (y + z)) a = ξ V (residue_basis_matrix (y + ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : witt_vector_ring p) ^ i)) a := by
    refine hT.congr V _ _ a hV (lifted_field_basis_of_witt _) fun _ b => ?_
    cases b
    · simp [residue_basis_matrix]
    · simpa [residue_basis_matrix, ht] using WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff z m
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  rw [matrix_vector_perturbation_expansion, ← sum_eq]
  convert hD using 3
  rw [lie_weight_condition_of_integral_eigenvalues, List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply, ht, inverse_frobenius_coefficient_formula (Nat.lt_succ_iff.1 j.2) hx, Nat.add_sub_cancel]

end w_arith.AllDegreesForm_1.ExactFibreBounds
