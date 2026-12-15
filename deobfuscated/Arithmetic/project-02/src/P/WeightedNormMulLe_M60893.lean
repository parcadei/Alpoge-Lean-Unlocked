import P.FgAdjoinAndIsTranscendenceBasis_M69025

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {R : Type} [CommRing R] {k : ℕ}

structure LaurentResidueBasis (n : Fin k → ℕ) (b : Fin k → R⸨X⸩) : Prop where
  monic : ∀ a, laurent_series_condition (n a) (b a)
  inj : ∀ a a', n a ≡ n a' [MOD k] → a = a'

variable {φ f : R⸨X⸩} {n : Fin k → ℕ} {b : Fin k → R⸨X⸩} {q : Fin k → R[X]} {m : ℤ}

private theorem sum_eval_mul_eq_sum_powers (φ : R⸨X⸩) (b : Fin k → R⸨X⸩) (q : Fin k → R[X]) (e : ℕ) :
    ∃ N, e < N ∧ ∑ a, aeval φ (q a) * b a =
      ∑ p ∈ Finset.univ ×ˢ Finset.range N, (q p.1).coeff p.2 • (φ ^ p.2 * b p.1) := by
  refine ⟨(Finset.univ.sup fun a => (q a).natDegree) + e + 1, by omega, ?_⟩
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => ?_
  have := Finset.le_sup (f := fun a => (q a).natDegree) ha
  rw [aeval_eq_sum_range_1 φ (n := (Finset.univ.sup fun a => (q a).natDegree) + e + 1) (by omega), Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => laurent_smul_mul _ _ _

private theorem LaurentResidueBasis.fin_cast_injective (hb : LaurentResidueBasis n b) :
    Function.Injective fun p : Fin k × ℕ => p.2 * k + n p.1 := by
  rintro ⟨a, e⟩ ⟨a', e'⟩ h
  simp only at h
  obtain rfl : a = a' := hb.inj a a' (by
    have := congrArg (· % k) h
    simpa only [Nat.ModEq, Nat.mul_add_mod_of_lt, Nat.mul_add_mod'] using this)
  rw [Nat.eq_of_mul_eq_mul_right a.pos (Nat.add_right_cancel h)]

theorem LaurentResidueBasis.local_approximation_of_place_bounds (hb : LaurentResidueBasis n b) (hφ : laurent_series_condition k φ) (h : laurent_order_condition_2 m (∑ a, aeval φ (q a) * b a))
    {a : Fin k} {e : ℕ} (hm : m < (e * k + n a : ℕ)) : (q a).coeff e = 0 := by
  obtain ⟨N, hN, h'⟩ := sum_eval_mul_eq_sum_powers φ b q e
  rw [h'] at h
  exact coeff_zero_of_weight_gt_order hb.fin_cast_injective.injOn (fun p _ => (hφ.pow p.2).mul (hb.monic p.1)) h (a, e)
    (by simpa using hN) hm

theorem LaurentResidueBasis.coeff_sum_aeval_eq_coeff (hb : LaurentResidueBasis n b) (hφ : laurent_series_condition k φ) {a : Fin k} {e : ℕ}
    (h : laurent_order_condition_2 (e * k + n a : ℕ) (∑ a, aeval φ (q a) * b a)) :
    (∑ a, aeval φ (q a) * b a).coeff (-(e * k + n a : ℕ)) = (q a).coeff e := by
  obtain ⟨N, hN, h'⟩ := sum_eval_mul_eq_sum_powers φ b q e
  rw [h']
  exact coeff_sum_eq_of_max_weight hb.fin_cast_injective.injOn (fun p _ => (hφ.pow p.2).mul (hb.monic p.1)) (i := (a, e))
    (by simpa using hN) fun p _ hp => hb.local_approximation_of_place_bounds hφ h (Int.ofNat_lt.2 hp)

theorem LaurentResidueBasis.integral_frame_root_estimate (hb : LaurentResidueBasis n b) (hφ : laurent_series_condition k φ) (h : ∑ a, aeval φ (q a) * b a = 0) : q = 0 := by
  ext a e
  exact hb.local_approximation_of_place_bounds (m := -1) hφ (h ▸ laurent_order_condition_2.exists_bounded_local_ideal_expansion) (by omega)

private theorem fin_eq_of_mul_succ_mod_eq {a a' : Fin k} (h : a * (k + 1) ≡ a' * (k + 1) [MOD k]) : a = a' :=
  Fin.ext (by simpa only [Nat.ModEq, Nat.mul_succ, Nat.mul_add_mod', Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt a'.2]
    using h)

theorem laurent_residue_basis_pow (hf : laurent_series_condition (k + 1) f) : LaurentResidueBasis (fun j : Fin k => j * (k + 1)) fun j => f ^ (j : ℕ) :=
  ⟨fun j => hf.pow j, fun _ _ => fin_eq_of_mul_succ_mod_eq⟩

theorem laurent_residue_basis_of_orders {l : ℕ} (hb : ∀ a : Fin k, laurent_series_condition (l + a) (b a)) : LaurentResidueBasis (fun a : Fin k => l + a) b :=
  ⟨hb, fun a a' h => Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' l h) a.2 a'.2)⟩

def weighted_norm_mul_le (p : PairedCoordinateIndices k) : ℕ := p.1.1 * k + p.1.2 * (k + 1)

theorem paired_coordinate_encoding_injective : Function.Injective (weighted_norm_mul_le : PairedCoordinateIndices k → ℕ) := by
  rintro ⟨⟨i, j⟩, _⟩ ⟨⟨i', j'⟩, _⟩ h
  simp only [weighted_norm_mul_le] at h
  obtain rfl : j = j' := fin_eq_of_mul_succ_mod_eq (by
    have := congrArg (· % k) h
    simpa only [Nat.ModEq, Nat.mul_add_mod'] using this)
  obtain rfl : i = i' := Fin.ext (Nat.eq_of_mul_eq_mul_right j.pos (Nat.add_right_cancel h))
  rfl

theorem laurent_condition_monomial (hφ : laurent_series_condition k φ) (hf : laurent_series_condition (k + 1) f) (p : PairedCoordinateIndices k) :
    laurent_series_condition (weighted_norm_mul_le p) (φ ^ (p.1.1 : ℕ) * f ^ (p.1.2 : ℕ)) :=
  (hφ.pow _).mul (hf.pow _)

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
