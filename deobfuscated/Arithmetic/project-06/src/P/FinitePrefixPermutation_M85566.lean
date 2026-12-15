import P.NormKroneckerEqMul_M89961
import P.WeightedWittConstant_M82865

noncomputable section
namespace w_arith.IntegralPoints_1
open Polynomial

namespace FinitePrefixPermutation

theorem marked_points_sum_map {R S M : Type} [Semiring R] [Semiring S] [AddCommMonoid M] (φ : R →+* S) (q : R[X])
    (F : ℕ → S → M) (hF : ∀ i, F i 0 = 0) : (q.map φ).sum F = q.sum fun i c => F i (φ c) := by
  rw [Polynomial.sum_def, Polynomial.sum_def,
    Finset.sum_subset (Polynomial.support_map_subset φ q) (fun i _ hi => by rw [notMem_support_iff.mp hi, hF])]
  exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_map]

theorem map_ternary_polynomial_lift {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a N : ℕ) (G : R[X][X]) :
    MvPolynomial.map f (ternary_polynomial_lift a N G) = ternary_polynomial_lift a N (G.map (mapRingHom f)) := by
  simp (disch := simp) only [ternary_polynomial_lift, marked_points_sum_map, Polynomial.coe_mapRingHom]
  simp only [Polynomial.sum_def, map_sum, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]

theorem weighted_homogeneous_ternary_lift_1 {R : Type} [CommRing R] {a N : ℕ} {G : R[X][X]} (hG : ValuativeRankOneBounds a N G) :
    (ternary_polynomial_lift a N G).IsWeightedHomogeneous (exponent_triple a N) (2 * N * (a * N)) := by
  unfold ternary_polynomial_lift
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have nonnegative_scale_3 : i ≤ N := hG.deg ▸ le_natDegree_of_mem_supp i hi
  have hj' : j ≤ a * (N - i) := (le_natDegree_of_mem_supp j hj).trans (hG.wt i)
  have hle : j + a * i ≤ a * N := by
    calc j + a * i ≤ a * (N - i) + a * i := Nat.add_le_add_right hj' _
      _ = a * N := by rw [← mul_add, Nat.sub_add_cancel nonnegative_scale_3]
  have h := (((MvPolynomial.isWeightedHomogeneous_C (exponent_triple a N) ((G.coeff i).coeff j)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (exponent_triple a N) 0).pow j)).mul
      ((MvPolynomial.isWeightedHomogeneous_X R (exponent_triple a N) 1).pow i)).mul
        ((MvPolynomial.isWeightedHomogeneous_X R (exponent_triple a N) 2).pow (2 * N * (a * N - a * i - j)))
  convert h using 1
  have wei_121 : exponent_triple a N 0 = 2 * N := rfl
  have tez_100 : exponent_triple a N 1 = 2 * N * a := rfl
  have twm_100 : exponent_triple a N 2 = 1 := rfl
  rw [wei_121, tez_100, twm_100, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, show j + a * i + k - a * i - j = k by omega]
  ring

end FinitePrefixPermutation

theorem finite_prefix_permutation : FinitePrefixPermutation := by
  intro p _ K _ _ a N G hG
  obtain ⟨-, C0, h0, h1, h2, h3⟩ :=
    FinitePrefixPermutation.weighted_witt_condition_of_homogeneous (p := p) (K := K) (FinitePrefixPermutation.weighted_homogeneous_ternary_lift_1 hG)
  rw [FinitePrefixPermutation.map_ternary_polynomial_lift] at h1 h2 h3
  exact ⟨C0, ⟨h0, h3⟩, h1, h2⟩

end w_arith.IntegralPoints_1
