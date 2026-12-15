import P.MapNormAdjoinRoot_M93716
import P.ExistsMonicDivisionDegreeBound_M40876

noncomputable section
namespace ExplicitBounds_1.Curves_1
open Polynomial w_arith.D

section Weight
variable {K : Type} [Field K]

private theorem weighted_homogeneous_one_iff {σ : Type} (p : MvPolynomial σ K) (n : ℕ) :
    p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) n ↔ p.IsHomogeneous n := by
  have hw (d : σ →₀ ℕ) :
      Finsupp.weight (fun _ => (1 : ℤ)) d = (Finsupp.weight (1 : σ → ℕ) d : ℤ) := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · exact_mod_cast (hw d).symm.trans (h hd)
  · rw [hw, h hd]

def polynomial_order_condition_1 (a : ℕ) (n : ℤ) (u : (OrthogonalTripotentDecomposition K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace polynomial_order_condition_1
variable {a : ℕ}

theorem exists_bounded_local_ideal_expansion (n : ℤ) : polynomial_order_condition_1 a n (0 : (OrthogonalTripotentDecomposition K)[X]) := fun i => by
  rw [coeff_zero]
  exact MvPolynomial.isWeightedHomogeneous_zero K _ _

theorem mul {n m : ℤ} {u v : (OrthogonalTripotentDecomposition K)[X]} (hu : polynomial_order_condition_1 a n u) (wed_100 : polynomial_order_condition_1 a m v) :
    polynomial_order_condition_1 a (n + m) (u * v) := fun k => by
  rw [coeff_mul]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun x hx => ?_
  convert (hu x.1).mul (wed_100 x.2) using 1
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
  push_cast
  ring

theorem fg_adjoin_and_is_transcendence_basis {n : ℤ} {u v : (OrthogonalTripotentDecomposition K)[X]} (hu : polynomial_order_condition_1 a n u) (wed_100 : polynomial_order_condition_1 a n v) :
    polynomial_order_condition_1 a n (u - v) := fun i => by
  rw [coeff_sub]
  exact (hu i).sub (wed_100 i)

theorem add {n : ℤ} {u v : (OrthogonalTripotentDecomposition K)[X]} (hu : polynomial_order_condition_1 a n u) (wed_100 : polynomial_order_condition_1 a n v) :
    polynomial_order_condition_1 a n (u + v) := fun i => by
  rw [coeff_add]
  exact (hu i).add (wed_100 i)

theorem polynomial_size_x_pow (j : ℕ) : polynomial_order_condition_1 a (a * (j : ℤ)) (X ^ j : (OrthogonalTripotentDecomposition K)[X]) := fun i => by
  rw [coeff_X_pow]
  split_ifs with h
  · rw [h, sub_self]
    exact MvPolynomial.isWeightedHomogeneous_one K _
  · exact MvPolynomial.isWeightedHomogeneous_zero K _ _

private theorem exists_polynomial_order_witness {N : ℕ} {n : ℤ} {G u : (OrthogonalTripotentDecomposition K)[X]} (hG : G.Monic)
    (hN : G.natDegree = N) (hw : polynomial_order_condition_1 a (a * (N : ℤ)) G) (hu : polynomial_order_condition_1 a n u) :
    ∃ f r : (OrthogonalTripotentDecomposition K)[X], polynomial_order_condition_1 a (n - a * (N : ℤ)) f ∧ polynomial_order_condition_1 a n r ∧
      r.degree < G.degree ∧ r + G * f = u := by
  obtain ⟨k, hk⟩ : ∃ k, u.natDegree = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing u with
  | _ k ih =>
  by_cases hb : u.degree < G.degree
  · exact ⟨0, u, exists_bounded_local_ideal_expansion _, hu, hb, by simp⟩
  rw [not_lt] at hb
  have h_loc_15795 : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have hne_106 : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact hne_106 hb
  have hlc : u.coeff k ≠ 0 := hk ▸ leadingCoeff_ne_zero.mpr hu0
  set c : (OrthogonalTripotentDecomposition K)[X] := C (u.coeff k) * X ^ (k - N) with hc
  have h_loc_17032 : polynomial_order_condition_1 a (n - a * (N : ℤ)) c := fun i => by
    rw [hc, coeff_C_mul_X_pow]
    split_ifs with h
    · rw [h, show n - a * (N : ℤ) - a * ((k - N : ℕ) : ℤ) = n - a * k by
        rw [Nat.cast_sub h_loc_15795]; ring]
      exact hu k
    · exact MvPolynomial.isWeightedHomogeneous_zero K _ _
  have h_mem_588 : polynomial_order_condition_1 a n (u - c * G) := hu.fg_adjoin_and_is_transcendence_basis (by simpa using h_loc_17032.mul hw)
  by_cases hu' : u - c * G = 0
  · exact ⟨c, 0, h_loc_17032, exists_bounded_local_ideal_expansion _, by simpa [bot_lt_iff_ne_bot] using hne_106,
      by linear_combination -hu'⟩
  have exists_weighted_homogeneous_monic_relation : (c * G).degree = u.degree := by
    rw [hG.degree_mul, hc, degree_C_mul_X_pow _ hlc, degree_eq_natDegree hne_106,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel h_loc_15795]
  have hlead : u.leadingCoeff = (c * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, hc, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - c * G).natDegree < k :=
    hk ▸ natDegree_lt_natDegree hu' (degree_sub_lt_left exists_weighted_homogeneous_monic_relation.symm hu0 hlead)
  obtain ⟨f, r, hf, hr, hrd, he⟩ := ih _ hlt h_mem_588 rfl
  exact ⟨f + c, r, hf.add h_loc_17032, hr, hrd, by linear_combination he⟩

theorem submodule_limit_model_mod_by_monic {N : ℕ} {n : ℤ} {G u : (OrthogonalTripotentDecomposition K)[X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : polynomial_order_condition_1 a (a * (N : ℤ)) G) (hu : polynomial_order_condition_1 a n u) : polynomial_order_condition_1 a n (u %ₘ G) := by
  obtain ⟨f, r, -, hr, hrd, he⟩ := exists_polynomial_order_witness hG hN hw hu
  rwa [(div_modByMonic_unique f r hG ⟨he, hrd⟩).2]

end polynomial_order_condition_1

theorem h_arg_12813.polynomial_order_of_singular_chart {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) :
    polynomial_order_condition_1 a (a * (N : ℤ)) G := fun i => by
  by_cases hi : i ≤ N
  · have he : a * (N : ℤ) - a * (i : ℤ) = ((a * (N - i) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hi]
      ring
    rw [he, weighted_homogeneous_one_iff]
    exact hG.hom i hi
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    exact MvPolynomial.isWeightedHomogeneous_zero K _ _

theorem homogeneous_residue_specialization {a N w : ℕ} {G H : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G)
    (hH : ∀ i, (H.coeff i).IsHomogeneous (w - a * i)) (h_le_7456 : ∀ i, w < a * i → H.coeff i = 0) :
    (exists_residue_specialization G H).IsHomogeneous (N * w) := by
  have h_loc_4279 : polynomial_order_condition_1 a (w : ℤ) H := fun i => by
    by_cases hi : a * i ≤ w
    · rw [← Nat.cast_mul, ← Nat.cast_sub hi, weighted_homogeneous_one_iff]
      exact hH i
    · rw [h_le_7456 i (by omega)]
      exact MvPolynomial.isWeightedHomogeneous_zero K _ _
  have hdim : (AdjoinRoot.powerBasis' hG.monic).dim = N := by
    rw [AdjoinRoot.powerBasis'_dim, hG.deg]
  rw [← weighted_homogeneous_one_iff, exists_residue_specialization,
    Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG.monic).basis, Matrix.det_apply']
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [← map_intCast (MvPolynomial.C : K →+* OrthogonalTripotentDecomposition K)]
  refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ _
  have hsum : ∑ i, ((w : ℤ) + a * ((i : Fin (AdjoinRoot.powerBasis' hG.monic).dim) : ℕ) -
      a * ((σ i : Fin _) : ℕ)) = ((N * w : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ (fun i : Fin (AdjoinRoot.powerBasis' hG.monic).dim => (a : ℤ) * (i : ℕ)),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim]
    push_cast
    ring
  rw [← hsum]
  refine MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun i _ => ?_
  rw [left_mul_matrix_eq_remainder_coeff]
  exact polynomial_order_condition_1.submodule_limit_model_mod_by_monic hG.monic hG.deg (h_arg_12813.polynomial_order_of_singular_chart hG)
    (h_loc_4279.mul (polynomial_order_condition_1.polynomial_size_x_pow i)) (σ i)

end Weight

end ExplicitBounds_1.Curves_1
