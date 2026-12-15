import Mathlib
import P.ExistsMonicDivisionDegreeBound_M40876
import P.MapNormAdjoinRoot_M33800

noncomputable section
namespace w_arith.D
open Polynomial

section Weight
variable {K : Type} [Field K]

theorem weighted_homogeneous_one_iff {σ : Type} (p : MvPolynomial σ K) (n : ℕ) :
    p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n : ℤ) ↔ p.IsHomogeneous n := by
  have hw : ∀ d : σ →₀ ℕ, Finsupp.weight (fun _ => (1 : ℤ)) d = (Finsupp.weight (1 : σ → ℕ) d : ℤ) := by
    intro d
    simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  constructor
  · intro h d hd
    exact_mod_cast (hw d).symm.trans (h hd)
  · intro h d hd
    rw [hw, h hd]

def polynomial_order_condition_1 (a : ℕ) (n : ℤ) (u : (OrthogonalTripotentDecomposition K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace polynomial_order_condition_1
variable {a : ℕ}

private theorem valuation_base_change_of_order_one (m : ℤ) (p : OrthogonalTripotentDecomposition K) :
    p ∈ MvPolynomial.weightedHomogeneousSubmodule K (fun _ => (1 : ℤ)) m ↔
      p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) m :=
  MvPolynomial.mem_weightedHomogeneousSubmodule K _ m p

theorem exists_bounded_local_ideal_expansion (n : ℤ) : polynomial_order_condition_1 a n (0 : (OrthogonalTripotentDecomposition K)[X]) := by
  intro i d hd
  simp at hd

theorem mul {n m : ℤ} {u v : (OrthogonalTripotentDecomposition K)[X]} (hu : polynomial_order_condition_1 a n u) (wed_100 : polynomial_order_condition_1 a m v) :
    polynomial_order_condition_1 a (n + m) (u * v) := by
  intro k
  rw [coeff_mul, ← valuation_base_change_of_order_one]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hxk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have he : n + m - a * (k : ℤ) = (n - a * (x.1 : ℤ)) + (m - a * (x.2 : ℤ)) := by
    rw [← hxk]; push_cast; ring
  rw [valuation_base_change_of_order_one, he]
  exact (hu x.1).mul (wed_100 x.2)

theorem fg_adjoin_and_is_transcendence_basis {n : ℤ} {u v : (OrthogonalTripotentDecomposition K)[X]} (hu : polynomial_order_condition_1 a n u) (wed_100 : polynomial_order_condition_1 a n v) :
    polynomial_order_condition_1 a n (u - v) := by
  intro i
  rw [coeff_sub, ← valuation_base_change_of_order_one]
  exact Submodule.sub_mem _ ((valuation_base_change_of_order_one _ _).2 (hu i)) ((valuation_base_change_of_order_one _ _).2 (wed_100 i))

theorem add {n : ℤ} {u v : (OrthogonalTripotentDecomposition K)[X]} (hu : polynomial_order_condition_1 a n u) (wed_100 : polynomial_order_condition_1 a n v) :
    polynomial_order_condition_1 a n (u + v) := by
  intro i
  rw [coeff_add, ← valuation_base_change_of_order_one]
  exact Submodule.add_mem _ ((valuation_base_change_of_order_one _ _).2 (hu i)) ((valuation_base_change_of_order_one _ _).2 (wed_100 i))

theorem polynomial_size_x_pow (j : ℕ) : polynomial_order_condition_1 a (a * (j : ℤ)) (X ^ j : (OrthogonalTripotentDecomposition K)[X]) := by
  intro i
  rw [coeff_X_pow]
  split_ifs with h
  · subst h
    rw [sub_self]
    simpa using MvPolynomial.isWeightedHomogeneous_C (fun _ : Fin 2 => (1 : ℤ)) (1 : K)
  · intro d hd
    simp at hd

theorem exists_polynomial_order_witness {N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : polynomial_order_condition_1 a (a * (N : ℤ)) G) :
    ∀ (k : ℕ) (n : ℤ) (u : (OrthogonalTripotentDecomposition K)[X]), u.natDegree = k → polynomial_order_condition_1 a n u →
      ∃ f r : (OrthogonalTripotentDecomposition K)[X], polynomial_order_condition_1 a (n - a * (N : ℤ)) f ∧ polynomial_order_condition_1 a n r ∧ r.degree < G.degree ∧
        r + G * f = u := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n u hk hu
  by_cases hb : u.degree < G.degree
  · exact ⟨0, u, exists_bounded_local_ideal_expansion _, hu, hb, by simp⟩
  rw [not_lt] at hb
  have h_loc_15795 : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have hne_106 : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact hne_106 hb
  have hlc : u.coeff k ≠ 0 := by
    rw [← hk]; exact leadingCoeff_ne_zero.mpr hu0
  set c : (OrthogonalTripotentDecomposition K)[X] := C (u.coeff k) * X ^ (k - N) with h_arg_12545
  have h_loc_17032 : polynomial_order_condition_1 a (n - a * (N : ℤ)) c := by
    intro i
    rw [h_arg_12545, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h
      have he : n - a * (N : ℤ) - a * ((k - N : ℕ) : ℤ) = n - a * (k : ℤ) := by
        rw [Nat.cast_sub h_loc_15795]; ring
      rw [he]
      exact hu k
    · intro d hd
      simp at hd
  have combine_polynomial_atlases : polynomial_order_condition_1 a n (c * G) := by
    have := mul h_loc_17032 hw
    rwa [sub_add_cancel] at this
  have h_loc_4495 : polynomial_order_condition_1 a n (u - c * G) := fg_adjoin_and_is_transcendence_basis hu combine_polynomial_atlases
  by_cases hu' : u - c * G = 0
  · refine ⟨c, 0, h_loc_17032, exists_bounded_local_ideal_expansion _, ?_, ?_⟩
    · rw [degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]; exact hne_106
    · linear_combination (-1 : (OrthogonalTripotentDecomposition K)[X]) * hu'
  have exists_weighted_homogeneous_monic_relation : (c * G).degree = u.degree := by
    rw [hG.degree_mul, h_arg_12545, degree_C_mul_X_pow _ hlc, degree_eq_natDegree hne_106,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel h_loc_15795]
  have hlead : u.leadingCoeff = (c * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, h_arg_12545, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - c * G).degree < u.degree := degree_sub_lt_left exists_weighted_homogeneous_monic_relation.symm hu0 hlead
  have log_height_nat_cast_le_finrank_mul : (u - c * G).natDegree < k := hk ▸ natDegree_lt_natDegree hu' hlt
  obtain ⟨f, r, hf, hr, hrd, he⟩ := ih _ log_height_nat_cast_le_finrank_mul n (u - c * G) rfl h_loc_4495
  refine ⟨f + c, r, add hf h_loc_17032, hr, hrd, ?_⟩
  linear_combination he

theorem submodule_limit_model_mod_by_monic {N : ℕ} {n : ℤ} {G u : (OrthogonalTripotentDecomposition K)[X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : polynomial_order_condition_1 a (a * (N : ℤ)) G) (hu : polynomial_order_condition_1 a n u) : polynomial_order_condition_1 a n (u %ₘ G) := by
  obtain ⟨f, r, -, hr, hrd, he⟩ := exists_polynomial_order_witness hG hN hw _ n u rfl hu
  rw [(div_modByMonic_unique f r hG ⟨he, hrd⟩).2]
  exact hr

end polynomial_order_condition_1

theorem CommonFormallyEtaleHypersurfaceChart.polynomial_order_of_singular_chart {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) : polynomial_order_condition_1 a (a * (N : ℤ)) G := by
  intro i
  by_cases hi : i ≤ N
  · have he : a * (N : ℤ) - a * (i : ℤ) = ((a * (N - i) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub hi]; ring
    rw [he, weighted_homogeneous_one_iff]
    exact hG.hom i hi
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    intro d hd
    simp at hd

theorem residue_specialization_homogeneous {K : Type} [Field K] {a N w : ℕ} {G H : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G)
    (hH : ∀ i, (H.coeff i).IsHomogeneous (w - a * i)) (h_le_7456 : ∀ i, w < a * i → H.coeff i = 0) :
    (exists_residue_specialization G H).IsHomogeneous (N * w) := by
  have h_loc_4279 : polynomial_order_condition_1 a (w : ℤ) H := by
    intro i
    by_cases hi : a * i ≤ w
    · have he : (w : ℤ) - a * (i : ℤ) = ((w - a * i : ℕ) : ℤ) := by
        rw [Nat.cast_sub hi, Nat.cast_mul]
      rw [he, weighted_homogeneous_one_iff]
      exact hH i
    · rw [h_le_7456 i (by omega)]
      intro d hd
      simp at hd
  have h_loc_2234 := hG.polynomial_order_of_singular_chart
  set b := (AdjoinRoot.powerBasis' hG.monic).basis with hb
  have hdim : (AdjoinRoot.powerBasis' hG.monic).dim = N := by
    rw [AdjoinRoot.powerBasis'_dim, hG.deg]
  have hentry : ∀ i j : Fin (AdjoinRoot.powerBasis' hG.monic).dim,
      (Algebra.leftMulMatrix b (AdjoinRoot.mk G H) i j).IsWeightedHomogeneous (fun _ => (1 : ℤ))
        ((w : ℤ) + a * (j : ℕ) - a * (i : ℕ)) := by
    intro i j
    rw [hb, left_mul_matrix_eq_remainder_coeff]
    exact (polynomial_order_condition_1.submodule_limit_model_mod_by_monic hG.monic hG.deg h_loc_2234 (h_loc_4279.mul (polynomial_order_condition_1.polynomial_size_x_pow (j : ℕ)))) i
  rw [← weighted_homogeneous_one_iff, exists_residue_specialization, Algebra.norm_eq_matrix_det b, Matrix.det_apply',
    ← polynomial_order_condition_1.valuation_base_change_of_order_one]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [polynomial_order_condition_1.valuation_base_change_of_order_one, ← zero_add ((N * w : ℕ) : ℤ)]
  refine MvPolynomial.IsWeightedHomogeneous.mul ?_ ?_
  · rw [← map_intCast (MvPolynomial.C : K →+* OrthogonalTripotentDecomposition K)]
    exact MvPolynomial.isWeightedHomogeneous_C _ _
  · have hsum : ∑ i, ((w : ℤ) + a * ((i : Fin (AdjoinRoot.powerBasis' hG.monic).dim) : ℕ) - a * ((σ i : Fin _) : ℕ))
        = ((N * w : ℕ) : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Equiv.sum_comp σ (fun i : Fin (AdjoinRoot.powerBasis' hG.monic).dim => (a : ℤ) * ((i : ℕ) : ℤ)),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim]
      push_cast; ring
    rw [← hsum]
    exact MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun i _ => hentry (σ i) i

end Weight

end w_arith.D
