module

public import P.FgAdjoinAndIsTranscendenceBasis_M72411

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
namespace PolynomialRootSet

open Polynomial PolynomialFinset Finset

variable {L α : Type} [Field L] [DecidableEq α] (s : Finset α) (a w : α → L)

def first_auxiliary_polynomial : L[X] := ∏ p ∈ s, (X - C (a p))

def prod_linear_factors_erase (p : α) : L[X] := ∏ q ∈ s.erase p, (X - C (a q))

def second_auxiliary_polynomial : L[X] := ∑ p ∈ s, C (w p) * prod_linear_factors_erase s a p

def plane_curve_coordinates (j : ℕ) : L := ∑ p ∈ s, w p * a p ^ j

omit [DecidableEq α] in
theorem nat_degree_prod_linear : (first_auxiliary_polynomial s a).natDegree = s.card := by
  rw [first_auxiliary_polynomial, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

omit [DecidableEq α] in
theorem finset_polynomial_monic : (first_auxiliary_polynomial s a).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem linear_factor_mul_erased_product {p : α} (hp : p ∈ s) : (X - C (a p)) * prod_linear_factors_erase s a p = first_auxiliary_polynomial s a :=
  mul_prod_erase s (fun q => X - C (a q)) hp

theorem aux_size_scaled_basis {p : α} (hp : p ∈ s) (c : L) : AuxiliarySizeBounds (C c * prod_linear_factors_erase s a p) 1 s.card := by
  right
  have h1 : (prod_linear_factors_erase s a p).natDegree = s.card - 1 := by
    rw [prod_linear_factors_erase, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp [card_erase_of_mem hp]
  have h2 := natDegree_C_mul_le c (prod_linear_factors_erase s a p)
  have h3 := card_pos.2 ⟨p, hp⟩
  omega

theorem auxiliary_size_bounds_of_finset : AuxiliarySizeBounds (second_auxiliary_polynomial s a w) 1 s.card :=
  AuxiliarySizeBounds.pol_100 _ _ fun _ hp => aux_size_scaled_basis s a hp _

theorem weighted_polynomial_division (J : ℕ) : X ^ J * second_auxiliary_polynomial s a w =
    first_auxiliary_polynomial s a * ∑ i ∈ range J, C (plane_curve_coordinates s a w (J - 1 - i)) * X ^ i +
      second_auxiliary_polynomial s a (fun p => w p * a p ^ J) := by
  have hg : ∀ p ∈ s, X ^ J * (C (w p) * prod_linear_factors_erase s a p) = first_auxiliary_polynomial s a *
      (C (w p) * ∑ i ∈ range J, X ^ i * C (a p) ^ (J - 1 - i)) + C (w p * a p ^ J) * prod_linear_factors_erase s a p := by
    intro p hp
    have e := Commute.geom_sum₂_mul (Commute.all (X : L[X]) (C (a p))) J
    rw [← linear_factor_mul_erased_product s a hp, map_mul, map_pow]
    linear_combination (-(C (w p) * prod_linear_factors_erase s a p)) * e
  have hsum : ∑ p ∈ s, C (w p) * ∑ i ∈ range J, X ^ i * C (a p) ^ (J - 1 - i) =
      ∑ i ∈ range J, C (plane_curve_coordinates s a w (J - 1 - i)) * X ^ i := by
    simp only [plane_curve_coordinates, mul_sum, map_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
    rw [map_mul, map_pow]
    ring
  rw [second_auxiliary_polynomial, mul_sum, sum_congr rfl hg, sum_add_distrib, ← mul_sum, hsum, second_auxiliary_polynomial]

theorem aux_size_pow_mul {F : L[X]} {J d n : ℕ} (h : AuxiliarySizeBounds F (J + d) n) : AuxiliarySizeBounds (X ^ J * F) d n := by
  rcases h with rfl | h
  · simp [auxiliary_size_bounds_zero]
  · right
    have := natDegree_mul_le (p := (X : L[X]) ^ J) (q := F)
    rw [natDegree_X_pow] at this
    omega

theorem aux_size_of_coordinates_zero (d : ℕ) (h : ∀ j, j + 1 < d → plane_curve_coordinates s a w j = 0) :
    AuxiliarySizeBounds (second_auxiliary_polynomial s a w) d s.card := by
  rcases Nat.lt_or_ge d 2 with hd | hd
  · exact (auxiliary_size_bounds_of_finset s a w).mono (by omega) le_rfl
  have e := weighted_polynomial_division s a w (d - 1)
  rw [sum_eq_zero fun i hi => by rw [h _ (by simp at hi; omega), map_zero, zero_mul], mul_zero, zero_add] at e
  rcases eq_or_ne (second_auxiliary_polynomial s a w) 0 with h0 | h0
  · exact Or.inl h0
  right
  rcases auxiliary_size_bounds_of_finset s a (fun p => w p * a p ^ (d - 1)) with h1 | h1
  · exact absurd (e.trans h1) (mul_ne_zero (pow_ne_zero _ X_ne_zero) h0)
  · rw [← e, natDegree_mul (pow_ne_zero _ X_ne_zero) h0, natDegree_X_pow] at h1
    omega

theorem coordinates_zero_of_aux_size (d : ℕ) (hF : AuxiliarySizeBounds (second_auxiliary_polynomial s a w) d s.card) (j : ℕ) (hj : j + 1 < d) :
    plane_curve_coordinates s a w j = 0 := by
  set J := d - 1
  set G : L[X] := ∑ i ∈ range J, C (plane_curve_coordinates s a w (J - 1 - i)) * X ^ i
  have e := weighted_polynomial_division s a w J
  have h_loc_15316 : AuxiliarySizeBounds (first_auxiliary_polynomial s a * G) 1 s.card := by
    rw [eq_sub_of_add_eq e.symm]
    exact (aux_size_pow_mul (hF.mono (by omega) le_rfl)).fg_adjoin_and_is_transcendence_basis (auxiliary_size_bounds_of_finset s a _)
  have hG : G = 0 := by
    by_contra hG
    rcases h_loc_15316 with h | h
    · exact mul_ne_zero (finset_polynomial_monic s a).ne_zero hG h
    · rw [natDegree_mul (finset_polynomial_monic s a).ne_zero hG, nat_degree_prod_linear] at h
      omega
  have hc := congrArg (fun q => coeff q (J - 1 - j)) hG
  simp only [G, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [sum_eq_single (J - 1 - j) (fun b _ hb => if_neg (Ne.symm hb)) (fun hn => by simp at hn; omega),
    if_pos rfl] at hc
  rwa [show J - 1 - (J - 1 - j) = j by omega] at hc

end PolynomialRootSet
end Corollaries_1.Curves_1
