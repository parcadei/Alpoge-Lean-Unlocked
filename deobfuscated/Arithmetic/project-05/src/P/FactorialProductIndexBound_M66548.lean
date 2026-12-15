module
public import P.IterateMulOne_M27215
public import P.TwiceLeTwoPowAddTwo_M67060
public import P.LogProdFactorialLe_M29662
public import P.SuccessorWitness_M33931
public import P.PrimeLeOfDvdFactorialProduct_M77260
public import P.ExistsBoundOfDegreeCoeff_M25951

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

def prime_set_index_bound (mul_106 h_arg_13336 : ℕ) : ℕ :=
  max (prime_complexity_bound mul_106) (max (prime_factor_cutoff h_arg_13336) (max factorial_cutoff 2))

theorem prime_finset_bound_mono {mul_106 ad_inclusion_eq h_arg_13336 h_arg_11247 : ℕ} (h2 : mul_106 ≤ ad_inclusion_eq) (h_loc_18083 : h_arg_13336 ≤ h_arg_11247) :
    prime_set_index_bound mul_106 h_arg_13336 ≤ prime_set_index_bound ad_inclusion_eq h_arg_11247 :=
  max_le_max (monotone_prime_bound h2) (max_le_max (prime_threshold_monotone h_loc_18083) le_rfl)

theorem primrec_prime_pair_bound : Primrec₂ prime_set_index_bound :=
  Primrec.nat_max.comp (primrec_prime_bound.comp Primrec.fst)
    (Primrec.nat_max.comp (primrec_prime_threshold.comp Primrec.snd) (Primrec.const _))

theorem factorial_product_index_bound {K : ℕ → ℕ → ℕ → ℕ} (hK : ternary_polynomial_bound_spec K) {n : ℕ} {l : List ℕ}
    (hl : ∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n) (height_bound_prod : (l.map Nat.factorial).prod = n.factorial) :
    n < prime_set_index_bound (K 2 2 1) (K 100 (Nat.factorial 100) 1) := by
  refine lt_of_not_ge fun hle => ?_
  simp only [prime_set_index_bound, max_le_iff] at hle
  obtain ⟨h1, h2, h3, h4⟩ := hle
  obtain ⟨m, b, l', hm, hmn, -, dedekind_bound_of_eliminant, hbl, hl', h_loc_17436⟩ := exists_bounded_natural_list h4 hl height_bound_prod
  have hp : ∀ p : ℕ, p.Prime → p ∣ n.descFactorial m → p ≤ b := by
    intro p pp hd
    rw [← h_loc_17436] at hd
    exact prime_le_of_dvd_factorial_product (fun a ha => (hl' a ha).2) pp hd
  have hdvd : b.factorial ∣ n.descFactorial m := by
    rw [← h_loc_17436]
    exact List.dvd_prod (List.mem_map.2 ⟨b, hbl, rfl⟩)
  rcases lt_or_ge m 100 with h_arg_10856 | h_arg_10856
  · exact desc_factorial_bound_of_prime_divisors hK n m b h1 hm h_arg_10856 hmn hp hdvd
  rcases le_or_gt (m : ℝ) (10 * Real.logb 2 n) with exh_100 | exh_100
  · exact descending_factorial_prime_estimate hK n m b h2 h_arg_10856 hmn exh_100 hp hdvd
  · exact factorial_product_desc_factorial_bound n m b l' h3 hmn dedekind_bound_of_eliminant exh_100 hl' hbl h_loc_17436

theorem nat_list_definability_of_integer_bound {K : ℕ → ℕ → ℕ → ℕ} (hK : ternary_polynomial_bound_spec K) :
    nat_list_definability := by
  refine Set.Finite.subset
    (Finset.range (prime_set_index_bound (K 2 2 1) (K 100 (Nat.factorial 100) 1))).finite_toSet ?_
  rintro n ⟨l, hl, height_bound_prod⟩
  simpa using factorial_product_index_bound hK hl height_bound_prod

theorem computable_prime_pair_bound_comp {α : Type} [Primcodable α] {mul_106 h_arg_13336 : α → ℕ} (h2 : Computable mul_106)
    (h_loc_18083 : Computable h_arg_13336) : Computable fun x => prime_set_index_bound (mul_106 x) (h_arg_13336 x) :=
  primrec_prime_pair_bound.to_comp.comp h2 h_loc_18083

theorem computable_specialized_prime_finset_bound {α : Type} [Primcodable α] {K : α → ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : α × ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable fun x => prime_set_index_bound (K x 2 2 1) (K x 100 (Nat.factorial 100) 1) := by
  have h2 : Computable fun x => K x 2 2 1 :=
    hK.comp (Computable.pair Computable.id (Computable.const ((2, 2, 1) : ℕ × ℕ × ℕ)))
  have h_loc_18083 : Computable fun x => K x 100 (Nat.factorial 100) 1 :=
    hK.comp (Computable.pair Computable.id
      (Computable.const ((100, Nat.factorial 100, 1) : ℕ × ℕ × ℕ)))
  exact computable_prime_pair_bound_comp h2 h_loc_18083

theorem natural_list_property : nat_list_uniform_definability := fun h =>
  (exists_integer_bound_of_integrality h).elim fun _ hK =>
    nat_list_definability_of_integer_bound hK

end Corollaries_1
