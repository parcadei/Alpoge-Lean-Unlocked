module

public import P.WeierstrassBoundConstant_M45620

@[expose] public section

namespace Corollaries_1.WeierstrassArithmetic_3

open Polynomial Finset

open scoped Classical in
private noncomputable def bounded_integer_polynomials (d c : ℕ) : Finset ℤ[X] :=
  (Fintype.piFinset fun _ : Fin (d + 1) => Icc (-(c : ℤ)) c).image
    fun a => ∑ i : Fin (d + 1), monomial (i : ℕ) (a i)

private theorem card_bounded_polynomials_le (d c : ℕ) :
    (bounded_integer_polynomials d c).card ≤ (2 * c + 1) ^ (d + 1) := by
  refine card_image_le.trans_eq ?_
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

private theorem nat_degree_le_of_mem_bounded {d c : ℕ} {P : ℤ[X]}
    (hP : P ∈ bounded_integer_polynomials d c) : P.natDegree ≤ d := by
  obtain ⟨a, -, rfl⟩ := mem_image.1 hP
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 i.2)

private theorem mem_bounded_polynomials_2 {d c : ℕ} {P : ℤ[X]} (hd : P.natDegree ≤ d)
    (hc : ∀ i, (P.coeff i).natAbs ≤ c) : P ∈ bounded_integer_polynomials d c := by
  refine mem_image.2
    ⟨fun i : Fin (d + 1) => P.coeff i, Fintype.mem_piFinset.2 fun i => mem_Icc.2 ?_, ?_⟩
  · have := hc i
    omega
  · rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (P.coeff i)),
      ← as_sum_range' P (d + 1) (Nat.lt_succ_of_le hd)]

theorem field_criterion_1 : uniform_weierstrass_bound_1 := by
  intro F _ _ d c
  classical
  let roots := (bounded_integer_polynomials d c).biUnion fun P => (P.aroots F).toFinset
  have hsub : {x : F | bounded_field_element_condition d c x} ⊆ roots := by
    rintro x ⟨P, hP, hd, hc, hx⟩
    refine mem_biUnion.2 ⟨P, mem_bounded_polynomials_2 hd hc, Multiset.mem_toFinset.2 ?_⟩
    exact mem_aroots.2 ⟨hP, hx⟩
  have hcard : roots.card ≤ polynomial_complexity d c := by
    refine (card_biUnion_le_card_mul _ _ d fun P hP => ?_).trans ?_
    · exact (Multiset.toFinset_card_le _).trans <| (card_roots' _).trans <|
        natDegree_map_le.trans (nat_degree_le_of_mem_bounded hP)
    · rw [polynomial_complexity, mul_comm]
      exact Nat.mul_le_mul_left d (card_bounded_polynomials_le d c)
  calc {x : F | bounded_field_element_condition d c x}.encard ≤ (roots : Set F).encard :=
        Set.encard_le_encard hsub
    _ = roots.card := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ polynomial_complexity d c := by exact_mod_cast hcard

end Corollaries_1.WeierstrassArithmetic_3
