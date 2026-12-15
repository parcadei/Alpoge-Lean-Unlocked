module
public import P.ValuativeRankOneBounds_M72248

@[expose] public section

namespace w_arith.AbelianHeights_1

open MvPolynomial

private noncomputable def integer_polynomial_part_1 {n : ℕ} (f : MvPolynomial (Fin n) ℤ) : polynomial_part :=
  f.support.toList.map fun m => (List.ofFn fun i : Fin n => m i, f.coeff m)

private theorem get_default_of_fn_exponent {n : ℕ} (m : Fin n →₀ ℕ) (i : Fin n) :
    (List.ofFn fun j : Fin n => m j).getD i 0 = m i := by
  simp

private theorem decode_encode_polynomial_1 {n : ℕ} (f : MvPolynomial (Fin n) ℤ) :
    (integer_polynomial_part_1 f).exists_homogeneous_dot_product n = f := by
  unfold integer_polynomial_part_1 polynomial_part.exists_homogeneous_dot_product
  rw [List.map_map, Finset.sum_map_toList]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Function.comp_apply, get_default_of_fn_exponent, monomial_eq]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero (X i : MvPolynomial (Fin n) ℤ))]

private theorem exists_support_of_mem {n : ℕ} (f : MvPolynomial (Fin n) ℤ) :
    ∀ t ∈ integer_polynomial_part_1 f, ∃ m ∈ f.support, ∀ i : Fin n, t.1.getD i 0 = m i := by
  intro t ht
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ht
  exact ⟨m, Finset.mem_toList.1 hm, get_default_of_fn_exponent m⟩

private theorem decode_zipped_coefficients (h_le_5282 : sparse_polynomial_rules) {n : ℕ} :
    ∀ (l : List polynomial_part) (f : MvPolynomial (Fin n) ℤ),
      f ∈ Ideal.ofList (l.map (polynomial_part.exists_homogeneous_dot_product n)) →
      ∃ cs : List polynomial_part, cs.length = l.length ∧ (polynomial_part.weierstrass_sum_sub_coordinates (cs.zip l)).exists_homogeneous_dot_product n = f
  | [], f, hf => by
    have eq_zero_of_rat_mul_integral : f = 0 := by simpa [Ideal.ofList] using hf
    exact ⟨[], rfl, by simp [eq_zero_of_rat_mul_integral, polynomial_part.weierstrass_sum_sub_coordinates, polynomial_part.exists_homogeneous_dot_product]⟩
  | a :: l, f, hf => by
    have h_loc_4613 : {x | x ∈ (a :: l).map (polynomial_part.exists_homogeneous_dot_product n)} =
        insert (a.exists_homogeneous_dot_product n) {x | x ∈ l.map (polynomial_part.exists_homogeneous_dot_product n)} := by
      ext x
      simp
    rw [Ideal.ofList, h_loc_4613, Ideal.mem_span_insert] at hf
    obtain ⟨b, z, hz, rfl⟩ := hf
    obtain ⟨cs, hlen, hcs⟩ := decode_zipped_coefficients h_le_5282 l z hz
    refine ⟨integer_polynomial_part_1 b :: cs, by simp [hlen], ?_⟩
    have hsum := h_le_5282.2.2.2.2.2.2.2.2.2.1 n
    rw [hsum, List.zip_cons_cons, List.map_cons, List.sum_cons, ← hsum, hcs,
      decode_encode_polynomial_1]

theorem multivariate_polynomial_bound_5 : exists_list_representation_of_ideal_mem := fun h_le_5282 =>
  ⟨fun _ f => ⟨integer_polynomial_part_1 f, decode_encode_polynomial_1 f, exists_support_of_mem f⟩,
    fun _ l f hf => decode_zipped_coefficients h_le_5282 l f hf⟩

end w_arith.AbelianHeights_1
