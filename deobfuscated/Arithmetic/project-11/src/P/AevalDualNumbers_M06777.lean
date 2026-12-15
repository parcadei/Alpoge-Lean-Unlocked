import P.SublatticeShiftAndTailConditions_M88220

section

namespace ExplicitBounds_1.CountingFieldsBounds_1
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1
namespace PolynomialNorms
open w_arith.V.AlgebraicSpecialization_1.PolynomialNorms
namespace dual_number_evaluation_identities
open MvPolynomial TrivSqZeroExt

theorem aeval_dual_numbers {ι A : Type} [CommRing A] [Fintype ι] (y v : ι → A) (f : MvPolynomial ι ℤ) :
    aeval (PolynomialNorms.exists_dual_coordinate_expansion y v) f = inl (aeval y f) + inr (map_of_equiv_add_smul y v f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C n =>
    ext <;> simp [map_of_equiv_add_smul]
  | add f g hf hg =>
    rw [map_add, hf, hg]
    ext <;> simp [map_of_equiv_add_smul, Finset.sum_add_distrib, mul_add]
  | mul_X f i hf =>
    have hs : map_of_equiv_add_smul y v (f * X i) = map_of_equiv_add_smul y v f * y i + v i * aeval y f := by
      have hx : ∀ x, v x * aeval y (pderiv x (f * X i)) =
          v x * aeval y (pderiv x f) * y i + if x = i then v i * aeval y f else 0 := by
        intro x
        rw [Derivation.leibniz, pderiv_X]
        by_cases h : x = i
        · subst h
          simp
          try ring
        · simp [Ne.symm h, h]
          try ring
      unfold map_of_equiv_add_smul
      rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ← Finset.sum_mul]
      simp
    rw [map_mul, hf, aeval_X]
    ext <;> simp [hs, PolynomialNorms.exists_dual_coordinate_expansion] <;> ring

theorem prod_add_square_zero {ι R : Type} [CommRing R] [DecidableEq ι] (e : R)
    (he : e * e = 0) (p q : ι → R)
    (s : Finset ι) : ∏ a ∈ s, (p a + e * q a) = ∏ a ∈ s, p a + e * ∑ b ∈ s,
        q b * ∏ a ∈ s.erase b, p a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    rw [Finset.prod_insert hc, ih, Finset.sum_insert hc, Finset.prod_insert hc,
        Finset.erase_insert hc]
    have hs : ∀ b ∈ s, q b * ∏ a ∈ (insert c s).erase b, p a = p c *
        (q b * ∏ a ∈ s.erase b, p a) := by
      intro b hb
      rw [Finset.erase_insert_of_ne (by rintro rfl; exact hc hb), Finset.prod_insert (by simp [hc])]
      ring
    rw [Finset.sum_congr rfl hs, ← Finset.mul_sum]
    linear_combination (q c * ∑ b ∈ s, q b * ∏ a ∈ s.erase b, p a) * he

theorem coordinate_factor_expansion {d : ℕ} {A : Type} [CommRing A] (z β : Fin d → A) :
    PolynomialNorms.exists_sum_mul_of_mem_gen (PolynomialNorms.exists_dual_coordinate_expansion z β) = PolynomialNorms.exists_dual_coordinate_expansion (PolynomialNorms.exists_sum_mul_of_mem_gen z) (PolynomialNorms.coordinate_factor z β) := by
  set e : Polynomial (DualNumber A) := Polynomial.C (inr 1) with h_arg_13085
  have he : e * e = 0 := by rw [h_arg_13085, ← map_mul, inr_mul_inr, map_zero]
  have h1 : (∏ a, (Polynomial.X - Polynomial.C (z a))).map (inlHom A A) =
      ∏ a, (Polynomial.X - Polynomial.C (inl (z a) : DualNumber A)) := by
    simp [Polynomial.map_prod]
  have h2 : (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b,
      (Polynomial.X - Polynomial.C (z a))).map
      (inlHom A A) = ∑ b, -Polynomial.C (inl (β b) : DualNumber A) *
        ∏ a ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (inl (z a) : DualNumber A)) := by
    simp [Polynomial.map_prod, Polynomial.map_sum, Finset.sum_neg_distrib]
  have key : ∏ a, (Polynomial.X - Polynomial.C (PolynomialNorms.exists_dual_coordinate_expansion z β a)) =
      (∏ a, (Polynomial.X - Polynomial.C (z a))).map (inlHom A A) + e *
        (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b,
            (Polynomial.X - Polynomial.C (z a))).map
          (inlHom A A) := by
    rw [h1, h2, ← prod_add_square_zero e he]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hd : PolynomialNorms.exists_dual_coordinate_expansion z β a = inl (z a) + inl (β a) * inr 1 := by
      rw [inl_mul_inr, smul_eq_mul, mul_one]; rfl
    rw [hd, h_arg_13085, map_add, map_mul]
    ring
  funext i
  show (∏ a, (Polynomial.X - Polynomial.C (PolynomialNorms.exists_dual_coordinate_expansion z β a))).coeff i = inl (PolynomialNorms.exists_sum_mul_of_mem_gen z i) + inr
      (PolynomialNorms.coordinate_factor z β i)
  rw [key, Polynomial.coeff_add, h_arg_13085, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      Polynomial.coeff_map]
  ext <;> simp [PolynomialNorms.exists_sum_mul_of_mem_gen, PolynomialNorms.coordinate_factor]

end dual_number_evaluation_identities

theorem dual_number_eval_1 : PolynomialNorms.dual_number_evaluation_identities := fun _ _ =>
  ⟨fun _ _ y v f => dual_number_evaluation_identities.aeval_dual_numbers y v f, fun _ z β => dual_number_evaluation_identities.coordinate_factor_expansion z β⟩

end ExplicitBounds_1.CountingFieldsBounds_1.PolynomialNorms
