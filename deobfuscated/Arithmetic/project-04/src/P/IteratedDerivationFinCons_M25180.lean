import P.ModelLiftingPrinciples_M40020

namespace w_arith.PolynomialLinearAlgebra_1.Order

variable {d : ℕ}

private theorem gen_mul_self (i : Fin d) : gen i * gen i = (1 : DirectionalValuationData d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem generator_inv (i : Fin d) : (gen i)⁻¹ = (gen i : DirectionalValuationData d) :=
  inv_eq_of_mul_eq_one_right (gen_mul_self i)

private theorem iterated_derivation_fin_cons (a : Fin d) (l : List (Fin d)) : exists_eventual_affine_exponent (a :: l) = gen a * exists_eventual_affine_exponent l := by
  simp [exists_eventual_affine_exponent]

private def cancel_or_cons (a : Fin d) : List (Fin d) → List (Fin d)
  | b :: l => if b = a then l else a :: b :: l
  | [] => [a]

private theorem cancel_or_cons_involutive (a : Fin d) {l : List (Fin d)} (hl : CompatibleValuationFamily l) :
    cancel_or_cons a (cancel_or_cons a l) = l := by
  match l, hl with
  | [], _ => simp [cancel_or_cons]
  | b :: [], _ => by_cases h : b = a <;> simp [cancel_or_cons, h]
  | b :: c :: l, hl =>
    by_cases h : b = a
    · subst h
      have hbc : b ≠ c := (List.isChain_cons.1 hl).1 c (by simp)
      simp [cancel_or_cons, Ne.symm hbc]
    · simp [cancel_or_cons, h]

private theorem compatible_cancel_or_cons (a : Fin d) {l : List (Fin d)} (hl : CompatibleValuationFamily l) : CompatibleValuationFamily (cancel_or_cons a l) := by
  match l with
  | [] => exact List.isChain_singleton a
  | b :: l =>
    simp only [cancel_or_cons]
    split_ifs with h
    · exact List.IsChain.tail (l := b :: l) hl
    · exact List.isChain_cons.2 ⟨by simpa [eq_comm] using h, hl⟩

private theorem word_product_cancel_or_cons (a : Fin d) (l : List (Fin d)) : exists_eventual_affine_exponent (cancel_or_cons a l) = gen a * exists_eventual_affine_exponent l := by
  match l with
  | [] => simp [cancel_or_cons, exists_eventual_affine_exponent]
  | b :: l =>
    simp only [cancel_or_cons]
    split_ifs with h
    · subst h
      rw [iterated_derivation_fin_cons, ← mul_assoc, gen_mul_self, one_mul]
    · rw [iterated_derivation_fin_cons]

private def compatible_list_perm (a : Fin d) : Equiv.Perm {l : List (Fin d) // CompatibleValuationFamily l} where
  toFun l := ⟨cancel_or_cons a l.1, compatible_cancel_or_cons a l.2⟩
  invFun l := ⟨cancel_or_cons a l.1, compatible_cancel_or_cons a l.2⟩
  left_inv l := Subtype.ext (cancel_or_cons_involutive a l.2)
  right_inv l := Subtype.ext (cancel_or_cons_involutive a l.2)

private def valuation_list_action : DirectionalValuationData d →* Equiv.Perm {l : List (Fin d) // CompatibleValuationFamily l} :=
  PresentedGroup.toGroup (f := compatible_list_perm) (by
    rintro _ ⟨i, rfl⟩
    ext l : 2
    simp [compatible_list_perm, cancel_or_cons_involutive i l.2])

private theorem generator_action_eq_cancel_or_cons (a : Fin d) (l : {l : List (Fin d) // CompatibleValuationFamily l}) :
    (valuation_list_action (gen a) l).1 = cancel_or_cons a l.1 := by
  simp [valuation_list_action, gen, compatible_list_perm]

private theorem short_reduced_word_action {l : List (Fin d)} (hl : CompatibleValuationFamily l) :
    (valuation_list_action (exists_eventual_affine_exponent l) ⟨[], List.isChain_nil⟩).1 = l := by
  induction l with
  | nil => simp [exists_eventual_affine_exponent]
  | cons a l ih =>
    have hl' : CompatibleValuationFamily l := (List.isChain_cons.1 hl).2
    rw [iterated_derivation_fin_cons, map_mul, Equiv.Perm.mul_apply, generator_action_eq_cancel_or_cons, ih hl']
    match l, hl with
    | [], _ => rfl
    | b :: l, hl =>
      have hab : a ≠ b := (List.isChain_cons.1 hl).1 b (by simp)
      simp [cancel_or_cons, Ne.symm hab]

private theorem chain_nil_exponent_eq (g : DirectionalValuationData d) : exists_eventual_affine_exponent (valuation_list_action g ⟨[], List.isChain_nil⟩).1 = g := by
  have hg : g ∈ Subgroup.closure (Set.range
      (PresentedGroup.of (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i))) := by
    rw [PresentedGroup.closure_range_of]
    trivial
  induction hg using Subgroup.closure_induction_left with
  | one => simp [exists_eventual_affine_exponent]
  | mul_left x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    rw [map_mul, Equiv.Perm.mul_apply]
    erw [generator_action_eq_cancel_or_cons i, word_product_cancel_or_cons, ih]
    rfl
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    erw [generator_inv i, map_mul, Equiv.Perm.mul_apply, generator_action_eq_cancel_or_cons i, word_product_cancel_or_cons, ih]

theorem bounded_integral_polynomial_data : BoundedIntegralPolynomialData := by
  intro d g
  refine ⟨(valuation_list_action g ⟨[], List.isChain_nil⟩).1, ⟨(valuation_list_action g _).2, chain_nil_exponent_eq g⟩, ?_⟩
  rintro l ⟨hl, rfl⟩
  exact (short_reduced_word_action hl).symm

end w_arith.PolynomialLinearAlgebra_1.Order
