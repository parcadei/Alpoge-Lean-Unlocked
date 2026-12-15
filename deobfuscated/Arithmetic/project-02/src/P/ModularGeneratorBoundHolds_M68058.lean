import P.ModelLiftingPrinciples_M40020

namespace w_arith.PolynomialLinearAlgebra_1.Order

variable {d : ℕ}

private lemma gen_mul_self (i : Fin d) : gen i * gen i = 1 := by
  unfold gen
  change PresentedGroup.mk _ (FreeGroup.of i) * PresentedGroup.mk _ (FreeGroup.of i) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨i, rfl⟩

private lemma generator_inv (i : Fin d) : (gen i)⁻¹ = gen i :=
  inv_eq_of_mul_eq_one_left (gen_mul_self i)

private lemma list_product_append (u v : List (Fin d)) : exists_eventual_affine_exponent (u ++ v) = exists_eventual_affine_exponent u * exists_eventual_affine_exponent v := by
  simp [exists_eventual_affine_exponent, List.map_append, List.prod_append]

private lemma word_reverse_eq_inv (l : List (Fin d)) : exists_eventual_affine_exponent l.reverse = (exists_eventual_affine_exponent l)⁻¹ := by
  rw [exists_eventual_affine_exponent, exists_eventual_affine_exponent, List.prod_inv_reverse, List.map_map, List.map_reverse]
  simp [Function.comp_def, generator_inv]

private lemma pairing_swap (x y : Option (Fin d)) : con_101 y x = -con_101 x y := by
  rcases x with _ | a <;> rcases y with _ | b <;> simp [con_101, ← Int.sign_neg]

private lemma list_weight_cons (a : Fin d) (l : List (Fin d)) :
    mul_eq_map_inv_of_inv_eq (a :: l) = con_101 (some a) l.head? + mul_eq_map_inv_of_inv_eq l := by
  cases l with
  | nil => simp [mul_eq_map_inv_of_inv_eq, con_101]
  | cons b t => simp [mul_eq_map_inv_of_inv_eq]

private lemma weight_append_1 (u v : List (Fin d)) :
    mul_eq_map_inv_of_inv_eq (u ++ v) = mul_eq_map_inv_of_inv_eq u + con_101 u.getLast? v.head? + mul_eq_map_inv_of_inv_eq v := by
  induction u with
  | nil => simp [mul_eq_map_inv_of_inv_eq, con_101]
  | cons a t ih =>
    rw [List.cons_append, list_weight_cons, ih, list_weight_cons a t]
    cases t with
    | nil => simp [mul_eq_map_inv_of_inv_eq, con_101]
    | cons b s =>
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]
      ring

private lemma reverse_eq_neg (l : List (Fin d)) : mul_eq_map_inv_of_inv_eq l.reverse = -mul_eq_map_inv_of_inv_eq l := by
  induction l with
  | nil => simp [mul_eq_map_inv_of_inv_eq]
  | cons a t ih =>
    rw [List.reverse_cons, weight_append_1, ih, List.getLast?_reverse, list_weight_cons a t,
      List.head?_cons, pairing_swap (some a) t.head?, show mul_eq_map_inv_of_inv_eq [a] = 0 from rfl]
    ring

private lemma compatible_valuation_family_reverse {l : List (Fin d)} (h : CompatibleValuationFamily l) : CompatibleValuationFamily l.reverse :=
  List.isChain_reverse.2 (h.imp fun _ _ hab => hab.symm)

private lemma word_power_induction_eq (hN : BoundedIntegralPolynomialData) {l : List (Fin d)} (hl : CompatibleValuationFamily l) :
    set_pow_induction_1 (exists_eventual_affine_exponent l) = mul_eq_map_inv_of_inv_eq l := by
  have hs := Classical.epsilon_spec (p := fun l' => CompatibleValuationFamily l' ∧ exists_eventual_affine_exponent l' = exists_eventual_affine_exponent l) ⟨l, hl, rfl⟩
  obtain ⟨_, _, huniq⟩ := hN d (exists_eventual_affine_exponent l)
  unfold set_pow_induction_1
  rw [(huniq _ hs).trans (huniq l ⟨hl, rfl⟩).symm]

private lemma exists_power_series_solution_1 (l l' : List (Fin d)) :
    ∃ u v w, l = u ++ v ∧ l' = u ++ w ∧ ∀ a, v.head? = some a → w.head? ≠ some a := by
  induction l generalizing l' with
  | nil => exact ⟨[], [], l', by simp, by simp, by simp⟩
  | cons a t ih =>
    cases l' with
    | nil => exact ⟨[], a :: t, [], by simp, by simp, by simp⟩
    | cons b t' =>
      by_cases hab : a = b
      · obtain ⟨u, v, w, h1, h2, h3⟩ := ih t'
        exact ⟨a :: u, v, w, by simp [h1], by simp [h2, hab], h3⟩
      · exact ⟨[], a :: t, b :: t', by simp, by simp, by simp [Ne.symm hab]⟩

theorem modular_generator_bound_holds : modular_generator_bound_1 := by
  intro hN d
  refine ⟨fun l hl => word_power_induction_eq hN hl, weight_append_1, ?_, exists_power_series_solution_1, ?_⟩
  · intro g
    obtain ⟨l, ⟨hl, rfl⟩, -⟩ := hN d g
    rw [← word_reverse_eq_inv, word_power_induction_eq hN (compatible_valuation_family_reverse hl), word_power_induction_eq hN hl, reverse_eq_neg]
  · intro u v w huv huw hvw
    have wed_100 : CompatibleValuationFamily v := (List.isChain_append.1 huv).2.1
    have hw : CompatibleValuationFamily w := (List.isChain_append.1 huw).2.1
    have hvw' : CompatibleValuationFamily (v.reverse ++ w) := by
      refine List.isChain_append.2 ⟨compatible_valuation_family_reverse wed_100, hw, ?_⟩
      intro x hx y hy
      rw [List.getLast?_reverse] at hx
      rintro rfl
      exact hvw x hx hy
    have height_bound_prod : (exists_eventual_affine_exponent (u ++ v))⁻¹ * exists_eventual_affine_exponent (u ++ w) = exists_eventual_affine_exponent (v.reverse ++ w) := by
      rw [list_product_append, list_product_append, list_product_append, word_reverse_eq_inv]
      group
    unfold exists_involution_transversal
    rw [height_bound_prod, word_power_induction_eq hN huv, word_power_induction_eq hN huw, word_power_induction_eq hN hvw', weight_append_1, weight_append_1,
      weight_append_1, reverse_eq_neg, List.getLast?_reverse]
    ring

end w_arith.PolynomialLinearAlgebra_1.Order
