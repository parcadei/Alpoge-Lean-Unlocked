module
public import P.ExistsSectionDerivativeMatrix_M93135
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

namespace w_arith.scalar_extension_condition_1.EffectiveForm_1

open Polynomial w_arith.V.EffectiveForm_1

private theorem eq_sum_coeff_mul_pow {R : Type} [CommRing R] {g : ℕ} {h : R[X]} (hh : h.natDegree ≤ g) :
    h = ∑ k : Fin (g + 1), C (h.coeff k) * X ^ (k : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => C (h.coeff i) * X ^ i)]
  simp_rw [C_mul_X_pow_eq_monomial]
  exact as_sum_range' h _ (Nat.lt_succ_of_le hh)

private theorem le_lift_of_le_iterate {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) :
    g + g * (g + 1) + (g + 1) ≤ G' g := by
  have local_valuation_transfer_of_variable_family : id ≤ G := fun b => (Nat.le_add_right b 2).trans
    ((Nat.le_self_pow (by omega) _).trans (hlift.1.2 b))
  calc g + g * (g + 1) + (g + 1) ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hlift.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hlift.2 g

theorem finite_polynomial_condition_9 : polynomial_reindexing_condition := by
  intro ten_101 G G' hlift τ g ν h hν hh hpos
  choose q r hqr hr _ noe_100 _ using fun k : Fin (g + 1) =>
    ten_101 τ g g k ν hν hpos (Nat.lt_succ_iff.mp k.2)
  have exists_weighted_homogeneous_monic_relation : (∑ k : Fin (g + 1), C (h.coeff k) * r k).natDegree < ν.natDegree := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := ν.natDegree - 1) fun k _ => ?_)
      (by omega)
    exact (natDegree_C_mul_le _ _).trans (by have := hr k; omega)
  refine ⟨∑ k : Fin (g + 1), C (h.coeff k) * q k, ∑ k : Fin (g + 1), C (h.coeff k) * r k, ?_, exists_weighted_homogeneous_monic_relation,
    (exists_weighted_homogeneous_monic_relation.trans_le (hν.1.trans ((Nat.le_add_right g _).trans
      ((Nat.le_add_right _ _).trans (le_lift_of_le_iterate hlift g))))).le, fun m => ?_⟩
  · conv_lhs => rw [eq_sum_coeff_mul_pow hh.1]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by linear_combination C (h.coeff k) * hqr k
  · simp only [finsetSum_coeff, coeff_C_mul]
    have h_loc_5629 (k : Fin (g + 1)) : Bounded_1 (g + g * (g + 1)) (h.coeff k * (r k).coeff m) := by
      obtain ⟨-, -, -, -, -, -, hmul, -⟩ := bombieri_lang_height_conjecture_holds_1 τ τ g _ (h.coeff k) ((r k).coeff m)
      exact hmul (hh.2 k) (noe_100 k m).2
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ :=
      bombieri_lang_height_conjecture_holds_1 τ (Fin (g + 1)) (g + g * (g + 1)) 0 0 0
    obtain ⟨hmono, -⟩ := bombieri_lang_height_conjecture_holds_1 τ τ _ (G' g) (∑ k : Fin (g + 1), h.coeff k * (r k).coeff m) 0
    exact hmono (le_lift_of_le_iterate hlift g) (by simpa using (hsum Finset.univ _ fun k _ => h_loc_5629 k).1)

end w_arith.scalar_extension_condition_1.EffectiveForm_1
