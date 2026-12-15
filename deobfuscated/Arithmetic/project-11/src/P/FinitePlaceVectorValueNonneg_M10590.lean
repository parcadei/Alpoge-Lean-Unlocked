import P.CompositeArithmeticBound_M93886
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem finite_place_vector_value_nonneg_1 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finite_place_vector_value v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

private theorem finite_place_le_vector_value {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (i : Fin n) :
    v (x i) ≤ finite_place_vector_value v x :=
  le_ciSup (Set.finite_range fun i => v (x i)).bddAbove i

private theorem place_dot_product_le {n : ℕ} (v : FinitePlace K) (y x : Fin n → K) :
    v (y ⬝ᵥ x) ≤ finite_place_vector_value v x * finite_place_vector_value v y := by
  unfold dotProduct
  refine Finset.sum_induction _ (fun z => v z ≤ finite_place_vector_value v x * finite_place_vector_value v y)
    (fun a b ha hb => (v.add_le a b).trans (max_le ha hb))
    (by simpa using mul_nonneg (finite_place_vector_value_nonneg_1 v x) (finite_place_vector_value_nonneg_1 v y)) fun i _ => ?_
  rw [map_mul, mul_comm]
  exact mul_le_mul (finite_place_le_vector_value v x i) (finite_place_le_vector_value v y i) (apply_nonneg v _) (finite_place_vector_value_nonneg_1 v x)

private theorem finite_place_log_pairing_formula {n : ℕ} (v : FinitePlace K) (y x : Fin n → K) :
    0 ≤ Real.log (finite_place_vector_value v x * finite_place_vector_value v y / v (y ⬝ᵥ x)) := by
  rcases (apply_nonneg v (y ⬝ᵥ x)).eq_or_lt with h | h
  · rw [← h, div_zero, Real.log_zero]
  · exact Real.log_nonneg ((one_le_div h).2 (place_dot_product_le v y x))

theorem finite_set_field_bound : number_field_finite_family_condition_3 := by
  intro K _ _ n q L x
  unfold linear_forms_height
  refine div_nonneg (finsum_nonneg fun v => le_min ?_ ?_) (Nat.cast_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  · exact Finset.sum_nonneg fun j _ => finite_place_log_pairing_formula v (L j) x

end ExplicitBounds_1.EffectiveSubspace_1
