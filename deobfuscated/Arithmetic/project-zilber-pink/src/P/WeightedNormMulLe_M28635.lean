module
public import P.ProjectiveGeneratorsTrdegBound_M88508

@[expose] public section

namespace Ari_102.PolynomialEliminationData.prime_transform_condition
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
noncomputable section
variable {G C : Type} [Fintype G] [Fintype C] {r D : ℕ} {H : ℕ → ℕ}

def dot_product_pos_of_intertwining (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) : ℕ := ∑ g, ∑ c with vr c ≤ j, n g c

def NumberFieldApproximationData (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : Prop := ∀ j,
  dot_product_pos_of_intertwining vr (fun (_ : G) _ => D) j < H 0 + dot_product_pos_of_intertwining vr n j ∧ H 0 + dot_product_pos_of_intertwining vr n j ≤ H j + dot_product_pos_of_intertwining vr (fun (_ : G) _ => D) j

def weighted_norm_mul_le (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) : ℤ :=
  if NumberFieldApproximationData H D vr n then 2 ^ (dot_product_pos_of_intertwining vr (fun (_ : G) _ => D) (.last r) - dot_product_pos_of_intertwining vr n (.last r)) else 0

lemma dot_product_le_card_mul (vr : C → Fin r) {n : G → C → ℕ} {m : ℕ} (h : ∀ g c, n g c ≤ m) (j : Fin r) :
    dot_product_pos_of_intertwining vr n j ≤ card G * (card C * m) := by
  unfold dot_product_pos_of_intertwining
  refine (sum_le_card_nsmul _ _ (card C * m) fun g _ => ?_).trans (by simp [card_univ])
  refine (sum_le_card_nsmul _ _ m fun c _ => h g c).trans ?_
  exact Nat.mul_le_mul_right m (card_filter_le _ _)

def exists_polynomial_gl_curve_of_nilpotent (h D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : determinant_product_equations :=
  Finsupp.single 0 (h : ℤ) + ∑ g, ∑ c, Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)

lemma sum_range_eq_dot_difference (h : ℕ) (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) :
    ∑ k ∈ range (j + 1), exists_polynomial_gl_curve_of_nilpotent h D vr n k = h + dot_product_pos_of_intertwining vr n j - dot_product_pos_of_intertwining vr (fun (_ : G) _ => D) j := by
  simp only [exists_polynomial_gl_curve_of_nilpotent, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, sum_add_distrib,
    sum_ite_eq, mem_range, Nat.succ_pos, ite_true]
  rw [sum_comm, sum_congr rfl fun g _ => sum_comm]
  simp only [sum_ite_eq, mem_range, Nat.lt_succ_iff, Fin.val_fin_le, ← sum_filter, dot_product_pos_of_intertwining, Nat.cast_sum,
    sum_sub_distrib]
  ring

lemma last_dot_product_difference (h : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) :
    norm_sum_le_homogeneous_card (exists_polynomial_gl_curve_of_nilpotent h D vr n) = h + dot_product_pos_of_intertwining vr n (.last r) - dot_product_pos_of_intertwining vr (fun (_ : G) _ => D) (.last r) := by
  have hs : (exists_polynomial_gl_curve_of_nilpotent h D vr n).support ⊆ range (r + 1) := fun k hk => by
    rw [mem_range]; by_contra hk'
    refine Finsupp.mem_support_iff.1 hk ?_
    simp only [exists_polynomial_gl_curve_of_nilpotent, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [sum_eq_zero fun g _ => sum_eq_zero fun c _ => by simp only [ite_eq_right_iff]; intro; have := (vr c).isLt; omega]
    simp; omega
  rw [norm_sum_le_homogeneous_card, Finsupp.sum_of_support_subset _ hs _ fun _ _ => rfl]
  simpa using sum_range_eq_dot_difference (D := D) h vr n (.last r)

lemma approximation_bound_iff (vr : C → Fin r) (n : G → C → ℕ) : determinant_equation_bound H r (exists_polynomial_gl_curve_of_nilpotent (H 0) D vr n) ↔ NumberFieldApproximationData H D vr n := by
  refine ⟨fun hw j => ?_, fun hw j hj => ?_⟩
  · have := hw j j.isLt; rw [sum_range_eq_dot_difference] at this; omega
  · have := hw ⟨j, hj⟩; rw [sum_range_eq_dot_difference (j := ⟨j, hj⟩)]; simp only at this ⊢; omega

lemma monoid_algebra_product_expansion (hH : H r = H 0) (vr : C → Fin (r + 1)) (n : G → C → ℕ) (z : G → C → ℤ) :
    2 ^ H 0 * local_derivation_defect_le H (r + 1) (tripotent_period_estimate (Finsupp.single 0 (H 0)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c)) =
      (((∏ g, ∏ c, z g c) * weighted_norm_mul_le H D vr n : ℤ) : ℚ) := by
  have height_bound_prod : tripotent_period_estimate (Finsupp.single 0 (H 0 : ℤ)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c) =
      AddMonoidAlgebra.single (exists_polynomial_gl_curve_of_nilpotent (H 0) D vr n) (∏ g, ∏ c, z g c) := by
    simp only [AddMonoidAlgebra.prod_single, tripotent_period_estimate, AddMonoidAlgebra.single_mul_single, one_mul, exists_polynomial_gl_curve_of_nilpotent]
  rw [height_bound_prod, local_derivation_defect_le, weighted_single_value, last_dot_product_difference, weighted_norm_mul_le]
  by_cases hw : NumberFieldApproximationData H D vr n
  · have hle : dot_product_pos_of_intertwining vr n (.last r) ≤ dot_product_pos_of_intertwining vr (fun (_ : G) _ => D) (.last r) := by
      have := (hw (.last r)).2; simp only [Fin.val_last, hH] at this; omega
    simp only [(approximation_bound_iff vr n).2 hw, hw, ite_true]
    push_cast
    rw [mul_left_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 2
    push_cast [hle]; ring
  · simp [mt (approximation_bound_iff vr n).1 hw, hw]

end
end Ari_102.PolynomialEliminationData.prime_transform_condition
