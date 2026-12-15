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
    dot_product_pos_of_intertwining vr n j ≤ card G * (card C * m) :=
  sum_le_card_nsmul _ _ _ fun g _ => (sum_le_card_nsmul _ _ m fun c _ => h g c).trans
    (Nat.mul_le_mul_right m (card_le_univ _))

def exists_polynomial_gl_curve_of_nilpotent (h D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : determinant_product_equations :=
  Finsupp.single 0 (h : ℤ) + ∑ g, ∑ c, Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)

lemma sum_range_eq_dot_difference (h : ℕ) (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) :
    ∑ k ∈ range (j + 1), exists_polynomial_gl_curve_of_nilpotent h D vr n k = h + dot_product_pos_of_intertwining vr n j - dot_product_pos_of_intertwining vr (fun (_ : G) _ => D) j := by
  have one : ∀ (i : ℕ) (a : ℤ), ∑ k ∈ range (j + 1), Finsupp.single i a k = if i ≤ j then a else 0 :=
    fun i a => by simp [Finsupp.single_apply]
  simp only [exists_polynomial_gl_curve_of_nilpotent, Finsupp.add_apply, sum_add_distrib, Finsupp.finsetSum_apply]
  rw [one, ite_eq_left (Nat.zero_le _), sum_comm, add_sub_assoc]
  congr 1
  simp only [dot_product_pos_of_intertwining, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm, sum_filter]
  exact sum_congr rfl fun c _ => by rw [one]; rfl

lemma last_dot_product_difference (h : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) :
    norm_sum_le_homogeneous_card (exists_polynomial_gl_curve_of_nilpotent h D vr n) = h + dot_product_pos_of_intertwining vr n (.last r) - dot_product_pos_of_intertwining vr (fun (_ : G) _ => D) (.last r) := by
  rw [← sum_range_eq_dot_difference, norm_sum_le_homogeneous_card]
  refine Finsupp.sum_of_support_subset _ (fun k hk => ?_) _ fun _ _ => rfl
  by_contra hk'
  have matrix_comparison_of_local_data : r + 1 ≤ k := by simpa using hk'
  have : ∀ c, (vr c : ℕ) ≠ k := fun c => ((vr c).2.trans_le matrix_comparison_of_local_data).ne
  have h0 : 0 ≠ k := by omega
  simp [exists_polynomial_gl_curve_of_nilpotent, this, h0] at hk

lemma approximation_bound_iff (vr : C → Fin r) (n : G → C → ℕ) : determinant_equation_bound H r (exists_polynomial_gl_curve_of_nilpotent (H 0) D vr n) ↔ NumberFieldApproximationData H D vr n := by
  refine ⟨fun h j => ?_, fun h j hj => ?_⟩
  · have := h j j.2
    rw [sum_range_eq_dot_difference] at this; omega
  · have := h ⟨j, hj⟩
    have e := sum_range_eq_dot_difference (D := D) (H 0) vr n ⟨j, hj⟩
    simp only at this e
    rw [e]; omega

lemma prod_single_eq_single_sum {X : Type} (S : Finset X) (e : X → determinant_product_equations) (z : X → ℤ) :
    ∏ x ∈ S, (AddMonoidAlgebra.single (e x) (z x) : DifferentialHeightData) = AddMonoidAlgebra.single (∑ x ∈ S, e x) (∏ x ∈ S, z x) := by
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [prod_insert ha, sum_insert ha, prod_insert ha, ih, AddMonoidAlgebra.single_mul_single]

lemma monoid_algebra_product_expansion (hH : H r = H 0) (vr : C → Fin (r + 1)) (n : G → C → ℕ) (z : G → C → ℤ) :
    2 ^ H 0 * local_derivation_defect_le H (r + 1) (tripotent_period_estimate (Finsupp.single 0 (H 0)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c)) =
      (((∏ g, ∏ c, z g c) * weighted_norm_mul_le H D vr n : ℤ) : ℚ) := by
  simp only [prod_single_eq_single_sum, tripotent_period_estimate, AddMonoidAlgebra.single_mul_single, one_mul]
  rw [local_derivation_defect_le, weighted_single_value]
  change _ * (if determinant_equation_bound H (r + 1) (exists_polynomial_gl_curve_of_nilpotent (H 0) D vr n) then _ * (2 : ℚ) ^ (-norm_sum_le_homogeneous_card (exists_polynomial_gl_curve_of_nilpotent (H 0) D vr n)) else 0) = _
  rw [approximation_bound_iff, weighted_norm_mul_le, last_dot_product_difference]
  split_ifs with hw
  · have := (hw (.last r)).2
    rw [Fin.val_last, hH] at this
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_add_le_add_left this)
    rw [hq, Nat.add_sub_cancel_left, mul_left_comm, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    push_cast
    rw [← zpow_natCast]
    congr 2; ring
  · simp

end
end Ari_102.PolynomialEliminationData.prime_transform_condition
