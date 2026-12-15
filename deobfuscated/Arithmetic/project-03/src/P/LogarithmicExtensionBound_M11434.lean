module
public import P.AugmentedCoordinateVector_M43861

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

def logarithmic_growth_condition_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (a x : Fin (n + 1) → K), (∀ i, a i ≠ 0) →
    0 ≤ affineHeight_1 a ∧ affineHeight_1 x ≤ affineHeight_1 (fun i => a i * x i) + n * affineHeight_1 a

def height_bound_from_ternary_function (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ := A n d t + n

theorem logarithmic_extension_bound {A : ℕ → ℕ → ℕ → ℕ} (hN : uniform_independence_bound A) (hC : logarithmic_growth_condition_3) (hB : form_and_integer_vector_height_bounds) :
    abc_bound_condition_3 (height_bound_from_ternary_function A) := by
  intro n d t hn K _ _ hd a x ha hsum h_loc_21909
  obtain ⟨ha0, hx⟩ := hC K n a x ha
  have key := hN n d t hn K hd (fun i => a i * x i) hsum h_loc_21909
  obtain ⟨_, hAD⟩ := hB.1 K 0 (fun _ => 0)
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [field_tuple_height] at hAD; linarith
  have hcast : (height_bound_from_ternary_function A n d t : ℝ) = (A n d t : ℝ) + n := by simp only [height_bound_from_ternary_function]; push_cast; ring
  rw [hcast]
  have h_ne_zero_861 : (0 : ℝ) ≤ A n d t := Nat.cast_nonneg _
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)|) ≤
      (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)| + affineHeight_1 a) := mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_861
  have h2 : (n : ℝ) * affineHeight_1 a ≤ (n : ℝ) * (1 + Real.log |(discr K : ℝ)| + affineHeight_1 a) :=
    mul_le_mul_of_nonneg_left (by linarith) form_nonneg_of_mem
  have e1 : ((A n d t : ℝ) + n) * (1 + Real.log |(discr K : ℝ)| + affineHeight_1 a) =
      (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)| + affineHeight_1 a) + (n : ℝ) * (1 + Real.log |(discr K : ℝ)| + affineHeight_1 a) := by
    ring
  rw [e1]
  linarith

theorem computable_bound_of_field_estimates (h : arithmetic_independence_condition) (hC : logarithmic_growth_condition_3) (hB : form_and_integer_vector_height_bounds) : exists_computable_abc_bound := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨fun p => A p + p.1, Primrec.nat_add.to_comp.comp hA Computable.fst,
    logarithmic_extension_bound hW hC hB⟩

end w_arith.Roth_1.Subspace_1
