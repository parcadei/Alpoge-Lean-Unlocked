module
public import P.NonnegativeBoundProfile_M19487
public import P.UniformizationRowSum_M79874
public import P.UniformizationRowSum_M01645

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.GaloisPrimeMeasure

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

section Equivs

variable {R : Type*} [AddCommGroup R] {σ : Type*} [DecidableEq σ]

def sum_function_equiv (s : Finset σ) : (σ → R) × (σ → R) ≃ (σ ⊕ σ → R) where
  toFun q := Sum.elim (fun α => q.1 α + if α ∈ s then q.2 α else 0) q.2
  invFun f := (fun α => f (Sum.inl α) - if α ∈ s then f (Sum.inr α) else 0, fun α => f (Sum.inr α))
  left_inv q := by
    ext α <;> simp
  right_inv f := by
    ext (α | α) <;> simp

end Equivs

def residue_shift_equiv_1 {R : Type*} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) where
  toFun x := exists_unique_power_series_lift s x
  invFun x := exists_unique_power_series_lift (-s) x
  left_inv x := by
    simp only [exists_unique_power_series_lift, Matrix.mulVec_mulVec, matrix_family_mul, neg_add_cancel, matrix_factor_zero, Matrix.one_mulVec]
  right_inv x := by
    simp only [exists_unique_power_series_lift, Matrix.mulVec_mulVec, matrix_family_mul, add_neg_cancel, matrix_factor_zero, Matrix.one_mulVec]

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

section residue_polynomial_condition

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem joint_uniformization_projection {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, com_125.nonnegative_function_family_bound n (A α))
    (hB : ∀ α, com_125.nonnegative_function_family_bound n (B α)) (hle : ∀ α j, ∀ μ ∈ ima_100 p, A α j μ ≤ B α j μ)
    {X Y : characteristic_locus → σ → ZMod (p ^ n)} (hXY : siegel_uniformization_1 fun ω => (X ω, Y ω)) :
    com_125.Cone.homogeneous_mem_span_of_degree_gt S n A X ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n B Y =
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n A (fun ω => X ω + Y ω) ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n B Y := by
  have hC : ∀ α, com_125.nonnegative_function_family_bound n (Sum.elim A B α) := fun α => by
    cases α with
    | inl α => exact hA α
    | inr α => exact hB α
  have hU : ∀ s : Finset σ, siegel_uniformization_1 fun ω => sum_function_equiv s (X ω, Y ω) := fun s =>
    hXY.comp (uniform_fibers_of_equiv (sum_function_equiv s))
  have key : ∀ s : Finset σ,
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n (Sum.elim A B) (fun ω => sum_function_equiv s (X ω, Y ω)) =
        com_125.Cone.homogeneous_mem_span_of_degree_gt S n (Sum.elim A B) (fun ω => sum_function_equiv ∅ (X ω, Y ω)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s is_unit_of_invertible_change ih =>
      rw [← ih]
      have h_loc_20222 := com_125.Cone.witness_update_of_weight_le S hC (α := Sum.inl a) (γ := Sum.inr a) Sum.inl_ne_inr 0
        (fun j μ hμ => by simpa using hle a j μ hμ) 1 1 (hU s)
      rw [← h_loc_20222]
      congr 1
      funext ω
      ext (b | b)
      · by_cases hb : b = a
        · subst hb
          simp [sum_function_equiv, is_unit_of_invertible_change]
        · simp [sum_function_equiv, Function.update_apply, hb]
      · simp [sum_function_equiv, Function.update_apply]
  have e0 := com_125.Cone.sum_type_family_decomposition S hC (hU ∅)
  have e1 := com_125.Cone.sum_type_family_decomposition S hC (hU Finset.univ)
  have pair_eq_code_of_equality : (fun ω α => sum_function_equiv (∅ : Finset σ) (X ω, Y ω) (Sum.inl α)) = X := by
    funext ω α
    simp [sum_function_equiv]
  have f1 : (fun ω α => sum_function_equiv (Finset.univ : Finset σ) (X ω, Y ω) (Sum.inl α)) =
      fun ω => X ω + Y ω := by
    funext ω α
    simp [sum_function_equiv]
  rw [pair_eq_code_of_equality] at e0
  rw [f1] at e1
  rw [key] at e1
  exact e0.symm.trans e1

end residue_polynomial_condition

theorem optional_residue_weight_comparison {t m : SignOrderData r} (ht : sign_order_condition_1 n t) (hm : sign_order_condition_1 n m)
    (hle : ∀ i j, ∀ μ ∈ ima_100 p, t i j μ ≤ m i j μ) {Z₁ : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}
    (h_arg_13283 : siegel_uniformization_1 fun ω => (Z ω, Z₁ ω)) (u : marked_geometric_fiber) :
    optional_residue_weight S n t Z u ⊞₂ optional_residue_weight S n m Z₁ u = optional_residue_weight S n t (fun ω => Z ω + Z₁ ω) u ⊞₂ optional_residue_weight S n m Z₁ u := by
  cases u with
  | none =>
    simp only [optional_residue_weight, signed_theta_value]
    exact joint_uniformization_projection S (A := t ∘ Fin.rev) (B := m ∘ Fin.rev) (fun i => ht (Fin.rev i))
      (fun i => hm (Fin.rev i)) (fun i j μ hμ => hle (Fin.rev i) j μ hμ) h_arg_13283
  | some v =>
    have hT : siegel_uniformization_1 fun ω => (exists_unique_power_series_lift (v : ZMod (p ^ n)) (Z ω), exists_unique_power_series_lift (v : ZMod (p ^ n)) (Z₁ ω)) :=
      h_arg_13283.comp (uniform_fibers_of_equiv ((residue_shift_equiv_1 r (v : ZMod (p ^ n))).prodCongr (residue_shift_equiv_1 r (v : ZMod (p ^ n)))))
    have log_height_add_le_of_finrank_le : (fun ω => exists_unique_power_series_lift (v : ZMod (p ^ n)) (Z ω + Z₁ ω)) =
        fun ω => exists_unique_power_series_lift (v : ZMod (p ^ n)) (Z ω) + exists_unique_power_series_lift (v : ZMod (p ^ n)) (Z₁ ω) :=
      funext fun ω => Matrix.mulVec_add _ _ _
    simp only [optional_residue_weight, theta_signed_value]
    rw [log_height_add_le_of_finrank_le]
    exact joint_uniformization_projection S ht hm hle hT

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.GaloisPrimeMeasure
