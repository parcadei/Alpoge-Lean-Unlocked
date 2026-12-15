module
public import P.NonnegativeBoundProfile_M19487
public import P.PrimeProfileFiberEstimate_M35694
public import P.SignOrderDataLeRestriction_M64848
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

theorem prime_measure_lift_bound (hW : com_125.pri_102) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : Non_100 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → marked_geometric_fiber)
    (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) {Z₁ : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (h_arg_13283 : siegel_uniformization_1 fun ω => (Z ω, Z₁ ω))
    {B : Set ℝ} (hB : profile_set_condition L B) {transform_compatible : SignOrderData r}
    (h_loc_6215 : sign_order_condition_1 n transform_compatible) (h_le_4603 : ∀ i j μ, μ ∈ real_parameter_region L.a → sign_order_data_of_two_families r L.a L.b L.c i j μ ≤ transform_compatible i j μ)
    (h_loc_10337 : ∀ i j μ, μ ∉ real_parameter_region L.a → transform_compatible i j μ = transform_compatible 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (h_le_995 : ∀ j μ, μ ∉ real_parameter_region L.a → j < L.Gen_100 → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ transform_compatible 0 j μ) (s : marked_geometric_fiber) :
    dist (marked_projective_value S L r N ℓ (fun _ => 0) Z s ⊞₂ optional_residue_weight S n transform_compatible Z₁ s)
        (marked_projective_value S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s ⊞₂ optional_residue_weight S n transform_compatible Z₁ s) ≤ 2 * √(prime_measure_bound_2 p r n) := by
  obtain ⟨u, h₁, h₂⟩ := prime_profile_fiber_estimate (S := S) hW hn hp hrp L hN ℓ hℓ h_arg_13283 hB s
  have e := joint_uniform_fiber_estimate (S := S) (N := N) hW hn hp hrp L h_arg_13283 hB h_loc_6215 h_le_4603 h_loc_10337 hc₀ h_le_995 s u
  have k₁ : dist (marked_projective_value S L r N ℓ (fun _ => 0) Z s)
      (fiber_measure_vector S L B Z s u ⊞₂ real_place_factor p N (fun _ => (0 : W.M.F)) (s.exists_multiple_of_eigenvalue_mem p)) ≤ √(prime_measure_bound_2 p r n) :=
    (le_abs_self _).trans (Real.abs_le_sqrt h₁)
  have k₂ : dist (marked_projective_value S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s)
      (fiber_measure_vector S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ real_place_factor p N (fun _ => (0 : W.M.F)) (s.exists_multiple_of_eigenvalue_mem p)) ≤ √(prime_measure_bound_2 p r n) :=
    (le_abs_self _).trans (Real.abs_le_sqrt h₂)
  have box_mono : ∀ x x' y : W.M.F, dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := fun x x' y => by
    simpa using dist_translate_scaled_sum x y x' y
  calc _ ≤ dist (marked_projective_value S L r N ℓ (fun _ => 0) Z s ⊞₂ optional_residue_weight S n transform_compatible Z₁ s)
          ((fiber_measure_vector S L B Z s u ⊞₂ real_place_factor p N (fun _ => (0 : W.M.F)) (s.exists_multiple_of_eigenvalue_mem p)) ⊞₂ optional_residue_weight S n transform_compatible Z₁ s) +
        dist ((fiber_measure_vector S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ real_place_factor p N (fun _ => (0 : W.M.F)) (s.exists_multiple_of_eigenvalue_mem p)) ⊞₂
            optional_residue_weight S n transform_compatible Z₁ s)
          (marked_projective_value S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s ⊞₂ optional_residue_weight S n transform_compatible Z₁ s) := by
        rw [← e]; exact dist_triangle _ _ _
    _ ≤ √(prime_measure_bound_2 p r n) + √(prime_measure_bound_2 p r n) := by
        gcongr
        · exact (box_mono _ _ _).trans k₁
        · exact (box_mono _ _ _).trans (by rw [dist_comm]; exact k₂)
    _ = 2 * √(prime_measure_bound_2 p r n) := by ring

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure
