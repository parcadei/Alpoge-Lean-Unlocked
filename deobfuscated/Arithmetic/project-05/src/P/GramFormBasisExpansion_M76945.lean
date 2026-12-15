module
public import P.DerivationEqSumBasisCoordinates_M98144

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open Module MvPolynomial

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {h_arg_4678 : Type}
  {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousMatrixFamily ρ} {Z : PointedFieldExtension k r}

namespace PointedFieldExtension

private theorem smooth_presentation_descent {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.gram_form_eq_quadratic_of_sum ω (I₀ i) (δ p) = if i = p then 1 else 0) (X : Derivation ℚ Z.K Z.K)
    (y : Z.K) : X y = ∑ p, Z.gram_form_eq_quadratic_of_sum ω (I₀ p) X * δ p y := by
  simpa using congrArg (fun D : Derivation ℚ Z.K Z.K => D y) (derivation_eq_sum_basis_coordinates δ hδ X)

private theorem gram_form_basis_expansion {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.gram_form_eq_quadratic_of_sum ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (X : Derivation ℚ Z.K Z.K) :
    Z.gram_form_eq_quadratic_of_sum ω a X = ∑ p, Z.gram_form_eq_quadratic_of_sum ω (I₀ p) X * Z.gram_form_eq_quadratic_of_sum ω a (δ p) := by
  have h := congrArg (Z.differential_component ω a) (derivation_eq_sum_basis_coordinates δ hδ X)
  rw [map_sum] at h
  simpa only [map_smul, smul_eq_mul, derivation_form_eq_gram_form] using h

theorem homogeneous_polynomial_derivation_condition {deg : h_arg_4678 → ℕ} (h_le_1549 : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hω : ω.Closed_1) (h_loc_1613 : ∀ i, aeval Z.ξ (ρ i) = 0) {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.gram_form_eq_quadratic_of_sum ω (I₀ i) (δ p) = if i = p then 1 else 0) {m : ℕ}
    (e : Fin m → Fin Z.n → Z.K) (σ : Fin m → Fin Z.n)
    (hlo_136 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.gram_form_eq_quadratic_of_sum ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s)
    (h_loc_5765 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.gram_form_eq_quadratic_of_sum ω a (δ q)) = 0) →
      ∀ s p, ∑ l, u l * δ l (e s p) = 0)
    (P : Fin m → Fin ω.g) (V : Fin m → Derivation ℚ Z.K Z.K)
    (hV : ∀ j a q, V j (Z.gram_form_eq_quadratic_of_sum ω a (δ q)) = 0)
    (h_loc_4065 : ∀ i j, Z.gram_form_eq_quadratic_of_sum ω (P i) (V j) = if i = j then 1 else 0) :
    (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.gram_form_eq_quadratic_of_sum ω a (V j)) = 0 := by
  have hu : ∀ j a q, ∑ p, Z.gram_form_eq_quadratic_of_sum ω (I₀ p) (V j) * δ p (Z.gram_form_eq_quadratic_of_sum ω a (δ q)) = 0 := fun j a q => by
    rw [← smooth_presentation_descent δ hδ, hV]
  obtain ⟨γ, hγ⟩ : ∃ γ : Matrix (Fin m) (Fin m) Z.K, ∀ s j, γ s j = Z.gram_form_eq_quadratic_of_sum ω (I₀ (σ s)) (V j) :=
    ⟨Matrix.of fun s j => Z.gram_form_eq_quadratic_of_sum ω (I₀ (σ s)) (V j), fun _ _ => rfl⟩
  obtain ⟨H, hH⟩ :
      ∃ H : Matrix (Fin m) (Fin m) Z.K, ∀ i s, H i s = ∑ p, e s p * Z.gram_form_eq_quadratic_of_sum ω (P i) (δ p) :=
    ⟨Matrix.of fun i s => ∑ p, e s p * Z.gram_form_eq_quadratic_of_sum ω (P i) (δ p), fun _ _ => rfl⟩
  have h_loc_2409 : ∀ j p, Z.gram_form_eq_quadratic_of_sum ω (I₀ p) (V j) = ∑ s, γ s j * e s p := fun j p => by
    have h := congrFun (hlo_136 _ (hu j)) p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simpa only [hγ] using h
  have h_loc_12326 : H * γ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← h_loc_4065 i j, gram_form_basis_expansion δ hδ (P i) (V j)]
    simp only [hH, h_loc_2409, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h_diff_65 : ∀ c s p, V c (e s p) = 0 := fun c s p => by
    rw [smooth_presentation_descent δ hδ]
    exact h_loc_5765 _ (hu c) s p
  have h_le_6023 : ∀ c i s, V c (H i s) = 0 := fun c i s => by
    simp [hH, Derivation.leibniz, h_diff_65, hV]
  have h_loc_10450 : ∀ c s j, V c (γ s j) = 0 :=
    fun c s j => derivation_left_inverse_eq_zero (V c) (mul_eq_one_comm.mp h_loc_12326) (h_le_6023 c) s j
  have h_loc_15747 : ∀ i j a, V i (Z.gram_form_eq_quadratic_of_sum ω a (V j)) = 0 := fun i j a => by
    rw [gram_form_basis_expansion δ hδ a (V j)]
    simp [h_loc_2409, Finset.sum_mul, Derivation.leibniz, h_loc_10450, h_diff_65, hV]
  refine ⟨fun i j => ?_, h_loc_15747⟩
  rw [derivation_eq_sum_basis_coordinates δ hδ ⁅V i, V j⁆]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← (number_field_extension_condition_holds_14 k r h_arg_4678 ρ deg h_le_1549 ω Z h_loc_1613).2.2 hω (I₀ p) (V i) (V j), h_loc_15747, h_loc_15747,
    sub_zero, zero_smul]

end PointedFieldExtension

end Corollaries_1.GeneratedCotangent_1
