module
public import P.DerivationConstraintOfEtale_M20424
public import P.TangentMinorCrossIdentity_M76276
public import P.DerivationZeroOnAdjoin_M05233

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open Module MvPolynomial

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {h_arg_4678 : Type}
  {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousMatrixFamily ρ) (Z : PointedFieldExtension k r)

namespace PointedFieldExtension

def differential_component (a : Fin ω.g) : Derivation ℚ Z.K Z.K →ₗ[Z.K] Z.K where
  toFun := Z.gram_form_eq_quadratic_of_sum ω a
  map_add' δ δ' := by
    simp only [gram_form_eq_quadratic_of_sum, Derivation.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c δ := by
    simp only [gram_form_eq_quadratic_of_sum, Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

@[simp]
theorem derivation_form_eq_gram_form (a : Fin ω.g) (δ : Derivation ℚ Z.K Z.K) :
    Z.differential_component ω a δ = Z.gram_form_eq_quadratic_of_sum ω a δ := rfl

variable {ω Z}

theorem derivation_eq_sum_basis_coordinates {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.gram_form_eq_quadratic_of_sum ω (I₀ i) (δ p) = if i = p then 1 else 0) (X : Derivation ℚ Z.K Z.K) :
    X = ∑ p, Z.gram_form_eq_quadratic_of_sum ω (I₀ p) X • δ p := by
  have h_loc_10914 : ∀ p, Z.gram_form_eq_quadratic_of_sum ω (I₀ p) X = δ.repr X p := by
    intro p
    conv_lhs => rw [← δ.sum_repr X]
    rw [← derivation_form_eq_gram_form, map_sum]
    simp only [map_smul, derivation_form_eq_gram_form, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [h_loc_10914]
  exact (δ.sum_repr X).symm

theorem closed_form_derivation_basis_identity {deg : h_arg_4678 → ℕ} (h_le_1549 : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hω : ω.Closed_1) (h_loc_1613 : ∀ i, aeval Z.ξ (ρ i) = 0) {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.gram_form_eq_quadratic_of_sum ω (I₀ i) (δ p) = if i = p then 1 else 0) (p q : Fin Z.n) :
    ⁅δ p, δ q⁆ = 0 := by
  have hsymm := (number_field_extension_condition_holds_14 k r h_arg_4678 ρ deg h_le_1549 ω Z h_loc_1613).2.2 hω
  rw [derivation_eq_sum_basis_coordinates δ hδ ⁅δ p, δ q⁆]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← hsymm]
  simp only [hδ]
  split_ifs <;> simp

theorem homogeneous_relation_derivation_condition {deg : h_arg_4678 → ℕ} (h_le_1549 : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hω : ω.Closed_1) (h_loc_1613 : ∀ i, aeval Z.ξ (ρ i) = 0) {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.gram_form_eq_quadratic_of_sum ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (p q : Fin Z.n) : δ p (Z.gram_form_eq_quadratic_of_sum ω a (δ q)) = δ q (Z.gram_form_eq_quadratic_of_sum ω a (δ p)) := by
  have h := (number_field_extension_condition_holds_14 k r h_arg_4678 ρ deg h_le_1549 ω Z h_loc_1613).2.2 hω a (δ p) (δ q)
  have h0 : Z.gram_form_eq_quadratic_of_sum ω a 0 = 0 := by simp [gram_form_eq_quadratic_of_sum]
  rw [closed_form_derivation_basis_identity h_le_1549 hω h_loc_1613 δ hδ p q, h0] at h
  exact sub_eq_zero.mp h

theorem tangent_minor_update {I₀ : Fin Z.n → Fin ω.g} (δ : Fin Z.n → Derivation ℚ Z.K Z.K)
    (log_height_rat_cast_le_1 : ∀ I, Z.tangent_minor_cross_identity ω I₀ I = (Matrix.of fun i p => Z.gram_form_eq_quadratic_of_sum ω (I i) (δ p)).det)
    (com_102 : ∀ a p, Z.gram_form_eq_quadratic_of_sum ω a (δ p) = Z.tangent_minor_cross_identity ω I₀ (Function.update I₀ p a))
    (X : Derivation ℚ Z.K Z.K) :
    (∀ I, X (Z.tangent_minor_cross_identity ω I₀ I) = 0) ↔ ∀ a p, X (Z.gram_form_eq_quadratic_of_sum ω a (δ p)) = 0 := by
  constructor
  · intro h a p
    rw [com_102]
    exact h _
  · intro h I
    rw [log_height_rat_cast_le_1]
    exact derivation_det_eq_zero X _ fun i j => by simpa using h (I i) j

theorem kills_field_iff_kills_minors (I₀ : Fin Z.n → Fin ω.g) (X : Derivation ℚ Z.K Z.K) :
    (∀ y ∈ IntermediateField.adjoin ℚ (Set.range (Z.tangent_minor_cross_identity ω I₀)), X y = 0) ↔
      ∀ I, X (Z.tangent_minor_cross_identity ω I₀ I) = 0 := by
  constructor
  · intro h I
    exact h _ (IntermediateField.subset_adjoin _ _ ⟨I, rfl⟩)
  · intro h y hy
    exact derivation_zero_on_adjoin_1 X (by rintro _ ⟨I, rfl⟩; exact h I) hy

end PointedFieldExtension

end Corollaries_1.GeneratedCotangent_1
