module
public import P.FieldExtensionGrowthCondition_M26613
public import P.UltrafilterBoxFamily_M11172
public import P.WittLiftSubtractionCompatibility_M59692

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

def bounded_exceptional_finset (g : ℕ) {E : Type} [Field E] (V : Finset E) : Prop :=
  V.card ≤ g ∧ ∀ t ∈ V, Exceptional_1 g fun _ : Unit => t

def TaylorValuationEstimates (g : ℕ) (Φ : Polynomial ℤ) : Prop := Φ.natDegree ≤ g ∧ ∀ i, (Φ.coeff i).natAbs ≤ g

def projective_valuation_matrix_condition (e : ℕ) {ι E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] (W : ι → Ω) (T : Finset ι) (w : ι → E) : Prop :=
  is_specialization_over E W w ∧ ¬ Exceptional_1 e fun t : T => w t

namespace SmoothHomogeneousPresentation
variable (S : SmoothHomogeneousPresentation)

def number_field_parameter_condition (g : ℕ) (θ : S.k) : Prop :=
  S.homogeneous_chart_data g θ ∧ (∀ b, S.ω.Λ b = ∅) ∧
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.FieldValuedPoint K₀) (h_loc_18639 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
      S.field_point_coordinate_condition_1 g Z h_loc_18639 ζ T₀ ∧ S.binary_witt_polynomials Z = Set.univ

structure PointSubgroupData (g : ℕ) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (P : S.G.FieldValuedPoint Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1))) where
  H : AddSubgroup (S.G.FieldValuedPoint S.E)
  Q : S.G.FieldValuedPoint Ω
  η : Fin (S.r + 1) → Ω
  p : ℕ
  lam : Fin p → Fin S.ω.g → S.E
  n : ℕ
  V : Finset S.E
  sized : S.field_point_coordinate_condition_1 g P o ξ T
  basis : IsTranscendenceBasis S.E fun t : T => ξ t
  is_unit_of_invertible_change : S.ω.projective_chart_condition_1 o η ∧ Q.BaseChangeCompatibility η ∧ ∀ l, Alg_102 g (fun t : T => ξ t) (η l)
  polynomial_component_1 : S.binary_witt_polynomials (P - Q) = H
  alg_of_size_sub : ∃ o' b T', S.field_point_coordinate_condition_1 g (P - Q) o' b T'
  le : H ≤ S.point_subgroup P
  exists_pow_eq_point : add_subgroup_condition H
  index : 0 < n ∧ n ≤ g ∧ ∀ s ∈ S.point_subgroup P, n • s ∈ H
  constants : bounded_exceptional_finset g V ∧ p ≤ g ∧ ∀ i a, lam i a ∈ V
  frame : ∀ v : Fin S.ω.g → S.E,
    (∀ i, ∑ a, lam i a * v a = 0) ↔ ∃ D, S.point_derivation_coordinate D P = fun a => algebraMap S.E Ω (v a)
  scalar_mul_matrix_eq_zero : ∀ D : Derivation S.E Ω Ω, (∀ i, ∑ a, lam i a • S.point_derivation_coordinate D P a = 0) → ∀ l, D (η l) = 0
  polynomial_condition_of_descent : ∀ τ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V, τ t = t) →
    ∀ x, (x ∈ S.binary_witt_polynomials P ↔ S.arithmeticAction_1 τ x ∈ S.binary_witt_polynomials P) ∧ (x ∈ H ↔ S.arithmeticAction_1 τ x ∈ H)

end SmoothHomogeneousPresentation
end Corollaries_1.LogCotangent_1
