import P.AnalyticCoordinateData_M41451

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix
open MvPolynomial Filter SiegelGeometry.F
open is_admissible_matrix (exi_111 exists_bounded_conjugate_fields coordinate_field_relation_1)

structure IndexedLocus : Type 1 where
  A : Type
  κ : Type
  [fin : Fintype κ]
  X : Set A
  θ : A → κ → ℂ
  𝒯 : Finset (Finset κ)
  is_subalgebra_orbit_image : Set A → Prop
  sp : A → Set A
  BoundedCoefficientFamily : Set A → ℕ → Prop
  ζ : ℂ
  Id : ℕ → A → Prop
  model : ProjectiveImageCriterion X θ 𝒯
  spec : Spec X θ is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ
  alg : IsAlgebraic ℚ ζ
  orbit : DistinctProjectiveOrbit X θ sp BoundedCoefficientFamily
  arith : ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K → Closed_1 X (complex_point_set θ K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V,
    complex_polynomial_ideal_degree_condition K d (θ p) → ¬ theta_locus_at X θ sp V p → BoundedCoefficientFamily (sp p) (c * d ^ k) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : A), (∀ a ∈ K, σ a = a) ∧ FilteredMatrixExpansion X θ σ p p' ∧ Id c p'
attribute [instance] IndexedLocus.fin
namespace IndexedLocus
variable (S S' : IndexedLocus)
abbrev mollify_support_and_fderiv (W : Set S.A) : ℕ := dim S.X (exists_valuation_comparison_family S.θ) W
def sd (p : S.A) : ℕ := S.mollify_support_and_fderiv (S.sp p)
def total_degree_aeval_le_sq (p : S.A) : ℕ := exi_111 Alg_100 (S.θ p)
def TwoPointTestFunction (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (p : ℕ → S.A) (q : S.A) : Prop :=
  q ∈ S.X ∧ ∀ f ∈ complex_point_set S.θ K, f q = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (p m) = 0
structure Bou_100 where
  R : S.A → S'.A → Prop
  lam : ℕ
  mem : ∀ p p', R p p' → p ∈ S.X ∧ p' ∈ S'.X ∧ coordinate_field_relation_1 Alg_100 (S.θ p) (S'.θ p') ∧ S.sd p ≤ S'.sd p' + lam ∧
    S'.sd p' + exi_111 (exists_bounded_conjugate_fields Alg_100 (S'.θ p')) (S.θ p) ≤ S.sd p
  cl : ∃ 𝓡 : Set (MvPolynomial (S.κ ⊕ S'.κ) ℂ), (∀ f ∈ 𝓡, is_admissible_matrix.Over Alg_100 f) ∧ ∀ p ∈ S.X, ∀ p' ∈ S'.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
    ((∀ f ∈ 𝓡, eval (Sum.elim (a • S.θ p) (b • S'.θ p')) f = 0) ↔ R p p')
def Core : Prop := ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → S.A) q, (∀ m, p m ∈ S.X) → S.TwoPointTestFunction Alg_100 𝒰 p q →
  ∀ᶠ m in (𝒰 : Filter ℕ), S.sd q + S.total_degree_aeval_le_sq (p m) ≤ S.sd (p m) + S.total_degree_aeval_le_sq q
end IndexedLocus
variable {ι : Type} (S : ι → IndexedLocus) (a : ι)
def tripotent_analytic_subfield_condition : Prop := ∀ V, Closed_1 (S a).X (complex_point_set (S a).θ Alg_100) V → matrix_domain_condition (S a).X (exists_valuation_comparison_family (S a).θ) V →
  ∃ (n : ℕ) (b : Fin n → ι) (R : ∀ i, (S a).Bou_100 (S (b i))), ∀ p ∈ V, 0 < (S a).total_degree_aeval_le_sq p → ∃ i p' W,
    matrix_domain_condition (S a).X (exists_valuation_comparison_family (S a).θ) W ∧ p ∈ W ∧ W ⊆ V ∧ (∀ w ∈ W, (R i).R w p') ∧ (S (b i)).total_degree_aeval_le_sq p' = 0 ∧ 0 < (S a).mollify_support_and_fderiv W ∧
      (S (b i)).sd p' + (R i).lam + (S a).total_degree_aeval_le_sq p ≤ (S a).sd p + (S a).mollify_support_and_fderiv W
def galois_equivariant_correspondence_growth : Prop := ∃ (J : Type) (b : J → ι) (R : ∀ j, (S a).Bou_100 (S (b j))) (G : ∀ j, (S a).A → (S (b j)).A → Prop)
  (n : J → ℕ) (N : ℕ), (∃ j, ∀ p ∈ (S a).X, ∃ p', G j p p') ∧ ∀ j, n j ≤ N ∧
    (∀ p p', G j p p' → (R j).R p p' ∧ (S (b j)).sd p' + (R j).lam ≤ (S a).sd p) ∧
    (∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ p p' p₁ p₁', G j p p' → FilteredMatrixExpansion (S a).X (S a).θ σ p p₁ →
      FilteredMatrixExpansion (S (b j)).X (S (b j)).θ σ p' p₁' → G j p₁ p₁') ∧
    ∀ c, ∃ F : Finset J, ∀ p p', G j p p' → (S (b j)).Id c p' → ∃ j' ∈ F, n j < n j' ∧ ∃ p'', G j' p p''
def matrix_regularity : Prop := ∀ (n : ℕ) (κ : Fin n → ℂ) (K : Subfield ℂ), AlgebraicIndependent ℚ κ → IsAlgClosed K → (∀ j, κ j ∈ K) →
  (∀ t ∈ K, IsAlgebraic (Subfield.closure (Set.range κ)) t) → ∃ (b : ι) (e : ℕ → (S a).A → (S b).A),
    (∀ p ∈ (S a).X, (∀ k, e k p ∈ (S b).X ∧ (S b).total_degree_aeval_le_sq (e k p) = exi_111 K ((S a).θ p) + n ∧ (S b).sd (e k p) ≤ (S a).sd p + n) ∧
      ∃ k, (S b).sd (e k p) = (S a).sd p + n) ∧
    ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → (S a).A), (∀ m, p m ∈ (S a).X) →
      ∃ q, (S a).TwoPointTestFunction K 𝒰 p q ∧ ∀ k, (S b).TwoPointTestFunction Alg_100 𝒰 (fun m => e k (p m)) (e k q)
def bounded_hypersurface_condition_2 : Prop := ∀ (ι : Type) (S : ι → IndexedLocus), (∀ a, tripotent_analytic_subfield_condition S a ∧ galois_equivariant_correspondence_growth S a) → ∀ a, (S a).Core
def analytic_coordinate_field_condition : Prop := ∀ (ι : Type) (S : ι → IndexedLocus) a, (∀ a, (S a).Core) → matrix_regularity S a → witt_lift_matrix_differential_condition (S a).X (exists_valuation_comparison_family (S a).θ) (S a).is_subalgebra_orbit_image
end ArithmeticMatrix
