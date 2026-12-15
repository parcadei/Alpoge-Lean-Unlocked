import Mathlib

set_option autoImplicit false
noncomputable section
namespace Ana_100.G
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Type} [MeasurableSpace Y]
abbrev upper_half_plane_relation (ι : Type) := Matrix ι ι ℝ
instance : MeasurableSpace (upper_half_plane_relation ι) := borel _
instance : BorelSpace (upper_half_plane_relation ι) := ⟨rfl⟩
def ideal_tuple_condition (w : ι → ℝ) (A : upper_half_plane_relation ι) : Prop := IsUnit A ∧ ∀ i j, A i j ≠ 0 → w i = w j
def Moc_103 (w : ι → ℝ) (X : upper_half_plane_relation ι) : Prop := ∀ i j, X i j ≠ 0 → w j < w i
def finitary_rank_one_update (w : ι → ℝ) (t : ℝ) : upper_half_plane_relation ι := Matrix.diagonal fun i => Real.exp (t * w i)
def automorphy_factor_action (T : Y → Y) (A : Y → upper_half_plane_relation ι) : ℕ → Y → upper_half_plane_relation ι
  | 0, _ => 1
  | n + 1, y => A (T^[n] y) * automorphy_factor_action T A n y
def has_negligible_height (P : Measure Y) (T : Y → Y) (w : ι → ℝ) (A : Y → upper_half_plane_relation ι) : Prop :=
  Measurable A ∧ (∀ᵐ y ∂P, ideal_tuple_condition w (A y)) ∧ ∀ ε > (0 : ℝ), ∃ C : Y → ℝ, Measurable C ∧ ∀ᵐ y ∂P, ∀ n : ℕ,
    ‖finitary_rank_one_update w (-n) * automorphy_factor_action T A n y‖ + ‖(automorphy_factor_action T A n y)⁻¹ * finitary_rank_one_update w n‖ ≤ C y * C (T^[n] y) * Real.exp (ε * n)
def valuation_derivation_compatible (P : Measure Y) (A : Y → upper_half_plane_relation ι) : Prop := Integrable (fun y => Real.log (1 + ‖A y‖ + ‖(A y)⁻¹‖)) P
def submodule_family_condition {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Y → Submodule ℝ F) : Prop := ∀ c, Measurable fun y => infDist c (v y : Set F)

def integral_form_condition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y)
  (w : ι → ℝ) (A : Y → upper_half_plane_relation ι) (v : Y → Submodule ℝ (ι → ℝ)), MeasurePreserving T P P → has_negligible_height P T w A → submodule_family_condition v →
    (∀ᵐ y ∂P, v (T y) ≤ (v y).map (A y).mulVecLin) → ∀ᵐ y ∂P, (v y).map (A y).mulVecLin = v (T y) ∧ ∀ t, (v y).map (finitary_rank_one_update w t).mulVecLin = v y
def measure_condition : Prop := ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (P : Measure Y) [IsFiniteMeasure P] (F : Y → ℕ → ℝ) (G : Set Y),
  Measurable F → (∀ᵐ y ∂P, y ∈ G) → ∀ η > (0 : ENNReal), ∃ K ⊆ G, MeasurableSet K ∧ P Kᶜ ≤ η ∧ IsCompact (F '' K)
def field_integral_degree_bound_condition : Prop := ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (Y : Type) [MeasurableSpace Y]
  (f : ℕ → Y → F →ₗ[ℝ] ℝ), (∀ i c, Measurable fun y => f i y c) → submodule_family_condition fun y => ⨅ i, LinearMap.ker (f i y)
def intermediate_field_valuation_bound_6 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y)
  (w : ι → ℝ) (A : Y → upper_half_plane_relation ι), Ergodic T P → has_negligible_height P T w A →
    (Integrable (fun y => Real.log (1 + ‖A y‖)) P ∨ Integrable (fun y => Real.log (1 + ‖(A y)⁻¹‖)) P) → valuation_derivation_compatible P A

def local_parameter (T : Y ≃ᵐ Y) (A : Y → upper_half_plane_relation ι) : ℤ → Y → upper_half_plane_relation ι
  | .ofNat n, y => automorphy_factor_action T A n y
  | .negSucc n, y => (automorphy_factor_action T A (n + 1) (T.symm^[n + 1] y))⁻¹
def sum_imaginary_smul_eq (T : Y ≃ᵐ Y) : ℤ → Y → Y
  | .ofNat n => T^[n]
  | .negSucc n => T.symm^[n + 1]
def GradedFractionGenerators (T : Y ≃ᵐ Y) (A : Y → upper_half_plane_relation ι) (χ : ℝ) (y : Y) (v : ι → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℤ, ‖(local_parameter T A n y).mulVec v‖ ≤ C * Real.exp (χ * n + ε * |(n : ℝ)|)
def SymmetricCocycleRelations (P : Measure Y) (T : Y ≃ᵐ Y) (A : Y → upper_half_plane_relation ι) : Prop := Ergodic T P ∧ Measurable A ∧ (∀ y, IsUnit (A y)) ∧ valuation_derivation_compatible P A
def WeightFiltrationSplitting (P : Measure Y) (T : Y ≃ᵐ Y) (A : Y → upper_half_plane_relation ι) (w : ι → ℝ) (Z : Y → upper_half_plane_relation ι) : Prop :=
  Measurable Z ∧ ∀ᵐ y ∂P, IsUnit (Z y) ∧ ideal_tuple_condition w ((Z (T y))⁻¹ * A y * Z y) ∧ ∀ i, GradedFractionGenerators T A (w i) y fun j => Z y j i
def Sub (P : Measure Y) (T : Y → Y) (a : ℕ → Y → ℝ) (χ : ℝ) : Prop := (∀ n, Measurable (a n) ∧ Integrable (a n) P) ∧ (∀ y, a 0 y = 0) ∧
  (∀ k n y, a (k + n) y ≤ a k y + a n (T^[k] y)) ∧ Tendsto (fun n : ℕ => (∫ y, a n y ∂P) / n) atTop (𝓝 χ)
def integrability_condition_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y)
  (A : Y → upper_half_plane_relation ι), SymmetricCocycleRelations P T A → ∃ w Z, WeightFiltrationSplitting P T A w Z
def hypersurface_family_eq_and_minimal : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (T : Y ≃ᵐ Y) (A : Y → upper_half_plane_relation ι), (∀ y, IsUnit (A y)) →
  (∀ k n y, sum_imaginary_smul_eq T (k + n) y = sum_imaginary_smul_eq T n (sum_imaginary_smul_eq T k y) ∧ local_parameter T A (k + n) y = local_parameter T A n (sum_imaginary_smul_eq T k y) * local_parameter T A k y ∧ IsUnit (local_parameter T A n y)) ∧
  (Measurable A → ∀ n, Measurable (local_parameter T A n) ∧ Measurable fun y => (A y)⁻¹)
def integrability_condition_1 : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y) (f : Y → ℝ), Ergodic T P → Measurable f →
  Integrable f P → ∀ᵐ y ∂P, Tendsto (fun n : ℕ => birkhoffSum T f n y / n) atTop (𝓝 (∫ y, f y ∂P))
def integral_bound_condition : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y) (f : Y → ℝ), Ergodic T P → Measurable f →
  Integrable (fun y => f (T y) - f y) P → ∀ᵐ y ∂P, ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℤ, |f (sum_imaginary_smul_eq T n y)| ≤ C + ε * |(n : ℝ)|
def measurable_family_condition : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y) a χ, Ergodic T P → Sub P T a χ →
  ∀ᵐ y ∂P, ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℕ, a n y ≤ C + (χ + ε) * n
def even_theta_relations_condition_1 : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y) a χ, MeasurePreserving T P P → Sub P T a χ →
  0 < χ → P {y | ∃ᶠ n in atTop, ∀ k ≤ n, a (n - k) (T^[k] y) ≤ a n y} ≠ 0
def integrability_condition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ p : Submodule ℝ (ι → ℝ) → upper_half_plane_relation ι,
  (∀ v, (p v).transpose = p v ∧ p v * p v = p v ∧ LinearMap.range (p v).mulVecLin = v ∧ (p v).trace = Module.finrank ℝ v) ∧
  (∀ (Y : Type) [MeasurableSpace Y] (v : Y → Submodule ℝ (ι → ℝ)), submodule_family_condition v ↔ Measurable fun y => p (v y)) ∧
  ∃ c : ℝ, ∀ (g : upper_half_plane_relation ι) v v', IsUnit g → ‖p (v.map g.mulVecLin) - p (v'.map g.mulVecLin)‖ ≤ c * ‖g‖ * ‖g⁻¹‖ * ‖p v - p v'‖
def integrable_family_condition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (B : ℕ → Y → upper_half_plane_relation ι) (v : Y → Submodule ℝ (ι → ℝ)),
  (∀ k, Measurable (B k)) → (∀ y u, u ∈ v y ↔ Summable fun k => ‖(B k y).mulVec u‖ ^ 2) → submodule_family_condition v
def measure_integral_condition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
  (T : Y ≃ᵐ Y) (A : Y → upper_half_plane_relation ι), SymmetricCocycleRelations P T A → ∃ (χ : ℝ) (k : ℕ) (v : Y → Submodule ℝ (ι → ℝ)), 0 < k ∧ submodule_family_condition v ∧ ∀ᵐ y ∂P, Module.finrank ℝ (v y) = k ∧
    (v y).map (A y).mulVecLin = v (T y) ∧ (∀ u ∈ v y, GradedFractionGenerators T A χ y u) ∧ ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℕ, ‖(local_parameter T A (-n) y)⁻¹‖ ≤ C * Real.exp ((χ + ε) * n)
def projective_image_growth_condition_1 : Prop := ∀ (k l : ℕ) (Y : Type) [MeasurableSpace Y] (v : Y → Submodule ℝ (Fin k ⊕ Fin l → ℝ)), submodule_family_condition v →
  ∃ (M : Y → upper_half_plane_relation (Fin k ⊕ Fin l)) (c : ℝ), Measurable M ∧ ∀ y, IsUnit (M y) ∧ ‖M y‖ + ‖(M y)⁻¹‖ ≤ c ∧
    (Module.finrank ℝ (v y) = k → ∀ u, (M y).mulVec u ∈ v y ↔ ∀ i, u (.inr i) = 0)
def filtration_integrability_condition_1 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y)
  (A : Y → upper_half_plane_relation ι) (χ : ℝ), SymmetricCocycleRelations P T A → (∀ᵐ y ∂P, ∀ u, GradedFractionGenerators T A χ y u) →
    ∀ᵐ y ∂P, ∀ ε > (0 : ℝ), ∃ C, ∀ k n : ℤ, ‖local_parameter T A n (sum_imaginary_smul_eq T k y)‖ ≤ C * Real.exp (χ * n + ε * (|(n : ℝ)| + |(k : ℝ)|))
def even_theta_condition : Prop := ∀ (k l : ℕ) (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y) (A : Y → upper_half_plane_relation (Fin k ⊕ Fin l))
  (χ : ℝ) w Z, SymmetricCocycleRelations P T A → (∀ y, (A y).toBlocks₂₁ = 0) → SymmetricCocycleRelations P T (fun y => (A y).toBlocks₁₁) → SymmetricCocycleRelations P T (fun y => (A y).toBlocks₂₂) →
    (∀ᵐ y ∂P, ∀ u, GradedFractionGenerators T (fun y => (A y).toBlocks₁₁) χ y u) → WeightFiltrationSplitting P T (fun y => (A y).toBlocks₂₂) w Z → (∀ i, w i ≤ χ) →
    ∃ Z', WeightFiltrationSplitting P T A (Sum.elim (fun _ => χ) w) Z'
def measure_estimate_condition : Prop := hypersurface_family_eq_and_minimal → measure_integral_condition → projective_image_growth_condition_1 → even_theta_condition → integrability_condition_2
def uniform_integrability_condition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y)
  (A : Y → upper_half_plane_relation ι) w Z, MeasurePreserving T P P → Measurable A → (∀ y, IsUnit (A y)) → WeightFiltrationSplitting P T A w Z →
    has_negligible_height P T w (fun y => (Z (T y))⁻¹ * A y * Z y) ∧ ∀ᵐ y ∂P, ∀ χ u, GradedFractionGenerators T A χ y ((Z y).mulVec u) ↔ ∀ i, u i ≠ 0 → w i = χ

end Ana_100.G
