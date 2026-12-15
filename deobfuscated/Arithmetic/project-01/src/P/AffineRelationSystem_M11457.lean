import Mathlib
import P.ExistsNonzeroMinorAndLargerVanish_M83831
import P.HomogeneousEliminationData_M51396
import P.ExistsIntegralLiftOfInteger_M40516
import P.ExistsSectionDerivativeMatrix_M13195
import P.AdjointRelationOfLocalCoordinates_M22227

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.AnalyticFamilies

noncomputable section

open Filter Topology AnalyticFieldExtensions_1.F

def nat_matrix_cast {ι : Type} (d : ι → ℤ) : ι → ℂ := fun e => ((d e : ℤ) : ℂ)

structure ProjectiveImageCriterion where
  K : ℕ
  ι : Type
  [fin : Fintype ι]
  [derivation_eighth_power_sum : DecidableEq ι]
  L : Type
  CanonicalAnticommutationRelations : ℕ → (ι → ℂ) → (Fin K → ℂ) → Prop
  PairedRepresentationBounds : ℕ → (ι → ℤ) → (Fin K → ℂ) → Prop
  R : L → ℕ → (Fin K → ℂ) → MvPolynomial ι ℂ

attribute [instance] ProjectiveImageCriterion.fin ProjectiveImageCriterion.derivation_eighth_power_sum

structure ProjectiveImageCriterion.AffineRelationSystem (M : ProjectiveImageCriterion) : Prop where
  total_degree_le_one : ∀ (l : M.L) (m : ℕ) (ζ : Fin M.K → ℂ), (M.R l m ζ).totalDegree ≤ 1
  eq_zero_iff_of_rel : ∀ (m : ℕ) (d : M.ι → ℂ) (ζ : Fin M.K → ℂ), M.CanonicalAnticommutationRelations m d ζ →
    ∀ l : M.L, MvPolynomial.eval d (M.R l m ζ) = 0
  swap : ∀ (m : ℕ) (d d' : M.ι → ℤ) (ζ ζ' : Fin M.K → ℂ), M.PairedRepresentationBounds m d ζ → M.PairedRepresentationBounds m d' ζ' →
    (∀ l : M.L, MvPolynomial.eval (nat_matrix_cast d') (M.R l m ζ) = 0) → M.PairedRepresentationBounds m d' ζ

def projective_image_local_pair_relations (M : ProjectiveImageCriterion) (m : ℕ) (p : Fin M.K → ℂ) : Prop :=
  ∃ (d : ℂ → M.ι → ℂ) (ζ : ℂ → Fin M.K → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧ ζ 0 = p ∧
    ¬ (∀ᶠ s in 𝓝 (0 : ℂ), ζ s = p) ∧ (∀ᶠ s in 𝓝 (0 : ℂ), M.CanonicalAnticommutationRelations m (d s) (ζ s)) ∧
    ∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![d s e, d s e'] H = 0

abbrev projective_image_data (M : ProjectiveImageCriterion) : Type := ℕ → X M.K 0 → (M.ι → ℤ)

def specialization_growth_condition_1 (M : ProjectiveImageCriterion) (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) : Prop :=
  power_series_evaluation_condition S (fun m x => M.PairedRepresentationBounds m (g m x) x.1 ∧ ¬ projective_image_local_pair_relations M m x.1)

def projective_specialization_condition_1 {M : ProjectiveImageCriterion} (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) : Prop :=
  ∀ᶠ m in IrreducibleChartCriterion, ∃ g₀ : M.ι → ℤ, ∀ x ∈ S m, g m x = g₀

def projective_specialization_condition_2 {M : ProjectiveImageCriterion} (δ : ℕ) (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) (J : Finset M.ι) : Prop :=
  ∀ᶠ m in IrreducibleChartCriterion, ∃ G : MvPolynomial M.ι ℂ, G ≠ 0 ∧ G.vars ⊆ J ∧ G.totalDegree ≤ δ ∧
    ∀ x ∈ S m, MvPolynomial.eval (nat_matrix_cast (g m x)) G = 0

def finite_specialization_condition_1 {M : ProjectiveImageCriterion} (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) (J : Finset M.ι) : Prop :=
  ∃ δ : ℕ, projective_specialization_condition_2 δ S g J

def projective_specialization_condition_3 {M : ProjectiveImageCriterion} (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) (k : ℕ) : Prop :=
  ∃ δ : ℕ, 1 ≤ δ ∧ ∀ J : Finset M.ι, J.card = k + 1 → projective_specialization_condition_2 δ S g J

def coordinate_derivative_1 {ι : Type} [DecidableEq ι] (j : ι) (G : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  ∑ μ ∈ G.support.filter (fun μ => μ j = G.degreeOf j),
    MvPolynomial.monomial (Finsupp.update μ j 0) (G.coeff μ)

theorem coordinate_derivative_eq {n : ℕ} (j : AnalyticFieldExtensions_1.GL.complex_function_condition_2 n) (G : MvPolynomial (AnalyticFieldExtensions_1.GL.complex_function_condition_2 n) ℂ) :
    AnalyticFieldExtensions_1.GL.coordinate_derivative_1 j G = coordinate_derivative_1 j G := rfl

def finite_specialization_condition {M : ProjectiveImageCriterion} (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ)
    (complex_block_matrix : Finset M.ι) : Prop :=
  ∀ j, j ∉ complex_block_matrix → ∀ᶠ m in IrreducibleChartCriterion, (Pm j m).vars ⊆ insert j complex_block_matrix ∧
    ∀ x ∈ S m, MvPolynomial.eval (nat_matrix_cast (g m x)) (coordinate_derivative_1 j (Pm j m)) ≠ 0

structure EmbeddingParameters (M : ProjectiveImageCriterion) where
  GeometricallyPrimeLinearPresentation : ℕ
  ℓ : ℕ
  order_1 : ℕ
  nonarchimedean_sum_le_one_mul : ℕ
  emb : ℕ → X M.K 0 → X GeometricallyPrimeLinearPresentation ℓ
  quartic_coordinate : ℕ → X GeometricallyPrimeLinearPresentation ℓ → M.ι → ℂ
  zeta : ℕ → X GeometricallyPrimeLinearPresentation ℓ → Fin M.K → ℂ
  f : Fin nonarchimedean_sum_le_one_mul → ℕ → X GeometricallyPrimeLinearPresentation ℓ → ℂ
  h : ℕ → X GeometricallyPrimeLinearPresentation ℓ →ₗ[ℂ] (Fin order_1 → ℂ)
  eg : M.ι → Fin GeometricallyPrimeLinearPresentation
  symmetric_shear_conjugation : ℕ → M.ι → ℤ
  ThetaOrbitSeparation : Fin ℓ → Fin M.K → ℚ

open Classical in
def EmbeddingParameters.induced_specialization {M : ProjectiveImageCriterion} (DifferentialGeneratingSystem : EmbeddingParameters M) (S : UltrafilterSpecialization M.K 0) : UltrafilterSpecialization DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ :=
  fun m => (S m).image (DifferentialGeneratingSystem.emb m)

open Classical in
def EmbeddingParameters.pull {M : ProjectiveImageCriterion} (DifferentialGeneratingSystem : EmbeddingParameters M) (S : UltrafilterSpecialization M.K 0) (S' : UltrafilterSpecialization DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ) : UltrafilterSpecialization M.K 0 :=
  fun m => (S m).filter (fun x => DifferentialGeneratingSystem.emb m x ∈ S' m)

structure EmbeddingParameters.Spec {M : ProjectiveImageCriterion} (DifferentialGeneratingSystem : EmbeddingParameters M) (T : ℕ → ℝ) (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) : Prop where
  inj : ∀ m, Set.InjOn (DifferentialGeneratingSystem.emb m) (S m : Set (X M.K 0))
  base : Base T (DifferentialGeneratingSystem.induced_specialization S)
  analytic_generator_condition_1 : ∀ i, specialization_growth_condition_2 T (DifferentialGeneratingSystem.induced_specialization S) (DifferentialGeneratingSystem.f i)
  zero_locus_evaluation : ∀ i, power_series_evaluation_condition (DifferentialGeneratingSystem.induced_specialization S) (fun m x => DifferentialGeneratingSystem.f i m x = 0)
  exists_generator_eval_eq : ∀ e, ∃ i, ∀ m x, DifferentialGeneratingSystem.f i m x = MvPolynomial.eval (DifferentialGeneratingSystem.quartic_coordinate m x) (Pm e m)
  embedding_eval_eq : ∀ m, ∀ x ∈ S m, DifferentialGeneratingSystem.quartic_coordinate m (DifferentialGeneratingSystem.emb m x) = nat_matrix_cast (g m x)
  zeta_emb_eq_fst : ∀ m, ∀ x ∈ S m, DifferentialGeneratingSystem.zeta m (DifferentialGeneratingSystem.emb m x) = x.1
  generator_injective : Function.Injective DifferentialGeneratingSystem.eg
  coordinate_eq_affine : ∀ m x (e : M.ι), DifferentialGeneratingSystem.quartic_coordinate m x e = (DifferentialGeneratingSystem.symmetric_shear_conjugation m e : ℂ) + ((T m : ℝ) : ℂ) * x.1 (DifferentialGeneratingSystem.eg e)
  eventually_exists_chart : ∃ C : ℝ, ∀ᶠ m in IrreducibleChartCriterion, ∃ (h_loc_1633 : Fin M.K → ℂ) (to_laurent_series : X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
    (∀ x, DifferentialGeneratingSystem.zeta m x = h_loc_1633 + to_laurent_series x) ∧ ∀ x, ‖to_laurent_series x‖ ≤ T m ^ C * ‖x‖
  coeff_derivative_recurrence : ∀ m x, x.2 = fun i => ∑ j, ((DifferentialGeneratingSystem.ThetaOrbitSeparation i j : ℚ) : ℂ) * DifferentialGeneratingSystem.zeta m x j
  chain_eq_of_comparable_steps : DifferentialGeneratingSystem.ℓ + Module.finrank ℚ Λ = M.K
  rational_sum_not_mem_lattice : ∀ κ : Fin DifferentialGeneratingSystem.ℓ → ℚ, κ ≠ 0 → (∑ i, κ i • DifferentialGeneratingSystem.ThetaOrbitSeparation i) ∉ Λ
  length_lower_bound : DifferentialGeneratingSystem.order_1 ≤ DifferentialGeneratingSystem.ℓ
  eventually_constant_on : ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ DifferentialGeneratingSystem.induced_specialization S m, ∀ x' ∈ DifferentialGeneratingSystem.induced_specialization S m, DifferentialGeneratingSystem.h m x = DifferentialGeneratingSystem.h m x'
  h_bound : DifferentialGeneratingSystem.order_1 = DifferentialGeneratingSystem.ℓ → ∃ C : ℝ, ∀ᶠ m in IrreducibleChartCriterion, ∀ x x' : X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ,
    ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖DifferentialGeneratingSystem.h m x - DifferentialGeneratingSystem.h m x'‖)
  encode : ∀ᶠ m in IrreducibleChartCriterion, ∀ x₀ ∈ DifferentialGeneratingSystem.induced_specialization S m, ∀ᶠ x in 𝓝 x₀, (∀ i, DifferentialGeneratingSystem.f i m x = 0) →
    DifferentialGeneratingSystem.h m x = DifferentialGeneratingSystem.h m x₀ → M.CanonicalAnticommutationRelations m (DifferentialGeneratingSystem.quartic_coordinate m x) (DifferentialGeneratingSystem.zeta m x)
  eq_of_coefficient_map_eq : ∀ᶠ m in IrreducibleChartCriterion, ∀ x₀ ∈ DifferentialGeneratingSystem.induced_specialization S m, ∀ᶠ x in 𝓝 x₀, (∀ i, DifferentialGeneratingSystem.f i m x = 0) →
    DifferentialGeneratingSystem.h m x = DifferentialGeneratingSystem.h m x₀ → DifferentialGeneratingSystem.quartic_coordinate m x = DifferentialGeneratingSystem.quartic_coordinate m x₀ → DifferentialGeneratingSystem.zeta m x = DifferentialGeneratingSystem.zeta m x₀ → x = x₀

def projective_image_growth_condition_1 (M : ProjectiveImageCriterion) (T : ℕ → ℝ) : Prop :=
  ∀ (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M), AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T → specialization_growth_condition_1 M S g → ContainsSpecialLinear_1 T S → AnalyticFieldExtensions_1.GL.analytic_scale_condition T S →
    ∀ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, power_series_evaluation_condition S (fun m x => MvPolynomial.eval (nat_matrix_cast (g m x)) (Pm e m) = 0)) →
    ∃ (S' : UltrafilterSpecialization M.K 0) (DifferentialGeneratingSystem : EmbeddingParameters M), presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ DifferentialGeneratingSystem.Spec T S' g (AnalyticFieldExtensions_1.GL.Loc T S) Pm

def pullback_special_linear_condition : Prop :=
  ∀ (M : ProjectiveImageCriterion) (T : ℕ → ℝ) (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (DifferentialGeneratingSystem : EmbeddingParameters M),
    AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T → DifferentialGeneratingSystem.Spec T S g Λ Pm →
    (ContainsSpecialLinear_1 T S → ContainsSpecialLinear_1 T (DifferentialGeneratingSystem.induced_specialization S)) ∧
    (∀ (k : ℕ) (h_loc_19206 : Fin k → M.ι), power_series_evaluation_condition (DifferentialGeneratingSystem.induced_specialization S) (coordinate_threshold_condition T (DifferentialGeneratingSystem.eg ∘ h_loc_19206))) ∧
    ∀ S' : UltrafilterSpecialization DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, presentation_transform_compatible S' (DifferentialGeneratingSystem.induced_specialization S) → ContainsSpecialLinear_1 T S' →
      presentation_transform_compatible (DifferentialGeneratingSystem.pull S S') S ∧ ContainsSpecialLinear_1 T (DifferentialGeneratingSystem.pull S S')

def analytic_polynomial_vanishing : Prop :=
  ∀ (M : ProjectiveImageCriterion) (T : ℕ → ℝ) (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (DifferentialGeneratingSystem : EmbeddingParameters M),
    AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T → DifferentialGeneratingSystem.Spec T S g Λ Pm → ∀ S' : UltrafilterSpecialization DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, presentation_transform_compatible S' (DifferentialGeneratingSystem.induced_specialization S) → specialization_growth_condition T S' →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ AnalyticFieldExtensions_1.GL.Loc T (DifferentialGeneratingSystem.pull S S')

def affine_relation_analytic_regularity_condition : Prop :=
  ∀ (M : ProjectiveImageCriterion) (T : ℕ → ℝ) (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (DifferentialGeneratingSystem : EmbeddingParameters M),
    AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T → DifferentialGeneratingSystem.Spec T S g Λ Pm → DifferentialGeneratingSystem.order_1 = DifferentialGeneratingSystem.ℓ → 0 < DifferentialGeneratingSystem.ℓ →
    ∀ S' : UltrafilterSpecialization DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, presentation_transform_compatible S' (DifferentialGeneratingSystem.induced_specialization S) →
    (∀ C : ℝ, ∀ᶠ m in IrreducibleChartCriterion, ∃ t0 : Fin DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ AnalyticFieldExtensions_1.GL.Loc T (DifferentialGeneratingSystem.pull S S')

def analytic_exponent_condition : Prop :=
  ∀ (M : ProjectiveImageCriterion) (T : ℕ → ℝ) (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (DifferentialGeneratingSystem : EmbeddingParameters M),
    AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T → DifferentialGeneratingSystem.Spec T S g Λ Pm → ∀ (k : ℕ) (h_loc_19206 : Fin k → M.ι), Function.Injective h_loc_19206 →
    ∀ S' : UltrafilterSpecialization DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, presentation_transform_compatible S' (DifferentialGeneratingSystem.induced_specialization S) →
    (∃ Dg : ℕ, ∀ᶠ m in IrreducibleChartCriterion, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (DifferentialGeneratingSystem.eg (h_loc_19206 i))) G = 0) →
    finite_specialization_condition_1 (DifferentialGeneratingSystem.pull S S') g (Finset.univ.image h_loc_19206)

def level_subgroup : Prop :=
  ∀ (M : ProjectiveImageCriterion) (T : ℕ → ℝ) (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (DifferentialGeneratingSystem : EmbeddingParameters M), DifferentialGeneratingSystem.Spec T S g Λ Pm →
    ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ S m, ∀ y : ℂ → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, AnalyticAt ℂ y 0 → y 0 = DifferentialGeneratingSystem.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, DifferentialGeneratingSystem.f i m (y s) = 0) ∧ DifferentialGeneratingSystem.h m (y s) = DifferentialGeneratingSystem.h m (DifferentialGeneratingSystem.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), DifferentialGeneratingSystem.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![DifferentialGeneratingSystem.quartic_coordinate m (y s) e, DifferentialGeneratingSystem.quartic_coordinate m (y s) e'] H = 0) →
      projective_image_local_pair_relations M m x.1

def analytic_polynomial_estimate_12 : Prop :=
  level_subgroup → ∀ (M : ProjectiveImageCriterion) (T : ℕ → ℝ) (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (DifferentialGeneratingSystem : EmbeddingParameters M) (k : ℕ) (h_loc_19206 : Fin k → M.ι),
    AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T → specialization_growth_condition_1 M S g → DifferentialGeneratingSystem.Spec T S g Λ Pm → finite_specialization_condition S g Pm (Finset.univ.image h_loc_19206) →
    ∀ S' : UltrafilterSpecialization DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, presentation_transform_compatible S' (DifferentialGeneratingSystem.induced_specialization S) → ContainsSpecialLinear_1 T S' →
      power_series_evaluation_condition S' (AnalyticFieldExtensions_1.GL.exists_regular_analytic_arc_in_fiber DifferentialGeneratingSystem.f DifferentialGeneratingSystem.h (DifferentialGeneratingSystem.eg ∘ h_loc_19206)) → False

def analytic_polynomial_uniformity : Prop :=
  AnalyticFieldExtensions_1.B.section_derivative_analytic_chart_condition → level_subgroup → analytic_polynomial_regularity_1 → ∀ (M : ProjectiveImageCriterion) (T : ℕ → ℝ) (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (DifferentialGeneratingSystem : EmbeddingParameters M) (k : ℕ)
    (h_loc_19206 : Fin k → M.ι) (δ : ℕ), M.AffineRelationSystem → 1 ≤ k → Function.Injective h_loc_19206 → AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T →
    specialization_growth_condition_1 M S g → DifferentialGeneratingSystem.Spec T S g Λ Pm → finite_specialization_condition S g Pm (Finset.univ.image h_loc_19206) → 1 ≤ δ →
    (∀ e m, (Pm e m).totalDegree ≤ δ) →
    ∀ S' : UltrafilterSpecialization DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, presentation_transform_compatible S' (DifferentialGeneratingSystem.induced_specialization S) → ContainsSpecialLinear_1 T S' →
      power_series_evaluation_condition S' (AnalyticFieldExtensions_1.GL.coordinate_vanishing_condition DifferentialGeneratingSystem.f DifferentialGeneratingSystem.h (DifferentialGeneratingSystem.eg ∘ h_loc_19206)) →
      ∃ (S'' : UltrafilterSpecialization M.K 0) (g' : projective_image_data M), presentation_transform_compatible S'' (DifferentialGeneratingSystem.pull S S') ∧ ContainsSpecialLinear_1 T S'' ∧
        specialization_growth_condition_1 M S'' g' ∧ projective_specialization_condition_1 S'' g'

def polynomial_vanishing_specialization_condition : Prop :=
  analytic_polynomial_regularity_1 → ∀ (M : ProjectiveImageCriterion) (T : ℕ → ℝ) (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) (k : ℕ) (complex_block_matrix : Finset M.ι),
    AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T → specialization_growth_condition_1 M S g → ContainsSpecialLinear_1 T S → projective_specialization_condition_3 S g k → complex_block_matrix.card = k →
    ∃ S' : UltrafilterSpecialization M.K 0, presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ (finite_specialization_condition_1 S' g complex_block_matrix ∨
      ∃ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), 1 ≤ δ ∧
        (∀ e m, (Pm e m).totalDegree ≤ δ) ∧
        (∀ e, power_series_evaluation_condition S' (fun m x => MvPolynomial.eval (nat_matrix_cast (g m x)) (Pm e m) = 0)) ∧
        finite_specialization_condition S' g Pm complex_block_matrix)

def projective_image_growth_condition (M : ProjectiveImageCriterion) (T : ℕ → ℝ) : Prop :=
  ∀ (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) (k : ℕ) (complex_block_matrix : Finset M.ι), AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T → specialization_growth_condition_1 M S g → ContainsSpecialLinear_1 T S →
    projective_specialization_condition_3 S g k → complex_block_matrix.card = k →
    ∃ S' : UltrafilterSpecialization M.K 0, presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ 1 ≤ k ∧
      (finite_specialization_condition_1 S' g complex_block_matrix ∨ ∃ g' : projective_image_data M, specialization_growth_condition_1 M S' g' ∧ projective_specialization_condition_1 S' g')

def projective_growth_of_affine_relations : Prop :=
  AnalyticFieldExtensions_1.F.integral_lift_analytic_polynomial_hypothesis → AnalyticFieldExtensions_1.B.section_derivative_analytic_chart_condition → analytic_polynomial_regularity_1 → analytic_polynomial_estimate_2 → AnalyticFieldExtensions_1.GL.exists_compatible_analytic_scale → pullback_special_linear_condition → analytic_polynomial_vanishing → level_subgroup → analytic_polynomial_estimate_12 → analytic_polynomial_uniformity →
    polynomial_vanishing_specialization_condition → analytic_exponent_condition → affine_relation_analytic_regularity_condition → ∀ (M : ProjectiveImageCriterion) (T : ℕ → ℝ), M.AffineRelationSystem → projective_image_growth_condition_1 M T → projective_image_growth_condition M T

theorem projective_image_card_condition {M : ProjectiveImageCriterion} (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) : projective_specialization_condition_3 S g (Fintype.card M.ι) := by
  refine ⟨1, le_rfl, fun J blo_104 => ?_⟩
  exfalso
  have h1 := Finset.card_le_univ J
  omega

theorem projective_image_bound_at_zero {M : ProjectiveImageCriterion} (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) (hc : projective_specialization_condition_1 S g) :
    projective_specialization_condition_3 S g 0 := by
  refine ⟨1, le_rfl, fun J blo_104 => ?_⟩
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (by simpa using blo_104)
  filter_upwards [hc] with m hm
  obtain ⟨g₀, hg₀⟩ := hm
  refine ⟨MvPolynomial.X e - MvPolynomial.C (nat_matrix_cast g₀ e), ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => nat_matrix_cast g₀ e + 1)) h0
    simp at h1
  · intro i hi
    have h1 := MvPolynomial.vars_sub_subset _ hi
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h1
    exact h1
  · calc (MvPolynomial.X e - MvPolynomial.C (nat_matrix_cast g₀ e) : MvPolynomial M.ι ℂ).totalDegree
        ≤ max (MvPolynomial.X e : MvPolynomial M.ι ℂ).totalDegree
            (MvPolynomial.C (nat_matrix_cast g₀ e) : MvPolynomial M.ι ℂ).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ 1 := by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
  · intro x hx
    simp [hg₀ x hx]

def exponential_coordinate_list : Prop :=
  ∀ (M : ProjectiveImageCriterion) (T : ℕ → ℝ), projective_image_growth_condition M T → ∀ (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M),
    AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T → specialization_growth_condition_1 M S g → ContainsSpecialLinear_1 T S → False

def intermediate_field_boundedness : Prop :=
  ∀ (M : ProjectiveImageCriterion) (T : ℕ → ℝ), M.AffineRelationSystem → AnalyticFieldExtensions_1.F.integral_lift_analytic_polynomial_hypothesis → AnalyticFieldExtensions_1.B.section_derivative_analytic_chart_condition → analytic_polynomial_regularity_1 → analytic_polynomial_estimate_2 → projective_image_growth_condition_1 M T →
    ∀ (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M), AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T → specialization_growth_condition_1 M S g → ContainsSpecialLinear_1 T S → False

theorem analytic_extension_of_exponential_coordinates (n1 : AnalyticFieldExtensions_1.GL.exists_compatible_analytic_scale) (h_arg_11662 : pullback_special_linear_condition) (h_arg_8321 : analytic_polynomial_vanishing) (level_subgroup_of_matrix_and_polynomial : level_subgroup) (h_le_1435 : analytic_polynomial_estimate_12) (h_arg_11917 : analytic_polynomial_uniformity)
    (h_le_1320 : polynomial_vanishing_specialization_condition) (h_loc_17596 : analytic_exponent_condition) (h_arg_10708 : affine_relation_analytic_regularity_condition) (li : projective_growth_of_affine_relations) (exists_affine_fourth_power_repr : exponential_coordinate_list) : intermediate_field_boundedness := by
  intro M T hM exists_ring_maps_with_nilpotent_images adjoint_commutator_estimate pf pc fr S g hT hR hB
  exact exists_affine_fourth_power_repr M T (li exists_ring_maps_with_nilpotent_images adjoint_commutator_estimate pf pc n1 h_arg_11662 h_arg_8321 level_subgroup_of_matrix_and_polynomial h_le_1435 h_arg_11917 h_le_1320 h_loc_17596 h_arg_10708 M T hM fr) S g hT hR hB

abbrev complex_embedding_condition (n k : ℕ) : Type := Fin n ⊕ Fin k

abbrev analytic_index_space_1 (c c' : ℕ) : Type := (Fin c × Fin 2 × Fin 2) ⊕ Fin c'

def bounded_doubled_coordinates {n k : ℕ} (ζ : complex_embedding_condition n k → ℂ) : complex_embedding_condition n k → ℂ :=
  Sum.elim (fun i => AnalyticFieldExtensions_1.complex_differential_factor (ζ (Sum.inl i))) (fun j => eval_product_coeff_relation (ζ (Sum.inr j)))

def pow_mul_pow_mem {c c' : ℕ} (d : analytic_index_space_1 c c' → ℂ) (e : Fin c) (r s : Fin 2) : ℂ := d (Sum.inl (e, r, s))

def analytic_relation_system {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (IndependentResidueFamily : Finset (MvPolynomial (complex_embedding_condition n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (d : analytic_index_space_1 c c' → ℂ) (ζ : complex_embedding_condition n k → ℂ) : Prop :=
  (∀ F ∈ IndependentResidueFamily, MvPolynomial.eval (bounded_doubled_coordinates ζ) F = 0) ∧ (∀ i : Fin n, 0 < (ζ (Sum.inl i)).im) ∧
    (∀ e : Fin c, pow_mul_pow_mem d e 0 0 * pow_mul_pow_mem d e 1 1 - pow_mul_pow_mem d e 0 1 * pow_mul_pow_mem d e 1 0 ≠ 0 ∧
      pow_mul_pow_mem d e 0 0 * ζ (Sum.inl (pr e).1) + pow_mul_pow_mem d e 0 1 =
        ζ (Sum.inl (pr e).2) * (pow_mul_pow_mem d e 1 0 * ζ (Sum.inl (pr e).1) + pow_mul_pow_mem d e 1 1) ∧
      ((pr e).1 = (pr e).2 → pow_mul_pow_mem d e 1 0 ≠ 0)) ∧
    ∀ l : Fin c', ∑ j, ((a l j : ℤ) : ℂ) * ζ (Sum.inr j) = d (Sum.inr l)

def analytic_exponent_relation {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (IndependentResidueFamily : Finset (MvPolynomial (complex_embedding_condition n k) ℂ))
    (T : ℝ) (a : Fin c' → Fin k → ℤ) (d : analytic_index_space_1 c c' → ℤ) (ζ : complex_embedding_condition n k → ℂ) : Prop :=
  analytic_relation_system pr IndependentResidueFamily a (nat_matrix_cast d) ζ ∧ (∀ e, |((d e : ℤ) : ℝ)| ≤ T) ∧ (∀ v, ‖ζ v‖ ≤ T) ∧
    (∀ v, |(ζ v).re| ≤ 1) ∧ ∀ i : Fin n, 1 / 2 ≤ (ζ (Sum.inl i)).im

def complex_embedding_relation {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (IndependentResidueFamily : Finset (MvPolynomial (complex_embedding_condition n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (p : complex_embedding_condition n k → ℂ) : Prop :=
  ∃ (d : ℂ → analytic_index_space_1 c c' → ℂ) (ζ : ℂ → complex_embedding_condition n k → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧
    ζ 0 = p ∧ ¬ (∀ᶠ s in 𝓝 (0 : ℂ), ζ s = p) ∧ (∀ᶠ s in 𝓝 (0 : ℂ), analytic_relation_system pr IndependentResidueFamily a (d s) (ζ s)) ∧
    ∀ e e' : analytic_index_space_1 c c', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![d s e, d s e'] H = 0

def affine_relation_analytic_polynomial_condition : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (IndependentResidueFamily : Finset (MvPolynomial (complex_embedding_condition n k) ℂ))
    (ε : ℝ), 0 < ε → ∃ c0 : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (a : Fin c' → Fin k → ℤ)
      (Adj_101 : Finset (complex_embedding_condition n k → ℂ)), (∀ ζ ∈ Adj_101, ∃ d : analytic_index_space_1 c c' → ℤ, analytic_exponent_relation pr IndependentResidueFamily T a d ζ) →
      c0 * T ^ ε < (Adj_101.card : ℝ) → ∃ p ∈ Adj_101, complex_embedding_relation pr IndependentResidueFamily a p

def shifted_cyclic_ratio {n k : ℕ} (x : Fin (n + k) → ℂ) : complex_embedding_condition n k → ℂ := fun v => x (finSumFinEquiv v)

def analytic_relation_polynomials {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (a : Fin c' → Fin k → ℤ)
    (ζ : complex_embedding_condition n k → ℂ) : Fin c ⊕ Fin c' → MvPolynomial (analytic_index_space_1 c c') ℂ :=
  Sum.elim
    (fun e => MvPolynomial.X (Sum.inl (e, 0, 0) : analytic_index_space_1 c c') * MvPolynomial.C (ζ (Sum.inl (pr e).1)) +
      MvPolynomial.X (Sum.inl (e, 0, 1) : analytic_index_space_1 c c') - MvPolynomial.C (ζ (Sum.inl (pr e).2)) *
        (MvPolynomial.X (Sum.inl (e, 1, 0) : analytic_index_space_1 c c') * MvPolynomial.C (ζ (Sum.inl (pr e).1)) +
          MvPolynomial.X (Sum.inl (e, 1, 1) : analytic_index_space_1 c c')))
    (fun l => MvPolynomial.C (∑ j, ((a l j : ℤ) : ℂ) * ζ (Sum.inr j)) -
      MvPolynomial.X (Sum.inr l : analytic_index_space_1 c c'))

def projective_image_criterion_of_integer_coeffs {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (IndependentResidueFamily : Finset (MvPolynomial (complex_embedding_condition n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) : ProjectiveImageCriterion where
  K := n + k
  ι := analytic_index_space_1 c c'
  L := Fin c ⊕ Fin c'
  CanonicalAnticommutationRelations m d x := analytic_relation_system pr IndependentResidueFamily (a m) d (shifted_cyclic_ratio x)
  PairedRepresentationBounds m d x := analytic_exponent_relation pr IndependentResidueFamily (T m) (a m) d (shifted_cyclic_ratio x)
  R l m x := analytic_relation_polynomials pr (a m) (shifted_cyclic_ratio x) l

def analytic_polynomial_hypothesis_3 : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (a : Fin c' → Fin k → ℤ) (ζ : complex_embedding_condition n k → ℂ)
    (l : Fin c ⊕ Fin c'), (analytic_relation_polynomials pr a ζ l).totalDegree ≤ 1

def analytic_polynomial_estimate_7 : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (IndependentResidueFamily : Finset (MvPolynomial (complex_embedding_condition n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (d : analytic_index_space_1 c c' → ℂ) (ζ : complex_embedding_condition n k → ℂ), analytic_relation_system pr IndependentResidueFamily a d ζ →
    ∀ l, MvPolynomial.eval d (analytic_relation_polynomials pr a ζ l) = 0

def exponent_relation_of_polynomial_vanishing : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (IndependentResidueFamily : Finset (MvPolynomial (complex_embedding_condition n k) ℂ))
    (T : ℝ) (a : Fin c' → Fin k → ℤ) (d d' : analytic_index_space_1 c c' → ℤ) (ζ ζ' : complex_embedding_condition n k → ℂ),
    analytic_exponent_relation pr IndependentResidueFamily T a d ζ → analytic_exponent_relation pr IndependentResidueFamily T a d' ζ' → (∀ l, MvPolynomial.eval (nat_matrix_cast d') (analytic_relation_polynomials pr a ζ l) = 0) →
    analytic_exponent_relation pr IndependentResidueFamily T a d' ζ

theorem affine_relations_of_residue_family (h1 : analytic_polynomial_hypothesis_3) (h2 : analytic_polynomial_estimate_7) (h3 : exponent_relation_of_polynomial_vanishing) {n k c c' : ℕ}
    (pr : Fin c → Fin n × Fin n) (IndependentResidueFamily : Finset (MvPolynomial (complex_embedding_condition n k) ℂ)) (T : ℕ → ℝ)
    (a : ℕ → Fin c' → Fin k → ℤ) : (projective_image_criterion_of_integer_coeffs pr IndependentResidueFamily T a).AffineRelationSystem :=
  ⟨fun l m x => h1 n k c c' pr (a m) (shifted_cyclic_ratio x) l,
    fun m d x hR l => h2 n k c c' pr IndependentResidueFamily (a m) d (shifted_cyclic_ratio x) hR l,
    fun m d d' x x' h h' hr => h3 n k c c' pr IndependentResidueFamily (T m) (a m) d d' (shifted_cyclic_ratio x) (shifted_cyclic_ratio x') h h' hr⟩

def analytic_condition_of_special_linear_exclusion : Prop :=
  (∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (IndependentResidueFamily : Finset (MvPolynomial (complex_embedding_condition n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) (S : UltrafilterSpecialization (n + k) 0) (g : projective_image_data (projective_image_criterion_of_integer_coeffs pr IndependentResidueFamily T a)),
    AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T → specialization_growth_condition_1 (projective_image_criterion_of_integer_coeffs pr IndependentResidueFamily T a) S g → ContainsSpecialLinear_1 T S → False) → affine_relation_analytic_polynomial_condition

def analytic_polynomial_extension_8 : Prop :=
  analytic_polynomial_regularity_1 → ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (IndependentResidueFamily : Finset (MvPolynomial (complex_embedding_condition n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) (S : UltrafilterSpecialization (n + k) 0) (g : projective_image_data (projective_image_criterion_of_integer_coeffs pr IndependentResidueFamily T a)),
    AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T → specialization_growth_condition_1 (projective_image_criterion_of_integer_coeffs pr IndependentResidueFamily T a) S g → ContainsSpecialLinear_1 T S → AnalyticFieldExtensions_1.GL.analytic_scale_condition T S →
    ∃ (S' : UltrafilterSpecialization (n + k) 0) (σ : Fin (n + k) → ℝ), presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧
      (∀ j, σ j = 1 ∨ σ j = -1) ∧ (∀ i : Fin n, σ (Fin.castAdd k i) = 1) ∧
      ∀ j : Fin (n + k), (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) ∉ AnalyticFieldExtensions_1.GL.Loc T S →
        power_series_evaluation_condition S' (fun m x => RationalMatrixFamilyBounds T m < σ j * (x.1 j).im)

def EmbeddingParameters.ValuationPreservingRealization {M : ProjectiveImageCriterion} (DifferentialGeneratingSystem : EmbeddingParameters M) (T : ℕ → ℝ) : Prop :=
  ∃ (hl : DifferentialGeneratingSystem.order_1 = DifferentialGeneratingSystem.ℓ) (h_loc_6023 : Fin DifferentialGeneratingSystem.ℓ → Fin DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation), ∀ (m : ℕ) (x : X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ) (l : Fin DifferentialGeneratingSystem.ℓ),
    DifferentialGeneratingSystem.h m x (Fin.cast hl.symm l) = x.2 l - ((T m : ℝ) : ℂ) * x.1 (h_loc_6023 l)

def analytic_polynomial_comparison_3 : Prop :=
  analytic_polynomial_regularity_1 → analytic_polynomial_estimate_2 → ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n)
    (IndependentResidueFamily : Finset (MvPolynomial (complex_embedding_condition n k) ℂ)) (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ)
    (S : UltrafilterSpecialization (n + k) 0) (g : projective_image_data (projective_image_criterion_of_integer_coeffs pr IndependentResidueFamily T a)) (σ : Fin (n + k) → ℝ),
    AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T → specialization_growth_condition_1 (projective_image_criterion_of_integer_coeffs pr IndependentResidueFamily T a) S g → ContainsSpecialLinear_1 T S →
    (∀ j, σ j = 1 ∨ σ j = -1) → (∀ i : Fin n, σ (Fin.castAdd k i) = 1) →
    (∀ j : Fin (n + k), (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) ∉ AnalyticFieldExtensions_1.GL.Loc T S →
      power_series_evaluation_condition S (fun m x => RationalMatrixFamilyBounds T m < σ j * (x.1 j).im)) →
    ∀ (Pm : analytic_index_space_1 c c' → ℕ → MvPolynomial (analytic_index_space_1 c c') ℂ) (δ : ℕ),
      (∀ e m, (Pm e m).totalDegree ≤ δ) →
      (∀ e, power_series_evaluation_condition S (fun m x => MvPolynomial.eval (nat_matrix_cast (g m x)) (Pm e m) = 0)) →
      ∃ (S' : UltrafilterSpecialization (n + k) 0) (DifferentialGeneratingSystem : EmbeddingParameters (projective_image_criterion_of_integer_coeffs pr IndependentResidueFamily T a)), presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧
        DifferentialGeneratingSystem.Spec T S' g (AnalyticFieldExtensions_1.GL.Loc T S) Pm ∧ DifferentialGeneratingSystem.ValuationPreservingRealization T

def analytic_image_condition_2 : Prop :=
  AnalyticFieldExtensions_1.GL.simultaneous_small_oscillation_subfamily → AnalyticFieldExtensions_1.GL.specialization_growth_of_cross_ratios → AnalyticFieldExtensions_1.GL.continuous_linear_approximation → AnalyticFieldExtensions_1.F.analytic_polynomial_bound_2 → AnalyticFieldExtensions_1.F.analytic_polynomial_bound_1 → AnalyticFieldExtensions_1.F.analytic_polynomial_condition_6 → AnalyticFieldExtensions_1.F.specialization_growth_one_and_coordinates →
    AnalyticFieldExtensions_1.F.analytic_elimination_condition → analytic_polynomial_comparison_3

theorem projective_image_growth_1 (polynomial_bound_by_sixth_power : analytic_polynomial_extension_8) (lift_compatibility_of_intertwining : analytic_polynomial_comparison_3) (pf : analytic_polynomial_regularity_1) (pc : analytic_polynomial_estimate_2) {n k c c' : ℕ}
    (pr : Fin c → Fin n × Fin n) (IndependentResidueFamily : Finset (MvPolynomial (complex_embedding_condition n k) ℂ)) (T : ℕ → ℝ)
    (a : ℕ → Fin c' → Fin k → ℤ) : projective_image_growth_condition_1 (projective_image_criterion_of_integer_coeffs pr IndependentResidueFamily T a) T := by
  intro S g hT hR hB hM Pm δ exists_weighted_homogeneous_monic_relation h_mem_816
  obtain ⟨S1, σ, hs1, hB1, hσ, h_loc_10208, hL⟩ := polynomial_bound_by_sixth_power pf n k c c' pr IndependentResidueFamily T a S g hT hR hB hM
  have h_loc_5482 : AnalyticFieldExtensions_1.GL.Loc T S1 = AnalyticFieldExtensions_1.GL.Loc T S := hM S1 hs1 hB1
  obtain ⟨paired_coordinate_locus_1, DifferentialGeneratingSystem, det_eq_weight_two_minor, submodule_independence, hF, -⟩ := lift_compatibility_of_intertwining pf pc n k c c' pr IndependentResidueFamily T a S1 g σ hT (power_series_condition_restrict hR hs1) hB1
    hσ h_loc_10208 (fun j hj => hL j (by rwa [h_loc_5482] at hj)) Pm δ exists_weighted_homogeneous_monic_relation (fun e => power_series_condition_restrict (h_mem_816 e) hs1)
  refine ⟨paired_coordinate_locus_1, DifferentialGeneratingSystem, fun m => (det_eq_weight_two_minor m).trans (hs1 m), submodule_independence, ?_⟩
  rw [← h_loc_5482]
  exact hF

theorem polynomial_bound_of_intertwining (exists_ring_maps_with_nilpotent_images : AnalyticFieldExtensions_1.F.integral_lift_analytic_polynomial_hypothesis) (adjoint_commutator_estimate : AnalyticFieldExtensions_1.B.section_derivative_analytic_chart_condition) (pf : analytic_polynomial_regularity_1) (pc : analytic_polynomial_estimate_2) (desc : intermediate_field_boundedness)
    (st : analytic_condition_of_special_linear_exclusion) (h1 : analytic_polynomial_hypothesis_3) (h2 : analytic_polynomial_estimate_7) (h3 : exponent_relation_of_polynomial_vanishing) (polynomial_bound_by_sixth_power : analytic_polynomial_extension_8) (lift_compatibility_of_intertwining : analytic_polynomial_comparison_3) : affine_relation_analytic_polynomial_condition :=
  st fun _ _ _ _ pr IndependentResidueFamily T a S g hT hR hB =>
    desc (projective_image_criterion_of_integer_coeffs pr IndependentResidueFamily T a) T (affine_relations_of_residue_family h1 h2 h3 pr IndependentResidueFamily T a) exists_ring_maps_with_nilpotent_images adjoint_commutator_estimate pf pc
      (projective_image_growth_1 polynomial_bound_by_sixth_power lift_compatibility_of_intertwining pf pc pr IndependentResidueFamily T a) S g hT hR hB

def analytic_growth_condition_23 : Prop :=
  AnalyticFieldExtensions_1.F.integral_lift_analytic_polynomial_hypothesis → AnalyticFieldExtensions_1.B.section_derivative_analytic_chart_condition → analytic_polynomial_regularity_1 → analytic_polynomial_estimate_2 → AnalyticFieldExtensions_1.GL.exists_compatible_analytic_scale → pullback_special_linear_condition → analytic_polynomial_vanishing → level_subgroup → analytic_polynomial_estimate_12 → analytic_polynomial_uniformity →
    polynomial_vanishing_specialization_condition → analytic_exponent_condition → affine_relation_analytic_regularity_condition → projective_growth_of_affine_relations → exponential_coordinate_list → analytic_condition_of_special_linear_exclusion → analytic_polynomial_hypothesis_3 → analytic_polynomial_estimate_7 → exponent_relation_of_polynomial_vanishing → analytic_polynomial_extension_8 → analytic_polynomial_comparison_3 → affine_relation_analytic_polynomial_condition

theorem analytic_polynomial_estimate : analytic_growth_condition_23 := by
  intro exists_ring_maps_with_nilpotent_images adjoint_commutator_estimate pf pc n1 h_arg_11662 h_arg_8321 level_subgroup_of_matrix_and_polynomial h_le_1435 h_arg_11917 h_le_1320 h_loc_17596 h_arg_10708 li exists_affine_fourth_power_repr st h1 h2 h3 polynomial_bound_by_sixth_power lift_compatibility_of_intertwining
  exact polynomial_bound_of_intertwining exists_ring_maps_with_nilpotent_images adjoint_commutator_estimate pf pc (analytic_extension_of_exponential_coordinates n1 h_arg_11662 h_arg_8321 level_subgroup_of_matrix_and_polynomial h_le_1435 h_arg_11917 h_le_1320 h_loc_17596 h_arg_10708 li exists_affine_fourth_power_repr) st h1 h2 h3 polynomial_bound_by_sixth_power lift_compatibility_of_intertwining

end

end AnalyticFieldExtensions_1.AnalyticFamilies
