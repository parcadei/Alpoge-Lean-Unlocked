import P.AnalyticPolynomialHypothesisHolds_M48650
import P.MemPullIff_M54660
import P.ExponentialCoordinateListHolds_M73286
import P.LocalExponentMono_M38864
import P.PolynomialExpressionBoundMapOfMonomial_M54694

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SiegelGeometry.Count_1.D

noncomputable section

open Filter Topology AnalyticFieldExtensions_1.F AnalyticFieldExtensions_1.AnalyticFamilies AnalyticFieldExtensions_1.AnalyticFamilies.AnalyticContinuation AnalyticFieldExtensions_1.AnalyticFamilies.AnalyticExtensions_1

def projective_image_local_pair_relations (M : ProjectiveImageCriterion) (m : ℕ) (p : Fin M.K → ℂ) : Prop :=
  ∃ d₀ : M.ι → ℤ, M.PairedRepresentationBounds m d₀ p ∧ SiegelGeometry.Count_1.Germ (M.CanonicalAnticommutationRelations m) d₀ p

def specialization_growth_condition_1 (M : ProjectiveImageCriterion) (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) : Prop :=
  power_series_evaluation_condition S (fun m x => M.PairedRepresentationBounds m (g m x) x.1 ∧ ¬ projective_image_local_pair_relations M m x.1)

structure ProjectiveRelationLaws (M : ProjectiveImageCriterion) : Prop where
  eq_zero_iff_of_rel : ∀ (m : ℕ) (d : M.ι → ℂ) (ζ : Fin M.K → ℂ), M.CanonicalAnticommutationRelations m d ζ →
    ∀ l : M.L, MvPolynomial.eval d (M.R l m ζ) = 0
  swap : ∀ (m : ℕ) (d d' : M.ι → ℤ) (ζ ζ' : Fin M.K → ℂ), M.PairedRepresentationBounds m d ζ → M.PairedRepresentationBounds m d' ζ' →
    (∀ l : M.L, MvPolynomial.eval (nat_matrix_cast d') (M.R l m ζ) = 0) → M.PairedRepresentationBounds m d' ζ

structure SpecializationEmbeddingConditions {M : ProjectiveImageCriterion} (DifferentialGeneratingSystem : EmbeddingParameters M) (T : ℕ → ℝ) (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M)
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
  encode : ∀ᶠ m in IrreducibleChartCriterion, ∀ x₀ ∈ DifferentialGeneratingSystem.induced_specialization S m, ∀ᶠ x in 𝓝 x₀, (∀ i, DifferentialGeneratingSystem.f i m x = 0) →
    DifferentialGeneratingSystem.h m x = DifferentialGeneratingSystem.h m x₀ → M.CanonicalAnticommutationRelations m (DifferentialGeneratingSystem.quartic_coordinate m x) (DifferentialGeneratingSystem.zeta m x)
  eq_of_coefficient_map_eq : ∀ᶠ m in IrreducibleChartCriterion, ∀ x₀ ∈ DifferentialGeneratingSystem.induced_specialization S m, ∀ᶠ x in 𝓝 x₀, (∀ i, DifferentialGeneratingSystem.f i m x = 0) →
    DifferentialGeneratingSystem.h m x = DifferentialGeneratingSystem.h m x₀ → DifferentialGeneratingSystem.quartic_coordinate m x = DifferentialGeneratingSystem.quartic_coordinate m x₀ → DifferentialGeneratingSystem.zeta m x = DifferentialGeneratingSystem.zeta m x₀ → x = x₀

def projective_image_growth_condition_1 (M : ProjectiveImageCriterion) (T : ℕ → ℝ) : Prop :=
  ∀ (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M), AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T → specialization_growth_condition_1 M S g → ContainsSpecialLinear_1 T S → AnalyticFieldExtensions_1.GL.analytic_scale_condition T S →
    ∀ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, power_series_evaluation_condition S (fun m x => MvPolynomial.eval (nat_matrix_cast (g m x)) (Pm e m) = 0)) →
    ∃ (S' : UltrafilterSpecialization M.K 0) (DifferentialGeneratingSystem : EmbeddingParameters M), presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ SpecializationEmbeddingConditions DifferentialGeneratingSystem T S' g (AnalyticFieldExtensions_1.GL.Loc T S) Pm

def pullback_special_linear_condition : Prop :=
  ∀ (M : ProjectiveImageCriterion) (T : ℕ → ℝ) (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (DifferentialGeneratingSystem : EmbeddingParameters M),
    AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T → SpecializationEmbeddingConditions DifferentialGeneratingSystem T S g Λ Pm →
    (ContainsSpecialLinear_1 T S → ContainsSpecialLinear_1 T (DifferentialGeneratingSystem.induced_specialization S)) ∧
    (∀ (k : ℕ) (h_loc_19206 : Fin k → M.ι), power_series_evaluation_condition (DifferentialGeneratingSystem.induced_specialization S) (coordinate_threshold_condition T (DifferentialGeneratingSystem.eg ∘ h_loc_19206))) ∧
    ∀ S' : UltrafilterSpecialization DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, presentation_transform_compatible S' (DifferentialGeneratingSystem.induced_specialization S) → ContainsSpecialLinear_1 T S' →
      presentation_transform_compatible (DifferentialGeneratingSystem.pull S S') S ∧ ContainsSpecialLinear_1 T (DifferentialGeneratingSystem.pull S S')

def analytic_polynomial_vanishing : Prop :=
  ∀ (M : ProjectiveImageCriterion) (T : ℕ → ℝ) (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (DifferentialGeneratingSystem : EmbeddingParameters M),
    AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T → SpecializationEmbeddingConditions DifferentialGeneratingSystem T S g Λ Pm → ∀ S' : UltrafilterSpecialization DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, presentation_transform_compatible S' (DifferentialGeneratingSystem.induced_specialization S) → specialization_growth_condition T S' →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ AnalyticFieldExtensions_1.GL.Loc T (DifferentialGeneratingSystem.pull S S')

def analytic_exponent_condition : Prop :=
  ∀ (M : ProjectiveImageCriterion) (T : ℕ → ℝ) (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (DifferentialGeneratingSystem : EmbeddingParameters M),
    AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T → SpecializationEmbeddingConditions DifferentialGeneratingSystem T S g Λ Pm → ∀ (k : ℕ) (h_loc_19206 : Fin k → M.ι), Function.Injective h_loc_19206 →
    ∀ S' : UltrafilterSpecialization DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, presentation_transform_compatible S' (DifferentialGeneratingSystem.induced_specialization S) →
    (∃ Dg : ℕ, ∀ᶠ m in IrreducibleChartCriterion, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (DifferentialGeneratingSystem.eg (h_loc_19206 i))) G = 0) →
    finite_specialization_condition_1 (DifferentialGeneratingSystem.pull S S') g (Finset.univ.image h_loc_19206)

def level_subgroup : Prop :=
  ∀ (M : ProjectiveImageCriterion) (T : ℕ → ℝ) (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (DifferentialGeneratingSystem : EmbeddingParameters M), SpecializationEmbeddingConditions DifferentialGeneratingSystem T S g Λ Pm →
    ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ S m, M.PairedRepresentationBounds m (g m x) x.1 → ∀ y : ℂ → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, AnalyticAt ℂ y 0 → y 0 = DifferentialGeneratingSystem.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, DifferentialGeneratingSystem.f i m (y s) = 0) ∧ DifferentialGeneratingSystem.h m (y s) = DifferentialGeneratingSystem.h m (DifferentialGeneratingSystem.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), DifferentialGeneratingSystem.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![DifferentialGeneratingSystem.quartic_coordinate m (y s) e, DifferentialGeneratingSystem.quartic_coordinate m (y s) e'] H = 0) →
      projective_image_local_pair_relations M m x.1

def analytic_polynomial_estimate_12 : Prop :=
  level_subgroup → ∀ (M : ProjectiveImageCriterion) (T : ℕ → ℝ) (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (DifferentialGeneratingSystem : EmbeddingParameters M) (k : ℕ) (h_loc_19206 : Fin k → M.ι),
    AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T → specialization_growth_condition_1 M S g → SpecializationEmbeddingConditions DifferentialGeneratingSystem T S g Λ Pm → finite_specialization_condition S g Pm (Finset.univ.image h_loc_19206) →
    ∀ S' : UltrafilterSpecialization DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, presentation_transform_compatible S' (DifferentialGeneratingSystem.induced_specialization S) → ContainsSpecialLinear_1 T S' →
      power_series_evaluation_condition S' (AnalyticFieldExtensions_1.GL.exists_regular_analytic_arc_in_fiber DifferentialGeneratingSystem.f DifferentialGeneratingSystem.h (DifferentialGeneratingSystem.eg ∘ h_loc_19206)) → False

def analytic_polynomial_uniformity : Prop :=
  AnalyticFieldExtensions_1.B.section_derivative_analytic_chart_condition → level_subgroup → analytic_polynomial_regularity_1 → ∀ (M : ProjectiveImageCriterion) (T : ℕ → ℝ) (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (DifferentialGeneratingSystem : EmbeddingParameters M) (k : ℕ)
    (h_loc_19206 : Fin k → M.ι) (δ : ℕ), ProjectiveRelationLaws M → 1 ≤ k → Function.Injective h_loc_19206 → AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T →
    specialization_growth_condition_1 M S g → SpecializationEmbeddingConditions DifferentialGeneratingSystem T S g Λ Pm → finite_specialization_condition S g Pm (Finset.univ.image h_loc_19206) → 1 ≤ δ →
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

section frame

variable {M : ProjectiveImageCriterion} {T : ℕ → ℝ} {S : UltrafilterSpecialization M.K 0} {g : projective_image_data M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {DifferentialGeneratingSystem : EmbeddingParameters M}

theorem card_induced_specialization_1 (hF : SpecializationEmbeddingConditions DifferentialGeneratingSystem T S g Λ Pm) (m : ℕ) : (DifferentialGeneratingSystem.induced_specialization S m).card = (S m).card := by
  classical
  unfold EmbeddingParameters.induced_specialization
  convert Finset.card_image_of_injOn (hF.inj m)

theorem embedded_generator_expansion (hF : SpecializationEmbeddingConditions DifferentialGeneratingSystem T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (e : M.ι) :
    nat_matrix_cast (g m x) e = (DifferentialGeneratingSystem.symmetric_shear_conjugation m e : ℂ) + ((T m : ℝ) : ℂ) * (DifferentialGeneratingSystem.emb m x).1 (DifferentialGeneratingSystem.eg e) := by
  rw [← hF.embedding_eval_eq m x hx]
  exact hF.coordinate_eq_affine m _ e

theorem theta_coordinate_eq_sum (hF : SpecializationEmbeddingConditions DifferentialGeneratingSystem T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (i : Fin DifferentialGeneratingSystem.ℓ) :
    (DifferentialGeneratingSystem.emb m x).2 i = ∑ j, ((DifferentialGeneratingSystem.ThetaOrbitSeparation i j : ℚ) : ℂ) * x.1 j := by
  rw [hF.coeff_derivative_recurrence m (DifferentialGeneratingSystem.emb m x), hF.zeta_emb_eq_fst m x hx]

end frame

theorem analytic_family_polynomial_condition : pullback_special_linear_condition := by
  intro M T S g Λ Pm DifferentialGeneratingSystem hT hF
  refine ⟨fun hB => ?_, fun k h_loc_19206 => ?_, fun S' hS' hB' =>
    ⟨fun m x hx => (mem_pull_iff_1.mp hx).1, ?_⟩⟩
  · obtain ⟨η, hη, h⟩ := hB
    refine ⟨η, hη, h.mono fun m hm => ?_⟩
    rw [card_induced_specialization_1 hF m]
    exact hm
  · refine Filter.Eventually.of_forall fun m y hy => ?_
    obtain ⟨x, hx, rfl⟩ := mem_specialization_iff_1.mp hy
    intro i
    refine ⟨g m x (h_loc_19206 i) - DifferentialGeneratingSystem.symmetric_shear_conjugation m (h_loc_19206 i), ?_⟩
    have h1 := embedded_generator_expansion hF hx (h_loc_19206 i)
    have h2 : nat_matrix_cast (g m x) (h_loc_19206 i) = ((g m x (h_loc_19206 i) : ℤ) : ℂ) := rfl
    rw [h2] at h1
    simp only [Function.comp_apply]
    push_cast
    linear_combination -h1
  · obtain ⟨η, hη, h⟩ := hB'
    refine ⟨η, hη, h.mono fun m hm => hm.trans ?_⟩
    exact_mod_cast card_le_card_pull_1 hS' m

theorem analytic_family_degree_bound : analytic_polynomial_vanishing := by
  intro M T S g Λ Pm DifferentialGeneratingSystem hT hF S' hS' hW
  obtain ⟨κ, hκ, hw⟩ := hW
  refine ⟨∑ i, κ i • DifferentialGeneratingSystem.ThetaOrbitSeparation i, hF.rational_sum_not_mem_lattice κ hκ, ?_⟩
  rw [eventually_imaginary_sum_near_constant]
  intro η hη
  refine ⟨4 / η ^ 2, ?_⟩
  filter_upwards [hw] with m hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨hxS, h_loc_1283⟩ := mem_pull_iff_1.mp hx
  have e1 : (∑ i, ((κ i : ℚ) : ℂ) * (DifferentialGeneratingSystem.emb m x).2 i) =
      ∑ j, (((∑ i, κ i • DifferentialGeneratingSystem.ThetaOrbitSeparation i) j : ℚ) : ℂ) * x.1 j := by
    simp only [theta_coordinate_eq_sum hF hxS, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := hc _ h_loc_1283
  rw [e1, im_sum_rat_mul] at h3
  exact h3.trans (log_sq_le_power (hT.2 m) hη)

theorem analytic_family_coordinate_condition : analytic_exponent_condition := by
  intro M T S g Λ Pm DifferentialGeneratingSystem hT hF k h_loc_19206 blo_104 S' hS' hrel
  obtain ⟨Dg, hG⟩ := hrel
  refine ⟨Dg, ?_⟩
  filter_upwards [hG] with m hm
  obtain ⟨G, hne_106, h_loc_19712, h_loc_3456⟩ := hm
  have hTm : ((T m : ℝ) : ℂ) ≠ 0 := by
    have h1 := hT.2 m
    exact_mod_cast (by linarith : T m ≠ 0)
  let σ : Fin k → MvPolynomial M.ι ℂ := fun i =>
    (MvPolynomial.X (h_loc_19206 i) - MvPolynomial.C ((DifferentialGeneratingSystem.symmetric_shear_conjugation m (h_loc_19206 i) : ℤ) : ℂ)) *
      MvPolynomial.C (((T m : ℝ) : ℂ)⁻¹)
  have hσ : ∀ (a : M.ι → ℂ) (i : Fin k),
      MvPolynomial.eval a (σ i) = (a (h_loc_19206 i) - ((DifferentialGeneratingSystem.symmetric_shear_conjugation m (h_loc_19206 i) : ℤ) : ℂ)) * ((T m : ℝ) : ℂ)⁻¹ := by
    intro a i
    simp only [σ, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hcan : ∀ (u y : ℂ), (u + ((T m : ℝ) : ℂ) * y - u) * ((T m : ℝ) : ℂ)⁻¹ = y := by
    intro u y
    rw [add_sub_cancel_left, mul_comm, ← mul_assoc, inv_mul_cancel₀ hTm, one_mul]
  refine ⟨MvPolynomial.bind₁ σ G, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hne_106
    apply MvPolynomial.funext
    intro b
    have h1 := congrArg (MvPolynomial.eval (Function.extend h_loc_19206
      (fun i => ((DifferentialGeneratingSystem.symmetric_shear_conjugation m (h_loc_19206 i) : ℤ) : ℂ) + ((T m : ℝ) : ℂ) * b i) 0)) h0
    rw [eval_bind, map_zero] at h1
    rw [map_zero, ← h1]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, blo_104.extend_apply, hcan]
  · intro v wed_100
    have h1 := MvPolynomial.vars_bind₁ σ G wed_100
    rw [Finset.mem_biUnion] at h1
    obtain ⟨i, -, hi⟩ := h1
    have h2 := vars_affine_factor_subset (h_loc_19206 i) _ _ hi
    rw [Finset.mem_singleton] at h2
    rw [h2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · exact (total_degree_bind_linear_le σ (fun i => total_degree_affine_factor_le_one _ _ _) G).trans h_loc_19712
  · intro x hx
    obtain ⟨hxS, h_loc_1283⟩ := mem_pull_iff_1.mp hx
    rw [eval_bind, ← h_loc_3456 _ h_loc_1283]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, embedded_generator_expansion hF hxS, hcan]

theorem analytic_level_subgroup : level_subgroup := by
  intro M T S g Λ Pm DifferentialGeneratingSystem hF
  obtain ⟨C, hz⟩ := hF.eventually_exists_chart
  filter_upwards [hF.encode, hz] with m h_le_2274 h_le_1494
  obtain ⟨h_loc_1633, to_laurent_series, hζ, -⟩ := h_le_1494
  intro x hx hgd y hy hy0 exi_115 hnc hH
  have hx' : DifferentialGeneratingSystem.emb m x ∈ DifferentialGeneratingSystem.induced_specialization S m := Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (DifferentialGeneratingSystem.emb m x)) := by
    rw [← hy0]
    exact hy.continuousAt.tendsto
  refine ⟨g m x, hgd, fun s => DifferentialGeneratingSystem.quartic_coordinate m (y s), fun s => DifferentialGeneratingSystem.zeta m (y s), ?_, ?_, ?_, ?_, hnc, ?_, hH⟩
  · refine AnalyticAt.pi fun e => ?_
    have e1 : (fun s => DifferentialGeneratingSystem.quartic_coordinate m (y s) e) = fun s =>
        (DifferentialGeneratingSystem.symmetric_shear_conjugation m e : ℂ) + ((T m : ℝ) : ℂ) * (y s).1 (DifferentialGeneratingSystem.eg e) :=
      funext fun s => hF.coordinate_eq_affine m _ e
    rw [e1]
    exact analyticAt_const.add (analyticAt_const.mul (analytic_at_coordinate_1 _ hy))
  · have e1 : (fun s => DifferentialGeneratingSystem.zeta m (y s)) = fun s => h_loc_1633 + to_laurent_series (y s) :=
      funext fun s => hζ (y s)
    rw [e1]
    exact analyticAt_const.add (analytic_at_linear_map_comp_1 to_laurent_series hy)
  · show DifferentialGeneratingSystem.zeta m (y 0) = x.1
    rw [hy0, hF.zeta_emb_eq_fst m x hx]
  · show DifferentialGeneratingSystem.quartic_coordinate m (y 0) = nat_matrix_cast (g m x)
    rw [hy0, hF.embedding_eval_eq m x hx]
  · filter_upwards [ht.eventually (h_le_2274 _ hx'), exi_115] with s h1 h2
    exact h1 h2.1 h2.2

section frame

variable {M : ProjectiveImageCriterion} {T : ℕ → ℝ} {S : UltrafilterSpecialization M.K 0} {g : projective_image_data M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {DifferentialGeneratingSystem : EmbeddingParameters M}

theorem analytic_at_quartic_coordinate {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (hF : SpecializationEmbeddingConditions DifferentialGeneratingSystem T S g Λ Pm)
    (m : ℕ) {u : W → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ} {w : W} (hu : AnalyticAt ℂ u w) (e : M.ι) :
    AnalyticAt ℂ (fun s => DifferentialGeneratingSystem.quartic_coordinate m (u s) e) w := by
  have eval_product_coeff_relation : (fun s => DifferentialGeneratingSystem.quartic_coordinate m (u s) e) =
      fun s => (DifferentialGeneratingSystem.symmetric_shear_conjugation m e : ℂ) + ((T m : ℝ) : ℂ) * (u s).1 (DifferentialGeneratingSystem.eg e) :=
    funext fun s => hF.coordinate_eq_affine m _ e
  rw [eval_product_coeff_relation]
  exact analyticAt_const.add (analyticAt_const.mul (analytic_at_coordinate_3 _ hu))

theorem exists_local_solution_curve (hF : SpecializationEmbeddingConditions DifferentialGeneratingSystem T S g Λ Pm) :
    ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ S m, ∀ y : ℂ → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, ContinuousAt y 0 → y 0 = DifferentialGeneratingSystem.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, DifferentialGeneratingSystem.f i m (y s) = 0) ∧ DifferentialGeneratingSystem.h m (y s) = DifferentialGeneratingSystem.h m (DifferentialGeneratingSystem.emb m x) ∧
        DifferentialGeneratingSystem.quartic_coordinate m (y s) = DifferentialGeneratingSystem.quartic_coordinate m (DifferentialGeneratingSystem.emb m x) ∧ DifferentialGeneratingSystem.zeta m (y s) = DifferentialGeneratingSystem.zeta m (DifferentialGeneratingSystem.emb m x)) →
      ∀ᶠ s in 𝓝 (0 : ℂ), y s = DifferentialGeneratingSystem.emb m x := by
  filter_upwards [hF.eq_of_coefficient_map_eq] with m hm
  intro x hx y hy hy0 exi_115
  have hx' : DifferentialGeneratingSystem.emb m x ∈ DifferentialGeneratingSystem.induced_specialization S m := by
    unfold EmbeddingParameters.induced_specialization
    exact Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (DifferentialGeneratingSystem.emb m x)) := by
    rw [← hy0]
    exact hy.tendsto
  filter_upwards [ht.eventually (hm _ hx'), exi_115] with s hs1 det_eq_weight_two_minor
  exact hs1 det_eq_weight_two_minor.1 det_eq_weight_two_minor.2.1 det_eq_weight_two_minor.2.2.1 det_eq_weight_two_minor.2.2.2

theorem specialization_local_embedding (hF : SpecializationEmbeddingConditions DifferentialGeneratingSystem T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (h_loc_19206 : Fin k → M.ι) (hinj : Function.Injective h_loc_19206) (y : ℂ → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ)
    (v : Fin k → ℂ)
    (h_loc_14162 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, DifferentialGeneratingSystem.f i m (y s) = 0) ∧
      ∀ i, (y s).1 (DifferentialGeneratingSystem.eg (h_loc_19206 i)) = (DifferentialGeneratingSystem.emb m x).1 (DifferentialGeneratingSystem.eg (h_loc_19206 i)) + s * v i)
    (hLc : ∀ j, j ∉ Finset.univ.image h_loc_19206 → (Pm j m).vars ⊆ insert j (Finset.univ.image h_loc_19206) ∧
      MvPolynomial.eval (nat_matrix_cast (g m x)) (coordinate_derivative_1 j (Pm j m)) ≠ 0)
    (e : M.ι) : ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, DifferentialGeneratingSystem.quartic_coordinate m (y s) e] P = 0 := by
  classical
  set complex_block_matrix := Finset.univ.image h_loc_19206 with h_loc_16021
  set c := DifferentialGeneratingSystem.quartic_coordinate m (DifferentialGeneratingSystem.emb m x) with hc
  have hcx : c = nat_matrix_cast (g m x) := by rw [hc, hF.embedding_eval_eq m x hx]
  let β : M.ι → ℂ := fun e' =>
    if h : ∃ i, h_loc_19206 i = e' then ((T m : ℝ) : ℂ) * v h.choose else 0
  have hβ : ∀ i, β (h_loc_19206 i) = ((T m : ℝ) : ℂ) * v i := by
    intro i
    have h : ∃ i', h_loc_19206 i' = h_loc_19206 i := ⟨i, rfl⟩
    simp only [β, dif_pos h]
    rw [hinj h.choose_spec]
  have blo_104 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ e' ∈ complex_block_matrix, DifferentialGeneratingSystem.quartic_coordinate m (y s) e' = c e' + β e' * s := by
    filter_upwards [h_loc_14162] with s hs
    intro e' lie_bracket_eq_zero_of_ne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 lie_bracket_eq_zero_of_ne
    rw [hc, hF.coordinate_eq_affine, hF.coordinate_eq_affine, hs.2 i, hβ]
    ring
  by_cases he : e ∈ complex_block_matrix
  · refine ⟨MvPolynomial.X 1 - MvPolynomial.C (c e) - MvPolynomial.C (β e) * MvPolynomial.X 0,
      ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.eval ![0, c e + 1]) h0
      simp at h1
    · filter_upwards [blo_104] with s hs
      simp [hs e he]
  · obtain ⟨h_mem_558, hlc⟩ := hLc e he
    let ψ : M.ι → MvPolynomial (Fin 2) ℂ := fun e' =>
      if e' = e then MvPolynomial.X 1 else MvPolynomial.C (c e') + MvPolynomial.C (β e') * MvPolynomial.X 0
    refine ⟨MvPolynomial.aeval ψ (Pm e m), ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.aeval (R := ℂ) ![(0 : Polynomial ℂ), Polynomial.X]) h0
      rw [aeval_substitution_2, map_zero] at h1
      have e2 : (fun e' => MvPolynomial.aeval ![(0 : Polynomial ℂ), Polynomial.X] (ψ e')) =
          fun e' => if e' = e then (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e') := by
        funext e'
        by_cases h : e' = e
        · simp [ψ, h]
        · simp [ψ, h]
      rw [e2] at h1
      apply hlc
      rw [← hcx, ← coeff_specialize_degree_of, h1, Polynomial.coeff_zero]
    · filter_upwards [h_loc_14162, blo_104] with s hs hJs
      rw [eval_aeval_1]
      obtain ⟨i0, mul_vec_mem_kernel⟩ := hF.exists_generator_eval_eq e
      rw [← hs.1 i0, mul_vec_mem_kernel]
      apply eval_eq_of_eq_on_vars
      intro e' lie_bracket_eq_zero_of_ne
      rcases Finset.mem_insert.1 (h_mem_558 lie_bracket_eq_zero_of_ne) with h | h
      · subst h
        simp [ψ]
      · by_cases h' : e' = e
        · subst h'
          simp [ψ]
        · simp only [ψ, if_neg h']
          rw [hJs e' h]
          simp [mul_comm]

theorem analytic_presentation_bound (hF : SpecializationEmbeddingConditions DifferentialGeneratingSystem T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (h_loc_19206 : Fin k → M.ι) (hinj : Function.Injective h_loc_19206) (Θ : (Fin k → ℂ) → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ)
    (hΘ : AnalyticAt ℂ Θ 0) (h_le_3767 : Θ 0 = DifferentialGeneratingSystem.emb m x)
    (h_arg_4572 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, DifferentialGeneratingSystem.f i m (Θ v) = 0) ∧
      DifferentialGeneratingSystem.h m (Θ v) = DifferentialGeneratingSystem.h m (DifferentialGeneratingSystem.emb m x) ∧
      ∀ i, (Θ v).1 (DifferentialGeneratingSystem.eg (h_loc_19206 i)) = (DifferentialGeneratingSystem.emb m x).1 (DifferentialGeneratingSystem.eg (h_loc_19206 i)) + v i)
    (hLc : ∀ j, j ∉ Finset.univ.image h_loc_19206 → (Pm j m).vars ⊆ insert j (Finset.univ.image h_loc_19206) ∧
      MvPolynomial.eval (nat_matrix_cast (g m x)) (coordinate_derivative_1 j (Pm j m)) ≠ 0)
    (h_arg_4664 : ∃ (h_loc_1633 : Fin M.K → ℂ) (to_laurent_series : X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, DifferentialGeneratingSystem.zeta m x = h_loc_1633 + to_laurent_series x)
    (h_arg_5606 : ∀ y : ℂ → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, AnalyticAt ℂ y 0 → y 0 = DifferentialGeneratingSystem.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, DifferentialGeneratingSystem.f i m (y s) = 0) ∧ DifferentialGeneratingSystem.h m (y s) = DifferentialGeneratingSystem.h m (DifferentialGeneratingSystem.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), DifferentialGeneratingSystem.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![DifferentialGeneratingSystem.quartic_coordinate m (y s) e, DifferentialGeneratingSystem.quartic_coordinate m (y s) e'] H = 0) →
      projective_image_local_pair_relations M m x.1)
    (hnA : ¬ projective_image_local_pair_relations M m x.1) :
    ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), DifferentialGeneratingSystem.zeta m (Θ v) = x.1 := by
  obtain ⟨h_loc_1633, to_laurent_series, hζ⟩ := h_arg_4664
  by_contra hnc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΘ.eventually_analyticAt.and h_arg_4572)
  have hex : ∃ v ∈ Metric.ball (0 : Fin k → ℂ) (ε / 2), DifferentialGeneratingSystem.zeta m (Θ v) ≠ x.1 := by
    by_contra h
    push Not at h
    exact hnc (Metric.eventually_nhds_iff_ball.2 ⟨ε / 2, by linarith, h⟩)
  obtain ⟨v, wed_100, bounded_specialize_integer_variables⟩ := hex
  let y : ℂ → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ := fun s => Θ (s • v)
  have hmem : ∀ s ∈ Metric.ball (0 : ℂ) 2, s • v ∈ Metric.ball (0 : Fin k → ℂ) ε := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs wed_100 ⊢
    rw [norm_smul]
    nlinarith [norm_nonneg s, norm_nonneg v]
  have hyA : ∀ s ∈ Metric.ball (0 : ℂ) 2, AnalyticAt ℂ y s := fun s hs =>
    AnalyticAt.comp (g := Θ) (f := fun s : ℂ => s • v) (hball _ (hmem s hs)).1
      (analyticAt_id.smul analyticAt_const)
  have hy0 : y 0 = DifferentialGeneratingSystem.emb m x := by simp [y, h_le_3767]
  have coefficient_linear_map_3 : Tendsto (fun s : ℂ => s • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun s : ℂ => s • v := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  have h_loc_14162 := coefficient_linear_map_3.eventually h_arg_4572
  have h_loc_9149 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := Metric.mem_ball_self (by norm_num)
  apply hnA
  refine h_arg_5606 y (hyA 0 h_loc_9149) hy0 (h_loc_14162.mono fun s hs => ⟨hs.1, hs.2.1⟩) ?_ ?_
  · intro bounded_integral_weighted_coeff
    have h_analytic_18 : AnalyticOnNhd ℂ (fun s => DifferentialGeneratingSystem.zeta m (y s)) (Metric.ball 0 2) := by
      intro s hs
      have e : (fun s => DifferentialGeneratingSystem.zeta m (y s)) = fun s => h_loc_1633 + to_laurent_series (y s) := funext fun s => hζ _
      rw [e]
      exact analyticAt_const.add (analytic_at_linear_map_comp to_laurent_series (hyA s hs))
    have h_loc_5482 := h_analytic_18.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 2).isPreconnected h_loc_9149 bounded_integral_weighted_coeff
    have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]
      norm_num
    apply bounded_specialize_integer_variables
    have := h_loc_5482 h1
    simpa [y] using this
  · intro e e'
    have h_loc_21078 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, DifferentialGeneratingSystem.f i m (y s) = 0) ∧
        ∀ i, (y s).1 (DifferentialGeneratingSystem.eg (h_loc_19206 i)) = (DifferentialGeneratingSystem.emb m x).1 (DifferentialGeneratingSystem.eg (h_loc_19206 i)) + s * v i := by
      filter_upwards [h_loc_14162] with s hs
      refine ⟨hs.1, fun i => ?_⟩
      have := hs.2.2 i
      simpa [y] using this
    obtain ⟨P, hP, hPe⟩ := specialization_local_embedding hF m x hx k h_loc_19206 hinj y v h_loc_21078 hLc e
    obtain ⟨Q, hQ, hQe⟩ := specialization_local_embedding hF m x hx k h_loc_19206 hinj y v h_loc_21078 hLc e'
    exact eventually_eq_of_polynomial_relations (analytic_at_quartic_coordinate hF m (hyA 0 h_loc_9149) e) (analytic_at_quartic_coordinate hF m (hyA 0 h_loc_9149) e') hP hQ hPe hQe

theorem differential_system_condition_1 (hM : ProjectiveRelationLaws M) (hF : SpecializationEmbeddingConditions DifferentialGeneratingSystem T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m)
    (k : ℕ) (h_loc_19206 : Fin k → M.ι) (hinj : Function.Injective h_loc_19206) (hTm : T m ≠ 0)
    (Θ : (Fin k → ℂ) → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ) (hΘ : AnalyticAt ℂ Θ 0) (h_le_3767 : Θ 0 = DifferentialGeneratingSystem.emb m x)
    (h_arg_4572 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, DifferentialGeneratingSystem.f i m (Θ v) = 0) ∧
      DifferentialGeneratingSystem.h m (Θ v) = DifferentialGeneratingSystem.h m (DifferentialGeneratingSystem.emb m x) ∧
      ∀ i, (Θ v).1 (DifferentialGeneratingSystem.eg (h_loc_19206 i)) = (DifferentialGeneratingSystem.emb m x).1 (DifferentialGeneratingSystem.eg (h_loc_19206 i)) + v i)
    (bounded_integral_weighted_coeff : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), DifferentialGeneratingSystem.zeta m (Θ v) = x.1)
    (h_le_2274 : ∀ᶠ x'' in 𝓝 (DifferentialGeneratingSystem.emb m x), (∀ i, DifferentialGeneratingSystem.f i m x'' = 0) →
      DifferentialGeneratingSystem.h m x'' = DifferentialGeneratingSystem.h m (DifferentialGeneratingSystem.emb m x) → M.CanonicalAnticommutationRelations m (DifferentialGeneratingSystem.quartic_coordinate m x'') (DifferentialGeneratingSystem.zeta m x'')) :
    (germ_vanishing_ideal (fun v => DifferentialGeneratingSystem.quartic_coordinate m (Θ v)) 0).IsPrime ∧
    (∀ e, Pm e m ∈ germ_vanishing_ideal (fun v => DifferentialGeneratingSystem.quartic_coordinate m (Θ v)) 0) ∧
    (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ Finset.univ.image h_loc_19206 →
      F ∈ germ_vanishing_ideal (fun v => DifferentialGeneratingSystem.quartic_coordinate m (Θ v)) 0 → F = 0) ∧
    (∀ l, M.R l m x.1 ∈ germ_vanishing_ideal (fun v => DifferentialGeneratingSystem.quartic_coordinate m (Θ v)) 0) ∧
    (∀ F ∈ germ_vanishing_ideal (fun v => DifferentialGeneratingSystem.quartic_coordinate m (Θ v)) 0,
      MvPolynomial.eval (nat_matrix_cast (g m x)) F = 0) := by
  refine ⟨germ_vanishing_ideal_is_prime fun e => analytic_at_quartic_coordinate hF m hΘ e, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨i0, mul_vec_mem_kernel⟩ := hF.exists_generator_eval_eq e
    rw [mem_germ_ideal_iff_eventually_zero]
    filter_upwards [h_arg_4572] with v wed_100
    show MvPolynomial.eval (DifferentialGeneratingSystem.quartic_coordinate m (Θ v)) (Pm e m) = 0
    rw [← mul_vec_mem_kernel]
    exact wed_100.1 i0
  · intro F h_loc_15202 h_monic_9
    refine period_coordinate_criterion hTm hinj (fun e => (DifferentialGeneratingSystem.symmetric_shear_conjugation m e : ℂ)) (fun e => (DifferentialGeneratingSystem.emb m x).1 (DifferentialGeneratingSystem.eg e))
      ?_ h_loc_15202 h_monic_9
    filter_upwards [h_arg_4572] with v wed_100
    intro i
    show DifferentialGeneratingSystem.quartic_coordinate m (Θ v) (h_loc_19206 i) = (DifferentialGeneratingSystem.symmetric_shear_conjugation m (h_loc_19206 i) : ℂ) +
      ((T m : ℝ) : ℂ) * ((DifferentialGeneratingSystem.emb m x).1 (DifferentialGeneratingSystem.eg (h_loc_19206 i)) + v i)
    rw [hF.coordinate_eq_affine, wed_100.2.2 i]
  · intro l
    rw [mem_germ_ideal_iff_eventually_zero]
    have ht : Tendsto Θ (𝓝 0) (𝓝 (DifferentialGeneratingSystem.emb m x)) := by
      rw [← h_le_3767]
      exact hΘ.continuousAt.tendsto
    filter_upwards [h_arg_4572, bounded_integral_weighted_coeff, ht.eventually h_le_2274] with v wed_100 hz hA
    have hR := hM.eq_zero_iff_of_rel m _ _ (hA wed_100.1 wed_100.2.1) l
    rw [hz] at hR
    exact hR
  · intro F h_monic_9
    have h0 : MvPolynomial.eval (DifferentialGeneratingSystem.quartic_coordinate m (Θ 0)) F = 0 := (mem_germ_ideal_iff_eventually_zero.1 h_monic_9).self_of_nhds
    rw [h_le_3767, hF.embedding_eval_eq m x hx] at h0
    exact h0

end frame

theorem analytic_family_evaluation : analytic_polynomial_estimate_12 := by
  intro integral_extension_eq M T S g Λ Pm DifferentialGeneratingSystem k h_loc_19206 hT h_loc_20917 hF hLc S' hS' contains_special_linear_2 h_loc_4299
  set complex_block_matrix := Finset.univ.image h_loc_19206 with h_loc_16021
  have h_loc_3169 : ∀ᶠ m in IrreducibleChartCriterion, ∀ j : M.ι, j ∉ complex_block_matrix → ((Pm j m).vars ⊆ insert j complex_block_matrix ∧
      ∀ x ∈ S m, MvPolynomial.eval (nat_matrix_cast (g m x)) (coordinate_derivative_1 j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ complex_block_matrix
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨η, -, hcard⟩ := contains_special_linear_2
  obtain ⟨m, h1, h2, h3, h4, h5, abv_100⟩ := ((integral_extension_eq M T S g Λ Pm DifferentialGeneratingSystem hF).and (h_loc_20917.and (h_loc_3169.and
    (h_loc_4299.and (hcard.and (exists_local_solution_curve hF)))))).exists
  have hpos : 0 < ((S' m).card : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) h5
  obtain ⟨x', hx'⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
  have h_loc_10725 := hS' m hx'
  unfold EmbeddingParameters.induced_specialization at h_loc_10725
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 h_loc_10725
  obtain ⟨y, hyA, hy0, h_loc_14963, h_loc_14162⟩ := h4 x' hx'
  subst hxe
  have hyc : ContinuousAt y 0 := hyA.continuousAt
  set c := DifferentialGeneratingSystem.quartic_coordinate m (DifferentialGeneratingSystem.emb m x) with hc
  have hcx : c = nat_matrix_cast (g m x) := by rw [hc, hF.embedding_eval_eq m x hx]
  have h_loc_4879 : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ e ∈ complex_block_matrix, DifferentialGeneratingSystem.quartic_coordinate m (y u) e = c e := by
    filter_upwards [h_loc_14162] with u hu
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    rw [hc, hF.coordinate_eq_affine, hF.coordinate_eq_affine]
    have := congrFun hu.2.2 i
    simp only [Function.comp] at this
    rw [this]
  have h_loc_576 : ∀ e : M.ι, ∀ᶠ u in 𝓝 (0 : ℂ), DifferentialGeneratingSystem.quartic_coordinate m (y u) e = c e := by
    intro e
    by_cases he : e ∈ complex_block_matrix
    · exact h_loc_4879.mono fun u hu => hu e he
    · obtain ⟨h_mem_558, hlc⟩ := h3 e he
      have h_loc_6821 := hlc x hx
      set Q : Polynomial ℂ := MvPolynomial.aeval (fun e' => if e' = e then (Polynomial.X : Polynomial ℂ)
        else Polynomial.C (c e')) (Pm e m) with h_loc_22225
      have hQ : Q ≠ 0 := by
        intro h0
        apply h_loc_6821
        rw [← hcx, ← coeff_specialize_degree_of, ← h_loc_22225, h0, Polynomial.coeff_zero]
      have hφc : ContinuousAt (fun u => DifferentialGeneratingSystem.quartic_coordinate m (y u) e) 0 := by
        have : (fun u => DifferentialGeneratingSystem.quartic_coordinate m (y u) e) =
            fun u => (DifferentialGeneratingSystem.symmetric_shear_conjugation m e : ℂ) + ((T m : ℝ) : ℂ) * (y u).1 (DifferentialGeneratingSystem.eg e) :=
          funext fun u => hF.coordinate_eq_affine m _ e
        rw [this]
        exact continuousAt_const.add (continuousAt_const.mul
          ((continuous_apply _).continuousAt.comp (continuous_fst.continuousAt.comp hyc)))
      have scaled_root_bound : ∀ᶠ u in 𝓝 (0 : ℂ), DifferentialGeneratingSystem.quartic_coordinate m (y u) e ∈ {a : ℂ | Q.IsRoot a} := by
        filter_upwards [h_loc_14162, h_loc_4879] with u hu blo_104
        obtain ⟨i0, mul_vec_mem_kernel⟩ := hF.exists_generator_eval_eq e
        have h0 : MvPolynomial.eval (DifferentialGeneratingSystem.quartic_coordinate m (y u)) (Pm e m) = 0 := by
          rw [← mul_vec_mem_kernel]
          exact hu.1 i0
        show Polynomial.eval _ Q = 0
        rw [← Polynomial.coe_aeval_eq_eval, h_loc_22225, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        rw [← h0, ← MvPolynomial.coe_aeval_eq_eval]
        apply eval_eq_of_eq_on_vars
        intro i hi
        rcases Finset.mem_insert.1 (h_mem_558 hi) with h | h
        · subst h
          simp
        · by_cases h_loc_7060 : i = e
          · subst h_loc_7060
            simp
          · simp only [if_neg h_loc_7060, Polynomial.coe_aeval_eq_eval, Polynomial.eval_C]
            exact (blo_104 i h).symm
      have := eventually_eq_of_finite_range hφc (Polynomial.finite_setOfPred_isRoot hQ) scaled_root_bound
      refine this.mono fun u hu => ?_
      rw [hu, hy0]
  have mem_bot_of_is_algebraic : ∀ᶠ u in 𝓝 (0 : ℂ), DifferentialGeneratingSystem.quartic_coordinate m (y u) = DifferentialGeneratingSystem.quartic_coordinate m (DifferentialGeneratingSystem.emb m x) := by
    filter_upwards [Filter.eventually_all.2 h_loc_576] with u hu
    funext e
    exact hu e
  apply (h2 x hx).2
  refine h1 x hx (h2 x hx).1 y hyA hy0 ?_ ?_ ?_
  · exact h_loc_14162.mono fun u hu => ⟨hu.1, hu.2.1⟩
  · intro hz
    have h_loc_7969 := abv_100 x hx y hyc hy0 ((h_loc_14162.and (mem_bot_of_is_algebraic.and hz)).mono fun u hu =>
      ⟨hu.1.1, hu.1.2.1, hu.2.1, by rw [hu.2.2, hF.zeta_emb_eq_fst m x hx]⟩)
    apply h_loc_14963
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => DifferentialGeneratingSystem.emb m x) h_loc_7969]
    exact deriv_const _ _
  · intro e e'
    refine ⟨MvPolynomial.X 0 - MvPolynomial.C (c e), ?_, mem_bot_of_is_algebraic.mono fun u hu => by simp [hu, hc]⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => c e + 1)) h0
    simp at h1

theorem analytic_family_polynomial_bound : polynomial_vanishing_specialization_condition := by
  intro h_arg_11089 M T S g k complex_block_matrix hT h_loc_20917 contains_special_linear_2 h_arg_6004 hcard
  classical
  obtain ⟨δ, hδ, hrel⟩ := h_arg_6004
  let degree_bounded_family : M.ι → ℕ → MvPolynomial M.ι ℂ → Prop := fun j m G =>
    G ≠ 0 ∧ G.vars ⊆ insert j complex_block_matrix ∧ G.totalDegree ≤ δ ∧
      ∀ x ∈ S m, MvPolynomial.eval (nat_matrix_cast (g m x)) G = 0
  let ConvexEquivariantParametrization : M.ι → ℕ → MvPolynomial M.ι ℂ := fun j m =>
    if h : j ∉ complex_block_matrix ∧ ∃ G, degree_bounded_family j m G then h.2.choose else 0
  have h_measurable_43 : ∀ j, j ∉ complex_block_matrix → ∀ᶠ m in IrreducibleChartCriterion, degree_bounded_family j m (ConvexEquivariantParametrization j m) := by
    intro j hj
    have blo_104 : projective_specialization_condition_2 δ S g (insert j complex_block_matrix) := hrel _ (by rw [Finset.card_insert_of_notMem hj, hcard])
    refine blo_104.mono fun m hm => ?_
    have hh : j ∉ complex_block_matrix ∧ ∃ G, degree_bounded_family j m G := ⟨hj, hm⟩
    simp only [ConvexEquivariantParametrization, dif_pos hh]
    exact hh.2.choose_spec
  have exists_weighted_homogeneous_monic_relation : ∀ e m, (ConvexEquivariantParametrization e m).totalDegree ≤ δ := by
    intro e m
    by_cases hh : e ∉ complex_block_matrix ∧ ∃ G, degree_bounded_family e m G
    · simp only [ConvexEquivariantParametrization, dif_pos hh]
      exact hh.2.choose_spec.2.2.1
    · simp only [ConvexEquivariantParametrization, dif_neg hh, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  let F : Option M.ι → analytic_index_family (X M.K 0) := fun o m =>
    match o with
    | none => (S m).filter fun x => ∀ j, j ∉ complex_block_matrix →
        MvPolynomial.eval (nat_matrix_cast (g m x)) (coordinate_derivative_1 j (ConvexEquivariantParametrization j m)) ≠ 0
    | some j => (S m).filter fun x => j ∉ complex_block_matrix ∧
        MvPolynomial.eval (nat_matrix_cast (g m x)) (coordinate_derivative_1 j (ConvexEquivariantParametrization j m)) = 0
  have hcov : ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ S m, ∃ o, x ∈ F o m := by
    refine Filter.Eventually.of_forall fun m x hx => ?_
    by_cases h : ∀ j, j ∉ complex_block_matrix → MvPolynomial.eval (nat_matrix_cast (g m x)) (coordinate_derivative_1 j (ConvexEquivariantParametrization j m)) ≠ 0
    · exact ⟨none, Finset.mem_filter.2 ⟨hx, h⟩⟩
    · push Not at h
      obtain ⟨j, hj, h0⟩ := h
      exact ⟨some j, Finset.mem_filter.2 ⟨hx, hj, h0⟩⟩
  obtain ⟨o, S', hsub, h_arg_6799, hF⟩ := h_arg_11089 (X M.K 0) T hT.1 S (Option M.ι) F contains_special_linear_2 hcov
  refine ⟨S', hsub, h_arg_6799, ?_⟩
  cases o with
  | none =>
    right
    refine ⟨ConvexEquivariantParametrization, δ, hδ, exists_weighted_homogeneous_monic_relation, ?_, ?_⟩
    · intro e
      by_cases he : e ∈ complex_block_matrix
      · refine Filter.Eventually.of_forall fun m x _ => ?_
        have hh : ¬ (e ∉ complex_block_matrix ∧ ∃ G, degree_bounded_family e m G) := fun h => h.1 he
        simp only [ConvexEquivariantParametrization, dif_neg hh, map_zero]
      · exact (h_measurable_43 e he).mono fun m hm x hx => hm.2.2.2 x (hsub m hx)
    · intro j hj
      refine (h_measurable_43 j hj).mono fun m hm => ⟨hm.2.1, fun x hx => ?_⟩
      exact (Finset.mem_filter.1 (hF m hx)).2 j hj
  | some j =>
    left
    by_cases hj : j ∈ complex_block_matrix
    · exfalso
      have h_loc_12356 : S' = fun _ => (∅ : Finset (X M.K 0)) := by
        funext m
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        exact (Finset.mem_filter.1 (hF m hx)).2.1 hj
      rw [h_loc_12356] at h_arg_6799
      exact not_contains_special_linear_empty T hT.1 h_arg_6799
    · refine ⟨δ, (h_measurable_43 j hj).mono fun m hm => ?_⟩
      refine ⟨coordinate_derivative_1 j (ConvexEquivariantParametrization j m), coordinate_derivative_ne_zero j hm.1, ?_, (total_degree_coordinate_derivative_le j _).trans hm.2.2.1,
        fun x hx => (Finset.mem_filter.1 (hF m hx)).2.2⟩
      intro i hi
      have hi' := vars_coordinate_derivative_subset j _ hi
      rw [Finset.mem_erase] at hi'
      rcases Finset.mem_insert.1 (hm.2.1 hi'.2) with h | h
      · exact absurd h hi'.1
      · exact h

theorem analytic_family_specialization : analytic_polynomial_uniformity := by
  intro hC integral_extension_eq h_arg_11089 M T S g Λ Pm DifferentialGeneratingSystem k h_loc_19206 δ hM hk hinj hT h_loc_20917 hF hLc hδ exists_weighted_homogeneous_monic_relation S' hS' contains_special_linear_2 h_loc_4299
  classical
  set complex_block_matrix := Finset.univ.image h_loc_19206 with h_loc_16021
  have h_loc_3169 : ∀ᶠ m in IrreducibleChartCriterion, ∀ j : M.ι, j ∉ complex_block_matrix → ((Pm j m).vars ⊆ insert j complex_block_matrix ∧
      ∀ x ∈ S m, MvPolynomial.eval (nat_matrix_cast (g m x)) (coordinate_derivative_1 j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ complex_block_matrix
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨C0, hz⟩ := hF.eventually_exists_chart
  have hz' : ∀ᶠ m in IrreducibleChartCriterion, ∃ (h_loc_1633 : Fin M.K → ℂ) (to_laurent_series : X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, DifferentialGeneratingSystem.zeta m x = h_loc_1633 + to_laurent_series x :=
    hz.mono fun m hm => by
      obtain ⟨h_loc_1633, to_laurent_series, h1, -⟩ := hm
      exact ⟨h_loc_1633, to_laurent_series, h1⟩
  let h_loc_4207 : ℕ → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ → (Fin k → ℂ) → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ := fun m x' =>
    if h : AnalyticFieldExtensions_1.GL.coordinate_vanishing_condition DifferentialGeneratingSystem.f DifferentialGeneratingSystem.h (DifferentialGeneratingSystem.eg ∘ h_loc_19206) m x' then h.choose else fun _ => x'
  let pc : ℕ → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ → Ideal (MvPolynomial M.ι ℂ) := fun m x' =>
    germ_vanishing_ideal (fun v => DifferentialGeneratingSystem.quartic_coordinate m (h_loc_4207 m x' v)) 0
  have h_loc_6412 : presentation_transform_compatible (DifferentialGeneratingSystem.pull S S') S := fun m x hx => (Finset.mem_filter.1 hx).1
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ DifferentialGeneratingSystem.pull S S' m,
      (pc m (DifferentialGeneratingSystem.emb m x)).IsPrime ∧ (∀ e, Pm e m ∈ pc m (DifferentialGeneratingSystem.emb m x)) ∧
      (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ complex_block_matrix → F ∈ pc m (DifferentialGeneratingSystem.emb m x) → F = 0) ∧
      (∀ l, M.R l m x.1 ∈ pc m (DifferentialGeneratingSystem.emb m x)) ∧
      (∀ F ∈ pc m (DifferentialGeneratingSystem.emb m x), MvPolynomial.eval (nat_matrix_cast (g m x)) F = 0) := by
    filter_upwards [integral_extension_eq M T S g Λ Pm DifferentialGeneratingSystem hF, h_loc_20917, h_loc_3169, h_loc_4299, hF.encode, hz'] with m h1 h2 h3 h4 h5 abv_100
    intro x hx
    obtain ⟨hxS, h_loc_1283⟩ := Finset.mem_filter.1 hx
    have submodule_criterion : AnalyticFieldExtensions_1.GL.coordinate_vanishing_condition DifferentialGeneratingSystem.f DifferentialGeneratingSystem.h (DifferentialGeneratingSystem.eg ∘ h_loc_19206) m (DifferentialGeneratingSystem.emb m x) := h4 _ h_loc_1283
    have hΘ : h_loc_4207 m (DifferentialGeneratingSystem.emb m x) = submodule_criterion.choose := by simp only [h_loc_4207, dif_pos submodule_criterion]
    have hs := submodule_criterion.choose_spec
    rw [← hΘ] at hs
    obtain ⟨hA, h_ne_zero_861, h_loc_11304⟩ := hs
    have h_loc_8288 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, DifferentialGeneratingSystem.f i m (h_loc_4207 m (DifferentialGeneratingSystem.emb m x) v) = 0) ∧
        DifferentialGeneratingSystem.h m (h_loc_4207 m (DifferentialGeneratingSystem.emb m x) v) = DifferentialGeneratingSystem.h m (DifferentialGeneratingSystem.emb m x) ∧
        ∀ i, (h_loc_4207 m (DifferentialGeneratingSystem.emb m x) v).1 (DifferentialGeneratingSystem.eg (h_loc_19206 i)) = (DifferentialGeneratingSystem.emb m x).1 (DifferentialGeneratingSystem.eg (h_loc_19206 i)) + v i :=
      h_loc_11304.mono fun v wed_100 => ⟨wed_100.1, wed_100.2.1, fun i => by
        have := congrFun wed_100.2.2 i
        simpa using this⟩
    have h_subset_115 : ∀ j, j ∉ complex_block_matrix → (Pm j m).vars ⊆ insert j complex_block_matrix ∧
        MvPolynomial.eval (nat_matrix_cast (g m x)) (coordinate_derivative_1 j (Pm j m)) ≠ 0 :=
      fun j hj => ⟨(h3 j hj).1, (h3 j hj).2 x hxS⟩
    have bounded_integral_weighted_coeff := analytic_presentation_bound hF m x hxS k h_loc_19206 hinj (h_loc_4207 m (DifferentialGeneratingSystem.emb m x)) hA h_ne_zero_861 h_loc_8288 h_subset_115 abv_100
      (h1 x hxS (h2 x hxS).1) (h2 x hxS).2
    have hx' : DifferentialGeneratingSystem.emb m x ∈ DifferentialGeneratingSystem.induced_specialization S m := Finset.mem_image_of_mem _ hxS
    have hTm : T m ≠ 0 := (by linarith [hT.2 m] : (0 : ℝ) < T m).ne'
    exact differential_system_condition_1 hM hF m x hxS k h_loc_19206 hinj hTm (h_loc_4207 m (DifferentialGeneratingSystem.emb m x)) hA h_ne_zero_861 h_loc_8288 bounded_integral_weighted_coeff
      (h5 _ hx')
  have hne' : ∀ᶠ m in IrreducibleChartCriterion, (S' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := contains_special_linear_2
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let Ps : ℕ → Finset (Ideal (MvPolynomial M.ι ℂ)) := fun m =>
    (DifferentialGeneratingSystem.pull S S' m).image fun x => pc m (DifferentialGeneratingSystem.emb m x)
  have hcard : ∀ᶠ m in IrreducibleChartCriterion, (Ps m).card ≤ δ ^ (Fintype.card M.ι) := by
    filter_upwards [exists_ad_nilpotent_eigenvector_of_row_pairings, h_loc_3169, hne'] with m hm hlc hnm
    obtain ⟨x', hx'⟩ := hnm
    have h_loc_10725 := hS' m hx'
    unfold EmbeddingParameters.induced_specialization at h_loc_10725
    obtain ⟨x0, h_arg_4081, -⟩ := Finset.mem_image.1 h_loc_10725
    refine exists_nonzero_polynomials_with_bounded_vars hC complex_block_matrix δ hδ (fun j => Pm j m) ?_ (Ps m) ?_
    · intro j hj
      refine ⟨?_, (hlc j hj).1, exists_weighted_homogeneous_monic_relation j m⟩
      intro h0
      have h_loc_23187 : Pm j m = 0 := h0
      apply (hlc j hj).2 x0 h_arg_4081
      rw [h_loc_23187]
      simp [coordinate_derivative_1]
    · intro P hP
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨hp1, hp2, hp3, -, -⟩ := hm x hx
      exact ⟨hp1, fun j _ => hp2 j, fun F h_loc_15202 h_monic_9 => hp3 F h_loc_15202 h_monic_9⟩
  set K := δ ^ (Fintype.card M.ι) with hK
  let col : ℕ → X M.K 0 → ℕ := fun m x => min ((Ps m).toList.idxOf (pc m (DifferentialGeneratingSystem.emb m x))) K
  let AuxiliaryHypotheses : Fin (K + 1) → analytic_index_family (X M.K 0) := fun i m =>
    (DifferentialGeneratingSystem.pull S S' m).filter fun x => col m x = i.val
  have hcov : ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ DifferentialGeneratingSystem.pull S S' m, ∃ i, x ∈ AuxiliaryHypotheses i m :=
    Filter.Eventually.of_forall fun m x hx =>
      ⟨⟨col m x, Nat.lt_succ_of_le (min_le_right _ _)⟩, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  have h_loc_3390 : ContainsSpecialLinear_1 T (DifferentialGeneratingSystem.pull S S') := by
    obtain ⟨η, hη, hc⟩ := contains_special_linear_2
    refine ⟨η, hη, hc.mono fun m hm => le_trans hm ?_⟩
    have hsub : S' m ⊆ (DifferentialGeneratingSystem.pull S S' m).image (DifferentialGeneratingSystem.emb m) := by
      intro x' hx'
      have h_loc_10725 := hS' m hx'
      unfold EmbeddingParameters.induced_specialization at h_loc_10725
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 h_loc_10725
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hxS, hx'⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  obtain ⟨i, S'', hsub, h_arg_9129, hFi⟩ :=
    h_arg_11089 (X M.K 0) T hT.1 (DifferentialGeneratingSystem.pull S S') (Fin (K + 1)) AuxiliaryHypotheses h_loc_3390 hcov
  have h_loc_4804 : ∀ᶠ m in IrreducibleChartCriterion, (S'' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := h_arg_9129
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S'' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let p0 : ℕ → X M.K 0 := fun m => if h : (S'' m).Nonempty then h.choose else 0
  refine ⟨S'', fun m _ => g m (p0 m), hsub, h_arg_9129, ?_, ?_⟩
  · filter_upwards [exists_ad_nilpotent_eigenvector_of_row_pairings, h_loc_20917, hcard, h_loc_4804] with m hm hR hc hn
    intro x hx
    have hp0 : p0 m ∈ S'' m := by
      simp only [p0, dif_pos hn]
      exact hn.choose_spec
    have hxP := hsub m hx
    have h_loc_7802 := hsub m hp0
    have hxS := h_loc_6412 m hxP
    have h_loc_5100 := h_loc_6412 m h_loc_7802
    have h_le_8669 : pc m (DifferentialGeneratingSystem.emb m x) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ hxP)
    have hm0 : pc m (DifferentialGeneratingSystem.emb m (p0 m)) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ h_loc_7802)
    have hlt : ∀ P ∈ (Ps m).toList, (Ps m).toList.idxOf P ≤ K := fun P hP =>
      (List.idxOf_lt_length_of_mem hP).le.trans (by rw [Finset.length_toList]; exact hc)
    have c1 := (Finset.mem_filter.1 (hFi m hx)).2
    have c2 := (Finset.mem_filter.1 (hFi m hp0)).2
    simp only [col, min_eq_left (hlt _ h_le_8669), min_eq_left (hlt _ hm0)] at c1 c2
    have h_loc_19963 : pc m (DifferentialGeneratingSystem.emb m x) = pc m (DifferentialGeneratingSystem.emb m (p0 m)) :=
      (List.idxOf_inj h_le_8669).1 (c1.trans c2.symm)
    obtain ⟨h_loc_8825, -⟩ := hR _ h_loc_5100
    obtain ⟨h_arg_12994, h_arg_12656⟩ := hR x hxS
    refine ⟨?_, h_arg_12656⟩
    refine hM.swap m (g m x) (g m (p0 m)) x.1 (p0 m).1 h_arg_12994 h_loc_8825 fun l => ?_
    have hmem := (hm x hxP).2.2.2.1 l
    rw [h_loc_19963] at hmem
    exact (hm _ h_loc_7802).2.2.2.2 _ hmem
  · filter_upwards [h_loc_4804] with m hn
    exact ⟨g m (p0 m), fun x _ => rfl⟩

theorem specialization_embedding_change_generators {M : ProjectiveImageCriterion} {T : ℕ → ℝ} {S : UltrafilterSpecialization M.K 0} {g : projective_image_data M}
    {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {DifferentialGeneratingSystem : EmbeddingParameters M}
    (hT : AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T) (hF : SpecializationEmbeddingConditions DifferentialGeneratingSystem T S g Λ Pm) (S' : UltrafilterSpecialization DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ)
    (nonvanishing_on_closed_ball_of_frequently : ∀ C : ℝ, ∀ᶠ m in IrreducibleChartCriterion, ∃ t0 : Fin DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) :
    projective_specialization_condition_1 (DifferentialGeneratingSystem.pull S S') g := by
  filter_upwards [nonvanishing_on_closed_ball_of_frequently 2, hT.1.eventually_ge_atTop 3] with m hm h3
  obtain ⟨t0, exc_101⟩ := hm
  have h_mem_894 : 0 < T m := by linarith
  have key : ∀ x ∈ DifferentialGeneratingSystem.pull S S' m, ∀ x' ∈ DifferentialGeneratingSystem.pull S S' m, g m x = g m x' := by
    intro x hx x' hx'
    obtain ⟨h1, h2⟩ := mem_pull_iff_1.mp hx
    obtain ⟨h_loc_21736, h2'⟩ := mem_pull_iff_1.mp hx'
    funext e
    have e1 := embedded_generator_expansion hF h1 e
    have e2 := embedded_generator_expansion hF h_loc_21736 e
    have evr_100 := (norm_le_pi_norm _ (DifferentialGeneratingSystem.eg e)).trans (exc_101 _ h2)
    have blm_100 := (norm_le_pi_norm _ (DifferentialGeneratingSystem.eg e)).trans (exc_101 _ h2')
    have spe_100 : (((g m x e - g m x' e : ℤ)) : ℂ) = ((T m : ℝ) : ℂ) *
        (((DifferentialGeneratingSystem.emb m x).1 - t0) (DifferentialGeneratingSystem.eg e) - ((DifferentialGeneratingSystem.emb m x').1 - t0) (DifferentialGeneratingSystem.eg e)) := by
      simp only [nat_matrix_cast] at e1 e2
      simp only [Pi.sub_apply]
      push_cast
      linear_combination e1 - e2
    have finite_prime_condition_of_max_valuation_diff : T m ^ (-(2 : ℝ)) = (T m * T m)⁻¹ := by
      rw [Real.rpow_neg h_mem_894.le, Real.rpow_two, sq]
    have def_100 : ‖(((g m x e - g m x' e : ℤ)) : ℂ)‖ < 1 := by
      rw [spe_100, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_mem_894]
      have := (norm_sub_le _ _).trans (add_le_add evr_100 blm_100)
      rw [finite_prime_condition_of_max_valuation_diff] at this
      calc T m * _ ≤ T m * ((T m * T m)⁻¹ + (T m * T m)⁻¹) := mul_le_mul_of_nonneg_left this h_mem_894.le
        _ = 2 / T m := by field_simp; ring
        _ < 1 := by rw [div_lt_one h_mem_894]; linarith
    rw [Complex.norm_intCast] at def_100
    have par_102 : |g m x e - g m x' e| < 1 := by exact_mod_cast def_100
    have := Int.abs_lt_one_iff.mp par_102
    omega
  by_cases hn : (DifferentialGeneratingSystem.pull S S' m).Nonempty
  · obtain ⟨x0, hx0⟩ := hn
    exact ⟨g m x0, fun x hx => key x hx x0 hx0⟩
  · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hn⟩

def projective_image_growth_condition_2 (M : ProjectiveImageCriterion) (T : ℕ → ℝ) : Prop :=
  ∀ (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M), specialization_growth_condition_1 M S g → ContainsSpecialLinear_1 T S → projective_specialization_condition_1 S g → False

theorem eventually_plane_integral_estimate (M : ProjectiveImageCriterion) (T : ℕ → ℝ) (hM : ProjectiveRelationLaws M) (fr : projective_image_growth_condition_1 M T) (kill : projective_image_growth_condition_2 M T)
    (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) (complex_block_matrix : Finset M.ι) (hT : AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T) (hR : specialization_growth_condition_1 M S g)
    (hB : ContainsSpecialLinear_1 T S) (hK : projective_specialization_condition_3 S g complex_block_matrix.card) :
    ∃ S' : UltrafilterSpecialization M.K 0, presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ finite_specialization_condition_1 S' g complex_block_matrix := by
  classical
  have pf := AnalyticFieldExtensions_1.F.AnalyticDifferential_3.analytic_polynomial_regularity_holds
  obtain ⟨S1, hs1, hB1, hc1⟩ := analytic_family_polynomial_bound pf M T S g complex_block_matrix.card complex_block_matrix hT hR hB hK rfl
  have hR1 : specialization_growth_condition_1 M S1 g := power_series_condition_restrict hR hs1
  rcases hc1 with hrel | ⟨Pm, δ, hδ, exists_weighted_homogeneous_monic_relation, h_mem_816, hlc⟩
  · exact ⟨S1, hs1, hB1, hrel⟩
  obtain ⟨binary_relation_polynomials, h_le_1065, finsupp_identity, h_le_5598⟩ := AnalyticFieldExtensions_1.GL.MatrixRange_1.analytic_linear_group_condition M.K T S1 hB1
  have h_le_7490 : specialization_growth_condition_1 M binary_relation_polynomials g := power_series_condition_restrict hR1 h_le_1065
  obtain ⟨DominatesAckermann, DifferentialGeneratingSystem, h_lt_1280, h_loc_13110, hF⟩ := fr binary_relation_polynomials g hT h_le_7490 finsupp_identity h_le_5598 Pm δ exists_weighted_homogeneous_monic_relation
    (fun e => power_series_condition_restrict (h_mem_816 e) h_le_1065)
  have h_loc_13756 : specialization_growth_condition_1 M DominatesAckermann g := power_series_condition_restrict h_le_7490 h_lt_1280
  have h_loc_25104 : presentation_transform_compatible DominatesAckermann S1 := presentation_compatibility_trans h_lt_1280 h_le_1065
  have h_loc_20564 : presentation_transform_compatible DominatesAckermann S := presentation_compatibility_trans h_loc_25104 hs1
  let h_loc_19206 : Fin complex_block_matrix.card → M.ι := fun i => ((complex_block_matrix.equivFin.symm i : complex_block_matrix) : M.ι)
  have hJi : Function.Injective h_loc_19206 := Subtype.val_injective.comp complex_block_matrix.equivFin.symm.injective
  have h_loc_14788 : Finset.univ.image h_loc_19206 = complex_block_matrix := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (complex_block_matrix.equivFin.symm i).2
    · intro he
      exact ⟨complex_block_matrix.equivFin ⟨e, he⟩, by simp [h_loc_19206]⟩
  have h_loc_24886 : finite_specialization_condition DominatesAckermann g Pm (Finset.univ.image h_loc_19206) := by
    rw [h_loc_14788]
    exact polynomial_condition_of_compatible hlc h_loc_25104
  obtain ⟨h_loc_11024, hInt, positive_matrix_family_data⟩ := analytic_family_polynomial_condition M T DominatesAckermann g (AnalyticFieldExtensions_1.GL.Loc T binary_relation_polynomials) Pm DifferentialGeneratingSystem hT hF
  obtain ⟨S', hs', hB', hex⟩ := AnalyticFieldExtensions_1.local_derivation_condition.analytic_polynomial_hypothesis_holds_2 DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ DifferentialGeneratingSystem.nonarchimedean_sum_le_one_mul DifferentialGeneratingSystem.order_1 complex_block_matrix.card T hT.1
    (DifferentialGeneratingSystem.induced_specialization DominatesAckermann) (h_loc_11024 h_loc_13110)
    hF.base DifferentialGeneratingSystem.f hF.analytic_generator_condition_1 hF.zero_locus_evaluation DifferentialGeneratingSystem.h hF.length_lower_bound (DifferentialGeneratingSystem.eg ∘ h_loc_19206) (hF.generator_injective.comp hJi)
    (hInt complex_block_matrix.card h_loc_19206)
  obtain ⟨hps, h_monic_25⟩ := positive_matrix_family_data S' hs' hB'
  have hpS : presentation_transform_compatible (DifferentialGeneratingSystem.pull DominatesAckermann S') S := presentation_compatibility_trans hps h_loc_20564
  rcases hex with hw | ⟨val_151, hrel⟩ | ⟨-, -, nonvanishing_on_closed_ball_of_frequently⟩ | h4 | ⟨val_151, h5⟩
  · obtain ⟨v, h_loc_21870, wed_100⟩ := analytic_family_degree_bound M T DominatesAckermann g (AnalyticFieldExtensions_1.GL.Loc T binary_relation_polynomials) Pm DifferentialGeneratingSystem hT hF S' hs' hw
    rw [h_le_5598 _ (presentation_compatibility_trans hps h_lt_1280) h_monic_25] at wed_100
    exact (h_loc_21870 wed_100).elim
  · refine ⟨DifferentialGeneratingSystem.pull DominatesAckermann S', hpS, h_monic_25, ?_⟩
    have h2 := analytic_family_coordinate_condition M T DominatesAckermann g (AnalyticFieldExtensions_1.GL.Loc T binary_relation_polynomials) Pm DifferentialGeneratingSystem hT hF complex_block_matrix.card h_loc_19206 hJi S' hs' hrel
    rwa [h_loc_14788] at h2
  · exact (kill _ g (power_series_condition_restrict hR hpS) h_monic_25 (specialization_embedding_change_generators hT hF S' nonvanishing_on_closed_ball_of_frequently)).elim
  · exact (analytic_family_evaluation analytic_level_subgroup M T DominatesAckermann g (AnalyticFieldExtensions_1.GL.Loc T binary_relation_polynomials) Pm DifferentialGeneratingSystem complex_block_matrix.card h_loc_19206 hT h_loc_13756 hF h_loc_24886 S' hs'
      hB' h4).elim
  · obtain ⟨S'', g', -, h_le_8646, hR'', hC''⟩ := analytic_family_specialization AnalyticFieldExtensions_1.B.InvariantPairHypotheses.analytic_field_polynomial_criterion analytic_level_subgroup pf M T DominatesAckermann
      g (AnalyticFieldExtensions_1.GL.Loc T binary_relation_polynomials) Pm DifferentialGeneratingSystem complex_block_matrix.card h_loc_19206 δ hM val_151 hJi hT h_loc_13756 hF h_loc_24886 hδ exists_weighted_homogeneous_monic_relation S' hs' hB' h5
    exact (kill S'' g' hR'' h_le_8646 hC'').elim

theorem bounded_generated_family_transfer (M : ProjectiveImageCriterion) (T : ℕ → ℝ) (hM : ProjectiveRelationLaws M) (fr : projective_image_growth_condition_1 M T) (kill : projective_image_growth_condition_2 M T)
    (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) (hT : AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T) (hR : specialization_growth_condition_1 M S g) (hB : ContainsSpecialLinear_1 T S) : False := by
  classical
  have key : ∀ (k : ℕ) (S : UltrafilterSpecialization M.K 0), specialization_growth_condition_1 M S g → ContainsSpecialLinear_1 T S → projective_specialization_condition_3 S g k → False := by
    intro k
    induction k with
    | zero =>
      intro S hR hB hK
      obtain ⟨S', -, hB', h⟩ := eventually_plane_integral_estimate M T hM fr kill S g ∅ hT hR hB hK
      exact not_empty_index_condition hT hB' h
    | succ k ih =>
      intro S hR hB hK
      have step : ∀ 𝒥 : Finset (Finset M.ι), (∀ J ∈ 𝒥, J.card = k + 1) →
          ∃ (S' : UltrafilterSpecialization M.K 0) (δ : ℕ), presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ 1 ≤ δ ∧
            ∀ J ∈ 𝒥, projective_specialization_condition_2 δ S' g J := by
        intro 𝒥
        refine Finset.induction_on 𝒥 ?_ ?_
        · intro _
          exact ⟨S, 1, presentation_transform_compatible_refl S, hB, le_rfl, by simp⟩
        · intro J h_arg_12912 _ ih2 hc
          obtain ⟨S1, h_le_8259, hs1, hB1, hδ1, hr1⟩ :=
            ih2 (fun J' hJ' => hc J' (Finset.mem_insert_of_mem hJ'))
          obtain ⟨paired_coordinate_locus_1, det_eq_weight_two_minor, submodule_independence, directional_and_weierstrass_derivations, hrel⟩ := eventually_plane_integral_estimate M T hM fr kill S1 g J hT (power_series_condition_restrict hR hs1) hB1
            (by rw [hc J (Finset.mem_insert_self J h_arg_12912)]; exact index_condition_of_compatible hK hs1)
          refine ⟨paired_coordinate_locus_1, max h_le_8259 directional_and_weierstrass_derivations, presentation_compatibility_trans det_eq_weight_two_minor hs1, submodule_independence, le_max_of_le_left hδ1, ?_⟩
          intro J' hJ'
          rcases Finset.mem_insert.mp hJ' with rfl | hJ'
          · exact projective_specialization_mono hrel (le_max_right _ _)
          · exact projective_specialization_mono (polynomial_bound_of_compatible (hr1 J' hJ') det_eq_weight_two_minor) (le_max_left _ _)
      obtain ⟨S', δ, hs', hB', hδ, hr⟩ := step (Finset.univ.powersetCard (k + 1))
        (fun J blo_104 => (Finset.mem_powersetCard.mp blo_104).2)
      exact ih S' (power_series_condition_restrict hR hs') hB'
        ⟨δ, hδ, fun J blo_104 => hr J (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, blo_104⟩)⟩
  exact key (Fintype.card M.ι) S hR hB (AnalyticFieldExtensions_1.AnalyticFamilies.projective_image_card_condition S g)

end

end SiegelGeometry.Count_1.D
