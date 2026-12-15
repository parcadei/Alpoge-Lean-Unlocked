import Mathlib
import P.AlgebraicRatioApproximation_M81238
import P.ExistsBoundedIndexSpanningFamily_M39966
import P.SiegelZilberPinkHeightBound_M91952
import P.HeightBoundReduction_M84747

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Polynomial Complex ComplexConjugate NumberField

def root_field (P : ℚ[X]) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (P.rootSet ℂ)

instance splitting_field_of_polynomial (P : ℚ[X]) : IsSplittingField ℚ (root_field P) P :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance finite_dimensional_splitting_field (P : ℚ[X]) : FiniteDimensional ℚ (root_field P) := IsSplittingField.finiteDimensional _ P

instance normal_splitting_field (P : ℚ[X]) : Normal ℚ (root_field P) := Normal.of_isSplittingField P

instance galois_splitting_field (P : ℚ[X]) : IsGalois ℚ (root_field P) := isGalois_iff.2 ⟨inferInstance, inferInstance⟩

instance number_field_splitting_field (P : ℚ[X]) : NumberField (root_field P) := {}

theorem totally_real_of_real_roots (P : ℚ[X]) (h : ∀ z ∈ P.rootSet ℂ, conj z = z) : IsTotallyReal (root_field P) := by
  have hle : root_field P ≤ (Complex.ofRealAm.restrictScalars ℚ).fieldRange := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    intro z hz
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 (h z hz)
    exact ⟨r, hr.symm⟩
  have hR : ∀ x ∈ root_field P, conj x = x := by
    intro x hx
    obtain ⟨r, hr⟩ := hle hx
    rw [← hr]
    exact Complex.conj_ofReal r
  constructor
  intro w
  rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
  ext x
  have hφ := (AlgHom.fieldRange_of_normal (E := root_field P) w.embedding.toRatAlgHom).le
  have hx : w.embedding x ∈ root_field P := hφ ⟨x, rfl⟩
  rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
  exact hR _ hx

theorem algebraic_of_real_conjugates {z : ℂ} (hz : ∀ σ : ℂ ≃+* ℂ, conj (σ z) = σ z) : IsAlgebraic ℚ z := by
  by_contra hna
  let F : IntermediateField ℚ ℂ := ⊥
  have hc : Countable F.toSubfield := by
    have hs : ((F.toSubfield : Subfield ℂ) : Set ℂ) ⊆ Set.range (algebraMap ℚ ℂ) :=
      fun x hx => IntermediateField.mem_bot.1 hx
    exact ((Set.countable_range _).mono hs).to_subtype
  have trace_bound_of_entry_bounds : Transcendental F.toSubfield z := by
    intro ha
    exact hna (IsAlgebraic.restrictScalars (R := ℚ) (S := F) ha)
  have hI : IsIntegral F.toSubfield I := by
    refine ⟨X ^ 2 + 1, ?_, ?_⟩
    · exact (monic_X_pow 2).add_of_left (by rw [degree_one, degree_X_pow]; norm_num)
    · simp
  have h_loc_17044 : Transcendental F.toSubfield (z + I) := by
    intro ha
    apply trace_bound_of_entry_bounds
    have := (ha.isIntegral.sub hI)
    simpa using this.isAlgebraic
  obtain ⟨σ, -, hσ⟩ := ((SiegelGeometry.F.height_bound_reduction SiegelGeometry.F.siegel_zilber_pink_height_bound_1) F.toSubfield hc).1 1 ![z] ![z + I]
    (algebraicIndependent_unique_type_iff.2 trace_bound_of_entry_bounds) (algebraicIndependent_unique_type_iff.2 h_loc_17044)
  have h1 : σ z = z + I := by simpa using hσ 0
  have h2 := hz σ
  have h3 := hz (RingEquiv.refl ℂ)
  rw [h1, map_add, Complex.conj_I] at h2
  simp only [RingEquiv.refl_apply] at h3
  have h4 : (2 : ℂ) * I = 0 := by linear_combination h3 - h2
  simp [Complex.I_ne_zero] at h4

theorem minpoly_roots_real {z : ℂ} (hz : ∀ σ : ℂ ≃+* ℂ, conj (σ z) = σ z) (ha : IsIntegral ℚ z) :
    ∀ r ∈ (minpoly ℚ z).rootSet ℂ, conj r = r := by
  intro r hr
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {z}
  haveI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional ha
  have hK : Countable K.toSubfield := by
    show Countable K
    exact (Module.finBasis ℚ K).equivFun.injective.countable
  have hr' : r ∈ (minpoly ℚ z).aroots ℂ := by
    rw [Polynomial.mem_rootSet] at hr
    rw [Polynomial.mem_aroots]
    exact hr
  let ι : K →ₐ[ℚ] ℂ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ ha).symm ⟨r, hr'⟩
  obtain ⟨σ, hσ⟩ := (SiegelGeometry.F.siegel_zilber_pink_height_bound_1 K.toSubfield hK).1 ι.toRingHom
  have hg : σ z = r := by
    have h1 := hσ (IntermediateField.AdjoinSimple.gen ℚ z)
    have h2 := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ ha ⟨r, hr'⟩
    exact h1.trans h2
  rw [← hg]
  exact hz σ

theorem number_field_polynomial_method : polynomial_method_condition_1 := by
  intro l _ s hs
  obtain ⟨h_lt_532⟩ := finite_scale_index.E.IntegralBases.uniformization_comparison_of_kernel_and_action (p := l)
  have hz : ∀ c ∈ s, ∀ σ : ℂ ≃+* ℂ, conj (σ (h_lt_532.symm c)) = σ (h_lt_532.symm c) := by
    intro c hc σ
    have := hs (h_lt_532.symm.trans σ) c hc
    rw [Complex.star_def] at this
    simpa using this
  have hint : ∀ c ∈ s, IsIntegral ℚ (h_lt_532.symm c) := fun c hc => (algebraic_of_real_conjugates (hz c hc)).isIntegral
  let P : ℚ[X] := ∏ c ∈ s, minpoly ℚ (h_lt_532.symm c)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun c hc => minpoly.ne_zero (hint c hc)
  have scaled_root_bound : ∀ z ∈ P.rootSet ℂ, conj z = z := by
    intro z hz'
    rw [Polynomial.mem_rootSet] at hz'
    obtain ⟨-, h_loc_8439⟩ := hz'
    have : ∏ c ∈ s, aeval z (minpoly ℚ (h_lt_532.symm c)) = 0 := by
      rw [← map_prod]; exact h_loc_8439
    obtain ⟨c, hc, hc0⟩ := Finset.prod_eq_zero_iff.1 this
    exact minpoly_roots_real (hz c hc) (hint c hc) z
      (Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (hint c hc), hc0⟩)
  have hmem : ∀ c ∈ s, h_lt_532.symm c ∈ root_field P := by
    intro c hc
    refine IntermediateField.subset_adjoin ℚ _ (Polynomial.mem_rootSet.2 ⟨hP0, ?_⟩)
    rw [map_prod]
    exact Finset.prod_eq_zero hc (minpoly.aeval ℚ _)
  refine ⟨root_field P, inferInstance, totally_real_of_real_roots P scaled_root_bound, inferInstance,
    h_lt_532.toRingHom.comp (algebraMap (root_field P) ℂ), ?_⟩
  intro c hc
  refine ⟨⟨h_lt_532.symm c, hmem c hc⟩, ?_⟩
  simp

end finite_scale_index.E7
