module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M77800

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.homogeneous_test_restricted_valuation_condition.NumberFieldFractionalIdeal
open Finset NumberField IsDedekindDomain Module
open scoped Classical

variable (K' K : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K' K]

def combine_projector_height_bounds (q : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 K') where
  asIdeal := q.asIdeal.under (𝓞 K')
  isPrime := inferInstance
  ne_bot := Ideal.IsIntegral.under_ne_bot (𝓞 K') q.ne_bot

omit [NumberField K] [NumberField K'] in
theorem lies_over_under (q : HeightOneSpectrum (𝓞 K)) : q.asIdeal.LiesOver (combine_projector_height_bounds K' K q).asIdeal := ⟨rfl⟩

attribute [local instance] lies_over_under

theorem place_extension_relation (q : HeightOneSpectrum (𝓞 K)) (x : K') :
    valuation_pow_degree_le_of_total_degree_le q (algebraMap K' K x) = (q.asIdeal.ramificationIdx (𝓞 K') : ℤ) * valuation_pow_degree_le_of_total_degree_le (combine_projector_height_bounds K' K q) x := by
  rw [valuation_pow_degree_le_of_total_degree_le, valuation_pow_degree_le_of_total_degree_le, ← HeightOneSpectrum.valuation_liesOver K (combine_projector_height_bounds K' K q) q x, WithZero.log_pow,
    Ideal.ramificationIdx'_eq_ramificationIdx (combine_projector_height_bounds K' K q).asIdeal q.asIdeal (combine_projector_height_bounds K' K q).ne_bot,
    nsmul_eq_mul]
  ring

theorem log_residue_norm_eq_log_abs_norm (q : HeightOneSpectrum (𝓞 K)) :
    log_residue_norm q = (q.asIdeal.inertiaDeg (𝓞 K') : ℝ) * log_residue_norm (combine_projector_height_bounds K' K q) := by
  rw [log_residue_norm, log_residue_norm, ← Ideal.absNorm_pow_inertiaDeg (combine_projector_height_bounds K' K q).asIdeal q.asIdeal, Nat.cast_pow,
    Real.log_pow]

omit [NumberField K] in
theorem exists_prime_above_3 (p : HeightOneSpectrum (𝓞 K')) : ∃ q, combine_projector_height_bounds K' K q = p := by
  have : p.asIdeal.IsMaximal := p.isMaximal
  obtain ⟨Q, hQ, hQp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) p.asIdeal
  have eva_108 : Q ≠ ⊥ := by
    rintro rfl
    exact p.ne_bot (by rw [hQp.over, Ideal.under_def, Ideal.comap_bot_of_injective _
      (FaithfulSMul.algebraMap_injective _ _)])
  exact ⟨⟨Q, hQ.isPrime, eva_108⟩, HeightOneSpectrum.ext hQp.over.symm⟩

theorem sum_ramification_inertia_le_finrank (p : HeightOneSpectrum (𝓞 K'))
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ q ∈ T, combine_projector_height_bounds K' K q = p) :
    ∑ q ∈ T, q.asIdeal.ramificationIdx (𝓞 K') * q.asIdeal.inertiaDeg (𝓞 K') ≤ finrank K' K := by
  set g : Ideal (𝓞 K) → ℕ := fun I => I.ramificationIdx (𝓞 K') * I.inertiaDeg (𝓞 K')
  have hinj : Set.InjOn (fun q : HeightOneSpectrum (𝓞 K) => q.asIdeal) T :=
    fun a _ b _ h => HeightOneSpectrum.ext h
  have hsub : T.image (fun q => q.asIdeal) ⊆ (p.asIdeal.primesOver (𝓞 K)).toFinset := by
    intro I hI
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hI
    rw [Set.mem_toFinset]
    refine ⟨q.isPrime, ⟨?_⟩⟩
    rw [← hT q hq]
    rfl
  have h_le_3987 : ∑ I ∈ (p.asIdeal.primesOver (𝓞 K)).toFinset, g I = finrank K' K := by
    rw [IsFractionRing.finrank_eq (𝓞 K') K' (𝓞 K) K,
      ← Ideal.sum_ramification_inertia_eq_finrank p.asIdeal (𝓞 K)]
    exact Finset.sum_subtype _ (fun _ => Set.mem_toFinset) g
  calc ∑ q ∈ T, q.asIdeal.ramificationIdx (𝓞 K') * q.asIdeal.inertiaDeg (𝓞 K')
      = ∑ I ∈ T.image (fun q => q.asIdeal), g I := (Finset.sum_image (f := g) hinj).symm
    _ ≤ ∑ I ∈ (p.asIdeal.primesOver (𝓞 K)).toFinset, g I :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    _ = finrank K' K := h_le_3987

theorem exists_uniform_prime_exponents : ∃ (u : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 K'))
    (e f : HeightOneSpectrum (𝓞 K) → ℕ), (∀ q, 0 < e q) ∧ (∀ q, 0 < f q) ∧
    (∀ q (x : K'), valuation_pow_degree_le_of_total_degree_le q (algebraMap K' K x) = e q * valuation_pow_degree_le_of_total_degree_le (u q) x) ∧
    (∀ q, log_residue_norm q = f q * log_residue_norm (u q)) ∧ (∀ p, ∃ q, u q = p) ∧
    ∀ p (T : Finset (HeightOneSpectrum (𝓞 K))), (∀ q ∈ T, u q = p) →
      ∑ q ∈ T, e q * f q ≤ finrank K' K :=
  ⟨combine_projector_height_bounds K' K, fun q => q.asIdeal.ramificationIdx (𝓞 K'), fun q => q.asIdeal.inertiaDeg (𝓞 K'),
    fun q => Ideal.ramificationIdx_pos q.asIdeal (𝓞 K'), fun q => Ideal.inertiaDeg_pos q.asIdeal (𝓞 K'),
    place_extension_relation K' K, log_residue_norm_eq_log_abs_norm K' K, exists_prime_above_3 K' K, sum_ramification_inertia_le_finrank K' K⟩

end Corollaries_1.SumProduct_1.homogeneous_test_restricted_valuation_condition.NumberFieldFractionalIdeal
