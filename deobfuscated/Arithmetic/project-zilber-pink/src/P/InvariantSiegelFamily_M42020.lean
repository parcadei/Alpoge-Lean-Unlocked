module
public import P.InvariantPairApproximation_M30483
public import P.BilinearFormLowerBound_M98193
public import P.ExistsUniformWeightPowerBound_M38826
public import P.FiltrationEstimateOfIndep_M42752

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

def ultrascale_orbit_weight (sc : RationalUltrascale) {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (γ : ν) : ℝ :=
  ∑ τ' : L ≃ₐ[ℚ] L, weight_family_integral sc.n (a (γ, τ'))

def galois_profile_scale (sc : RationalUltrascale) {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (γ : ν) : ℝ :=
  ∑ τ' : L ≃ₐ[ℚ] L, profile_comparison sc.n (a (γ, τ')) (a (γ, τ'))

structure Inv_100 (sc : RationalUltrascale) (ν : Type) [Fintype ν] [DecidableEq ν] (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)]
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (o : ℝ) where
  part : ∀ γ, (characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) → w.W.M.F
  eqv : ∀ γ, Eqv (part γ)
  preserved_under_nonneg_shift : ∀ γ (X : characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)), siegel_uniformization_1 X → mem_polar_cone_1 (part γ X)
  fix : ∀ γ (X : characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)), siegel_uniformization_1 X → PrimeLocalAnalysis.bou_100 X (part γ X)
  parameter_estimate : ∀ X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ), (∀ γ, siegel_uniformization_1 (X γ)) →
    w.galois_approximation_condition sc a (fun γ => w.conjugate_integer_family 1 (X γ)) (prime_power_fiber_scaling_finset_sum Finset.univ fun γ => part γ (X γ))
  uniform_finset_bound : ∀ γ (X : characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)), siegel_uniformization_1 X → |matrix_family_bilinear_form (part γ X) (witt_lift_matrix_condition w.W X) - ultrascale_orbit_weight sc a γ| ≤ o
  neg_le : ∀ γ (X : characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)), siegel_uniformization_1 X → ∀ B : FilteredNilpotentGenerators, isi_100 (B.top w.W) ^ 2 ≤ sc.T ^ 2 →
    -ultrascale_orbit_weight sc a γ - o ≤ matrix_family_bilinear_form (part γ X) (B.exi_106 w.W)
  gram : ∀ γ (X : characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)), siegel_uniformization_1 X → |isi_100 (part γ X) ^ 2 - galois_profile_scale sc a γ| ≤ o
  norm_sq_eq_step_sum : ∀ γ (X : characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)), siegel_uniformization_1 X →
    isi_100 (part γ X) ^ 2 ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1

private theorem profile_comparison_zero_left (n : ℕ) (b : ℕ → ℝ → ℝ≥0) : profile_comparison n 0 b = 0 := by
  simp [profile_comparison]

private theorem profile_comparison_zero_right (n : ℕ) (b : ℕ → ℝ → ℝ≥0) : profile_comparison n b 0 = 0 := by
  simp [profile_comparison]

private theorem weight_family_integral_zero (n : ℕ) : weight_family_integral n 0 = 0 := by
  simp [weight_family_integral]

private theorem profile_comparison_self_of_binary (n : ℕ) (b : ℕ → ℝ → ℝ≥0) (h : ∀ m μ, b m μ = 0 ∨ b m μ = 1) :
    profile_comparison n b b = weight_family_integral n b := by
  unfold profile_comparison weight_family_integral
  refine Finset.sum_congr rfl fun m _ => ?_
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  rcases h m μ with h | h <;> simp [h]

private theorem galois_profile_scale_eq_orbit_weight (sc : RationalUltrascale) {ν : Type} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (β : L ≃ₐ[ℚ] L) (hβ : ∀ γ τ', τ' ≠ β → a (γ, τ') = 0)
    (hei_103 : ∀ γ m μ, a (γ, β) m μ = 0 ∨ a (γ, β) m μ = 1) (γ : ν) : galois_profile_scale sc a γ = ultrascale_orbit_weight sc a γ := by
  classical
  have hg : ∀ τ' τ'', profile_comparison sc.n (a (γ, τ')) (a (γ, τ'')) =
      if τ'' = β then (if τ' = β then weight_family_integral sc.n (a (γ, β)) else 0) else 0 := by
    intro τ' τ''
    split_ifs with h h'
    · rw [h, h', profile_comparison_self_of_binary _ _ (hei_103 γ)]
    · rw [hβ γ τ' h', profile_comparison_zero_left]
    · rw [hβ γ τ'' h, profile_comparison_zero_right]
  unfold galois_profile_scale ultrascale_orbit_weight
  simp_rw [hg]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single β (fun b _ hb =>  by rw [hβ γ b hb, weight_family_integral_zero])
    (fun h => absurd (Finset.mem_univ _) h)]

variable {w} {sc : RationalUltrascale} {ν : Type} [Fintype ν] [DecidableEq ν] {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)]
  {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}

def Inv_100.field_range_le_of_ratios_generate (Λ : w.Inv_100 sc ν Alg_100 a o) (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) : w.W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun γ => Λ.part γ (X γ)

theorem Inv_100.conjugate_family_bound (Λ : w.Inv_100 sc ν Alg_100 a o) {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} (hX : ∀ γ, siegel_uniformization_1 (X γ)) :
    w.galois_approximation_condition sc a (fun γ => w.conjugate_integer_family 1 (X γ)) (Λ.field_range_le_of_ratios_generate X) :=
  Λ.parameter_estimate X hX

theorem Inv_100.invariant_family_single_automorphism (Λ : w.Inv_100 sc ν Alg_100 a o) (β : L ≃ₐ[ℚ] L) (hβ : ∀ γ τ', τ' ≠ β → a (γ, τ') = 0)
    (hei_103 : ∀ γ m μ, a (γ, β) m μ = 0 ∨ a (γ, β) m μ = 1) {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)}
    (hX : siegel_uniformization_1 (fun t γ => X γ t)) :
    |isi_100 (Λ.field_range_le_of_ratios_generate X) ^ 2 - ∑ γ, ultrascale_orbit_weight sc a γ| ≤ Fintype.card ν * o := by
  obtain ⟨hU, hI⟩ := joint_iff_marginals_and_independence.mp hX
  have hx : ∀ γ, mem_polar_cone_1 (Λ.part γ (X γ)) ∧ PrimeLocalAnalysis.bou_100 (X γ) (Λ.part γ (X γ)) :=
    fun γ => ⟨Λ.preserved_under_nonneg_shift γ (X γ) (hU γ), Λ.fix γ (X γ) (hU γ)⟩
  have hn : isi_100 (Λ.field_range_le_of_ratios_generate X) ^ 2 = ∑ γ, isi_100 (Λ.part γ (X γ)) ^ 2 :=
    (filtration_estimate_of_indep (h := w.toMaskedCoefficientBounds) hI hx hx).2.1
  have hg : ∀ γ, galois_profile_scale sc a γ = ultrascale_orbit_weight sc a γ := galois_profile_scale_eq_orbit_weight sc β hβ hei_103
  rw [hn, ← Finset.sum_sub_distrib]
  calc |∑ γ, (isi_100 (Λ.part γ (X γ)) ^ 2 - ultrascale_orbit_weight sc a γ)|
      ≤ ∑ γ, |isi_100 (Λ.part γ (X γ)) ^ 2 - ultrascale_orbit_weight sc a γ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h_arg_7046 : ν, o := Finset.sum_le_sum fun γ _ => by rw [← hg γ]; exact Λ.gram γ (X γ) (hU γ)
    _ = Fintype.card ν * o := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable (w)

structure UltrascaleGrowthEstimates (rational_scale_1 : RationalUltrascale) (σ : L ≃ₐ[ℚ] L) (κ : Type) (translation_domain_condition : κ → ℕ → ℝ → ℝ≥0) (β c : ℝ) where
  coordinate_polynomial_sum : ∀ (α : κ) (N : ℕ) [NeZero N], rational_scale_1.Y ^ rational_scale_1.n * (β * rational_scale_1.T) ^ c ≤ N →
    (Fintype.card w.D : ℝ) * Real.log N ≤ rational_scale_1.T → w.InvariantPairApproximation rational_scale_1 σ N (translation_domain_condition α)

variable {w}

def UltrascaleGrowthEstimates.SmallRangeSequence {rational_scale_1 : RationalUltrascale} {σ : L ≃ₐ[ℚ] L} {κ : Type} {translation_domain_condition : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (_U : w.UltrascaleGrowthEstimates rational_scale_1 σ κ translation_domain_condition β c) (N : κ → ℕ) : Prop :=
  ∀ α, N α ≠ 0 ∧ rational_scale_1.Y ^ rational_scale_1.n * (β * rational_scale_1.T) ^ c ≤ N α ∧ (Fintype.card w.D : ℝ) * Real.log (N α) ≤ rational_scale_1.T

def UltrascaleGrowthEstimates.small_range_observable {rational_scale_1 : RationalUltrascale} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] {translation_domain_condition : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.UltrascaleGrowthEstimates rational_scale_1 σ κ translation_domain_condition β c) (N : κ → ℕ) (hN : U.SmallRangeSequence N) (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N α)) : w.W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun α =>
    haveI : NeZero (N α) := ⟨(hN α).1⟩
    (U.coordinate_polynomial_sum α (N α) (hN α).2.1 (hN α).2.2).Y (X α)

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
