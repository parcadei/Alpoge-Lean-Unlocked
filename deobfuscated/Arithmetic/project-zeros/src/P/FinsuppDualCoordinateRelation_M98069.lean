module

public import P.ArithmeticAction_M51426
public import P.ExistsPermutationFixingFieldRange_M23372
public import P.ExistsSupportedApproximation_M51154

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem finsupp_dual_coordinate_relation (h : Ext L) {A B : Set h.W.M.F} (hAB : quadruple_pair_condition h A B) (g : configuration_permutation_subgroup prime_measure_index)
    (J₀ : Finset prime_measure_index) :
    ∃ (k : configuration_permutation_subgroup prime_measure_index) (I J : Finset prime_measure_index), Disjoint J J₀ ∧ Disjoint I J ∧
      (∀ y ∈ A, k • y = g • y ∧ supported_on_variables I (k • y)) ∧ ∀ z ∈ B, supported_on_variables J (k • z) := by
  obtain ⟨g₀, I, I', h_le_57, hA, hB⟩ := hAB
  obtain ⟨S, hS⟩ := (g * g₀⁻¹).2
  obtain ⟨e, I'', h_ne_zero_1233, he⟩ := exists_disjoint_translate I' (I ∪ S ∪ J₀)
  have heR := (residue_index_sets_compatible.renaming he).1
  simp only [Finset.disjoint_union_right] at h_ne_zero_1233
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h_ne_zero_1233
  refine ⟨g * g₀⁻¹ * e * g₀, I ∪ S, I'', h4, Finset.disjoint_union_left.2 ⟨h2.symm, h3.symm⟩, ?_, ?_⟩
  · intro y hy
    have hfix : e • g₀ • y = g₀ • y :=
      hA y hy e (I' ∪ I'') heR (Finset.disjoint_union_right.2 ⟨h_le_57, h2.symm⟩)
    have hk : (g * g₀⁻¹ * e * g₀) • y = (g * g₀⁻¹) • g₀ • y := by
      simp only [mul_smul, hfix]
    refine ⟨by rw [hk, mul_smul, inv_smul_smul], ?_⟩
    rw [hk]
    exact ((hA y hy).mono Finset.subset_union_left).renaming (hS.mono Finset.subset_union_right)
  · intro z hz
    have hz' : supported_on_variables I'' (e • g₀ • z) := by
      have := supported_on_variables.exists_coordinate_basis_extension (I := ∅) (by simpa using hB z hz) he (Finset.disjoint_empty_left _)
      simpa using this
    have hk : (g * g₀⁻¹ * e * g₀) • z = e • g₀ • z := by
      have hfix : (g * g₀⁻¹) • e • g₀ • z = e • g₀ • z := hz' (g * g₀⁻¹) S hS h3
      rw [← hfix]
      simp only [mul_smul]
    rw [hk]
    exact hz'

theorem exists_permutation_fixing_field_range {h : MaskedCoefficientBounds L} {p : PadicComplexValuation L} (s : RationalShadowApproximation h p) (J₀ : Finset prime_measure_index)
    (hs : ∀ z ∈ s.bounded_complexity_polynomial_locus, supported_on_variables J₀ z) {I₀ J : Finset prime_measure_index} (hIJ : Disjoint I₀ J) :
    ∃ σ : configuration_permutation_subgroup prime_measure_index, (h.exists_universal_polynomial_system p).ordered_iso_apply_mem σ s.field_range_le_of_ratios_generate = s.field_range_le_of_ratios_generate ∧
      (∀ x : h.W.M.F, supported_on_variables I₀ x → σ • (sum_index_at h.toExt).φ x = (sum_index_at h.toExt).φ x) ∧
      ∃ invariant_pair_approx : Finset prime_measure_index, uniform_number_field_property_2 invariant_pair_approx ∧ Disjoint invariant_pair_approx J₀ ∧
        ∀ x : h.W.M.F, supported_on_variables J x → supported_on_variables invariant_pair_approx (σ • (sum_index_at h.toExt).φ x) := by
  exact DisjointReindexing.exists_permutation_fixing_field_range s J₀ hs hIJ

theorem exists_supported_approximation (h : Ext L) {z : h.W.M.F} (hz : z.mul_volume_ball_le_lintegral_of_circle_average = 0) {J : Finset prime_measure_index} (blo_104 : supported_on_variables J z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : h.W.M.F, admissible_field_set z' ∧ filtration_condition_1 z' ∧ supported_on_variables J z' ∧ dist z z' ≤ ε := by
  exact NumberFieldGalois_9.exists_supported_approximation h hz blo_104 hε

end ExtendedRiemannHypothesis_1.Sub_100
