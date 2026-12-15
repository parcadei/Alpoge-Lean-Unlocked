module

public import P.ArithmeticAction_M51426
public import P.LogPlaceWeightNonneg_M71561

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem projector_log_weight_bound : ∃ C : ℝ, 0 < C ∧ ∀ (h : MaskedCoefficientBounds L) (extension_set_of_finset : ℝ) (m0 : ℕ), EquivariantRadialContraction h extension_set_of_finset m0 →
    ∀ (p : PadicComplexValuation L) (s : RationalShadowApproximation h p) (x : h.W.M.F) (R B : ℝ), h.IsRat x R B → 1 ≤ R →
      isi_100 (exi_148 x) * (1 + h.log_place_weight p * s.sum_nat_abs_coeff_le) ≤ 1 →
        h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b ((sum_index_at h.toExt).φ x) s.field_range_le_of_ratios_generate ≤
          B + 1 + C * extension_set_of_finset * R * Real.log (2 * R * (1 + h.log_place_weight p * s.sum_nat_abs_coeff_le)) ^ 2 := by
  classical
  obtain ⟨C, hC, hF⟩ := ExtendedRiemannHypothesis_1.EquivariantResidueModel.exists_uniform_rational_height_bound (L := L)
  refine ⟨C, hC, fun h extension_set_of_finset m0 hL p s x R B hx hR eval2_smul_of_is_homogeneous => ?_⟩
  let e : ∀ q : PadicComplexValuation L, RationalShadowApproximation h q := fun q => ⟨[], by simp, by simp, by simp⟩
  let S : ∀ q : PadicComplexValuation L, EquivariantResidueModel h (sum_index_at h.toExt) q := Function.update (fun q => (e q).differential_height_of_lattice_pairs) p s.differential_height_of_lattice_pairs
  have hSp : S p = s.differential_height_of_lattice_pairs := by simp [S]
  have h_loc_3150 : exists_aeval_compatible_specialization S {p} = h.log_place_weight p * s.sum_nat_abs_coeff_le := by
    simp [exists_aeval_compatible_specialization, hSp, RationalShadowApproximation.lattice_pair_length_eq_coeff_sum]
  have hHs : finite_place_sum S {p} x = h.height_1 x - h.log_place_weight p * s.exists_common_exceptional_integer x := by
    simp only [finite_place_sum, Finset.sum_singleton, hSp]
    rfl
  have hoff : s.exists_common_exceptional_integer x = (h.exists_alg_closed_valuation_extension p).b ((sum_index_at h.toExt).φ x) s.field_range_le_of_ratios_generate := by
    have hc : x.exists_maximal_ideal_of_valuation = x := by
      unfold Mri_100.exists_maximal_ideal_of_valuation
      rw [hx.mean, neg_zero, Mri_100.scalar_action_zero]
    simp only [RationalShadowApproximation.exists_common_exceptional_integer, hc]
  obtain ⟨h1, -⟩ := hF h extension_set_of_finset m0 hL (sum_index_at h.toExt) S {p} x R B hx hR (by rwa [h_loc_3150])
  rw [hHs, h_loc_3150] at h1
  have hB := hx.ht
  rw [← hoff]
  linarith

end ExtendedRiemannHypothesis_1.Sub_100
