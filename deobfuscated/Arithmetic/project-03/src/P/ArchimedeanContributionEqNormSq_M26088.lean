module
public import P.LiftOfValuationAndNonresonance_M38405

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open NumberField Module Neron_1 MeasureTheory
open scoped NNReal ENNReal

namespace branch_index_type

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]

theorem archimedean_contribution_eq_norm_sq (hs : Function.Surjective (algebraMap K F)) (m : AffineFunctionFieldModel K F 0) {b : K}
    (hb : (m.coeff : F) = algebraMap K F b) (s : K →+* ℂ) : m.archimedean_contribution s = (‖s b‖₊ : ℝ≥0∞) ^ 2 := by
  have hbij : Function.Bijective (algebraMap K m.ring) := by
    refine ⟨(algebraMap K m.ring).injective, fun r => ?_⟩
    obtain ⟨c, hc⟩ := hs r
    exact ⟨c, Subtype.ext hc⟩
  let e := RingEquiv.ofBijective (algebraMap K m.ring) hbij
  have he : e.symm m.coeff = b := by
    rw [RingEquiv.symm_apply_eq]
    apply Subtype.ext
    simp [e, hb]
  let φ₀ : m.ring →+* ℂ := s.comp e.symm.toRingHom
  have hφ₀ : φ₀.comp (algebraMap K m.ring) = s := by
    ext c
    have : e.symm (algebraMap K m.ring c) = c := e.symm_apply_apply c
    simp [φ₀, this]
  have huniq : ∀ φ : m.ring →+* ℂ, φ.comp (algebraMap K m.ring) = s → φ = φ₀ := by
    intro φ hφ
    ext r
    obtain ⟨c, rfl⟩ := hbij.2 r
    rw [← RingHom.comp_apply, hφ, ← RingHom.comp_apply, hφ₀]
  have com_102 : ∀ z : Fin 0 → ℂ, (∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap K m.ring) = s ∧
      ∀ j, φ (m.coord j) = z j}, (‖φ.1 m.coeff‖₊ : ℝ≥0∞) ^ 2) = (‖s b‖₊ : ℝ≥0∞) ^ 2 := by
    intro z
    rw [tsum_eq_single ⟨φ₀, hφ₀, fun j => j.elim0⟩]
    · simp [φ₀, he]
    · intro φ hφ
      exact absurd (Subtype.ext (huniq φ.1 φ.2.1)) hφ
  unfold AffineFunctionFieldModel.archimedean_contribution
  simp only [com_102]
  rw [lintegral_const, volume_pi, Measure.pi_univ]
  simp

theorem volume_form_proportional_iff (hL : additive_lattice_condition) (hs : Function.Surjective (algebraMap K F)) :
    ∃ m : AffineFunctionFieldModel K F 0, m.Regular_1 ∧ ∀ m' : AffineFunctionFieldModel K F 0,
      m'.Regular_1 ↔ ∃ a : K, m'.base_change_volume_form K F = algebraMap K F a • m.base_change_volume_form K F := by
  have hbasis : Dua_100 K (Fin.elim0 : Fin 0 → F) := by
    refine ⟨algebraicIndependent_empty_type, ⟨⟨{1}, eq_top_iff.2 fun y _ => ?_⟩⟩⟩
    obtain ⟨c, rfl⟩ := hs y
    have hy : algebraMap K F c ∈ IntermediateField.adjoin K (Set.range (Fin.elim0 : Fin 0 → F)) :=
      IntermediateField.algebraMap_mem _ c
    have : algebraMap K F c =
        (⟨_, hy⟩ : IntermediateField.adjoin K (Set.range (Fin.elim0 : Fin 0 → F))) • (1 : F) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  obtain ⟨⟨m, parabolic_automorphism_and_mul_inv, -⟩, -⟩ := (hL K F 0).2 1 Fin.elim0 hbasis one_ne_zero
  have hm1 : (m.coeff : F) = algebraMap K F 1 := by rw [parabolic_automorphism_and_mul_inv, map_one]
  have complex_function_pairing : ∀ n : AffineFunctionFieldModel K F 0,
      n.base_change_volume_form K F = (n.coeff : F) • exteriorPower.ιMulti F 0 (Fin.elim0 : Fin 0 → Ω[F⁄K]) := by
    intro n
    simp only [AffineFunctionFieldModel.base_change_volume_form, Algebra.algebraMap_self, RingHom.id_apply]
    congr 2 <;> funext j <;> exact j.elim0
  have hreg : ∀ n : AffineFunctionFieldModel K F 0, n.Regular_1 := by
    intro n s
    obtain ⟨b, hb⟩ := hs n.coeff
    have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
      rintro rfl
      exact n.coeff_ne_zero (by simpa using hb.symm)
    rw [archimedean_contribution_eq_norm_sq hs n hb.symm]
    exact ⟨ENNReal.pow_pos (ENNReal.coe_pos.2 (nnnorm_pos.2 ((map_ne_zero s).2 analytic_polynomial_condition_of_special_linear))) 2,
      ENNReal.pow_lt_top ENNReal.coe_lt_top⟩
  refine ⟨m, hreg m, fun m' => ⟨fun _ => ?_, fun _ => hreg m'⟩⟩
  obtain ⟨b, hb⟩ := hs m'.coeff
  refine ⟨b, ?_⟩
  rw [complex_function_pairing, complex_function_pairing, hm1, ← hb, map_one, one_smul]

end branch_index_type

public theorem abstract_core_condition_holds : abstract_core_condition := by
  intro h_loc_18930 h_finite_24 hN h_loc_22687 R C int_109 K _ A
  refine ⟨(h_loc_22687 K A).2, ?_⟩
  rcases Nat.eq_zero_or_pos A.dim with h0 | hg
  · have hs := ((h_loc_22687 K A).1 h0).2
    rw [h0]
    exact branch_index_type.volume_form_proportional_iff h_loc_18930 hs
  · obtain ⟨_, τ, μ, u, W, T, hμ, hτ, hW, hu, hzar, -⟩ := int_109 0 K A
    obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, h_arg_14555, h_arg_480, h_arg_4438, _c, hψ, commuting_matrix_polynomial_relation, -⟩ :=
      hN A.dim μ 2 two_pos K A (algebraMap K base_field) τ u W T hg hμ even_two hτ hW hu hzar
    exact h_finite_24 K A.coordinate_field_of_two_families F (algebraMap K base_field) ψ hψ A.dim φ₀ x₀ commuting_matrix_polynomial_relation

end w_arith.AbelianHeights_1.Dual
