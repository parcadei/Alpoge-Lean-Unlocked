module
public import P.PairedIntegralsEqDiagonal_M43883
public import P.ExistsJointModularModel_M32126
public import P.ProjectiveCoordinateBound_M08004

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 PrimeMeasureEstimates_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] (D : CommonMeasureFamily W)

theorem bounded_profile_comparison {e e' : characteristic_locus → ZMod p} (he : siegel_uniformization_1 (exi_114 e e')) {Δ : Type} {Z : characteristic_locus → Δ}
    (int_109 : Indep (exi_114 e e') Z) (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, measurable_bounded_on_fundamental_interval p (d v)) (hc : ∀ v, measurable_bounded_on_fundamental_interval p (c v)) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, bou_100 Z (y v)) (s : OnePoint (ZMod p)) :
    isi_100 (real_place_factor p N (fun v => (D.indicator_transform_at_six (d v) (projective_linear_combination e e' v) ⊞₂ (D.indicator_transform_at_six (c v) e ⊞₂ D.indicator_transform_at_six (c v) e')) ⊞₂ y v) s) ^ 2 =
      ∫ μ, (2 * (∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ)) ^ 2 +
          ((μ.toNNReal * projective_weight_sum_2 N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2) ∂D.m +
        isi_100 (real_place_factor p N y s) ^ 2 := by
  classical
  set E : Fin 2 → characteristic_locus → ZMod p := ![e, e']
  have h_loc_108 : siegel_uniformization_1 fun ω α => E α ω := by
    have h := FiniteMeasureModels.siegel_uniformization_comp_equiv he (finTwoArrowEquiv (ZMod p)).symm
    convert h using 2 with ω
    funext α
    fin_cases α <;> simp [E, exi_114]
  obtain ⟨B, h_arg_8363, h_mem_1976⟩ := siegel_uniformization_1.periodic_relation_of_coefficients he int_109
  have hB : B.Is fun ω α => E α ω := by
    unfold FilteredNilpotentGenerators.Is at h_arg_8363 ⊢
    rw [← h_arg_8363]
    ext a b
    change (fun α => E α a) = (fun α => E α b) ↔ exi_114 e e' a = exi_114 e e' b
    constructor
    · intro h
      exact Prod.ext (congrFun h 0) (congrFun h 1)
    · intro h
      have h1 : e a = e b := congrArg Prod.fst h
      have h2 : e' a = e' b := congrArg Prod.snd h
      funext α
      fin_cases α <;> simp [E, h1, h2]
  obtain ⟨B', hm, hF, -, hH⟩ := D.lattice_atlas_interval_bound h_loc_108 hB
  have h_loc_2618 : ∀ v : OnePoint (ZMod p), lattice_atlas_compatible p 2 (projective_line_vector_1 v) := by
    intro v l hl
    rw [Finsupp.mem_support_iff] at hl
    rw [Finset.mem_range]
    by_contra h2
    apply hl
    have h0 : l ≠ 0 := by omega
    have h1 : l ≠ 1 := by omega
    induction v using OnePoint.rec with
    | infty => simp [projective_line_vector_1, Ari_102.PrimeLocalAnalysis.e, Finsupp.single_apply, Ne.symm h1]
    | coe s => simp [projective_line_vector_1, Ari_102.PrimeLocalAnalysis.e, Finsupp.single_apply, Ne.symm h0, Ne.symm h1]
  have coefficient_linear_map_3 : ∀ γ, measurable_bounded_on_fundamental_interval p γ → ∀ v, B'.F γ (projective_line_vector_1 v) = D.indicator_transform_at_six γ (projective_linear_combination e e' v) := by
    intro γ hγ v
    rw [hF γ (projective_line_vector_1 v) hγ (basis_add_smul_ne_zero v) (h_loc_2618 v)]
    congr 1
    funext ω
    induction v using OnePoint.rec with
    | infty => simp [projective_line_vector_1, projective_linear_combination, Fin.sum_univ_two, E, Ari_102.PrimeLocalAnalysis.e]
    | coe s => simp [projective_line_vector_1, projective_linear_combination, Fin.sum_univ_two, E, Ari_102.PrimeLocalAnalysis.e, ZMod.natCast_zmod_val]
  have hV : ∀ γ, measurable_bounded_on_fundamental_interval p γ → ContinuousMeasureTheory_1.V B' γ = D.indicator_transform_at_six γ e ⊞₂ D.indicator_transform_at_six γ e' := by
    intro γ hγ
    unfold ContinuousMeasureTheory_1.V
    have i0 : lattice_atlas_compatible p 2 (Ari_102.PrimeLocalAnalysis.e p 0) := by
      intro l hl
      simp [Ari_102.PrimeLocalAnalysis.e, Finsupp.support_single_ne_zero] at hl
      simp [hl]
    have ist_101 : lattice_atlas_compatible p 2 (Ari_102.PrimeLocalAnalysis.e p 1) := by
      intro l hl
      simp [Ari_102.PrimeLocalAnalysis.e, Finsupp.support_single_ne_zero] at hl
      simp [hl]
    rw [hF γ _ hγ (exponent_ne_zero_1 0) i0, hF γ _ hγ (exponent_ne_zero_1 1) ist_101]
    congr 2 <;> funext ω <;> simp [Fin.sum_univ_two, E, Ari_102.PrimeLocalAnalysis.e]
  have hunif : ∀ s : OnePoint (ZMod p), siegel_uniformization_1 (projective_linear_combination (p := p) e e' s) := by
    intro s
    induction s using OnePoint.rec with
    | infty => exact FiniteMeasureModels.uniformization_right he
    | coe s =>
      let f : ZMod p × ZMod p →+ ZMod p :=
        AddMonoidHom.fst _ _ + (AddMonoidHom.mulLeft ((s.val : ZMod p))).comp (AddMonoidHom.snd _ _)
      have hf : Function.Surjective f := fun a => ⟨(a, 0), by simp [f]⟩
      have h := siegel_uniformization_1.comp he (prime_condition_of_surjective f hf)
      convert h using 1
      funext ω
      simp [f, projective_linear_combination, exi_114]
  have hon : ∀ s : OnePoint (ZMod p), ∀ γ, measurable_bounded_on_fundamental_interval p γ →
      mem_polar_cone_1 (D.indicator_transform_at_six γ (projective_linear_combination e e' s)) ∧ B.power_series_evaluation_condition (D.indicator_transform_at_six γ (projective_linear_combination e e' s)) := by
    intro s γ hγ
    have hu : siegel_uniformization_1 fun ω (_ : Unit) => projective_linear_combination (p := p) e e' s ω := by
      have h := FiniteMeasureModels.siegel_uniformization_comp_equiv (hunif s) (Equiv.funUnique Unit (ZMod p)).symm
      convert h using 2 with ω
      funext u
      simp
    obtain ⟨𝒦, -, hmem, hK, -⟩ := D.flat (E := fun (_ : Unit) => projective_linear_combination (p := p) e e' s) hu
    have hx := hK _ (hmem γ () hγ)
    refine ⟨hx.1, bou_100.on hx.2 ?_⟩
    unfold FilteredNilpotentGenerators.filtered_generator_condition_1
    rw [← h_arg_8363]
    intro a b hab
    change exi_114 e e' a = exi_114 e e' b at hab
    have h1 : e a = e b := congrArg Prod.fst hab
    have h2 : e' a = e' b := congrArg Prod.snd hab
    change (fun _ : Unit => projective_linear_combination (p := p) e e' s a) = fun _ : Unit => projective_linear_combination (p := p) e e' s b
    induction s using OnePoint.rec with
    | infty => simp [projective_linear_combination, h2]
    | coe s => simp [projective_linear_combination, h1, h2]
  have complex_function_pairing : ∀ s : OnePoint (ZMod p), (∀ l, 2 ≤ l → projective_functional s (Finsupp.single l 1) = 0) ∧ projective_functional s ≠ 0 := by
    intro s
    refine ⟨fun l hl => ?_, fun h => ?_⟩
    · have h0 : l ≠ 0 := by omega
      have h1 : l ≠ 1 := by omega
      induction s using OnePoint.rec with
      | infty => simp [projective_functional, indexed_coordinate_functional, Finsupp.single_apply, Ne.symm h0]
      | coe s => simp [projective_functional, indexed_coordinate_functional, Finsupp.single_apply, Ne.symm h0, Ne.symm h1]
    · have h1 := (projective_pairing_eq_zero_iff (s := s) (t := OnePoint.infty)).1 (by rw [h]; rfl)
      have h2 := (projective_pairing_eq_zero_iff (s := s) (t := ((0 : ZMod p) : OnePoint (ZMod p)))).1 (by rw [h]; rfl)
      rw [h1] at h2
      exact OnePoint.infty_ne_coe _ h2
  have hpos : ∀ v ∈ N, ∀ γ, measurable_bounded_on_fundamental_interval p γ → ContinuousMeasureTheory_1.AlgebraicCoordinateData B' γ (y v) := by
    intro v wed_100 γ hγ s
    have hoff : B.uniform_polynomial_criterion W (y v) := bou_100.exists_common_exceptional_integer (hy v wed_100) h_mem_1976
    constructor
    · have h := hon s γ hγ
      change 0 ≤ matrix_family_bilinear_form (y v) (B'.F γ (projective_line_vector_1 s))
      rw [coefficient_linear_map_3 γ hγ s, matrix_family_pairing_comm, bilinear_form_eq_zero_of_polar_1 h.1 h.2 hoff]
    · have h := hH γ (projective_functional s) hγ (complex_function_pairing s).1 (complex_function_pairing s).2
      change 0 ≤ matrix_family_bilinear_form (y v) (B'.H γ (projective_functional s))
      rw [matrix_family_pairing_comm, bilinear_form_eq_zero_of_polar_1 h.1 h.2 hoff]
  have h_loc_11649 : real_place_factor p N (fun v => (D.indicator_transform_at_six (d v) (projective_linear_combination e e' v) ⊞₂ (D.indicator_transform_at_six (c v) e ⊞₂ D.indicator_transform_at_six (c v) e')) ⊞₂ y v) s =
      real_place_factor p N (fun v => (ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B' (d v) v ⊞₂ ContinuousMeasureTheory_1.V B' (c v)) ⊞₂ y v) s := by
    congr 1
    funext v
    rw [hV (c v) (hc v)]
    change _ = (B'.F (d v) (projective_line_vector_1 v) ⊞₂ _) ⊞₂ y v
    rw [coefficient_linear_map_3 (d v) (hd v) v]
  rw [h_loc_11649, projective_coordinate_bound_1 B' N d c hd hc hpos s, hm]

end com_125.Cone
