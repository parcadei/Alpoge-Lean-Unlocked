module

public import P.FiniteWeightedFiberBound_M12591
public import P.ExistsMaximalIdealOfValuation_M27479

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.EquivariantCones
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem exists_equivariant_approximation_same_value {ω : indexed_polynomial_family_parameter_condition} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} {j n : ℕ}
    (ha : nonnegative_function_family_bound j a) (hjn : j ≤ n) {R B e τ ε : ℝ} (J : w.EquivariantApproximation ω β q j a R B e τ ε) :
    ∃ J' : w.EquivariantApproximation ω β q n a R B e τ ε, J'.Y = J.Y := by
  refine ⟨{ Y := J.Y, eqv := J.eqv, preserved_under_nonneg_shift := J.preserved_under_nonneg_shift, fix := J.fix, approx := J.approx, names := ?_ }, rfl⟩
  intro X hX
  have blo_104 := J.names X hX
  unfold com_125.Field.Quantitative_1.FlatUltrafilterModel.IndexedClassPresentation at blo_104 ⊢
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω blo_104 le_rfl fun P _ hP E hE => ?_
  have hle_121 : siegel_uniformization_1 E ∧ thi_100 (fun o => E o ≠ w.pow_100 P n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X o))) ≤ τ := hE
  have number_field_polynomial_4 : siegel_uniformization_1 (Ari_102.PrimeLocalAnalysis.dist_le_of_rare_residue_error (P : ℕ) j ∘ E) := hle_121.1.comp (residue_map_of_le (p := (P : ℕ)) hjn)
  have h_loc_10644 : ∀ o, E o = w.pow_100 P n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X o)) →
      (Ari_102.PrimeLocalAnalysis.dist_le_of_rare_residue_error (P : ℕ) j ∘ E) o = w.pow_100 P j (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X o)) := by
    intro o h
    simp only [Function.comp_apply, h, Ari_102.PrimeLocalAnalysis.dist_le_of_rare_residue_error]
    rw [ZMod.natCast_val]
    by_cases hP' : P ∈ w.GermExpressionBound
    · rw [← w.power_basis_bound_compatibility hP' hjn, ZMod.castHom_apply]
    · simp [com_125.Field.Quantitative_1.FlatUltrafilterModel.pow_100, hP']
  have hpr : thi_100 (fun o => (Ari_102.PrimeLocalAnalysis.dist_le_of_rare_residue_error (P : ℕ) j ∘ E) o ≠ w.pow_100 P j (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X o))) ≤
      thi_100 (fun o => E o ≠ w.pow_100 P n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X o))) :=
    MeasureTheory.measureReal_mono (fun o h h' => h (h_loc_10644 o h')) (MeasureTheory.measure_ne_top _ _)
  have hcone : w.exists_derivation_over_algebraic_extension.con_100 P n a E = w.exists_derivation_over_algebraic_extension.con_100 P j a (Ari_102.PrimeLocalAnalysis.dist_le_of_rare_residue_error (P : ℕ) j ∘ E) := by
    unfold com_125.FlatUltrafilterModel.con_100
    by_cases h7 : 7 ≤ (P : ℕ)
    · simp only [dif_pos h7]
      rw [(Cone.filtration_sum_descends (w.exists_derivation_over_algebraic_extension.sys P h7) ha hjn hle_121.1).2]
    · simp only [dif_neg h7]
  rw [hcone]
  have hH : w.prime_power_lift_condition_1 P j τ (Ari_102.PrimeLocalAnalysis.dist_le_of_rare_residue_error (P : ℕ) j ∘ E) (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X o)) :=
    ⟨number_field_polynomial_4, hpr.trans hle_121.2⟩
  exact hP _ hH

theorem equivariant_approximation_cast {ω : indexed_polynomial_family_parameter_condition} {β : L ≃ₐ[ℚ] L} {q n : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0}
    {R B e τ ε : ℝ} (h : a = a') (J : w.EquivariantApproximation ω β q n a R B e τ ε) :
    (h ▸ J : w.EquivariantApproximation ω β q n a' R B e τ ε).Y = J.Y := by
  subst h
  rfl

theorem equivariant_approximation_enlarge {ω : indexed_polynomial_family_parameter_condition} {β : L ≃ₐ[ℚ] L} {q n : ℕ} [NeZero q] {b : ℕ → ℝ → ℝ≥0}
    {R B e τ ε e₁ : ℝ} (J : w.EquivariantApproximation ω β q n b R B e τ ε) (hb : nonnegative_function_family_bound n b) (κ : ℝ≥0) (hκ : κ ≤ 1)
    (hω : w.GeneratedFunctionAlgebra ω) (hε : 0 ≤ ε) (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (he₁ : 0 < e₁)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (R + 2) * (B + w.extension_set_of_finset * (R + 2) * Real.log (2 * (R + 2) / e))) /
      e₁ ^ 3 ≤ ω.Λ) :
    ∃ J' : w.EquivariantApproximation ω β q n (κ • b) (2 * (R + 2)) (B + w.extension_set_of_finset * (R + 2) * Real.log (2 * (R + 2) / e))
        (30 * e + e₁) τ (ε + e₁), ∀ X, J'.Y X = κ • J.Y X := by
  classical
  obtain ⟨J', hJ'⟩ := w.equivariant_approximation_family (Finset.univ : Finset Unit) (N := 1) (by simp) le_rfl (fun _ => b)
    (fun _ => κ) (fun _ => J) hω hε (fun _ _ => hb) (fun _ _ => hκ) hR hB he he1 he₁ rfl
    (by simpa using hΛ)
  have hst : (fun m μ => ∑ i ∈ (Finset.univ : Finset Unit), (fun _ => κ) i * (fun _ => b) i m μ) = κ • b := by
    funext m μ
    simp
  obtain ⟨invariant_pair_approx, h_loc_16190⟩ := com_125.Field.Quantitative_1.FlatUltrafilterModel.EquivariantApproximation.mono w (R' := 2 * (R + 2))
    (B' := B + w.extension_set_of_finset * (R + 2) * Real.log (2 * (R + 2) / e)) (e' := 30 * e + e₁) (τ' := τ) (ε' := ε + e₁) (hst ▸ J')
    (le_of_eq (by simp)) (le_of_eq (by simp)) (le_of_eq (by simp)) le_rfl (le_of_eq (by simp))
  refine ⟨invariant_pair_approx, fun X => ?_⟩
  rw [h_loc_16190, equivariant_approximation_cast w hst J', hJ' X]
  show ((Finset.univ : Finset Unit).toList.map fun _ => κ • J.Y X).foldr (· ⊞₂ ·) 0 = κ • J.Y X
  simp [Ari_102.MetricCone.box_zero_eq_top]

theorem weighted_fiber_estimate_zero_1 {R B e : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.WeightedFiberEstimate (0 : w.W.M.F) R B e := by
  have hr : filtration_level_condition (0 : w.W.M.F) 0 := ⟨(filtration_at_zero one_pos).2.1, (filtration_at_zero one_pos).2.2⟩
  refine ⟨(0 : w.W.M.F).exists_maximal_ideal_of_valuation, (Ext.IsRat.exists_maximal_ideal_of_valuation (ArithmeticMeasure_6.exists_gluing_root _) hr).mono ?_ ?_, ?_⟩
  · simp [Mri_100.projection_eq_zero_of_galois]; linarith
  · rw [ArithmeticMeasure_6.number_field_height_zero_1]; linarith
  · have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal (w.W.M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact w.W.mass
    rw [polynomial_point_condition.dist_normalized_eq_abs_shift h_loc_18941, Mri_100.projection_eq_zero_of_galois, abs_zero];   exact he

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.EquivariantCones
