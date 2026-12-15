module

public import P.RecursiveDegreeScaleEstimate_M80571
public import P.ExistsResidueSpecialization_M80458
public import P.ConjugateActionErrorLeQuarter_M34304

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.GaloisMeasure_9
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2
open com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2.PlaceIntegration_1 ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : BlowupSequenceOpenCover L)

theorem witt_coordinate_estimate_of_house_bound {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ z, NeZero (q z)]
    {X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z)} (hX : E.coordinate_extension_condition X) {x y : ι} (hxy : x ≠ y) (u : 𝓞 L)
    (hu : NumberField.house (u : L) ≤ E.sc.T ^ 62) (hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T)
    (hq : (q y : ℝ) * (8 * E.sc.T ^ 66 * E.g.β) ≤ q x) :
    thi_100 (fun o => E.w.conjugate_integer_family 1 (E.w.galois_translate 1 (X x) fun o => u * E.w.conjugate_integer_family 1 (X y) o) o ≠
      E.w.conjugate_integer_family 1 (X x) o + u * E.w.conjugate_integer_family 1 (X y) o) ≤ E.sc.τ / 4 := by
  have hT := E.sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ E.sc.T := by linarith
  have extension_size_le : E.w.extension_set_of_finset ^ 10 ≤ E.sc.T := E.log_terms_le_fractional_powers.2.2.2
  have h_loc_1976 : E.w.extension_set_of_finset ^ 2 ≤ E.sc.T := by
    rcases le_total |E.w.extension_set_of_finset| 1 with h | h
    · have : E.w.extension_set_of_finset ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
      linarith
    · calc E.w.extension_set_of_finset ^ 2 = |E.w.extension_set_of_finset| ^ 2 := (sq_abs _).symm
        _ ≤ |E.w.extension_set_of_finset| ^ 10 := pow_le_pow_right₀ h (by norm_num)
        _ = E.w.extension_set_of_finset ^ 10 := by rw [pow_abs, abs_of_nonneg (by positivity)]
        _ ≤ E.sc.T := extension_size_le
  set r : ℝ := E.w.extension_set_of_finset ^ 2 * Fintype.card E.w.D * E.sc.T ^ 62 * q y with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, basis_coordinate_size (E.w.is_transcendence_basis_sum_elim 1) (u * E.w.conjugate_integer_family 1 (X y) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold basis_coordinate_size
    refine Finset.sup_le fun i _ => ?_
    have h := ArithmeticMeasureData.NumberFieldVolume_5.basis_coordinate_sum_le E.w u hu (X y o) i
    have h' : (((E.w.is_transcendence_basis_sum_elim 1).repr (u * E.w.conjugate_integer_family 1 (X y) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : siegel_uniformization_1 (exi_114 (X x) fun o => ((fun γ : FiniteSystemHypotheses x y => X γ.1 o), X y o)) := distinct_coordinate_moduli_aux hX hxy
  have hi : Ari_102.PrimeLocalAnalysis.Indep (X x) fun o => u * E.w.conjugate_integer_family 1 (X y) o := by
    refine ResidueSums.indep_of_observable_relation h.alg_100 fun o o' h_loc_22284 => ?_
    have h1 : X y o = X y o' := congrArg Prod.snd h_loc_22284
    simp only [FlatUltrafilterModel.conjugate_integer_family, h1]
  have h_loc_3471 := modular_shift_error_bound (E.w.is_transcendence_basis_sum_elim 1) h.exists_level_three_translate hi hB
  refine le_trans (le_of_eq ?_) (h_loc_3471.trans ?_)
  · rfl
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q y := by
    have : 0 < q y := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have tan_101 : (0 : ℝ) ≤ q y := by linarith
  have hceil : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have hr' : r ≤ E.sc.T ^ 65 * q y := by
    calc r = E.w.extension_set_of_finset ^ 2 * Fintype.card E.w.D * E.sc.T ^ 62 * q y := hr
      _ ≤ E.sc.T * E.sc.T * E.sc.T ^ 62 * q y := by gcongr
      _ ≤ E.sc.T * E.sc.T * E.sc.T ^ 62 * q y * E.sc.T := le_mul_of_one_le_right (by positivity) pol_110
      _ = E.sc.T ^ 65 * q y := by ring
  have h_loc_2044 : (1 : ℝ) ≤ E.sc.T ^ 65 * q y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ pol_110) tangent_size_one_of_height_axioms
  have hnum : (Fintype.card E.w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * E.sc.T ^ 66 * q y := by
    calc (Fintype.card E.w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ E.sc.T * (E.sc.T ^ 65 * q y + E.sc.T ^ 65 * q y) := by
          gcongr
          linarith
      _ = 2 * E.sc.T ^ 66 * q y := by ring
  have h_ne_zero_1056 : 0 < E.g.β := E.g.beta_condition
  have h_loc_15369 : E.g.β⁻¹ ≤ E.sc.τ := E.log_terms_le_fractional_powers.1.1.2
  have hQx : (0 : ℝ) < q x := by
    have : 0 < q x := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  rw [div_le_iff₀ hQx]
  have h_le_4907 : 0 ≤ E.sc.τ / 4 := by linarith [E.sc.tau_pos]
  calc (Fintype.card E.w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * E.sc.T ^ 66 * q y := hnum
    _ = E.g.β⁻¹ / 4 * (q y * (8 * E.sc.T ^ 66 * E.g.β)) := by
        field_simp
        ring
    _ ≤ E.sc.τ / 4 * (q y * (8 * E.sc.T ^ 66 * E.g.β)) := by
        gcongr
    _ ≤ E.sc.τ / 4 * q x := mul_le_mul_of_nonneg_left hq h_le_4907

end ExtendedRiemannHypothesis_1.GaloisMeasure_9

end
