import P.ConfigurationTranslationFiltrationAndB_M94647
import P.PrimeCutoffConditionHolds_M89334
import P.FiniteSumRealBound_M53846

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds_1.FiniteWeights_6

open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExplicitBounds_1.meromorphic_valuation_condition_2

variable {A : DenseRationalPlaceSystem} {σ : Type} [DecidableEq σ] {Z : σ → residue_measure} {α γ : σ} {y : A.M.F}
  {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}

private theorem sum_tuple_degree_eq_mul (d : SubspaceDegree A) (F : ConfigurationTranslations Z α γ y ρ k N H π') :
    ∑ v, d.D (F.integral_tuple_of_filtration.z v) = k * d.D y := by
  have h v : d.D (F.integral_tuple_of_filtration.z v) = d.D y := by
    have e := d.degree_invariant_of_weight_parity (F.translation v)⁻¹ (F.integral_tuple_of_filtration.fin v)
    rw [F.point_eq_translation_smul] at e ⊢
    rw [show A.toNormalizedMeasureAction.aeval_preserves_congruence (F.translation v)⁻¹ (F.translation v • y) = y from
      inv_smul_smul (F.translation v) y] at e
    exact e.symm
  simp [h]

private theorem tuple_valuation_eq_mul_radius (F : ConfigurationTranslations Z α γ y ρ k N H π') :
    (F.integral_tuple_of_filtration.arithmetic_compatibility_of_three_comparisons : ℝ) = k * ρ := by
  change ((∑ v, F.integral_tuple_of_filtration.R v : ℕ) : ℝ) = _
  simp [F.r_eq_of_denominator_ne_zero]

private theorem height_mul_max_abs_le_exp {s : ℤ × ℤ} {T : ℝ} (hs : s.2 ≠ 0)
    (hT : ht s + Real.log (H + 1) ≤ T) :
    ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| ≤ Real.exp T := by
  have hpos : (0 : ℝ) < (max s.1.natAbs s.2.natAbs : ℕ) := by
    exact_mod_cast lt_max_of_lt_right (Int.natAbs_pos.2 hs)
  calc ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| = Real.exp (ht s + Real.log (H + 1)) := by
        rw [Real.exp_add, Real.exp_log (by positivity), ht, Real.exp_log hpos]
        push_cast [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
        ring
    _ ≤ Real.exp T := Real.exp_le_exp.2 hT

def finite_residue_condition_8 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → residue_measure} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : ConfigurationTranslations Z α γ y ρ k N H π') {d : SubspaceDegree A} {n : ℕ}
        (S : PrimeCutoffData d n) (s : ℤ × ℤ) (T : ℝ),
    F.BoundedAdjointLattice s → 2 * H < S.scale_power_ceiling → ht s + Real.log (H + 1) ≤ T →
    S.prime_interval_estimate (4 * (k * ρ) * F.prime_cutoff_weight S / S.η + 2 * (k + 1) * T) fun P =>
      ¬ ((P : ℕ) : ℤ) ∣ s.2 ∧ Function.Injective (fun v => (N v : ZMod P)) ∧
      (∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0) ∧
      dist (A.map_105 P (F.finsum_eq_finsum_fibers s))
          (perfect_field_interpolant (K := AlgebraicClosure (ZMod P)) P (fun v => residue_point_over_closure (N v : ZMod P))
        (fun v => A.map_105 P (F.integral_tuple_of_filtration.z v)) (residue_point_over_closure ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η)

theorem finite_log_estimate_2 : finite_residue_condition_8 := by
  rintro A σ _ _ Z α γ y ρ k H N π' F d n S s T ⟨-, hs₂, ind_103⟩ hH hT
  obtain ⟨eventually_common_zero_condition, common_zero_bound_nonneg, h_arg_3404, field_tower_derivation_property_of_uniformity⟩ := S.uniform_box_bounds_1.goodReduction F.integral_tuple_of_filtration
  have h_loc_4634 := tuple_valuation_eq_mul_radius F
  have hbound := height_mul_max_abs_le_exp hs₂ hT
  have h_loc_11833 : |((s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    nlinarith [le_max_right |(s.1 : ℝ)| |(s.2 : ℝ)|, abs_nonneg (s.2 : ℝ)]
  have h_mem_596 v : |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    have hN : |((N v : ℤ) : ℝ)| ≤ H := by exact_mod_cast F.abs_le v
    have h₁ := le_max_left |(s.1 : ℝ)| |(s.2 : ℝ)|
    have h₂ := le_max_right |(s.1 : ℝ)| |(s.2 : ℝ)|
    push_cast
    calc |(s.1 : ℝ) - N v * s.2| ≤ |(s.1 : ℝ)| + |((N v : ℤ) : ℝ)| * |(s.2 : ℝ)| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| := by
          nlinarith [abs_nonneg ((N v : ℤ) : ℝ), abs_nonneg (s.2 : ℝ)]
      _ ≤ Real.exp T := hbound
  obtain ⟨B₁, hB₁, h₁⟩ := prime_local_compatibility_holds S eventually_common_zero_condition (2 * (k * ρ) * F.prime_cutoff_weight S) S.η common_zero_bound_nonneg
    S.inv_sq_pos fun t => (h_arg_3404 t).trans_eq <| by
      rw [h_loc_4634, sum_tuple_degree_eq_mul, F.bounded_weight_decomposition, ConfigurationTranslations.prime_cutoff_weight]
  obtain ⟨B₂, hB₂, h₂⟩ := residue_exponential_estimate S s.2 T hs₂ (by exact_mod_cast h_loc_11833)
  obtain ⟨B₃, h_loc_708, h₃⟩ := prime_finset_card_bound S Finset.univ (2 * T) _ fun v _ =>
    residue_exponential_estimate S (s.1 - N v * s.2) T (sub_ne_zero.2 (ind_103 v)) (by exact_mod_cast h_mem_596 v)
  refine ⟨B₁ ∪ B₂ ∪ B₃, ?_, fun P hP hB => ?_⟩
  · rw [Finset.card_univ, Fintype.card_fin] at h_loc_708
    have hcard : ((B₁ ∪ B₂ ∪ B₃).card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    calc ((B₁ ∪ B₂ ∪ B₃).card : ℝ)
        ≤ 2 * (2 * (k * ρ) * F.prime_cutoff_weight S) / S.η + 2 * T + k * (2 * T) := by linarith
      _ = _ := by ring
  simp only [Finset.mem_union, not_or] at hB
  obtain ⟨⟨hP₁, hP₂⟩, hP₃⟩ := hB
  have h_loc_16384 := h₁ P hP hP₁
  obtain ⟨hdvd, -⟩ := h₂ P hP hP₂
  have hunit : ((s.2 : ℤ) : ZMod P) ≠ 0 := fun e =>
    hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  have h_loc_24013 v : ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0 := fun e =>
    (h₃ P hP hP₃ v (Finset.mem_univ _)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  have hinj : Function.Injective fun v => (N v : ZMod P) := by
    intro v w e
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (N v) (N w) P).1 e
    have h_le_2342 := (S.member_conditions_eq P hP).1
    obtain ⟨a₁, a₂⟩ := abs_le.1 (F.abs_le v)
    obtain ⟨b₁, b₂⟩ := abs_le.1 (F.abs_le w)
    exact F.injective (Int.eq_of_sub_eq_zero
      (Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by omega, by omega⟩))).symm
  have mab_100 := PrimeResidues_4.residue_specialization_bound F.integral_tuple_of_filtration F.threshold_eq_extension_step P (b := 4 * (k * ρ) * S.η)
    (fun E' h_loc_10644 hoff => ((field_tower_derivation_property_of_uniformity P E' h_loc_10644).2 s hoff).trans <| by rw [h_loc_4634]; gcongr) hinj hunit
    h_loc_24013
  exact ⟨hdvd, hinj, h_loc_24013, Real.le_sqrt_of_sq_le mab_100⟩

end ExplicitBounds_1.FiniteWeights_6
