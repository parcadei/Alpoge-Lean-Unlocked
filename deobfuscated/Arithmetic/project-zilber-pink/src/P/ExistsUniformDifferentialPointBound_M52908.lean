module
public import P.ResidueCoordinates_M97464
public import P.GaloisFieldMeasureCondition_M09036
public import P.OneLeBetaMulScale_M94233
public import P.ExistsCoordinateFamily_M91323
public import P.NumberFieldCoordinateConditions_M21008
public import P.ResidueMeasureEstimate_M17154
public import P.ExistsInjectiveResidueLifts_M21587
public import P.FiniteBallBoundMono_M22301
public import P.BallPairWeightBounded_M20672
public import P.ConjugateFamilyEqOfHeq_M24221

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PhasedCongruenceEquiv

variable {w : FlatUltrafilterModel L} {κ : Type} [Fintype κ] [DecidableEq κ]

abbrev exists_uniform_differential_point_bound (N : κ → ℕ) (polynomial_family_relation : ℕ) : κ ⊕ Unit → ℕ := Sum.elim N fun _ => polynomial_family_relation

instance ne_zero_sum_modulus_1 (N : κ → ℕ) [∀ α, NeZero (N α)] (polynomial_family_relation : ℕ) [NeZero polynomial_family_relation] : ∀ γ, NeZero (exists_uniform_differential_point_bound N polynomial_family_relation γ)
  | .inl α => inferInstanceAs (NeZero (N α))
  | .inr _ => inferInstanceAs (NeZero polynomial_family_relation)

def lift_change_index {N : κ → ℕ} {polynomial_family_relation : ℕ} (iterated_ratio_closure : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N α)) (Z : characteristic_locus → mem_of_coordinate_extension w.D polynomial_family_relation) :
    ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (exists_uniform_differential_point_bound N polynomial_family_relation γ)
  | .inl α => iterated_ratio_closure α
  | .inr _ => Z

def coordinate_extension_map (N : κ → ℕ) (polynomial_family_relation : ℕ) : ((∀ α, mem_of_coordinate_extension w.D (N α)) × mem_of_coordinate_extension w.D polynomial_family_relation) ≃ ∀ γ, mem_of_coordinate_extension w.D (exists_uniform_differential_point_bound N polynomial_family_relation γ) where
  toFun := fun q γ => match γ with
    | .inl α => q.1 α
    | .inr _ => q.2
  invFun := fun f => (fun α => f (.inl α), f (.inr ()))
  left_inv := fun _ => rfl
  right_inv := fun f => by
    funext γ
    cases γ <;> rfl

theorem siegel_uniformization_ratio_family {N : κ → ℕ} [∀ α, NeZero (N α)] {polynomial_family_relation : ℕ} [NeZero polynomial_family_relation] {iterated_ratio_closure : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N α)}
    {Z : characteristic_locus → mem_of_coordinate_extension w.D polynomial_family_relation} (h : siegel_uniformization_1 fun o => ((fun α => iterated_ratio_closure α o), Z o)) : siegel_uniformization_1 fun o γ => lift_change_index iterated_ratio_closure Z γ o := by
  have h' := FiniteMeasureModels.siegel_uniformization_comp_equiv h (coordinate_extension_map (w := w) N polynomial_family_relation)
  convert h' using 2 with o
  funext γ
  cases γ <;> rfl

end PhasedCongruenceEquiv

theorem exists_ultrascale_ball_threshold_2 (hH : galois_field_measure_condition L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) (α₀ : κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
      [∀ α, NeZero (N' α)] (hN : K.U.SmallRangeSequence N)
      (hN' : K.U.SmallRangeSequence N'), (∀ α, K.finite_scale_condition (N α)) → (∀ α, K.finite_scale_condition (N' α)) → (∀ α, α ≠ α₀ → N' α = N α) →
    ∀ (iterated_ratio_closure : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N α)) (h_loc_10542 : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N' α)),
      (∀ α, α ≠ α₀ → HEq (h_loc_10542 α) (iterated_ratio_closure α)) →
    ∀ (polynomial_family_relation : ℕ) [NeZero polynomial_family_relation] (Z : characteristic_locus → mem_of_coordinate_extension w.D polynomial_family_relation), K.finite_scale_condition polynomial_family_relation → polynomial_family_relation * K.Γ ≤ 2 * N α₀ →
      siegel_uniformization_1 (fun o => ((fun α => iterated_ratio_closure α o), Z o)) → siegel_uniformization_1 (fun o α => h_loc_10542 α o) →
    ∀ m : 𝓞 L, p.1.ι (σ • m) = 0 → Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2 →
      thi_100 (fun o => w.conjugate_integer_family 1 (h_loc_10542 α₀) o ≠ w.conjugate_integer_family 1 (iterated_ratio_closure α₀) o + m * w.conjugate_integer_family 1 Z o) ≤ sc.τ / 4 →
      dist (w.map_105 p (K.U.small_range_observable N' hN' h_loc_10542)) (w.map_105 p (K.U.small_range_observable N hN iterated_ratio_closure)) ≤ 2 * (4 * sc.T ^ (-9 : ℤ)) := by
  obtain ⟨c₂, hc₂, hR⟩ := finite_index_measure_estimate hH
  refine ⟨c₂, fun c hc cF w sc g measure_eq_2 σ p κ _ _ K α₀ N N' _ _ hN hN' hS hS' hNN' iterated_ratio_closure h_loc_10542 h_le_610 polynomial_family_relation _ Z h_loc_18029 h_loc_25007 hU hU'
    m hm h_le_3312 hpr => ?_⟩
  let Alg_100 : κ ⊕ Unit → ℕ := PhasedCongruenceEquiv.exists_uniform_differential_point_bound N polynomial_family_relation
  let h_loc_18711 : κ ⊕ Unit → ℕ := PhasedCongruenceEquiv.exists_uniform_differential_point_bound N' polynomial_family_relation
  let X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ) := PhasedCongruenceEquiv.lift_change_index iterated_ratio_closure Z
  let X' : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (h_loc_18711 γ) := PhasedCongruenceEquiv.lift_change_index h_loc_10542 Z
  let x : κ ⊕ Unit := .inl α₀
  let y : κ ⊕ Unit := .inr ()
  have hxy : x ≠ y := Sum.inl_ne_inr
  have hX : siegel_uniformization_1 fun o γ => X γ o := PhasedCongruenceEquiv.siegel_uniformization_ratio_family hU
  have h_loc_4062 : siegel_uniformization_1 fun o α => iterated_ratio_closure α o := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := fun o α => iterated_ratio_closure α o) (E' := Z) hU
  have h_loc_20584 : ∀ γ, siegel_uniformization_1 (X γ) := (joint_iff_marginals_and_independence.1 hX).1
  have h_loc_6201 : ∀ γ, siegel_uniformization_1 (X' γ) := by
    rintro (α | _)
    · exact (joint_iff_marginals_and_independence.1 hU').1 α
    · exact FiniteMeasureModels.uniformization_right (E := fun o α => iterated_ratio_closure α o) (E' := Z) hU
  have h_loc_3358 : (100 : ℝ) ≤ measure_eq_2 := K.hundred_le_parameter
  have pol_110 : 1 ≤ sc.T := by
    rw [K.T_eq]
    exact one_le_pow₀ (by linarith)
  have hme_102 : sc.T ^ c ≤ g.β := K.log_terms_le_fractional_powers.1.2.2.2.1
  have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) hme_102
  have hτ : 0 ≤ sc.τ / 4 := by
    have := le_trans (inv_pos.2 g.beta_condition).le K.log_terms_le_fractional_powers.1.1.2
    positivity
  have hQ : (Alg_100 y : ℝ) * sc.T ^ c ≤ Alg_100 x := by
    show (polynomial_family_relation : ℝ) * sc.T ^ c ≤ N α₀
    have h3 : (100 : ℝ) ^ 3 ≤ measure_eq_2 ^ 3 := pow_le_pow_left₀ (by norm_num) h_loc_3358 3
    have hb2 : 1 ≤ g.β ^ 2 := one_le_pow₀ h_le_1699
    have h2 : (2 : ℝ) ≤ g.β ^ 2 * measure_eq_2 ^ 3 := by nlinarith
    have hΓ : 2 * sc.T ^ c ≤ (K.Γ : ℝ) := by
      have e : (g.β * measure_eq_2) ^ 3 = g.β * (g.β ^ 2 * measure_eq_2 ^ 3) := by ring
      have := K.scaled_beta_cube_le_gamma
      rw [e] at this
      nlinarith [g.beta_condition]
    have h := (Nat.cast_le (α := ℝ)).2 h_loc_25007
    push_cast at h
    nlinarith [Nat.cast_nonneg (α := ℝ) polynomial_family_relation, pow_nonneg (le_trans zero_le_one pol_110) c]
  have hν : (Fintype.card (κ ⊕ Unit) : ℝ) ≤ measure_eq_2 ^ 4 + 2 := by
    rw [Fintype.card_sum, Fintype.card_unit]
    push_cast
    have := K.card
    have : measure_eq_2 ≤ measure_eq_2 ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hK : K.galois_profile_condition Alg_100 _ := FieldMeasureBounds_2.scaled_ball_weight_reindex K Alg_100 (by rintro (α | _); exacts [hS α, h_loc_18029])
  have hK' : K.galois_profile_condition h_loc_18711 _ := FieldMeasureBounds_2.scaled_ball_weight_reindex K h_loc_18711 (by rintro (α | _); exacts [hS' α, h_loc_18029])
  obtain ⟨lo, hi, hlo, h_loc_12016, hhi, log_height_rat_cast_le_1, h_mem_533⟩ := ArithmeticDensity.exists_prime_rich_interval K α₀
  obtain ⟨integer_index_set, h_loc_22387⟩ := NumberFieldDistribution_2.exists_coordinate_family K K.constant_le_field_constant (by omega) hK hν hX hxy hQ σ le_rfl
    (le_mul_of_one_le_right g.beta_condition.le (one_le_pow₀ pol_110)) (NumberFieldDistribution_2.galois_interval_comparison_left h_mem_533)
    (NumberFieldDistribution_2.galois_interval_bound h_mem_533 pol_110 hlo le_rfl (Or.inr rfl)) (NumberFieldDistribution_2.galois_interval_comparison_right h_mem_533)
  have h_mem_156 := NumberFieldDistribution_2.galois_interval_comparison_estimate h_loc_22387 h_mem_533
  obtain ⟨C, hCf, h_loc_18780, c₀, ul, adjoint_intertwiner_rigidity, hcard, -, h_le_3236, hinj, hneg, h_loc_2879⟩ := LocalVolume_3.exists_injective_residue_lifts K
  obtain ⟨D, hD, hF, -⟩ := hR c hc w sc g K.log_terms_le_fractional_powers _ _ _ _ _ integer_index_set {σ • m} (by simp) p lo hi hlo h_loc_12016 hhi h_mem_156 C
    (by rw [← hcard]; exact log_height_rat_cast_le_1) c₀ ul adjoint_intertwiner_rigidity hcard h_le_3236 (by rw [h_loc_22387.1]; exact hinj)
    (by rw [h_loc_22387.1]; exact hneg) h_loc_2879
  subst hD
  obtain ⟨Λ, hΛ, -⟩ := K.good (κ ⊕ Unit) Alg_100 Sum.inl Sum.inl_injective hN
  obtain ⟨Λ', h_loc_20888, -⟩ := K.good (κ ⊕ Unit) h_loc_18711 Sum.inl Sum.inl_injective hN'
  have e₀ : Λ.field_range_le_of_ratios_generate X = K.U.small_range_observable N hN iterated_ratio_closure := hΛ X h_loc_4062
  have e₁ : Λ'.field_range_le_of_ratios_generate X' = K.U.small_range_observable N' hN' h_loc_10542 := h_loc_20888 X' hU'
  have hx := NumberFieldDistribution_2.exists_coordinate_extension K hK hX h_loc_22387 Λ (X x) (h_loc_20584 x)
  rw [Function.update_eq_self] at hx
  have hx' := PlaceVolume.galois_profile_family_bound K hK hX h_loc_22387 hK'
    (by rintro (α | _) h; exacts [hNN' α (fun e => h (by rw [e])), rfl]) Λ' X' h_loc_6201
    (by rintro (α | _) h; exacts [h_le_610 α (fun e => h (by rw [e])), HEq.rfl])
  have hVn : ∀ o, D.integer_index_set.V none o = w.conjugate_integer_family 1 (iterated_ratio_closure α₀) o := fun o => by
    show w.conjugate_integer_family 1 D.integer_index_set.X o = _
    rw [h_loc_22387.2.2.1]
    rfl
  have h_loc_11731 : ∀ o, D.integer_index_set.V (some (.inr ())) o = w.conjugate_integer_family 1 Z o := fun o => by
    show w.conjugate_integer_family 1 (D.integer_index_set.U (.inr ())) o = _
    rw [h_loc_22387.2.2.2.2.2.1]
    rfl
  have key := ArchimedeanMeasure.residue_measure_estimate D m (by rw [h_loc_22387.1, hF]; exact Finset.mem_singleton_self _)
    (by rw [h_loc_22387.1]; exact hm) h_le_3312 (w.conjugate_integer_family 1 (X x)) (w.conjugate_integer_family 1 (X' x)) (by exact (h_loc_20584 x).1.comp fun q => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) q)
    (by exact (h_loc_6201 x).1.comp fun q => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) q)
    (by
      have hA : ∀ o, ¬ (w.conjugate_integer_family 1 (X x) o ≠ D.integer_index_set.V none o) := fun o h => h (by rw [hVn]; rfl)
      have h0 : thi_100 (fun o => w.conjugate_integer_family 1 (X x) o ≠ D.integer_index_set.V none o) = 0 := FiniteMeasureModels.measure_eq_zero_of_forall_not hA
      rw [h0]
      exact hτ)
    (by
      refine le_trans (le_of_eq ?_) hpr
      congr 1
      funext o
      rw [hVn, h_loc_11731]
      rfl)
    _ _ hx hx'
  rw [e₀, e₁] at key
  exact key

end com_125.Field.Quantitative_1.subspace_bound_condition
