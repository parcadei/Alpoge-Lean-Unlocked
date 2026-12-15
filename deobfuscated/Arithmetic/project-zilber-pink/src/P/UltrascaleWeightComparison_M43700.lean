module
public import P.InvariantPairApproximation_M30483
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.PrimePowerSumEqSumComponents_M87564
public import P.WeightedFiberEstimateOfEntropy_M11483
public import P.UltrascaleWeightedFiberEstimate_M61665
public import P.ShiftedResidueCoordinateEstimate_M31614
public import P.EntropyLeLogCardOfLoc_M03106
public import P.MapFinsetSum_M10057
public import P.ObservableRelationPrimePowerZeroOne_M72875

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

theorem ultrascale_weight_comparison {sc : RationalUltrascale} (hω : w.GeneratedFunctionAlgebra sc.ω) (hc : w.extension_set_of_finset ≤ sc.T) {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hs : ∀ i, nonnegative_function_family_bound sc.n (a i))
    (ha : ∀ i k μ, a i k μ ≤ 1) {V V' : ν → characteristic_locus → 𝓞 L} {x x' : w.W.M.F}
    (hx : w.galois_approximation_condition sc a V x) (hx' : w.galois_approximation_condition sc a V' x') {Δ : Type} [Fintype Δ] {Z : characteristic_locus → Δ}
    (int_109 : Loc Z) (h_loc_8499 : siegel_uniformization_1 Z) (hH : Real.log (Fintype.card Δ) ≤ sc.G) (κ : ν → Δ → 𝓞 L) {m : ℕ}
    (hm : 0 < m) (hml : (m : ℝ) < sc.lo)
    (hV' : ∀ α, thi_100 (fun t => V' α t ≠ (m : 𝓞 L) * V α t + κ α (Z t)) ≤ sc.τ / 4)
    (hE : ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
      w.prime_power_approximation_1 P sc.n (sc.τ / 4) E V ∧ Indep (fun t i => E i t) Z) :
    dist (x' ⊞₂ witt_lift_matrix_condition w.W Z) (x ⊞₂ witt_lift_matrix_condition w.W Z) ≤ 50 * sc.e := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  have hτ : 0 < sc.τ := sc.tau_pos
  have he : 0 < sc.e := sc.ramification_index_pos
  have h_loc_22551 : sc.ω.hol_101 (1 / 2) fun P =>
      dist (w.dist_le_of_rare_residue_error P x' ⊞₂ w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z)) (w.dist_le_of_rare_residue_error P x ⊞₂ w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z)) ≤ 2 * sc.e := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω hx'.2.2 hx.2.2) (by norm_num) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.GermExpressionBound := hω hP
    have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
    have h_le_62 : sc.lo ≤ (P : ℝ) := (sc.exists_computable_growth_exponent P hP).1
    obtain ⟨E, ⟨h_loc_22855, h_le_6567⟩, h_subset_72⟩ := hE P hP
    have h_loc_19757 : m < (P : ℕ) := by exact_mod_cast hml.trans_le h_le_62
    have hcop : Nat.Coprime m ((P : ℕ) ^ sc.n) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_comm).1
        ((Nat.Prime.coprime_iff_not_dvd P.2).2 (Nat.not_dvd_of_pos_of_lt hm h_loc_19757)))
    set u : ν × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ sc.n))ˣ := fun _ => ZMod.unitOfCoprime m hcop with hu
    have hu' : ∀ i, ((u i : (ZMod ((P : ℕ) ^ sc.n))ˣ) : ZMod ((P : ℕ) ^ sc.n)) = (m : ZMod ((P : ℕ) ^ sc.n)) :=
      fun i => ZMod.coe_unitOfCoprime m hcop
    set κ' : ν × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ sc.n) := fun i c => w.pow_100 P sc.n (i.2 • κ i.1 c) with hκ'
    set E' : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n) :=
      fun i o => (u i : ZMod ((P : ℕ) ^ sc.n)) * E i o + κ' i (Z o) with hle_121
    have hs₁ := Indep.finite_polynomial_system_estimate h_loc_22855 h_subset_72 fun _ => Equiv.piCongrRight fun i => Units.mulLeft (u i)
    have hs₂ := Indep.finite_polynomial_system_estimate hs₁.1 hs₁.2 fun c => Equiv.addRight fun i => κ' i c
    have h_loc_19829 : siegel_uniformization_1 (fun o i => E' i o) := hs₂.1
    have h_loc_15334 : ∀ α τ', thi_100 (fun o => E' (α, τ') o ≠ w.pow_100 P sc.n (τ' • V' α o)) ≤ sc.τ := by
      intro α τ'
      have hb := Ari_102.PrimeLocalAnalysis.ModularMeasure_3.measure_le_add_of_cover (h_le_6567 α τ') (hV' α) (A := fun o =>
        E' (α, τ') o ≠ w.pow_100 P sc.n (τ' • V' α o)) (fun o h1 h2 => by
          simp only [not_not, ne_eq] at h1 h2 ⊢
          have wed_100 : τ' • ((m : 𝓞 L)) = (m : 𝓞 L) := by
            first
              | (rw [← nsmul_one, smul_comm, smul_one])
              | exact map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ') m
          rw [h2, smul_add, smul_mul', map_add, w.reduce_matrix_mul_1 hSp, wed_100, w.residue_map_nat_cast hSp, ← h1]
          simp only [hle_121, hκ', hu'])
      linarith
    have d₁ := h₁ E' ⟨h_loc_19829, h_loc_15334⟩
    have d₂ := h₂ E ⟨h_loc_22855, fun α τ' => (h_le_6567 α τ').trans (by linarith)⟩
    have hcone : (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a i) (E' i)) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z =
        (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a i) (E i)) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z := by
      have key := shifted_residue_coordinate_estimate (w.sys P h7) hs (fun i μ _ => ha i 0 μ) u κ' h_loc_22855 h_subset_72
      have commutator_of_weight_vector := congrArg (w.core P).exi_102 key
      erw [(w.core P).map_pair_add, (w.core P).map_pair_add, (w.core P).map_valuation_matrix_of_loc int_109] at commutator_of_weight_vector
      simp only [Cone.homogeneous_mem_span_of_degree_gt, com_125.map_finset_sum_2] at commutator_of_weight_vector
      simp only [com_125.FlatUltrafilterModel.con_100, dif_pos h7]
      exact commutator_of_weight_vector
    rw [w.residue_error_eq_restriction hSp int_109]
    calc dist (w.dist_le_of_rare_residue_error P x' ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) (w.dist_le_of_rare_residue_error P x ⊞₂ witt_lift_matrix_condition (w.A.res P) Z)
        ≤ dist (w.dist_le_of_rare_residue_error P x' ⊞₂ witt_lift_matrix_condition (w.A.res P) Z)
            ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a i) (E' i)) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) +
          dist ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a i) (E' i)) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z)
            (w.dist_le_of_rare_residue_error P x ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) := dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (dist_translate_scaled_sum _ _ _ _) ?_) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_thirtieth_power sc.cubic_splitting_bound
  have he1 : sc.e ≤ 1 := le_trans sc.linear_count_le_log_cube (by rw [div_le_one (by linarith [sc.hundred_le_thirtieth_power])]; linarith [sc.hundred_le_thirtieth_power])
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have h_loc_15926 : 0 ≤ w.extension_set_of_finset := le_trans (by norm_num) (le_trans exists_normalized_moment_derivative w.card_domain_le_bound)
  have hF0 : (witt_lift_matrix_condition w.W Z).mul_volume_ball_le_lintegral_of_circle_average = 0 := (w.W.eventual_residue_invariants (eventual_residue_model_of_local int_109)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_loc_23294 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have h_mem_1333 : H Z ≤ √sc.G ^ 2 := by rw [h_loc_23294]; exact (com_125.entropy_le_log_card_of_loc int_109).trans hH
  have hFa := weighted_fiber_estimate_of_entropy w int_109 hsq he he1 h_mem_1333
  rw [h_loc_23294] at hFa
  have hsG : √sc.G ≤ sc.G := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have key := w.ultrascale_weighted_fiber_estimate sc hω hc hx'.2.1 hx.2.1 hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (mul_nonneg h_loc_15926 (by linarith)) (by nlinarith [mul_le_mul_of_nonneg_left (show √sc.G + 1 ≤ 3000 * sc.G by linarith) h_loc_15926]) h_loc_22551
  linarith

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
