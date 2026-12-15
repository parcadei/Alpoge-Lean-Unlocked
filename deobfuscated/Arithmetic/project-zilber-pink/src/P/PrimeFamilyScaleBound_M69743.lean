module
public import P.ResidueFamilyCompatibility_M83297
public import P.MaskedCoefficientPrimeFamily_M54917
public import P.BoundedFamilyComparison_M02106
public import P.IdealNormRootBound_M44876
public import P.ObservableRelationPair_M35498
public import P.BoundOfGaloisAction_M48304

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field

namespace GaloisGroup_1

theorem approximation_exponent_mono_1 {τ L L' : ℝ} (hτ : 0 ≤ τ) (h_le_2234 : L ≤ L') : exists_uniform_approximation_exponent τ L ≤ exists_uniform_approximation_exponent τ L' := by
  unfold exists_uniform_approximation_exponent
  apply Real.sqrt_le_sqrt
  linarith [mul_le_mul_of_nonneg_left h_le_2234 hτ]

theorem separated_modulus_error_bound {T c D q Ω GradedDomain h : ℝ} (hT : 100 ≤ T) (hc1 : 1 ≤ c) (h_loc_6340 : c ≤ T) (h_loc_15998 : 1 ≤ GradedDomain)
    (hh : T ^ 40 ≤ h) (hq : T ^ 3 * h * D * T ^ 41 ≤ q) (hD0 : 0 < D) (h_mem_2487 : T ^ 50 * GradedDomain ≤ Ω)
    (h_loc_5011 : Ω * T ^ 50 ≤ D) :
    10 * c ^ 5 * (T * D / q + T * (Ω + GradedDomain) / D + GradedDomain / Ω) ≤ 30 * (T ^ 40)⁻¹ := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have h_le_2079 : 0 < T ^ 45 := pow_pos adj_101 45
  have hlo_139 : 0 < T ^ 40 := pow_pos adj_101 40
  have h_le_4474 : 0 < T ^ 50 := pow_pos adj_101 50
  have h_ne_zero_348 : 0 < Ω := lt_of_lt_of_le (by positivity) h_mem_2487
  have tan_101 : 0 < q := lt_of_lt_of_le (by have : 0 < h := lt_of_lt_of_le hlo_139 hh; positivity) hq
  have e1 : T * D / q ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ tan_101, inv_mul_eq_div, le_div_iff₀ h_le_2079]
    have a : T * T ^ 45 ≤ T ^ 3 * h * T ^ 41 := by
      calc T * T ^ 45 = T ^ 46 := by ring
        _ ≤ T ^ 84 := pow_le_pow_right₀ pol_110 (by norm_num)
        _ = T ^ 3 * T ^ 40 * T ^ 41 := by ring
        _ ≤ T ^ 3 * h * T ^ 41 := by gcongr
    have b : T * D * T ^ 45 ≤ T ^ 3 * h * D * T ^ 41 := by
      have := mul_le_mul_of_nonneg_right a hD0.le
      linarith [show T * D * T ^ 45 = T * T ^ 45 * D by ring, show T ^ 3 * h * D * T ^ 41 = T ^ 3 * h * T ^ 41 * D by ring]
    linarith
  have h_le_6245 : GradedDomain ≤ Ω := by
    have : GradedDomain ≤ T ^ 50 * GradedDomain := le_mul_of_one_le_left (by linarith) (one_le_pow₀ pol_110)
    linarith
  have e2 : T * (Ω + GradedDomain) / D ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ h_le_2079]
    have a : T * (Ω + GradedDomain) * T ^ 45 ≤ 2 * Ω * T ^ 46 := by
      have := mul_le_mul_of_nonneg_right (show Ω + GradedDomain ≤ 2 * Ω by linarith) (pow_pos adj_101 46).le
      linarith [show T * (Ω + GradedDomain) * T ^ 45 = (Ω + GradedDomain) * T ^ 46 by ring, show 2 * Ω * T ^ 46 = 2 * Ω * T ^ 46 by ring]
    have b : 2 * T ^ 46 ≤ T ^ 50 := by
      have : T ^ 50 = T ^ 4 * T ^ 46 := by ring
      have h4 : (2 : ℝ) ≤ T ^ 4 := by nlinarith [one_le_pow₀ (n := 3) pol_110, pow_succ T 3]
      nlinarith [pow_pos adj_101 46]
    have c := mul_le_mul_of_nonneg_left b h_ne_zero_348.le
    linarith [show Ω * (2 * T ^ 46) = 2 * Ω * T ^ 46 by ring]
  have spe_100 : GradedDomain / Ω ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ h_ne_zero_348, inv_mul_eq_div, le_div_iff₀ h_le_2079]
    have : T ^ 45 ≤ T ^ 50 := pow_le_pow_right₀ pol_110 (by norm_num)
    nlinarith
  have h_loc_9592 : c ^ 5 ≤ T ^ 5 := pow_le_pow_left₀ (by linarith) h_loc_6340 5
  have hs : 0 ≤ T * D / q + T * (Ω + GradedDomain) / D + GradedDomain / Ω := by positivity
  have k : T ^ 5 * (T ^ 45)⁻¹ = (T ^ 40)⁻¹ := by
    field_simp
  calc 10 * c ^ 5 * (T * D / q + T * (Ω + GradedDomain) / D + GradedDomain / Ω)
      ≤ 10 * T ^ 5 * (T * D / q + T * (Ω + GradedDomain) / D + GradedDomain / Ω) := by gcongr
    _ ≤ 10 * T ^ 5 * (3 * (T ^ 45)⁻¹) := by gcongr; linarith
    _ = 30 * (T ^ 5 * (T ^ 45)⁻¹) := by ring
    _ = 30 * (T ^ 40)⁻¹ := by rw [k]

end GaloisGroup_1

open GaloisGroup_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {scaled_pair_sum : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → ValuativeRankOneBounds g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.InvariantPairApproximation sc scaled_pair_sum (q α) (S α).concatenate_intervals}
  {p : PadicComplexValuation L} {s : σ → ℝ} {cS : ℕ}

theorem prime_family_scale_bound_1 (ST : GaloisApproximationFamily w sc g scaled_pair_sum S hi q J p s cS) (hc : w.extension_set_of_finset ≤ sc.T)
    (h_arg_7052 : ∀ α, (S α).rooted_direction_relation (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_loc_25102 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (π : 𝓞 L) (h_loc_13310 : p.1.ι π = 0) (uniformizer_ne_zero_1 : π ≠ 0) (h_loc_16457 : NumberField.house (π : L) ≤ sc.T)
    (h_arg_4293 : NumberField.house ((π : L)⁻¹) ≤ sc.T) (𝔫 : Ideal (𝓞 L)) (h_loc_14661 : 𝔫 ≠ ⊥) (h_arg_11354 : 𝔫 ≤ Ideal.span {π})
    (Ω : σ → ℕ) (h_loc_5753 : ∀ α, 1 ≤ Ω α)
    (h_mem_2487 : ∀ α, sc.T ^ 50 * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α)
    (h_loc_5011 : ∀ α, (Ω α : ℝ) * sc.T ^ 50 ≤ ST.D α)
    {h_loc_1304 : σ → Type} [∀ α, Fintype (h_loc_1304 α)] [∀ α, Nonempty (h_loc_1304 α)] [∀ α, DecidableEq (h_loc_1304 α)]
    (wed_100 : ∀ α, Real.log (Fintype.card (h_loc_1304 α)) ≤ z)
    (X : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (q α)) (Rx : characteristic_locus → ∀ α, h_loc_1304 α) (G : characteristic_locus → ST.invariant_pair_family)
    (Y₀ : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (ST.D α)) (X'' : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (q α))
    (hU : siegel_uniformization_1 (exi_114 (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G))
    (hX : ∀ ω α, X ω α = X'' ω α - basis_coordinates_mod (w.is_transcendence_basis_sum_elim scaled_pair_sum) (q α) (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (Y₀ ω α))) :
    (w.exists_alg_closed_valuation_extension p).b (w.invariant_approximation_element J fun α ω => X ω α)
        ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (exists_iterate_close_to_constant w.W (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
          galois_family_element ST s₀ G)) -
        Fintype.card σ * s₀ * (200 * Fintype.card σ * ST.ultrascale.e * sc.T) -
        3 * sc.T * (Fintype.card σ * s₀ * (2 * exists_uniform_approximation_exponent (30 * (sc.T ^ 40)⁻¹) (2 * sc.T))) ≤
      (w.exists_alg_closed_valuation_extension p).b (w.invariant_approximation_element J fun α ω => X ω α)
        ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent ((prime_power_fiber_scaling_finset_sum Finset.univ fun α => (s α).toNNReal • witt_lift_matrix_condition w.W
          (fun ω => (Ideal.Quotient.mk 𝔫 (w.conjugate_integer_family scaled_pair_sum (fun o => X o α) ω), optional_coordinate_row (Ω α) (X ω α), Rx ω α))) ⊞₂
          galois_family_element ST s₀ G)) := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  set b := w.is_transcendence_basis_sum_elim scaled_pair_sum with h_arg_12842
  have hb : ResidueRepresentativeBound b w.extension_set_of_finset := w.radial_contraction.bound_of_galois_action scaled_pair_sum
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  set GradedDomain : ℝ := (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) with h_loc_5131
  have h_loc_15998 : 1 ≤ GradedDomain := by
    apply Real.one_le_rpow _ (by positivity)
    have : Ideal.absNorm 𝔫 ≠ 0 := fun h0 => h_loc_14661 (Ideal.absNorm_eq_zero_iff.mp h0)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have dedekind_valuation : siegel_uniformization_1 fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α) := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hU
  have hG : siegel_uniformization_1 G := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.uniformization_right hU
  have h_loc_1831 : ∀ α, siegel_uniformization_1 (exi_114 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := fun α =>
    Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1
      (((joint_iff_marginals_and_independence (E := fun α ω => ((X'' ω α, Y₀ ω α), Rx ω α))).mp dedekind_valuation).1 α)
  let e : (∀ α, (mem_of_coordinate_extension w.D (q α) × mem_of_coordinate_extension w.D (ST.D α)) × h_loc_1304 α) ≃
      (∀ α, mem_of_coordinate_extension w.D (q α)) × (∀ α, mem_of_coordinate_extension w.D (ST.D α) × h_loc_1304 α) :=
    { toFun := fun f => (fun α => (f α).1.1 - basis_coordinates_mod b (q α) (π * exists_uniform_adjoint_residual_bound b (f α).1.2), fun α => ((f α).1.2, (f α).2))
      invFun := fun g => fun α => ((g.1 α + basis_coordinates_mod b (q α) (π * exists_uniform_adjoint_residual_bound b (g.2 α).1), (g.2 α).1), (g.2 α).2)
      left_inv := fun f => by funext α; simp
      right_inv := fun g => by ext <;> simp }
  have h_le_5808 : siegel_uniformization_1 fun ω α => X ω α := by
    have h2 := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv dedekind_valuation e
    have h3 : (fun ω => e (fun α => ((X'' ω α, Y₀ ω α), Rx ω α))) =
        exi_114 (fun ω α => X ω α) (fun ω α => (Y₀ ω α, Rx ω α)) := by
      funext ω; simp [e, exi_114, hX, b]
    rw [h3] at h2
    exact Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h2
  have h_loc_2770 : ∀ α, siegel_uniformization_1 fun ω => X ω α := fun α => ((joint_iff_marginals_and_independence (E := fun α ω => X ω α)).mp h_le_5808).1 α
  have h_le_1258 : ∀ α, ∃ (C : characteristic_locus → ℕ) (Y' : characteristic_locus → mem_of_coordinate_extension w.D (ST.D α)),
      observable_relation C (exi_114 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) ∧ Indep C (fun ω => X'' ω α) ∧
      observable_relation Y' (exi_114 (fun ω => X'' ω α - basis_coordinates_mod b (q α) (π * exists_uniform_adjoint_residual_bound b (Y₀ ω α))) (fun ω => Y₀ ω α)) ∧
      observable_relation (fun ω => Y₀ ω α) (exi_114 (fun ω => X'' ω α - basis_coordinates_mod b (q α) (π * exists_uniform_adjoint_residual_bound b (Y₀ ω α))) Y') ∧
      siegel_uniformization_1 (exi_114 (fun ω => X'' ω α - basis_coordinates_mod b (q α) (π * exists_uniform_adjoint_residual_bound b (Y₀ ω α))) Y') ∧
      ∃ (f : mem_of_coordinate_extension w.D (q α) × ℕ → ((𝓞 L ⧸ 𝔫) × (w.D → ℕ)) × mem_of_coordinate_extension w.D (ST.D α))
        (g : ((𝓞 L ⧸ 𝔫) × (w.D → ℕ)) × mem_of_coordinate_extension w.D (ST.D α) → mem_of_coordinate_extension w.D (q α) × ℕ),
        thi_100 (fun ω => f (X'' ω α, C ω) ≠ (ideal_residue_encoding b 𝔫 (Ω α) (X'' ω α - basis_coordinates_mod b (q α) (π * exists_uniform_adjoint_residual_bound b (Y₀ ω α))), Y' ω)) ≤
          10 * w.extension_set_of_finset ^ 5 * (sc.T * (ST.D α : ℝ) / q α + sc.T * ((Ω α : ℝ) + GradedDomain) / ST.D α + GradedDomain / Ω α) ∧
        thi_100 (fun ω => g (ideal_residue_encoding b 𝔫 (Ω α) (X'' ω α - basis_coordinates_mod b (q α) (π * exists_uniform_adjoint_residual_bound b (Y₀ ω α))), Y' ω) ≠ (X'' ω α, C ω)) ≤
          10 * w.extension_set_of_finset ^ 5 * (sc.T * (ST.D α : ℝ) / q α + sc.T * ((Ω α : ℝ) + GradedDomain) / ST.D α + GradedDomain / Ω α) :=
    fun α => ideal_norm_root_bound hb uniformizer_ne_zero_1 h_loc_14661 h_arg_11354 le_rfl h_loc_15998 h_loc_16457 h_arg_4293 (h_loc_5753 α) (h_loc_1831 α)
  choose C Y' hCf h_loc_17455 h_loc_13878 h_arg_460 h_loc_3972 cf cg hcf hcg using h_le_1258
  have hτ : ∀ α, 10 * w.extension_set_of_finset ^ 5 * (sc.T * (ST.D α : ℝ) / q α + sc.T * ((Ω α : ℝ) + GradedDomain) / ST.D α + GradedDomain / Ω α) ≤
      30 * (sc.T ^ 40)⁻¹ := fun α =>
    separated_modulus_error_bound hT hb.one_le hc h_loc_15998
      ((pow_le_pow_right₀ pol_110 (by norm_num : 40 ≤ 41)).trans (by exact_mod_cast ST.scale_pow_le_2)) (ST.scale_mul_degree_le α) (Nat.cast_pos.mpr (NeZero.pos _)) (h_mem_2487 α) (h_loc_5011 α)
  have hτ2 : 30 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
    have : (100 : ℝ) ≤ sc.T ^ 40 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  have h_le_4907 : 0 ≤ 30 * (sc.T ^ 40)⁻¹ := by positivity
  have h_mem_1226 : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have hlt_101 : ∀ α, (0 : ℝ) < ST.D α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have h_ne_zero_248 : ∀ α, (ST.D α : ℝ) ≤ q α := by
    intro α
    have h1 := ST.scale_mul_degree_le α
    have h_le_3732 : (1 : ℝ) ≤ ST.h := (one_le_pow₀ pol_110).trans ST.scale_pow_le_2
    have a1 : (1 : ℝ) ≤ sc.T ^ 3 * ST.h * sc.T ^ 41 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ pol_110) h_le_3732) (one_le_pow₀ pol_110)
    have : (ST.D α : ℝ) ≤ sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41 := by
      have := mul_le_mul_of_nonneg_right a1 (hlt_101 α).le
      linarith [show sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 = sc.T ^ 3 * ST.h * sc.T ^ 41 * ST.D α by ring]
    linarith
  have has_matrix_derivative_at_ratio : 0 ≤ d := by positivity
  have h_le_5005 : ∀ α, 0 ≤ Real.log (q α) := fun α => Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have h_le_8586 : ∀ α, 0 ≤ Real.log (ST.D α) := fun α => Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have exh_100 : ∀ α, d * Real.log (q α) + d * Real.log (ST.D α) ≤ 2 * sc.T := fun α => by
    have a := Real.log_le_log (hlt_101 α) (h_ne_zero_248 α)
    have a' := mul_le_mul_of_nonneg_left a has_matrix_derivative_at_ratio
    linarith [hq α]
  let restricted_exponent_type : ∀ α, characteristic_locus → (𝓞 L ⧸ 𝔫) × (w.D → ℕ) := fun α ω =>
    (Ideal.Quotient.mk 𝔫 (exists_uniform_adjoint_residual_bound b (X ω α)), optional_coordinate_row (Ω α) (X ω α))
  have hφ : ∀ α, dist (witt_lift_matrix_condition w.W (exi_114 (fun ω => X'' ω α) (C α))) (witt_lift_matrix_condition w.W (exi_114 (restricted_exponent_type α) (Y' α))) ≤
      2 * exists_uniform_approximation_exponent (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := by
    intro α
    have hcd := coordinate_extension_observable w.W b 𝔫 π (h_loc_1831 α) (C α) (Y' α) (hCf α) (h_loc_13878 α) hτ2 (cf α) (cg α)
      ((hcf α).trans (hτ α)) ((hcg α).trans (hτ α))
    have h_loc_16879 : restricted_exponent_type α = fun ω => (Ideal.Quotient.mk 𝔫 (exists_uniform_adjoint_residual_bound b (X'' ω α - basis_coordinates_mod b (q α) (π * exists_uniform_adjoint_residual_bound b (Y₀ ω α)))),
        optional_coordinate_row (Ω α) (X'' ω α - basis_coordinates_mod b (q α) (π * exists_uniform_adjoint_residual_bound b (Y₀ ω α)))) := by
      funext ω; simp only [restricted_exponent_type, hX, b]
    rw [h_loc_16879]
    refine hcd.trans (mul_le_mul_of_nonneg_left (approximation_exponent_mono_1 h_le_4907 (exh_100 α)) (by norm_num))
  have h_loc_3505 : w.invariant_approximation_element ST.invariant_pair_approx (fun α ω => X ω α) = w.invariant_approximation_element J (fun α ω => X ω α) := by
    simp only [FlatUltrafilterModel.invariant_approximation_element, ST.local_section_operator_identity]
  have h_loc_15314 : w.weighted_approximation_family J (fun _ => 1) (fun α ω => X ω α) = w.invariant_approximation_element J (fun α ω => X ω α) := by
    simp only [FlatUltrafilterModel.weighted_approximation_family, FlatUltrafilterModel.invariant_approximation_element, one_smul]
  have hy0 : mem_polar_cone_1 (w.invariant_approximation_element J (fun α ω => X ω α)) := h_loc_15314 ▸ w.invariant_approximation_mem_polar_cone J (fun _ => 1) h_le_5808
  have hy : bou_100 (fun ω α => X ω α) (w.invariant_approximation_element J (fun α ω => X ω α)) := h_loc_15314 ▸ w.bounded_parameters_of_uniformization J (fun _ => 1) h_le_5808
  have h_loc_6445 : isi_100 (w.invariant_approximation_element J (fun α ω => X ω α)) ≤ 3 * sc.T :=
    galois_scale_weight_estimate ST h_arg_7052 hf hP hσ hs hs₀ h_loc_25102 hq hz (fun α ω => X ω α) h_le_5808
  have h_le_1001 : 0 ≤ 200 * (Fintype.card σ : ℝ) * ST.ultrascale.e * sc.T := by
    rw [ST.e'']; positivity
  have combined_constant_le : w.extension_set_of_finset ≤ ST.ultrascale.T := by rw [ST.doubled_scale_spec.2.2.2.2]; linarith
  have ho : ∀ α, -(200 * (Fintype.card σ : ℝ) * ST.ultrascale.e * sc.T) ≤
      matrix_family_bilinear_form (w.invariant_approximation_element J (fun α ω => X ω α)) (witt_lift_matrix_condition w.W (C α)) := by
    intro α
    have h_loc_20694 : Loc (C α) := (h_loc_1831 α).1.smooth_curve_pair_function (hCf α)
    have hH : H (C α) ≤ ST.ultrascale.T := by
      have a1 := entropy_le_of_observable (h_loc_1831 α).1 (hCf α)
      have a2 := (h_loc_1831 α).H
      rw [a2] at a1
      rw [ST.doubled_scale_spec.2.2.2.2]
      have a3 : Real.log (Fintype.card (mem_of_coordinate_extension w.D (q α) × mem_of_coordinate_extension w.D (ST.D α)) : ℝ) =
          d * Real.log (q α) + d * Real.log (ST.D α) := by
        simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
          Nat.cast_mul, Nat.cast_pow]
        rw [Real.log_mul (pow_ne_zero _ (h_mem_1226 α).ne') (pow_ne_zero _ (hlt_101 α).ne'), Real.log_pow, Real.log_pow]
      have := exh_100 α
      linarith
    have := w.localized_filtration_lower_bound ST.invariant_pair_approx combined_constant_le (fun α ω => X ω α) h_loc_2770 (C α) h_loc_20694 hH
    rw [h_loc_3505, ST.doubled_scale_spec.2.2.2.2] at this
    linarith
  obtain ⟨hr0, hr⟩ := (galois_family_polar_and_bounded ST s₀).2 G hG
  have hI : masked_coefficient_condition_1 w.toMaskedCoefficientBounds := masked_coefficient_condition_of_bounds w.toMaskedCoefficientBounds
  have hXe : ∀ α, (fun ω => X ω α) = fun ω => X'' ω α - basis_coordinates_mod b (q α) (π * exists_uniform_adjoint_residual_bound b (Y₀ ω α)) :=
    fun α => funext fun ω => hX ω α
  have hXY : ∀ α, siegel_uniformization_1 (exi_114 (fun ω => X ω α) (Y' α)) := fun α => by rw [hXe α]; exact h_loc_3972 α
  have h_loc_5549 : ∀ α, observable_relation (exi_114 (fun ω => X ω α) (Y' α)) (exi_114 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := by
    intro α ω ω' h
    simp only [exi_114, Prod.mk.injEq] at h ⊢
    refine ⟨by rw [hX, hX, h.1, h.2], h_loc_13878 α ω ω' ?_⟩
    simp only [exi_114, Prod.mk.injEq]
    exact ⟨by rw [h.1, h.2], h.2⟩
  have h_loc_5191 : ∀ α, observable_relation (exi_114 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) (exi_114 (fun ω => X ω α) (Y' α)) := by
    intro α ω ω' h
    simp only [exi_114, Prod.mk.injEq] at h ⊢
    have hy₀ : Y₀ ω α = Y₀ ω' α := h_arg_460 α ω ω' (by
      simp only [exi_114, Prod.mk.injEq]
      exact ⟨by rw [← hX, ← hX, h.1], h.2⟩)
    refine ⟨?_, hy₀⟩
    calc X'' ω α = X ω α + basis_coordinates_mod b (q α) (π * exists_uniform_adjoint_residual_bound b (Y₀ ω α)) := by rw [hX]; abel
      _ = X ω' α + basis_coordinates_mod b (q α) (π * exists_uniform_adjoint_residual_bound b (Y₀ ω' α)) := by rw [h.1, hy₀]
      _ = X'' ω' α := by rw [hX]; abel
  have h_le_6567 : ∀ α, observable_relation (restricted_exponent_type α) (fun ω => X ω α) := fun α ω ω' h => by
    simp only [restricted_exponent_type] at h ⊢
    simp only [h]
  have key := masked_coefficient_prime_family hI p (fun α ω => X'' ω α) (fun α ω => Y₀ ω α) (fun α ω => X ω α) Y'
    (fun α ω => Rx ω α) C restricted_exponent_type G hU hCf h_loc_17455 hXY h_loc_5549 h_loc_5191 h_le_6567 hφ hy0 hy h_le_1001 ho hr0 hr
    (fun α => (s α).toNNReal) (fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α))
  have h_loc_6512 : exists_iterate_close_to_constant w.W (fun α => exi_114 (restricted_exponent_type α) (fun ω => Rx ω α)) (fun α => (s α).toNNReal) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => (s α).toNNReal • witt_lift_matrix_condition w.W
        (fun ω => (Ideal.Quotient.mk 𝔫 (w.conjugate_integer_family scaled_pair_sum (fun o => X o α) ω), optional_coordinate_row (Ω α) (X ω α), Rx ω α)) := by
    unfold exists_iterate_close_to_constant
    congr 1; funext α; congr 1
    exact valuation_matrix_eq_of_same_fibers (fun ω ω' h => by simp only [exi_114, restricted_exponent_type, Prod.mk.injEq, FlatUltrafilterModel.conjugate_integer_family, b] at h ⊢; tauto)
      (fun ω ω' h => by simp only [exi_114, restricted_exponent_type, Prod.mk.injEq, FlatUltrafilterModel.conjugate_integer_family, b] at h ⊢; tauto)
  rw [h_loc_6512] at key
  have hK : 0 ≤ (Fintype.card σ : ℝ) * s₀ * (2 * exists_uniform_approximation_exponent (30 * (sc.T ^ 40)⁻¹) (2 * sc.T)) := by
    have : 0 ≤ exists_uniform_approximation_exponent (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := Real.sqrt_nonneg _
    positivity
  have hmul := mul_le_mul_of_nonneg_right h_loc_6445 hK
  linarith

end com_125.Field.Quantitative_1
