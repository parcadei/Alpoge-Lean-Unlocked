module
public import P.ResidueFamilyCompatibility_M83297
public import P.MaskedCoefficientPrimeBound_M63726
public import P.UltrascaleInversePowerBounds_M08670
public import P.GaloisApproximationScaleBound_M86362
public import P.PrimeScaleFamilyBound_M74377
public import P.GaloisApproximationLiftBound_M60928

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ResidueSet

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {scaled_pair_sum : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → ValuativeRankOneBounds g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.InvariantPairApproximation sc scaled_pair_sum (q α) (S α).concatenate_intervals}
  {p : PadicComplexValuation L} {s : σ → ℝ} {cS : ℕ}

theorem galois_family_scale_bound (ST : GaloisApproximationFamily w sc g scaled_pair_sum S hi q J p s cS)
    (h_arg_7052 : ∀ α, (S α).rooted_direction_relation (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_loc_25102 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (hW : w.extension_set_of_finset ^ 10 ≤ sc.T)
    (π : 𝓞 L) (h_loc_13310 : p.1.ι π = 0) (uniformizer_ne_zero_1 : π ≠ 0) (h_loc_16457 : NumberField.house (π : L) ≤ sc.T)
    (h_loc_8554 : NumberField.house ((π : L)⁻¹) ≤ sc.T) {η : ℝ}
    (hη : ∀ (U : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (ST.exponents α)) (upper_half_plane_quadruple : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (ST.D α * ST.h ^ 2)),
      siegel_uniformization_1 (fun ω α => (U α ω, upper_half_plane_quadruple α ω)) →
      dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal) U ⊞₂
          w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal) upper_half_plane_quadruple))
        ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal)
            (fun α ω => U α ω - basis_coordinates_mod (w.is_transcendence_basis_sum_elim scaled_pair_sum) (ST.exponents α) (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (upper_half_plane_quadruple α ω))) ⊞₂
          w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal) upper_half_plane_quadruple)) ≤ η)
    {h_loc_1304 : σ → Type} [∀ α, Fintype (h_loc_1304 α)] [∀ α, Nonempty (h_loc_1304 α)]
    (X : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (q α)) (Rx : characteristic_locus → ∀ α, h_loc_1304 α) (G : characteristic_locus → ST.invariant_pair_family) (hU : siegel_uniformization_1 (exi_114 (exi_114 X Rx) G)) :
    ∃ (Y₀ : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (ST.D α)) (X'' : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (q α)),
      siegel_uniformization_1 (exi_114 (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G) ∧
      (∀ ω α, X ω α = X'' ω α - basis_coordinates_mod (w.is_transcendence_basis_sum_elim scaled_pair_sum) (q α) (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (Y₀ ω α))) ∧
      ∑ α, s α * (profile_comparison sc.n (S α).concatenate_intervals (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
            weight_family_integral sc.n (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)) -
          Fintype.card σ * s₀ * (10000 * √(2 * sc.T) * (ST.ultrascale.e + paired_sum_scale ST) +
            400 * ST.ultrascale.e * sc.T ^ 2) -
          3 * sc.T * (η + Fintype.card σ * s₀ * (20 * ST.ultrascale.e + 20 * paired_sum_scale ST)) -
          Fintype.card σ * (70 * ST.ultrascale.e + 40 * paired_sum_scale ST) * (10 * s₀ * √(Fintype.card σ * z)) ≤
        (w.exists_alg_closed_valuation_extension p).b (w.invariant_approximation_element J fun α ω => X ω α)
          ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (exists_iterate_close_to_constant w.W (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
            galois_family_element ST s₀ G)) := by
  classical
  have hI : masked_coefficient_condition_1 w.toMaskedCoefficientBounds := masked_coefficient_condition_of_bounds w.toMaskedCoefficientBounds
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_loc_6340 : w.extension_set_of_finset ≤ sc.T := by
    rcases le_total w.extension_set_of_finset 1 with h1 | h1
    · linarith
    · exact (le_self_pow₀ h1 (by norm_num : (10 : ℕ) ≠ 0)).trans hW
  have combined_constant_le : w.extension_set_of_finset ≤ ST.ultrascale.T := by rw [ST.doubled_scale_spec.2.2.2.2]; linarith
  have h_loc_17165 : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T := fun α => (hq α).trans hz
  let U : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (ST.exponents α) := fun ω => (G ω).1
  let V₀ : characteristic_locus → ∀ _ : σ, mem_of_coordinate_extension w.D (ST.h ^ 2) := fun ω => (G ω).2.1
  let H : characteristic_locus → ∀ _ : σ, mem_of_coordinate_extension w.D ST.h := fun ω => (G ω).2.2.1
  let Lt : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (ST.D α) := fun ω => (G ω).2.2.2
  have hG : exi_114 U (exi_114 V₀ (exi_114 H Lt)) = G := rfl
  have hU' : siegel_uniformization_1 (exi_114 (exi_114 X Rx) (exi_114 U (exi_114 V₀ (exi_114 H Lt)))) := by rw [hG]; exact hU
  obtain ⟨Y₀, hv1, polynomial_span_condition_holds, h_le_6051, h_le_755, h_le_4431, h_le_5589, h_loc_3030, h_le_4486, h_le_1403, h_loc_191, h_loc_12784, h_loc_9466, h_loc_12284, h_loc_23827⟩ :=
    indexed_residue_ring_estimate (w.is_transcendence_basis_sum_elim scaled_pair_sum) q ST.exponents (fun _ => ST.h) ST.D (fun _ => π) X Rx U V₀ H Lt hU'
  refine ⟨Y₀, residue_coordinate_transform (w.is_transcendence_basis_sum_elim scaled_pair_sum) q ST.exponents (fun _ => ST.h) ST.D (fun _ => π)
    (combine_residue_coordinates_of_basis (w.is_transcendence_basis_sum_elim scaled_pair_sum) q ST.exponents (fun _ => ST.h) ST.D (fun _ => π) X U (combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀))
      U V₀, ?_, h_le_4486, ?_⟩
  · rw [← hG]; exact h_le_1403
  ·
    set s' : σ → ℝ≥0 := fun α => (s α).toNNReal with hs'
    have hs'₀ : ∀ α, s' α ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
    let upper_half_plane_quadruple := combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀
    let Z := combine_residue_coordinates_of_basis (w.is_transcendence_basis_sum_elim scaled_pair_sum) q ST.exponents (fun _ => ST.h) ST.D (fun _ => π) X U upper_half_plane_quadruple
    let W := combine_coordinates_at_product_modulus (fun _ => ST.h) ST.D H Lt Y₀
    let threshold_subspace_1 : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (ST.exponents α) := fun α ω =>
      U ω α - basis_coordinates_mod (w.is_transcendence_basis_sum_elim scaled_pair_sum) (ST.exponents α) (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (upper_half_plane_quadruple ω α))
    let log_104 := w.weighted_approximation_family ST.MatrixParameterBounds s' (fun α ω => U ω α)
    let e₀ := w.weighted_approximation_family ST.MatrixParameterBounds s' threshold_subspace_1
    let h_loc_18540 := w.weighted_approximation_family ST.local_section_transform s' (fun α ω => upper_half_plane_quadruple ω α)
    let h_loc_17758 := w.weighted_approximation_family ST.local_section_transform s' (fun α ω => combine_residue_coordinates_mod_n_mul_h_sq (fun _ => ST.h) ST.D upper_half_plane_quadruple W ω α)
    let h_loc_14096 := w.weighted_approximation_family ST.local_section_transform s' (fun α ω => lift_galois_coordinates ST V₀ H Lt ω α)
    let κ : (∀ α, mem_of_coordinate_extension w.D (ST.exponents α)) × (∀ α, mem_of_coordinate_extension w.D (ST.D α * ST.h ^ 2)) → (∀ α, mem_of_coordinate_extension w.D (q α)) :=
      fun uy α => basis_coordinates_mod (w.is_transcendence_basis_sum_elim scaled_pair_sum) (q α) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (uy.1 α)) -
        basis_coordinates_mod (w.is_transcendence_basis_sum_elim scaled_pair_sum) (q α) (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (uy.2 α))
    let κ' : ST.invariant_pair_family → (∀ α, mem_of_coordinate_extension w.D (q α)) :=
      fun gg α => basis_coordinates_mod (w.is_transcendence_basis_sum_elim scaled_pair_sum) (q α) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (gg.1 α)) -
        basis_coordinates_mod (w.is_transcendence_basis_sum_elim scaled_pair_sum) (q α) (π * (ST.D α • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (gg.2.1 α)))
    let m : (characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (q α)) → w.W.M.F := fun E => exists_iterate_close_to_constant w.W (fun α ω => E ω α) s'
    let four_to_nine_index : (characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (q α)) → w.W.M.F := fun E => w.invariant_approximation_element J fun α ω => E ω α
    have hXκ : (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) = X := by
      funext ω α
      have := h_loc_3030 ω α
      simp only [Pi.add_apply, κ]
      rw [this]; abel
    have hlo_148 : ∀ X' : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α), w.invariant_approximation_element J X' = w.weighted_approximation_family J (fun _ => 1) X' := fun X' => by
      simp only [FlatUltrafilterModel.invariant_approximation_element, FlatUltrafilterModel.weighted_approximation_family, one_smul]
    have h_loc_23063 : Eqv four_to_nine_index := by
      intro g E hE
      simp only [four_to_nine_index, hlo_148]
      exact w.weighted_approximation_coordinates J _ g E hE
    have h_ne_zero_772 : ∀ E, siegel_uniformization_1 E → mem_polar_cone_1 (four_to_nine_index E) := fun E hE => by
      simp only [four_to_nine_index, hlo_148]
      exact w.invariant_approximation_mem_polar_cone J _ hE
    have h_loc_18437 : siegel_uniformization_1 G := FiniteMeasureModels.uniformization_right hU
    have hX : siegel_uniformization_1 X := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hU)
    have h_loc_24734 : siegel_uniformization_1 U := by
      have h' : siegel_uniformization_1 (exi_114 U (exi_114 V₀ (exi_114 H Lt))) := by rw [hG]; exact h_loc_18437
      exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h'
    have h_loc_20342 : siegel_uniformization_1 upper_half_plane_quadruple := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.uniformization_right (FiniteMeasureModels.uniformization_right h_le_6051))
    have h_loc_11617 : siegel_uniformization_1 (combine_residue_coordinates_mod_n_mul_h_sq (fun _ => ST.h) ST.D upper_half_plane_quadruple W) := by
      rw [← h_loc_23827]; exact h_loc_20342.prime_power_lift_condition_reindex h_loc_191
    obtain ⟨hn1, hn2, hn3, h_le_4618, h_loc_18914⟩ := ultrascale_inverse_power_bounds ST h_loc_17165 h_loc_16457 hW
    obtain ⟨h_arg_9485, h_arg_11093, h_arg_1778, h_arg_9777, h_arg_3452⟩ := galois_approximation_lift_bound ST h_loc_17165 h_loc_16457 hW X Rx U V₀ H Lt Y₀ hv1
    obtain ⟨h_arg_10345, h_lt_595⟩ := galois_approximation_coordinate_bound ST X Rx U V₀ H Lt Y₀ hv1
    obtain ⟨h_arg_841, h_arg_6543⟩ := galois_approximation_family_bound ST (π := π) X Rx U V₀ H Lt Y₀ hv1 h_loc_191 h_loc_12784 h_loc_9466 h_loc_12284 h_loc_23827
    have h_loc_17723 : siegel_uniformization_1 (fun ω α => threshold_subspace_1 α ω) := h_arg_11093
    have h_loc_6637 : siegel_uniformization_1 (lift_galois_coordinates ST V₀ H Lt) := h_arg_10345
    have h_loc_19074 : siegel_uniformization_1 (exi_114 Z (exi_114 G Y₀)) := by rw [← hG]; exact polynomial_span_condition_holds
    have hZU : siegel_uniformization_1 (exi_114 Z (exi_114 U (exi_114 upper_half_plane_quadruple W))) := h_le_6051
    have h_le_8723 : observable_relation U G := by rw [← hG]; exact h_le_755
    have h_loc_2056 : observable_relation upper_half_plane_quadruple (exi_114 G Y₀) := by rw [← hG]; exact h_le_4431
    have h_loc_18103 : observable_relation W (exi_114 G Y₀) := by rw [← hG]; exact h_le_5589
    have heU : bou_100 U log_104 := w.bounded_parameters_of_uniformization ST.MatrixParameterBounds s' h_loc_24734
    have he₀ : bou_100 (exi_114 U upper_half_plane_quadruple) e₀ := by
      refine (w.bounded_parameters_of_uniformization ST.MatrixParameterBounds s' h_loc_17723).mono ?_
      intro ω ω' h
      have h1 : U ω = U ω' := (Prod.ext_iff.1 h).1
      have h2 : upper_half_plane_quadruple ω = upper_half_plane_quadruple ω' := (Prod.ext_iff.1 h).2
      funext α
      simp only [threshold_subspace_1, h1, h2]
    have h_loc_9591 : bou_100 upper_half_plane_quadruple h_loc_18540 := w.bounded_parameters_of_uniformization ST.local_section_transform s' h_loc_20342
    have h_mem_2401 : bou_100 (exi_114 upper_half_plane_quadruple W) h_loc_17758 := by
      refine (w.bounded_parameters_of_uniformization ST.local_section_transform s' h_loc_11617).mono ?_
      intro ω ω' h
      have h1 : upper_half_plane_quadruple ω = upper_half_plane_quadruple ω' := congrArg Prod.fst h
      have h2 : W ω = W ω' := congrArg Prod.snd h
      funext α j
      change upper_half_plane_quadruple ω α j + (((W ω α j).val : ℕ) : ZMod _) = upper_half_plane_quadruple ω' α j + (((W ω' α j).val : ℕ) : ZMod _)
      rw [h1, h2]
    have h_loc_15741 : bou_100 G h_loc_14096 := by
      refine (w.bounded_parameters_of_uniformization ST.local_section_transform s' h_loc_6637).mono ?_
      intro ω ω' h
      funext α
      show lift_galois_coordinates ST V₀ H Lt ω α = lift_galois_coordinates ST V₀ H Lt ω' α
      have e : ∀ o, lift_galois_coordinates ST V₀ H Lt o =
          lift_galois_coordinates ST (fun _ => (G o).2.1) (fun _ => (G o).2.2.1) (fun _ => (G o).2.2.2) ω := fun o => rfl
      rw [e ω, e ω', h]
    have h_loc_21896 : mem_polar_cone_1 log_104 := w.invariant_approximation_mem_polar_cone ST.MatrixParameterBounds s' h_loc_24734
    have h_loc_21431 : mem_polar_cone_1 e₀ := w.invariant_approximation_mem_polar_cone ST.MatrixParameterBounds s' h_loc_17723
    have h_loc_20716 : mem_polar_cone_1 h_loc_18540 := w.invariant_approximation_mem_polar_cone ST.local_section_transform s' h_loc_20342
    have h_loc_2550 : mem_polar_cone_1 h_loc_17758 := w.invariant_approximation_mem_polar_cone ST.local_section_transform s' h_loc_11617
    have h_loc_5196 : mem_polar_cone_1 h_loc_14096 := w.invariant_approximation_mem_polar_cone ST.local_section_transform s' h_loc_6637
    have h_loc_19962 : h_loc_191 • h_loc_18540 = h_loc_17758 := by
      have := w.weighted_approximation_coordinates ST.local_section_transform s' h_loc_191 upper_half_plane_quadruple h_loc_20342
      exact this.trans (by rw [h_loc_23827])
    have complex_coordinates : dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (log_104 ⊞₂ h_loc_18540)) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (e₀ ⊞₂ h_loc_18540)) ≤ η := by
      have h_loc_3584 : siegel_uniformization_1 (exi_114 U (exi_114 upper_half_plane_quadruple W)) := FiniteMeasureModels.uniformization_right h_le_6051
      obtain ⟨dedekind_valuation, hYW, h_arg_14688⟩ := uniform_pair_iff.1 h_loc_3584
      obtain ⟨h_le_6454, -, -⟩ := uniform_pair_iff.1 hYW
      have hUY : siegel_uniformization_1 (exi_114 U upper_half_plane_quadruple) :=
        uniform_pair_iff.2 ⟨dedekind_valuation, h_le_6454, h_arg_14688.mono (FiniteMeasureModels.random_variable_relation_refl U) (FiniteMeasureModels.observable_relation_prime_power_zero_one upper_half_plane_quadruple W)⟩
      let e : (∀ α, mem_of_coordinate_extension w.D (ST.exponents α)) × (∀ α, mem_of_coordinate_extension w.D (ST.D α * ST.h ^ 2)) ≃
          ∀ α, mem_of_coordinate_extension w.D (ST.exponents α) × mem_of_coordinate_extension w.D (ST.D α * ST.h ^ 2) :=
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact hη (fun α ω => U ω α) (fun α ω => upper_half_plane_quadruple ω α) (FiniteMeasureModels.siegel_uniformization_comp_equiv hUY e)
    have hT : ST.ultrascale.T = 2 * sc.T := ST.doubled_scale_spec.2.2.2.2
    have h_loc_11100 : (∑ α, s α * profile_comparison sc.n (S α).concatenate_intervals (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
        Fintype.card σ * s₀ * (10000 * √(2 * sc.T) * (ST.ultrascale.e + paired_sum_scale ST))) ≤
        matrix_family_bilinear_form (four_to_nine_index fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) ((e₀ ⊞₂ h_loc_18540) ⊞₂ m Z) := by
      have hpg := w.invariant_pair_family_bound ST.invariant_pair_approx combined_constant_le ST.MatrixParameterBounds ST.local_section_transform hs'₀ (fun α ω => X ω α) (fun α ω => Z ω α) threshold_subspace_1
        (fun α ω => upper_half_plane_quadruple ω α) h_arg_9485 h_arg_1778 h_arg_9777 hn1 h_arg_3452
      have e2 : four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) = w.invariant_approximation_element ST.invariant_pair_approx (fun α ω => X ω α) := by
        rw [hXκ]; simp only [four_to_nine_index, FlatUltrafilterModel.invariant_approximation_element, ST.local_section_operator_identity]
      rw [e2]
      have hn : ST.ultrascale.n = sc.n := ST.doubled_scale_spec.2.1
      have hs0 : ∀ α, 0 ≤ s α := fun α => by
        rcases hs α with h | h
        · exact h.ge
        · exact (div_nonneg g.beta_condition.le (by linarith)).trans h.1
      have hsum : ∑ α, ((s' α : ℝ≥0) : ℝ) * profile_comparison ST.ultrascale.n (S α).concatenate_intervals
            (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) =
          ∑ α, s α * profile_comparison sc.n (S α).concatenate_intervals (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) := by
        rw [hn]; congr 1; funext α; rw [hs', Real.coe_toNNReal _ (hs0 α)]
      simp only [paired_sum_scale]
      rw [hsum, hT] at hpg
      rw [hT]
      exact hpg
    have ho : dist (four_to_nine_index (prime_power_lift_condition_reindex h_loc_191 fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) ⊞₂ witt_lift_matrix_condition w.W W)
        (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) ⊞₂ witt_lift_matrix_condition w.W W) ≤
        Fintype.card σ * (70 * ST.ultrascale.e + 40 * paired_sum_scale ST) := by
      have h_loc_6201 : ∀ α, siegel_uniformization_1 (fun ω => prime_power_lift_condition_reindex h_loc_191 X ω α) := (joint_iff_marginals_and_independence.1 (hX.prime_power_lift_condition_reindex h_loc_191)).1
      have hps := w.indexed_filtration_entropy_estimate ST.invariant_pair_approx combined_constant_le (fun α ω => X ω α) (fun α ω => prime_power_lift_condition_reindex h_loc_191 X ω α) (fun α ω => W ω α) h_le_4618
        h_arg_841 h_loc_6201 (fun α d => -(π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) d)) hn1 h_loc_18914 (fun α => (h_arg_6543 α).trans hn2)
      have e1 : four_to_nine_index (prime_power_lift_condition_reindex h_loc_191 fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) = w.invariant_approximation_element ST.invariant_pair_approx (fun α ω => prime_power_lift_condition_reindex h_loc_191 X ω α) := by
        rw [hXκ]; simp only [four_to_nine_index, FlatUltrafilterModel.invariant_approximation_element, ST.local_section_operator_identity]
      have e2 : four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) = w.invariant_approximation_element ST.invariant_pair_approx (fun α ω => X ω α) := by
        rw [hXκ]; simp only [four_to_nine_index, FlatUltrafilterModel.invariant_approximation_element, ST.local_section_operator_identity]
      rw [e1, e2]
      exact hps
    have ho' : dist h_loc_17758 h_loc_14096 ≤ Fintype.card σ * s₀ * (20 * ST.ultrascale.e + 20 * paired_sum_scale ST) :=
      w.siegel_uniformization_comparison_1 ST.local_section_transform combined_constant_le hs'₀ (fun α ω => combine_residue_coordinates_mod_n_mul_h_sq (fun _ => ST.h) ST.D upper_half_plane_quadruple W ω α)
        (fun α ω => lift_galois_coordinates ST V₀ H Lt ω α) (joint_iff_marginals_and_independence.1 h_loc_11617).1 (joint_iff_marginals_and_independence.1 h_loc_6637).1 hn1
        (fun α => (h_lt_595 α).trans hn3)
    have h_loc_22239 : ∀ B : FilteredNilpotentGenerators, B.Is W → -(∑ α, s α * weight_family_integral sc.n
        (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) +
        Fintype.card σ * s₀ * (400 * ST.ultrascale.e * sc.T ^ 2)) ≤ matrix_family_bilinear_form h_loc_17758 (B.exi_106 w.W) :=
      fun B hB => galois_approximation_scale_bound ST hσ hs hs₀ hq hz _ (joint_iff_marginals_and_independence.1 h_loc_11617).1 W B hB
    have h_loc_1054 : isi_100 ((log_104 ⊞₂ h_loc_17758) ⊞₂ m Z) ≤ 10 * s₀ * √(Fintype.card σ * z) :=
      prime_scale_family_bound ST h_arg_7052 hf hP hσ hs hs₀ h_loc_25102 hq hz (fun α ω => U ω α) h_loc_24734
        (fun α ω => combine_residue_coordinates_mod_n_mul_h_sq (fun _ => ST.h) ST.D upper_half_plane_quadruple W ω α) h_loc_11617 Z (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hZU)
    have key := masked_coefficient_prime_bound hI p m (equivariant_intermediate_filtration s') (weighted_le_smul_uniform hs'₀) (fun E hE => masked_bounds_of_iterate s' hE) four_to_nine_index h_loc_23063 h_ne_zero_772
      Z G Y₀ U upper_half_plane_quadruple W h_loc_19074 hZU h_le_8723 h_loc_2056 h_loc_18103 heU he₀ h_loc_9591 h_mem_2401 h_loc_15741 h_loc_21896 h_loc_21431 h_loc_20716 h_loc_2550 h_loc_5196 κ κ' h_loc_191 h_loc_12784 h_loc_9466
      h_loc_12284 h_loc_19962 complex_coordinates h_loc_11100 ho ho' h_loc_22239 h_loc_1054
    have hB : four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) = w.invariant_approximation_element J fun α ω => X ω α := by
      simp only [four_to_nine_index]; congr 1; funext α ω; exact congrFun (congrFun hXκ ω) α
    have hM : m (fun ω => Z ω + κ' (G ω)) = exists_iterate_close_to_constant w.W (fun α ω => residue_coordinate_transform (w.is_transcendence_basis_sum_elim scaled_pair_sum) q ST.exponents (fun _ => ST.h)
        ST.D (fun _ => π) Z U V₀ ω α) s' := by
      simp only [m]; congr 1; funext α ω; simp only [Pi.add_apply, κ', residue_coordinate_transform]; abel
    have hR : (log_104 ⊞₂ h_loc_14096) ⊞₂ s₀ • witt_lift_matrix_condition w.W G = galois_family_element ST s₀ G := rfl
    rw [hB, hM, hR] at key
    have hN : isi_100 (w.invariant_approximation_element J fun α ω => X ω α) ≤ 3 * sc.T :=
      galois_scale_weight_estimate ST h_arg_7052 hf hP hσ hs hs₀ h_loc_25102 hq hz (fun α ω => X ω α) hX
    have hlt_103 : 0 ≤ η := dist_nonneg.trans complex_coordinates
    have hΦ : 0 ≤ paired_sum_scale ST := Real.sqrt_nonneg _
    have he'' : 0 < ST.ultrascale.e := ST.ultrascale.ramification_index_pos
    have h_le_7238 : 0 ≤ (Fintype.card σ : ℝ) * s₀ * (20 * ST.ultrascale.e + 20 * paired_sum_scale ST) := by positivity
    have h_le_4828 : isi_100 (w.invariant_approximation_element J fun α ω => X ω α) * (η + Fintype.card σ * s₀ * (20 * ST.ultrascale.e + 20 * paired_sum_scale ST)) ≤
        3 * sc.T * (η + Fintype.card σ * s₀ * (20 * ST.ultrascale.e + 20 * paired_sum_scale ST)) :=
      mul_le_mul_of_nonneg_right hN (by linarith)
    have hsum : ∑ α, s α * (profile_comparison sc.n (S α).concatenate_intervals (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
          weight_family_integral sc.n (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)) =
        ∑ α, s α * profile_comparison sc.n (S α).concatenate_intervals (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
          ∑ α, s α * weight_family_integral sc.n (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) := by
      rw [← Finset.sum_sub_distrib]; congr 1; funext α; ring
    rw [hsum]
    nlinarith [key, h_le_4828]

end com_125.Field.Quantitative_1
