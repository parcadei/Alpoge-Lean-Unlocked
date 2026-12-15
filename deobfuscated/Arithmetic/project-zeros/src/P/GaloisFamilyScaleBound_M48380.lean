module

public import P.ConeSumLeAdd_M91343
public import P.MaskedCoefficientPrimeBound_M22792
import P.DistEqCoordinateDist_M25890
import P.GaloisApproximationScaleBound_M07709
import P.GaloisResidueApproximation_M03669
import P.UltrascaleInversePowerBounds_M74439
import P.PrimeScaleFamilyBound_M77004

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis ModularSum

variable {w : FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → ValuativeRankOneBounds g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.InvariantPairApproximation sc (q α) (S α).concatenate_intervals} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

theorem galois_family_scale_bound (ST : GaloisApproximationFamily w sc g S hi q J P s cS)
    (h_arg_7052 : ∀ α, (S α).rooted_direction_relation (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_loc_25102 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) {η : ℝ}
    (hη : ∀ (U : ∀ α, characteristic_locus → ZMod (ST.exponents α)) (upper_half_plane_quadruple : ∀ α, characteristic_locus → ZMod (ST.D α * ST.h ^ 2)),
      siegel_uniformization_1 (fun ω α => (U α ω, upper_half_plane_quadruple α ω)) →
      dist ((w.A.pl P).exists_fixed_tripotent_of_idempotent (w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal) U ⊞₂
          w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal) upper_half_plane_quadruple))
        ((w.A.pl P).exists_fixed_tripotent_of_idempotent (w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal)
            (fun α ω => U α ω - ((P * (upper_half_plane_quadruple α ω).val : ℕ) : ZMod (ST.exponents α))) ⊞₂
          w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal) upper_half_plane_quadruple)) ≤ η)
    {v : σ → ℕ} [∀ α, NeZero (v α)] (X : characteristic_locus → ∀ α, ZMod (q α)) (Rx : characteristic_locus → ∀ α, Fin (v α))
    (G : characteristic_locus → ST.invariant_pair_family) (hU : siegel_uniformization_1 (exi_114 (exi_114 X Rx) G)) :
    ∃ (Y₀ : characteristic_locus → ∀ α, ZMod (ST.D α)) (X'' : characteristic_locus → ∀ α, ZMod (q α)),
      siegel_uniformization_1 (exi_114 (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G) ∧
      (∀ ω α, X ω α = X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))) ∧
      ∑ α, s α * (profile_comparison sc.n (S α).concatenate_intervals (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) 0) -
            weight_family_integral sc.n (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) 1)) -
          Fintype.card σ * s₀ * (10000 * √(2 * sc.T) * (ST.ultrascale.e + paired_sum_scale ST) +
            400 * ST.ultrascale.e * sc.T ^ 2) -
          3 * sc.T * (η + Fintype.card σ * s₀ * (20 * ST.ultrascale.e + 20 * paired_sum_scale ST)) -
          Fintype.card σ * (70 * ST.ultrascale.e + 40 * paired_sum_scale ST) * (10 * s₀ * √(Fintype.card σ * z)) ≤
        (w.A.pl P).b (w.invariant_approximation_element J fun α ω => X ω α)
          ((w.A.pl P).exists_fixed_tripotent_of_idempotent (exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
            galois_family_element ST s₀ G)) := by
  classical
  have hI : masked_coefficient_condition_1 w.A := fun ℓ x x' hx hx' => dist_eq_coordinate_dist w.exact ℓ hx hx'
  let U : characteristic_locus → ∀ α, ZMod (ST.exponents α) := fun ω => (G ω).1
  let V₀ : characteristic_locus → ∀ _ : σ, ZMod (ST.h ^ 2) := fun ω => (G ω).2.1
  let H : characteristic_locus → ∀ _ : σ, ZMod ST.h := fun ω => (G ω).2.2.1
  let L : characteristic_locus → ∀ α, ZMod (ST.D α) := fun ω => (G ω).2.2.2
  have hG : exi_114 U (exi_114 V₀ (exi_114 H L)) = G := rfl
  have hU' : siegel_uniformization_1 (exi_114 (exi_114 X Rx) (exi_114 U (exi_114 V₀ (exi_114 H L)))) := by rw [hG]; exact hU
  obtain ⟨Y₀, hv1, polynomial_span_condition_holds, h_le_6051, h_le_755, h_le_4431, h_le_5589, h_loc_3030, h_le_4486, h_le_1403, h_loc_191, h_loc_12784, h_loc_9466, h_loc_12284, h_loc_23827⟩ :=
    residue_box_lift q ST.exponents (fun _ => ST.h) ST.D v P X Rx U V₀ H L hU'
  refine ⟨Y₀, residue_coordinate_transform q ST.exponents (fun _ => ST.h) ST.D P
    (combine_residue_coordinates_of_basis q ST.exponents (fun _ => ST.h) ST.D P X U (combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀)) U V₀, ?_, h_le_4486, ?_⟩
  · rw [← hG]; exact h_le_1403
  ·
    set s' : σ → ℝ≥0 := fun α => (s α).toNNReal with hs'
    have hs'₀ : ∀ α, s' α ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
    let Z := combine_residue_coordinates_of_basis q ST.exponents (fun _ => ST.h) ST.D P X U (combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀)
    let upper_half_plane_quadruple := combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀
    let W := combine_coordinates_at_product_modulus (fun _ => ST.h) ST.D H L Y₀
    let threshold_subspace_1 : ∀ α, characteristic_locus → ZMod (ST.exponents α) := fun α ω => U ω α - ((P * (upper_half_plane_quadruple ω α).val : ℕ) : ZMod (ST.exponents α))
    let log_104 := w.weighted_approximation_family ST.MatrixParameterBounds s' (fun α ω => U ω α)
    let e₀ := w.weighted_approximation_family ST.MatrixParameterBounds s' threshold_subspace_1
    let h_loc_18540 := w.weighted_approximation_family ST.local_section_transform s' (fun α ω => upper_half_plane_quadruple ω α)
    let h_loc_17758 := w.weighted_approximation_family ST.local_section_transform s' (fun α ω => combine_residue_coordinates_mod_n_mul_h_sq (fun _ => ST.h) ST.D upper_half_plane_quadruple W ω α)
    let h_loc_14096 := w.weighted_approximation_family ST.local_section_transform s' (fun α ω => lift_galois_coordinates ST V₀ H L ω α)
    let κ : (∀ α, ZMod (ST.exponents α)) × (∀ α, ZMod (ST.D α * ST.h ^ 2)) → (∀ α, ZMod (q α)) :=
      fun uy α => (((uy.1 α).val : ℕ) : ZMod (q α)) - ((P * (uy.2 α).val : ℕ) : ZMod (q α))
    let κ' : ST.invariant_pair_family → (∀ α, ZMod (q α)) :=
      fun gg α => (((gg.1 α).val : ℕ) : ZMod (q α)) - ((P * ST.D α * (gg.2.1 α).val : ℕ) : ZMod (q α))
    let m : (characteristic_locus → ∀ α, ZMod (q α)) → w.A.M.F := fun E => exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α ω => E ω α) s'
    let four_to_nine_index : (characteristic_locus → ∀ α, ZMod (q α)) → w.A.M.F := fun E => w.invariant_approximation_element J fun α ω => E ω α
    have hXκ : (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) = X := by
      funext ω α
      have := h_loc_3030 ω α
      simp only [Pi.add_apply, κ]
      rw [this]; ring
    have hlo_148 : ∀ X' : ∀ α, characteristic_locus → ZMod (q α), w.invariant_approximation_element J X' = w.weighted_approximation_family J (fun _ => 1) X' := fun X' => by
      simp only [FlatUltrafilterModel.invariant_approximation_element, FlatUltrafilterModel.weighted_approximation_family, one_smul]
    have h_loc_23063 : Eqv four_to_nine_index := by
      intro g E hE
      simp only [four_to_nine_index, hlo_148]
      exact w.weighted_approximation_coordinates J _ g E hE
    have h_ne_zero_772 : ∀ E, siegel_uniformization_1 E → (four_to_nine_index E).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun E hE => by
      simp only [four_to_nine_index, hlo_148]
      exact w.invariant_approximation_mem_polar_cone J _ hE
    have h_loc_18437 : siegel_uniformization_1 G := FiniteMeasureModels.uniformization_right hU
    have hX : siegel_uniformization_1 X := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hU)
    have h_loc_24734 : siegel_uniformization_1 U := by
      have h' : siegel_uniformization_1 (exi_114 U (exi_114 V₀ (exi_114 H L))) := by rw [hG]; exact h_loc_18437
      exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h'
    have h_loc_20342 : siegel_uniformization_1 upper_half_plane_quadruple := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.uniformization_right (FiniteMeasureModels.uniformization_right h_le_6051))
    have h_loc_11617 : siegel_uniformization_1 (combine_residue_coordinates_mod_n_mul_h_sq (fun _ => ST.h) ST.D upper_half_plane_quadruple W) := by
      rw [← h_loc_23827]; exact h_loc_20342.prime_power_lift_condition_reindex h_loc_191
    have h_loc_17165 : ∀ α, Real.log (q α) ≤ sc.T := fun α => (hq α).trans hz
    obtain ⟨hn1, hn2, hn3, h_le_4618, h_loc_18914⟩ := ultrascale_inverse_power_bounds ST h_loc_17165
    obtain ⟨h_arg_9485, h_arg_11093, h_arg_1778, h_arg_9777, h_arg_3452⟩ := galois_approximation_lift_bound ST X Rx U V₀ H L Y₀ hv1
    obtain ⟨h_arg_10345, h_lt_595⟩ := galois_approximation_coordinate_bound ST X Rx U V₀ H L Y₀ hv1
    obtain ⟨h_arg_841, h_arg_6543⟩ := galois_approximation_family_bound ST X Rx U V₀ H L Y₀ hv1 h_loc_191 h_loc_12784 h_loc_9466 h_loc_12284 h_loc_23827
    have h_loc_17723 : siegel_uniformization_1 (fun ω α => threshold_subspace_1 α ω) := h_arg_11093
    have h_loc_6637 : siegel_uniformization_1 (lift_galois_coordinates ST V₀ H L) := h_arg_10345
    have h_loc_19074 : siegel_uniformization_1 (exi_114 Z (exi_114 G Y₀)) := by rw [← hG]; exact polynomial_span_condition_holds
    have hZU : siegel_uniformization_1 (exi_114 Z (exi_114 U (exi_114 upper_half_plane_quadruple W))) := h_le_6051
    have h_le_8723 : observable_relation U G := by rw [← hG]; exact h_le_755
    have h_loc_2056 : observable_relation upper_half_plane_quadruple (exi_114 G Y₀) := by rw [← hG]; exact h_le_4431
    have hW : observable_relation W (exi_114 G Y₀) := by rw [← hG]; exact h_le_5589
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
      have h1 : upper_half_plane_quadruple ω = upper_half_plane_quadruple ω' := (Prod.ext_iff.1 h).1
      have h2 : W ω = W ω' := (Prod.ext_iff.1 h).2
      funext α
      simp only [combine_residue_coordinates_mod_n_mul_h_sq, h1, h2]
    have h_loc_15741 : bou_100 G h_loc_14096 := by
      refine (w.bounded_parameters_of_uniformization ST.local_section_transform s' h_loc_6637).mono ?_
      intro ω ω' h
      funext α
      simp only [lift_galois_coordinates, V₀, H, L, h]
    have h_loc_21896 : log_104.mul_volume_ball_le_lintegral_of_circle_average = 0 := w.invariant_approximation_mem_polar_cone ST.MatrixParameterBounds s' h_loc_24734
    have h_loc_21431 : e₀.mul_volume_ball_le_lintegral_of_circle_average = 0 := w.invariant_approximation_mem_polar_cone ST.MatrixParameterBounds s' h_loc_17723
    have h_loc_20716 : h_loc_18540.mul_volume_ball_le_lintegral_of_circle_average = 0 := w.invariant_approximation_mem_polar_cone ST.local_section_transform s' h_loc_20342
    have h_loc_2550 : h_loc_17758.mul_volume_ball_le_lintegral_of_circle_average = 0 := w.invariant_approximation_mem_polar_cone ST.local_section_transform s' h_loc_11617
    have h_loc_5196 : h_loc_14096.mul_volume_ball_le_lintegral_of_circle_average = 0 := w.invariant_approximation_mem_polar_cone ST.local_section_transform s' h_loc_6637
    have h_loc_19962 : h_loc_191 • h_loc_18540 = h_loc_17758 := by
      have := w.weighted_approximation_coordinates ST.local_section_transform s' h_loc_191 upper_half_plane_quadruple h_loc_20342
      exact this.trans (by rw [h_loc_23827])
    have complex_coordinates : dist ((w.A.pl P).exists_fixed_tripotent_of_idempotent (log_104 ⊞₂ h_loc_18540)) ((w.A.pl P).exists_fixed_tripotent_of_idempotent (e₀ ⊞₂ h_loc_18540)) ≤ η := by
      have h_loc_3584 : siegel_uniformization_1 (exi_114 U (exi_114 upper_half_plane_quadruple W)) := FiniteMeasureModels.uniformization_right h_le_6051
      obtain ⟨dedekind_valuation, hYW, h_arg_14688⟩ := uniform_pair_iff.1 h_loc_3584
      obtain ⟨h_le_6454, -, -⟩ := uniform_pair_iff.1 hYW
      have hUY : siegel_uniformization_1 (exi_114 U upper_half_plane_quadruple) :=
        uniform_pair_iff.2 ⟨dedekind_valuation, h_le_6454, h_arg_14688.mono (FiniteMeasureModels.random_variable_relation_refl U) (FiniteMeasureModels.observable_relation_prime_power_zero_one upper_half_plane_quadruple W)⟩
      let e : (∀ α, ZMod (ST.exponents α)) × (∀ α, ZMod (ST.D α * ST.h ^ 2)) ≃
          ∀ α, ZMod (ST.exponents α) × ZMod (ST.D α * ST.h ^ 2) :=
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact hη (fun α ω => U ω α) (fun α ω => upper_half_plane_quadruple ω α) (FiniteMeasureModels.siegel_uniformization_comp_equiv hUY e)
    have h_loc_11100 : (∑ α, s α * profile_comparison sc.n (S α).concatenate_intervals (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) 0) -
        Fintype.card σ * s₀ * (10000 * √(2 * sc.T) * (ST.ultrascale.e + paired_sum_scale ST))) ≤
        matrix_family_bilinear_form (four_to_nine_index fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) ((e₀ ⊞₂ h_loc_18540) ⊞₂ m Z) := by
      have hpg := w.invariant_pair_family_bound ST.invariant_pair_approx ST.MatrixParameterBounds ST.local_section_transform hs'₀ (fun α ω => X ω α) (fun α ω => Z ω α) threshold_subspace_1
        (fun α ω => upper_half_plane_quadruple ω α) h_arg_9485 h_arg_1778 h_arg_9777 hn1 h_arg_3452
      have e2 : four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) = w.invariant_approximation_element ST.invariant_pair_approx (fun α ω => X ω α) := by
        rw [hXκ]; simp only [four_to_nine_index, FlatUltrafilterModel.invariant_approximation_element, ST.local_section_operator_identity]
      rw [e2]
      have hn : ST.ultrascale.n = sc.n := ST.doubled_scale_spec.2.1
      have hT : ST.ultrascale.T = 2 * sc.T := ST.doubled_scale_spec.2.2.2.2
      have hs0 : ∀ α, 0 ≤ s α := fun α => by
        rcases hs α with h | h
        · exact h.ge
        · exact (div_nonneg g.beta_condition.le (by linarith [sc.hundred_le_thirtieth_power])).trans h.1
      have hsum : ∑ α, ((s' α : ℝ≥0) : ℝ) * profile_comparison ST.ultrascale.n (S α).concatenate_intervals
            (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) 0) =
          ∑ α, s α * profile_comparison sc.n (S α).concatenate_intervals (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) 0) := by
        rw [hn]; congr 1; funext α; rw [hs', Real.coe_toNNReal _ (hs0 α)]
      simp only [paired_sum_scale]
      rw [hsum, hT] at hpg
      rw [hT]
      exact hpg
    have ho : dist (four_to_nine_index (prime_power_lift_condition_reindex h_loc_191 fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction W)
        (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction W) ≤
        Fintype.card σ * (70 * ST.ultrascale.e + 40 * paired_sum_scale ST) := by
      have h_loc_6201 : ∀ α, siegel_uniformization_1 (fun ω => prime_power_lift_condition_reindex h_loc_191 X ω α) := (joint_iff_marginals_and_independence.1 (hX.prime_power_lift_condition_reindex h_loc_191)).1
      have hps := w.indexed_filtration_entropy_estimate ST.invariant_pair_approx (fun α ω => X ω α) (fun α ω => prime_power_lift_condition_reindex h_loc_191 X ω α) (fun α ω => W ω α) h_le_4618 h_arg_841
        h_loc_6201 (fun α d => -((P : ℤ) * (d.val : ℤ))) hn1 h_loc_18914 (fun α => (h_arg_6543 α).trans hn2)
      have e1 : four_to_nine_index (prime_power_lift_condition_reindex h_loc_191 fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) = w.invariant_approximation_element ST.invariant_pair_approx (fun α ω => prime_power_lift_condition_reindex h_loc_191 X ω α) := by
        rw [hXκ]; simp only [four_to_nine_index, FlatUltrafilterModel.invariant_approximation_element, ST.local_section_operator_identity]
      have e2 : four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) = w.invariant_approximation_element ST.invariant_pair_approx (fun α ω => X ω α) := by
        rw [hXκ]; simp only [four_to_nine_index, FlatUltrafilterModel.invariant_approximation_element, ST.local_section_operator_identity]
      rw [e1, e2]
      exact hps
    have ho' : dist h_loc_17758 h_loc_14096 ≤ Fintype.card σ * s₀ * (20 * ST.ultrascale.e + 20 * paired_sum_scale ST) :=
      w.siegel_uniformization_comparison_1 ST.local_section_transform hs'₀ (fun α ω => combine_residue_coordinates_mod_n_mul_h_sq (fun _ => ST.h) ST.D upper_half_plane_quadruple W ω α)
        (fun α ω => lift_galois_coordinates ST V₀ H L ω α) (joint_iff_marginals_and_independence.1 h_loc_11617).1 (joint_iff_marginals_and_independence.1 h_loc_6637).1 hn1
        (fun α => (h_lt_595 α).trans hn3)
    have h_loc_22239 : ∀ B : FilteredNilpotentGenerators, B.Is W → -(∑ α, s α * weight_family_integral sc.n (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) 1) +
        Fintype.card σ * s₀ * (400 * ST.ultrascale.e * sc.T ^ 2)) ≤ matrix_family_bilinear_form h_loc_17758 (B.exi_106 w.A.toNormalizedMeasureAction) :=
      fun B hB => galois_approximation_scale_bound ST hσ hs hs₀ hq hz _ (joint_iff_marginals_and_independence.1 h_loc_11617).1 W B hB
    have h_loc_1054 : isi_100 ((log_104 ⊞₂ h_loc_17758) ⊞₂ m Z) ≤ 10 * s₀ * √(Fintype.card σ * z) :=
      prime_scale_family_bound ST h_arg_7052 hf hP hσ hs hs₀ h_loc_25102 hq hz (fun α ω => U ω α) h_loc_24734
        (fun α ω => combine_residue_coordinates_mod_n_mul_h_sq (fun _ => ST.h) ST.D upper_half_plane_quadruple W ω α) h_loc_11617 Z (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hZU)
    have key := masked_coefficient_prime_bound hI P m (equivariant_intermediate_filtration s') (weighted_le_smul_uniform hs'₀) (fun E hE => masked_bounds_of_iterate s' hE) four_to_nine_index h_loc_23063 h_ne_zero_772
      Z G Y₀ U upper_half_plane_quadruple W h_loc_19074 hZU h_le_8723 h_loc_2056 hW heU he₀ h_loc_9591 h_mem_2401 h_loc_15741 h_loc_21896 h_loc_21431 h_loc_20716 h_loc_2550 h_loc_5196 κ κ' h_loc_191 h_loc_12784 h_loc_9466 h_loc_12284
      h_loc_19962 complex_coordinates h_loc_11100 ho ho' h_loc_22239 h_loc_1054
    have hB : four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) = w.invariant_approximation_element J fun α ω => X ω α := by
      simp only [four_to_nine_index]; congr 1; funext α ω; exact congrFun (congrFun hXκ ω) α
    have hM : m (fun ω => Z ω + κ' (G ω)) = exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α ω => residue_coordinate_transform q ST.exponents (fun _ => ST.h) ST.D P
        (combine_residue_coordinates_of_basis q ST.exponents (fun _ => ST.h) ST.D P X U (combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀)) U V₀ ω α) s' := by
      simp only [m]; congr 1; funext α ω; simp only [Pi.add_apply, κ', residue_coordinate_transform]; ring
    have hR : (log_104 ⊞₂ h_loc_14096) ⊞₂ s₀ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction G = galois_family_element ST s₀ G := rfl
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
    have hsum : ∑ α, s α * (profile_comparison sc.n (S α).concatenate_intervals (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) 0) -
          weight_family_integral sc.n (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) 1)) =
        ∑ α, s α * profile_comparison sc.n (S α).concatenate_intervals (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) 0) -
          ∑ α, s α * weight_family_integral sc.n (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) 1) := by
      rw [← Finset.sum_sub_distrib]; congr 1; funext α; ring
    rw [hsum]
    nlinarith [key, h_le_4828]

end com_125
