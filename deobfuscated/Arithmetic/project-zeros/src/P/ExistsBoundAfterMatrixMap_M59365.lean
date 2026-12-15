module

public import P.SquareCornerBounds_M08298
import P.ExistsWeightApproximation_M67128
import P.SumCharacterEqJointCondition_M70864
import P.LocalizedIndicatorWeightSubEq_M07097
import P.DistNormalizeLeOfZero_M88122
import P.IndependentSumMatrixEstimate_M99878
import P.AlgebraicIndependentOfAdjoinEqTop_M59505
import P.MatrixFamilyPairingComm_M10674
import P.DisjointAverageNormDistBounds_M28661
import P.ExistsMaximalIdealOfValuation_M89781
import P.MatrixBoundsOfEntrywiseApprox_M59184
import P.ExistsColumnChoiceForDetProduct_M70893
import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

namespace FiniteIndexData

section One

variable {Γ Γ' Φ Θ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ] [Fintype Θ]

theorem SquareCornerBounds.exi_108 {f : Γ' → Γ} (hf : padic_coefficient_condition f) {y y' : Inv_100 w Γ} {e : ℝ} (h : SquareCornerBounds y y' e) :
    SquareCornerBounds (exi_108 f hf y) (exi_108 f hf y') e := by
  intro X hX
  exact h _ (uniformization_comp_1 hf X hX)

theorem SquareCornerBounds.add {y y' z z' : Inv_100 w Γ} {e e' : ℝ} (h : SquareCornerBounds y y' e) (h' : SquareCornerBounds z z' e') :
    SquareCornerBounds (add y z) (add y' z') (e + e') := by
  intro X hX
  show dist (y.Y X ⊞₂ z.Y X) (y'.Y X ⊞₂ z'.Y X) ≤ e + e'
  exact (Ari_102.MetricCone.dist_translate_scaled_sum _ _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem SquareCornerBounds.smul (c : ℝ≥0) {y y' : Inv_100 w Γ} {e : ℝ} (h : SquareCornerBounds y y' e) :
    SquareCornerBounds (y.smul c) (y'.smul c) (c * e) := by
  intro X hX
  show dist (c • y.Y X) (c • y'.Y X) ≤ c * e
  rw [Ari_102.MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left (h X hX) c.2

theorem SquareCornerBounds.square_corner_bounds_map (ρ : ℝ≥0) (φ : Γ → Θ) {y y' : Inv_100 w Γ} {e : ℝ} (h : SquareCornerBounds y y' e) :
    SquareCornerBounds (square_corner_bounds_map ρ φ y) (square_corner_bounds_map ρ φ y') e := by
  intro X hX
  show dist (y.Y X ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o))
    (y'.Y X ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o)) ≤ e
  refine (Ari_102.MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h X hX

theorem SquareCornerBounds.push [Nonempty Φ] {y y' : Inv_100 w (Γ × Φ)} {e : ℝ} (h : SquareCornerBounds y y' e) : SquareCornerBounds (push y) (push y') e := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := Ari_102.PrimeLocalAnalysis.exists_independent_subset_rank_bound Φ hX.1
  have hex : ∃ U : characteristic_locus → Φ, siegel_uniformization_1 (exi_114 X U) := ⟨U, uniform_pair_iff.2 ⟨hX, hU, hind.symm⟩⟩
  show dist (siegel_family_projection y X) (siegel_family_projection y' X) ≤ e
  simp only [siegel_family_projection, dif_pos hex]
  exact (ModularMeasure_3.dist_filtration_map_le_1 X _ _).trans (h _ hex.choose_spec)

theorem SquareCornerBounds.global_bound_of_projective_image (θ : ℝ≥0) {y y' : Inv_100 w Γ} {e : ℝ} (h : SquareCornerBounds y y' e) :
    SquareCornerBounds (global_bound_of_projective_image θ y) (global_bound_of_projective_image θ y') e := by
  intro X hX
  exact (Ari_102.PrimeLocalAnalysis.dist_local_mean_le ((y.fix X hX).parameter_condition_of_local hX.1) ((y'.fix X hX).parameter_condition_of_local hX.1) θ).trans (h X hX)

theorem SquareCornerBounds.exists_annihilator_mod_principal (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → Φ) {y y' : Inv_100 w Γ} {e : ℝ} (h : SquareCornerBounds y y' e) :
    SquareCornerBounds (exists_annihilator_mod_principal ρ φ ψ y) (exists_annihilator_mod_principal ρ φ ψ y') e :=
  SquareCornerBounds.global_bound_of_projective_image ρ (SquareCornerBounds.square_corner_bounds_map ρ ψ (SquareCornerBounds.square_corner_bounds_map ρ φ h))

end One

section arithmetic_scheme_data

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem combine_residue_coordinates_bijective_1 {q' : σ → ℕ} [∀ α, NeZero (q' α)] :
    padic_coefficient_condition fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => combine_residue_families_1 a.1 a.2 := by
  intro c
  have e : {a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) // combine_residue_families_1 a.1 a.2 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (q α)), d), by
        funext α; simp only [combine_residue_families_1]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨x, d⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext α
        have h' := congrFun h α
        simp only [combine_residue_families_1] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

private theorem combine_residue_coordinates_swap_bijective {q' : σ → ℕ} [∀ α, NeZero (q' α)] :
    padic_coefficient_condition fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => combine_residue_families_1 a.2 a.1 := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // combine_residue_families_1 a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((d α).val : ZMod (q α))), by
        funext α; simp only [combine_residue_families_1]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [combine_residue_families_1] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

private theorem square_corner_bounds_extend_product (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : Inv_100 w (∀ α, ZMod (q α))}
    {e : ℝ} (h : SquareCornerBounds y y' e) : SquareCornerBounds (extend_product_family θ q' y) (extend_product_family θ q' y') e := by
  intro V hV
  have hu : siegel_uniformization_1 fun o => combine_residue_families_1 (V o).1 (V o).2 := hV.comp combine_residue_coordinates_bijective_1
  show dist (y.Y (fun o => combine_residue_families_1 (V o).1 (V o).2) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).2)
    (y'.Y (fun o => combine_residue_families_1 (V o).1 (V o).2) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).2) ≤ e
  refine (Ari_102.MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h _ hu

private theorem square_corner_bounds_residue (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : Inv_100 w (∀ α, ZMod (q α))}
    {e : ℝ} (h : SquareCornerBounds y y' e) : SquareCornerBounds (product_siegel_family_1 ρ q' y) (product_siegel_family_1 ρ q' y') e := by
  intro V hV
  have hu : siegel_uniformization_1 fun o => combine_residue_families_1 (V o).2 (V o).1 := hV.comp combine_residue_coordinates_swap_bijective
  show dist (y.Y (fun o => combine_residue_families_1 (V o).2 (V o).1) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).2)
    (y'.Y (fun o => combine_residue_families_1 (V o).2 (V o).1) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).2) ≤ e
  refine (Ari_102.MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h _ hu

theorem SquareCornerBounds.square_corner_bounds_lift (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : Inv_100 w (∀ α, ZMod (q α))} {e : ℝ}
    (h : SquareCornerBounds y y' e) : SquareCornerBounds (square_corner_bounds_lift θ q' y) (square_corner_bounds_lift θ q' y') e :=
  SquareCornerBounds.push (SquareCornerBounds.exists_annihilator_mod_principal 2 Prod.fst Prod.snd (square_corner_bounds_extend_product θ q' h))

theorem SquareCornerBounds.exists_algebraically_closed_lift (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : Inv_100 w (∀ α, ZMod (q α))}
    {e : ℝ} (h : SquareCornerBounds y y' e) : SquareCornerBounds (exists_algebraically_closed_lift ρ q' y) (exists_algebraically_closed_lift ρ q' y') e :=
  SquareCornerBounds.push (square_corner_bounds_residue ρ q' h)

end arithmetic_scheme_data

section FixedPairDecomposition

variable {Γ : Type} [Fintype Γ] {k : ℕ}

private theorem dist_scaled_filtration_le (y y' : w.A.M.F) (t : ℝ≥0) (R : ℕ) :
    dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • y)) (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • y')) ≤ t * dist y y' + 2 := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have projection_relations_vanish : ∀ u : w.A.M.F, dist (u.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded R u) ≤ 1 := by
    intro u
    have h1 := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos (u.prime_weight_bound_of_uniform_estimate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c : dist ((t • y).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) ((t • y').prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) ≤ t * dist y y' := by
    have h := (Mri_100.lipschitz_scaled_projection (R : ℝ≥0)).dist_le_mul (t • y) (t • y')
    simp only [NNReal.coe_one, one_mul] at h
    rw [Ari_102.MetricCone.dist_smul_smul] at h
    exact h
  have h4 := dist_triangle4 (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • y)) ((t • y).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) ((t • y').prime_weight_bound_of_uniform_estimate (R : ℝ≥0))
    (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • y'))
  linarith [dist_comm (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • y)) ((t • y).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)), projection_relations_vanish (t • y), projection_relations_vanish (t • y')]

theorem SquareCornerBounds.has_100 {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) (R : ℕ) {z z' : Fin k → Inv_100 w Γ} {e : ℝ} (h : ∀ v, SquareCornerBounds (z v) (z' v) e) :
    SquareCornerBounds (has_100 hν pt t R z) (has_100 hν pt t R z') (e + 2 / t) := by
  classical
  intro X hX
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have exc_101 : (0 : ℝ) < t := by exact_mod_cast ht
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast hk
  have prime_condition_of_integral_matrix : (0 : ℝ) < k * t := mul_pos matrix_comparison_of_local_data exc_101
  have outside_exceptional_primes : ∀ v, dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (z v).Y X)) (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (z' v).Y X)) ≤ t * e + 2 :=
    fun v => (dist_scaled_filtration_le _ _ t R).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (h v X hX) t.2) 2)
  obtain ⟨hg, -⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings
  have tan_101 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h0
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h0
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h0
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  obtain ⟨D, hD⟩ : ∃ D, D = wei_102 hν t R z X := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = wei_102 hν t R z' X := ⟨_, rfl⟩
  have hgg : D.g = D'.g := by rw [hD, hD']; rfl
  have h_loc_5154 : ∀ v, D.z v = weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (z v).Y X) := fun v => by rw [hD]; rfl
  have h_loc_18643 : ∀ v, D'.z v = weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (z' v).Y X) := fun v => by rw [hD']; rfl
  have exists_normalized_moment_derivative := weighted_atlas_transform.dist_eval_le_sum_dist D D' hgg _ tan_101
  have has_deriv_at_linear_mul_difference : ∑ v, dist (D.z v) (D'.z v) ≤ k * (t * e + 2) := by
    calc _ ≤ ∑ _v : Fin k, ((t : ℝ) * e + 2) :=
          Finset.sum_le_sum fun v _ => by rw [h_loc_5154, h_loc_18643]; exact outside_exceptional_primes v
      _ = k * (t * e + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlo_173 := Mri_100.dist_normalize_le_of_zero hm (D.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))) (D'.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)))
  have hY : ∀ (smul_mixed_monomial_inl : Fin k → Inv_100 w Γ) (transform_bivariate : weighted_atlas_transform.Data_1 w.A.M k), transform_bivariate = wei_102 hν t R smul_mixed_monomial_inl X →
      (FiniteIndexData.has_100 hν pt t R smul_mixed_monomial_inl).Y X = ((k : ℝ≥0) * t)⁻¹ • (transform_bivariate.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))).exists_maximal_ideal_of_valuation := by
    intro smul_mixed_monomial_inl transform_bivariate hx
    rw [hx]
    rfl
  rw [hY z D hD, hY z' D' hD', Ari_102.MetricCone.dist_smul_smul]
  have h_mem_1479 : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by
    push_cast
    ring
  have h5 : ((k : ℝ) * t)⁻¹ * (k * (t * e + 2)) = e + 2 / t := by
    field_simp
  rw [h_mem_1479]
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (t * e + 2)) :=
        mul_le_mul_of_nonneg_left (hlo_173.trans (exists_normalized_moment_derivative.trans has_deriv_at_linear_mul_difference)) (inv_nonneg.mpr prime_condition_of_integral_matrix.le)
    _ = e + 2 / t := h5

end FixedPairDecomposition

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]

theorem SquareCornerBounds.wei_100 {F F' : ∀ α, Inv_100 w (Γ α)} {e : σ → ℝ} (h : ∀ α, SquareCornerBounds (F α) (F' α) (e α)) :
    SquareCornerBounds (Inv_100.wei_100 F) (Inv_100.wei_100 F') (Real.sqrt (∑ α, e α ^ 2)) := by
  intro X hX
  have h_loc_8274 : (∀ α, siegel_uniformization_1 fun o => X o α) ∧ joint_observable_condition fun α o => X o α :=
    (joint_iff_marginals_and_independence (E := fun α o => X o α)).mp hX
  have hsq := com_125.dist_sum_sq_eq_sum w.A h_loc_8274.2 (fun α => (F α).Y fun o => X o α) (fun α => (F' α).Y fun o => X o α)
    (fun α => ⟨(F α).fix _ (h_loc_8274.1 α), (F α).mean _ (h_loc_8274.1 α)⟩)
    (fun α => ⟨(F' α).fix _ (h_loc_8274.1 α), (F' α).mean _ (h_loc_8274.1 α)⟩)
  show dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (F α).Y fun o => X o α)
    (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (F' α).Y fun o => X o α) ≤ Real.sqrt (∑ α, e α ^ 2)
  calc dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (F α).Y fun o => X o α)
        (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (F' α).Y fun o => X o α)
      = Real.sqrt (dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (F α).Y fun o => X o α)
          (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (F' α).Y fun o => X o α) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ = Real.sqrt (∑ α, dist ((F α).Y fun o => X o α) ((F' α).Y fun o => X o α) ^ 2) := by rw [hsq]
    _ ≤ Real.sqrt (∑ α, e α ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (h α _ (h_loc_8274.1 α)) 2)

end Pi

end FiniteIndexData

end ExtendedRiemannHypothesis_1
