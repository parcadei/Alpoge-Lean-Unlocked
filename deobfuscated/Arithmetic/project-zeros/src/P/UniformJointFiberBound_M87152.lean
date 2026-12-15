module

public import P.ExistsBoundAfterMatrixMap_M59365
public import P.UnimodularMatrixFamilyEstimate_M75497
public import P.ScaledFiltrationBound_M70989
public import P.PairingSingletonEqIntegral_M11882

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.MatrixMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open FiniteIndexData FiniteMeasureModels

variable {w : com_125.FlatUltrafilterModel}

theorem uniform_joint_fiber_bound {k : ℕ} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt) {A : characteristic_locus → Γ} {X : characteristic_locus → Δ} (h_le_5470 : siegel_uniformization_1 (exi_114 A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) R) (hy' : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y' v) R')
    (hs : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, bou_100 A (y v)) (hX : ∀ v, bou_100 X (y' v)) :
    dist ((unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν)
          (fun v => y v ⊞₂ y' v) (R + R') hs).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν) y R hy).exi_107.exi_113
            ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν) y' R' hy').exi_107.exi_113
            ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k := by
  have hp : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Int.cast_eq_zero] at h
    have h3 := exists_ad_nilpotent_eigenvector_of_row_pairings.1
    rw [h.1, h.2] at h3
    simp at h3
  obtain ⟨J, blo_104⟩ := h_le_5470.1
  have h_loc_16765 : DependsOn A (J : Set prime_measure_index) := by
    intro ω ω' h
    exact congrArg Prod.fst (blo_104 h)
  have h_le_3757 : DependsOn X (J : Set prime_measure_index) := by
    intro ω ω' h
    exact congrArg Prod.snd (blo_104 h)
  obtain ⟨g₀, I', h_arg_11233, hex⟩ := exists_disjoint_translate J J
  have h_loc_12268 : DependsOn (prime_power_lift_condition_reindex g₀ X) (I' : Set prime_measure_index) := by
    have h := hex.depends_on_residue_reindex (J := ∅) (by simp) (Z := X) (by simpa using h_le_3757)
    simpa using h
  have hdisj : Disjoint J I' := (Finset.disjoint_union_right.1 h_arg_11233).1.symm
  have hme_110 : siegel_uniformization_1 A := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_le_5470
  have hUY : siegel_uniformization_1 (prime_power_lift_condition_reindex g₀ X) := (FiniteMeasureModels.uniformization_right h_le_5470).prime_power_lift_condition_reindex g₀
  have h_le_7119 : siegel_uniformization_1 (exi_114 A (prime_power_lift_condition_reindex g₀ X)) := uniform_pair_iff.2 ⟨hme_110, hUY, indep_of_disjoint_supports h_loc_16765 h_loc_12268 hdisj⟩
  obtain ⟨g, hgA, h_le_6348⟩ := weight_three_modular_form_comparison h_le_5470.1 h_le_7119.1 (uniformizations_equivalent h_le_5470 h_le_7119)
  have hgy : ∀ v, g • y v = y v := fun v => hA v g hgA
  have hfix : ∀ v, bou_100 (prime_power_lift_condition_reindex g₀ X) (g • y' v) := fun v => by
    rw [← h_le_6348]
    exact (hX v).smul g
  have hint : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (g • y v) R := fun v => number_field_zeta_condition.RealScaleEstimates.bounded_filtration_permute (hy v) g
  have hint' : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (g • y' v) R' := fun v => number_field_zeta_condition.RealScaleEstimates.bounded_filtration_permute (hy' v) g
  have hints : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (g • (y v ⊞₂ y' v)) (R + R') := fun v => number_field_zeta_condition.RealScaleEstimates.bounded_filtration_permute (hs v) g
  have height_bound_scaled_monomial : ∀ v, g • (y v ⊞₂ y' v) = y v ⊞₂ g • y' v := fun v => by
    have h := w.A.toNormalizedMeasureAction.action_map_add g (y v) (y' v)
    calc g • (y v ⊞₂ y' v) = g • y v ⊞₂ g • y' v := h
      _ = y v ⊞₂ g • y' v := by rw [hgy v]
  have hs' : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v ⊞₂ g • y' v) (R + R') := fun v => by
    rw [← height_bound_scaled_monomial v]
    exact hints v
  have key := FiniteAdditivity.uniform_trace_family_comparison hν exists_ad_nilpotent_eigenvector_of_row_pairings h_le_7119 (y := y) (y' := fun v => g • y' v) hy hint' hs'
    hA hfix h_loc_16765 h_loc_12268 hdisj
  have scaled_pair_sum : ∀ (u₁ finite_index_system_data : Fin k → w.A.M.F) (S : ℕ) (h₁ : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (u₁ v) S)
      (h₂ : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (finite_index_system_data v) S), u₁ = finite_index_system_data →
      (unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν) u₁ S h₁).exi_107.exi_113
          ((pt.1 : ℚ), (pt.2 : ℚ)) =
        (unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν) finite_index_system_data S h₂).exi_107.exi_113
          ((pt.1 : ℚ), (pt.2 : ℚ)) := by
    intro u₁ finite_index_system_data S h₁ h₂ e
    subst e
    rfl
  have decode_assignment := MatrixMeasure_8.unimodular_matrix_family_estimate (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v))
    (pairwise_projective_cross_products_ne_1 hν) g (fun v => y v ⊞₂ y' v) (R + R') hs hints hp
  have E2 := MatrixMeasure_8.unimodular_matrix_family_estimate (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v))
    (pairwise_projective_cross_products_ne_1 hν) g y' R' hy' hint' hp
  have indexed_polynomial_row := MatrixMeasure_8.unimodular_matrix_family_estimate (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v))
    (pairwise_projective_cross_products_ne_1 hν) g y R hy hint hp
  have L1 := scaled_pair_sum (fun v => y v ⊞₂ g • y' v) (fun v => g • (y v ⊞₂ y' v)) (R + R') hs' hints
    (funext fun v => (height_bound_scaled_monomial v).symm)
  have period_coordinate_list := scaled_pair_sum (fun v => g • y v) y R hint hy (funext hgy)
  rw [L1.trans decode_assignment, E2, period_coordinate_list.symm.trans indexed_polynomial_row] at key
  have hb : ∀ a b : w.A.M.F, g • (a ⊞₂ b) = g • a ⊞₂ g • b := fun a b => w.A.toNormalizedMeasureAction.action_map_add g a b
  rw [← hb, _root_.dist_smul] at key
  exact key

end ExtendedRiemannHypothesis_1.MatrixMeasure_1
