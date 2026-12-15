module
public import P.GeneratedCotangentOfHomogeneousSystem_M31510
public import P.HomogeneousMatrixNormalizedBound_M24277

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial GeneratedCotangent_1

theorem HomogeneousCoefficientSystem.homogeneous_matrix_normalized_bound {k : Type} [Field k] {r : ℕ} {h_arg_4678 : Type}
    {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousCoefficientSystem ρ) {F : Type} [Field F] [CharZero F]
    [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_ne_208 : z o = 1) (hΛ : ω.Λ o = ∅) {ι : Type} [Fintype ι]
    (T : Finset ι) (coordinate_polynomials_1 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : w_arith.V.EffectiveForm_1.polynomial_coordinate_family_condition T coordinate_polynomials_1 x) (definable_exists_of_reindexing : Fin (r + 1) → ι) (h_mem_467 : ι) (hxc : ∀ l, x (definable_exists_of_reindexing l) = z l)
    (hcov : ∀ i, i = h_mem_467 ∨ ∃ l, i = definable_exists_of_reindexing l) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_mem_1890 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (coordinate_polynomials_1 i) = 0) (h_loc_4089 : w h_mem_467 = algebraMap F (MvPowerSeries T F) (x h_mem_467))
    (hwo : w (definable_exists_of_reindexing o) = 1) (h_loc_345 : ∀ i, aeval (fun l => w (definable_exists_of_reindexing l)) (ρ i) = 0) {c d : ℕ} (hd : 0 < d)
    (C : Fin c ⊕ Fin d ≃ T) (h_loc_11205 : Fin d → T → MvPowerSeries T F)
    (hcU : ∀ j t, formal_series_relation x w (h_loc_11205 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (h_loc_3015 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (h_mem_943 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, h_loc_11205 j t * MvPowerSeries.pderiv t f))
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, formal_series_relation x w (Q i))
    (h_loc_3196 : ∀ i j, ∑ t, h_loc_11205 j t * MvPowerSeries.pderiv t (Q i) = 0)
    (h_loc_5460 : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => MvPowerSeries.pderiv (C (.inl j)) (Q i)).det ≠ 0)
    (P : Fin d → Fin ω.g)
    (hP : ∀ i j, ∑ t, h_loc_11205 j t * coordinate_power_series ω.generated_cotangent_of_homogeneous_system o w definable_exists_of_reindexing (P i) t = if i = j then 1 else 0)
    (hκ : ∀ i j a,
      ∑ t, h_loc_11205 i t * MvPowerSeries.pderiv t (∑ t', h_loc_11205 j t' * coordinate_power_series ω.generated_cotangent_of_homogeneous_system o w definable_exists_of_reindexing a t') = 0) :
    ω.dyadic_derivation_condition fun l => algebraMap F (AlgebraicClosure F) (z l) := by
  classical
  obtain ⟨ψ, hψ⟩ := reindexed_coordinate_cover hw0 definable_exists_of_reindexing h_mem_467 hcov h_loc_4089 Φ h_loc_3015
  obtain ⟨Θ, hΘ⟩ := formal_solution_of_coordinate_relations hx hw0 h_mem_1890 hw definable_exists_of_reindexing h_loc_11205 hcU Φ h_mem_943 ψ hψ
  have hlo_136 := formal_coordinate_field_of_homogeneous_family ω.generated_cotangent_of_homogeneous_system o hx hw0 h_mem_1890 hw definable_exists_of_reindexing C h_loc_11205 hcU Φ h_loc_3015 h_mem_943 ψ hψ
    Θ hΘ Q hQ h_loc_3196 h_loc_5460 P hP
  have h_loc_7251 := homogeneous_relations_of_formal_coordinates ω.generated_cotangent_of_homogeneous_system o hx hw0 h_mem_1890 hw definable_exists_of_reindexing h_loc_11205 hcU Φ ψ Θ hΘ
  let v : Fin ω.g → KaehlerDifferential (AlgebraicClosure F) (field_of_selected_series Φ w definable_exists_of_reindexing) := fun a =>
    ∑ l, aeval (fun l => ψ ⟨w (definable_exists_of_reindexing l), formal_series_relation_apply (definable_exists_of_reindexing l)⟩)
        (map (algebraMap k (AlgebraicClosure F)) (ω.generated_cotangent_of_homogeneous_system.c a o l)) •
      KaehlerDifferential.D (AlgebraicClosure F) (field_of_selected_series Φ w definable_exists_of_reindexing)
        (ψ ⟨w (definable_exists_of_reindexing l), formal_series_relation_apply (definable_exists_of_reindexing l)⟩)
  have hδ : ∀ i j, (Θ j).liftKaehlerDifferential (v (P i)) = if i = j then 1 else 0 := by
    intro i j
    rw [h_loc_7251]
    split_ifs with hij
    · rw [← map_one ψ]
      congr 1
      exact Subtype.ext ((hP i j).trans (by simp [hij]))
    · rw [← map_zero ψ]
      congr 1
      exact Subtype.ext ((hP i j).trans (by simp [hij]))
  have hinj := injective_kaehler_of_spanning Θ hlo_136
  have hfin := differentials_dual_to_spanning_derivations Θ hlo_136 (fun i => v (P i)) hδ
  have hconst : ∀ a j, (LinearMap.pi fun j => (Θ j).liftKaehlerDifferential) (v a) j ∈
      Set.range (algebraMap (AlgebraicClosure F) (field_of_selected_series Φ w definable_exists_of_reindexing)) := by
    intro a j
    rw [LinearMap.pi_apply, h_loc_7251, power_series_constant_term_criterion definable_exists_of_reindexing h_loc_11205 Φ h_loc_3015 h_mem_943 ψ hψ
      ⟨_, formal_series_relation_sum_mul (hcU j) fun t => coordinate_series_relation ω.generated_cotangent_of_homogeneous_system o hx hw0 h_mem_1890 hw definable_exists_of_reindexing a t⟩
      fun i => hκ i j a]
    exact ⟨_, rfl⟩
  have commuting_matrix_polynomial_relation := linear_independence_of_coordinate_map (E := AlgebraicClosure F) _ hinj v hconst P
    (fun i j => by rw [LinearMap.pi_apply]; exact hδ i j)
  refine ⟨o, field_of_selected_series Φ w definable_exists_of_reindexing, inferInstance, inferInstance,
    fun l => ψ ⟨w (definable_exists_of_reindexing l), formal_series_relation_apply (definable_exists_of_reindexing l)⟩, hΛ, by simp [h_ne_208],
    map_selected_series_one definable_exists_of_reindexing o hwo Φ ψ, adjoin_selected_series_image definable_exists_of_reindexing Φ ψ hψ,
    aeval_relation_map_selected_series definable_exists_of_reindexing h_loc_345 Φ ψ, fun G hG => ?_,
    by rw [hfin]; exact hd, commuting_matrix_polynomial_relation.trans hfin.symm⟩
  exact selected_series_specialization hw0 definable_exists_of_reindexing z o h_ne_208 hxc Φ h_loc_3015 ψ hψ G hG

end Corollaries_1.LogCotangent_1
