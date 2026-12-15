module
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.FiniteEncodingCriterion_M89999
public import P.ReprNatCastMul_M66825
public import P.ExistsIntegralBasisBound_M54887
public import P.GaloisFieldMeasureCondition_M09036
public import P.MemRealSliceIff_M14346
public import P.LocusMeasureMono_M17037
public import P.UniformBasisCoordinatesMod_M85330
public import P.WittGaloisDistanceBound_M67381
public import P.FilteredSubmoduleParameterBound_M02159

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.NumberFieldMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem measure_estimate_of_kobayashi_chain (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r : ℕ) (f : BlowupSequenceOpenCover.PolynomialListBounds L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r : ℝ) ≤ E.Z ^ 3 → E.ProjectiveKobayashiChain m r f →
      E.galois_weight_condition m r (E.Z ^ k)⁻¹ (E.exists_multiple_of_eigenvalue_mem f) := by
  intro k
  obtain ⟨k', c₁, h_arg_12345⟩ := BlowupSequenceOpenCover.finite_encoding_criterion (L := L) 3 k
  obtain ⟨c₂, cF, hIp⟩ := NumberFieldMeasure_4.filtered_submodule_parameter_bound hH k'
  obtain ⟨c₃, h_loc_1019⟩ := NumberFieldMeasure_4.witt_galois_distance_bound (L := L) k'
  obtain ⟨c₄, hB⟩ := NumberFieldMeasure_4.nonempty_witt_galois_parameters (L := L) cF
  refine ⟨max (max c₁ c₂) (max c₃ c₄), fun E hE m r f h1 h_loc_17113 hmn hr hch => ?_⟩
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_loc_13482 : E.AffineRelationSystem c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_ne_zero_608 : E.AffineRelationSystem c₄ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have hδ : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos (lt_of_lt_of_le one_pos map_zeta_ratio) _)
  obtain ⟨F, hF, rfl⟩ := hch
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · intro _ X H _
    have h0 : E.exists_multiple_of_eigenvalue_mem (F 0) = 0 := by
      rw [hF.1]
      funext τ j μ
      simp [BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem]
    simp only [h0, BlowupSequenceOpenCover.commute_or_bounded_common_multiple, E.ℛ.zero, dist_self]
    exact hδ.le
  · obtain ⟨K⟩ := hB E h_ne_zero_608 m r F h1 h_loc_17113 hmn hr1 hr hF
    have hn : K.G.n = r := K.n_eq
    have h_linIndep_34 : r ≤ ⌈E.Z ^ 5⌉₊ := by
      have h_le_2910 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ map_zeta_ratio (by norm_num)
      exact_mod_cast (hr.trans h_le_2910).trans (Nat.le_ceil _)
    set A : Fin 2 → characteristic_locus → mem_of_coordinate_extension E.w.D E.top := fun j ω =>
      basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) E.top (E.w.conjugate_integer_family 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.conjugate_integer_family 1 (K.H j) ω) with hA
    have h_loc_7251 : ∀ j : Fin 2, siegel_uniformization_1 fun ω => (K.Ê ω, K.H j ω) := by
      intro j
      have hU := K.eventually_norm_sub_fderiv_le_second_variable
      fin_cases j
      · exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun ω => (K.H 1 ω, fun k : {k : Fin K.G.n // 1 ≤ k.1} => K.G.X k.1 ω))
          (FiniteMeasureModels.siegel_uniformization_comp_equiv hU
            { toFun := fun x => ((x.1, x.2.1), x.2.2), invFun := fun y => (y.1.1, y.1.2, y.2),
              left_inv := fun _ => rfl, right_inv := fun _ => rfl })
      · exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun ω => (K.H 0 ω, fun k : {k : Fin K.G.n // 1 ≤ k.1} => K.G.X k.1 ω))
          (FiniteMeasureModels.siegel_uniformization_comp_equiv hU
            { toFun := fun x => ((x.1, x.2.2.1), (x.2.1, x.2.2.2)),
              invFun := fun y => (y.1.1, y.2.1, y.1.2, y.2.2),
              left_inv := fun _ => rfl, right_inv := fun _ => rfl })
    have hD : ∀ j : Fin 2, siegel_uniformization_1 (A j) ∧ ∀ ω, E.w.conjugate_integer_family 1 (A j) ω =
        E.w.conjugate_integer_family 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.conjugate_integer_family 1 (K.H j) ω :=
      fun j => NumberFieldMeasure_4.uniform_basis_coordinates_mod E h_linIndep_34 K.Ê (K.H j) (h_loc_7251 j)
    have h_le_4758 : ∀ j : Fin 2, thi_100 (fun ω => E.w.conjugate_integer_family 1 (A j) ω ≠
        E.w.conjugate_integer_family 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.conjugate_integer_family 1 (K.H j) ω) ≤ E.sc.τ / 4 := by
      intro j
      have exi_115 : (fun ω => E.w.conjugate_integer_family 1 (A j) ω ≠
          E.w.conjugate_integer_family 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.conjugate_integer_family 1 (K.H j) ω) = fun _ => False :=
        funext fun ω => by simp [(hD j).2 ω]
      have h0 : thi_100 (fun _ : characteristic_locus => False) = 0 := by simp [thi_100]
      rw [exi_115, h0]
      exact div_nonneg E.sc.tau_pos.le (by norm_num)
    have hip : ∀ j : Fin 2, galois_weight_pairing_2 m (E.exists_multiple_of_eigenvalue_mem (F r)) (E.exists_multiple_of_eigenvalue_mem (F r)) - (E.Z ^ k')⁻¹ ≤
        matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (GaloisAction.galois_weight_series E.ℛ K.G K.C.frame_vanishing_and_independence)) (E.commute_or_bounded_common_multiple (E.exists_multiple_of_eigenvalue_mem (F r)) E.top (A j)) := by
      intro j
      refine hIp E h_loc_11752 m r F h1 h_loc_17113 hmn hr1 hr hF cF le_rfl K j (A j) (hD j).1 ?_
      have e : (fun ω => E.w.conjugate_integer_family 1 (A j) ω ≠
          E.w.conjugate_integer_family 1 (prime_power_lift_condition_reindex (K.g j) fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (K.G.M 0) (K.G.exi_138 0 ω)) ω) =
          fun ω => E.w.conjugate_integer_family 1 (prime_power_lift_condition_reindex (K.g j) fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (K.G.M 0) (K.G.exi_138 0 ω)) ω ≠
            E.w.conjugate_integer_family 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.conjugate_integer_family 1 (K.H j) ω := by
        funext ω
        rw [(hD j).2 ω, ne_comm]
      rw [e]
      exact K.agree j
    have hpre : ∀ s ≤ r, E.filtered_submodule_condition m s F := fun s hs =>
      ⟨hF.1, fun i hi => hF.2.1 i (lt_of_lt_of_le hi hs), fun i hi => hF.2.2 i (le_trans hi hs)⟩
    have h_mem_1067 : ∀ s ≤ r, galois_weight_type.power_series_evaluation_condition E.g m (E.exists_multiple_of_eigenvalue_mem (F s)) := fun s hs => power_series_condition_of_eigenvalue E ⟨F, hpre s hs, rfl⟩
    have h_loc_9256 : ∀ i : {k : Fin K.G.n // 1 ≤ k.1}, E.EncodingSizeBounds m (K.C.frame_vanishing_and_independence (K.G.n - i.1.1)) (K.G.MonotoneOrbitBounds i.1.1) := by
      intro i
      refine ⟨h1, hmn, h_loc_17113, ?_, (K.adm i.1.1 i.1.2).1⟩
      rw [K.frame_eq_eigenvalue_data _ (Nat.sub_le _ _)]
      exact h_mem_1067 _ (le_trans (Nat.sub_le _ _) hn.le)
    have hcard : (Fintype.card {k : Fin K.G.n // 1 ≤ k.1} : ℝ) ≤ E.Z ^ 3 := by
      refine le_trans ?_ hr
      have hc := Fintype.card_subtype_le (fun k : Fin K.G.n => 1 ≤ k.1)
      rw [Fintype.card_fin] at hc
      exact_mod_cast hc.trans hn.le
    exact h_arg_12345 E h_loc_9427 m r (E.exists_multiple_of_eigenvalue_mem (F r)) (fun i : {k : Fin K.G.n // 1 ≤ k.1} => K.C.frame_vanishing_and_independence (K.G.n - i.1.1))
      (fun i => K.G.MonotoneOrbitBounds i.1.1) (fun i => K.G.X i.1.1) K.Ê (K.H 0) (K.H 1) (A 0) (A 1)
      (E.S.dist_le_of_rare_residue_error (GaloisAction.galois_weight_series E.ℛ K.G K.C.frame_vanishing_and_independence)) hcard h1 h_loc_17113 hmn (h_mem_1067 r le_rfl) hr h_loc_9256 K.eventually_norm_sub_fderiv_le_second_variable (hD 0).1 (hD 1).1
      (h_le_4758 0) (h_le_4758 1) (h_loc_1019 E h_loc_13482 m r F h1 h_loc_17113 hmn hr1 hr hF cF K) (hip 0) (hip 1)

end ExtendedRiemannHypothesis_1.NumberFieldMeasures

end
