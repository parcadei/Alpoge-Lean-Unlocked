module
public import P.AevalSpecialise_M89780
public import P.ExistsSubsetShiftOfNormLe_M87270
public import P.PointSpecializationMono_M24048
public import P.HomogeneousPresentationRootFamily_M78534
public import P.AlgebraicFamilyIntermediateFieldBound_M55957
public import P.SumSmulDerivationApply_M53975
public import P.MapRationalMulVec_M00459
public import P.ExistsFiniteLinearDecomposition_M70654
public import P.AevalOptionEqEval_M42115
public import P.AlgOfSizeMono_M59497
public import P.AutPowFactorialFixesRoot_M53379
public import P.ExistsHomogeneousSubstitution_M42211
public import P.MapAevalInt_M32677

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
open MvPolynomial w_arith.V.EffectiveForm_1

theorem valuation_bound_of_local_conditions (h_loc_17145 : theta_embedding_of_point_specialization) (h_arg_13460 : number_field_local_valuation_condition) {G G' G'' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G')
    (hJ' : theta_locus_at 1 G' G'') (hT : GrowthDualityHypotheses G) (h_loc_23519 : growth_duality_valuation_comparison G G') (h_loc_2340 : UltrafilterBoxFamily G) (h_ne_zero_522 : is_finite_valuation G)
    (submodule_integrality : has_bounded_valuations G) (h_loc_3734 : factorial_iterate_preserves_submodule G) (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k) (hS : S.homogeneous_chart_data g θ)
    (Ω : Type) [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (P : S.G.FieldValuedPoint Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1)))
    (Ψ : S.PointSubgroupData g P o ξ T) (σ : S.E ≃ₐ[S.k] S.E) (h_le_1695 : ∀ t ∈ Ψ.V, σ t = t)
    (Φ : Polynomial ℤ) (hn : 1 ≤ Φ.natDegree) (h0 : Φ.coeff 0 ≠ 0)
    (hΦs : TaylorValuationEstimates g Φ) (x : S.G.FieldValuedPoint S.E) (w : Fin (S.r + 1) → S.E) (hxw : x.BaseChangeCompatibility w)
    (hgen : projective_valuation_matrix_condition (G'' g) ξ T w) (h_diff_47 : Polynomial.aeval (S.arithmeticAction_1 σ) Φ x ∈ Ψ.H) :
    ∃ (q : S.G.FieldValuedPoint S.E) (N : ℕ), x - q ∈ Ψ.H ∧ N ≠ 0 ∧ N ∣ (G'' g).factorial ∧ (S.arithmeticAction_1 σ ^ N) q = q := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hG : Num_100 G := blo_104.1
  have hG' : Num_100 G' := hJ'.1
  have hGG' : ∀ b, G b ≤ G' b := fun b => (hG.le_jump_of_two_iterate_bounds b).trans (by simpa using blo_104.2 b)
  obtain ⟨_, ⟨h_loc_15361, hμ, -, h_loc_21209, -, h_le_6218, -, -⟩, -⟩ := id hS
  set n := Φ.natDegree with h_arg_13580
  have hng : n ≤ g := hΦs.1
  have hpg : Ψ.p ≤ g := Ψ.constants.2.1
  let SiegelGeometryCoreHypotheses : Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) → S.E := fun j =>
    j.elim (algebraMap S.k S.E θ) (Sum.elim (fun bounded_aeval_int => Ψ.lam bounded_aeval_int.1 bounded_aeval_int.2) fun rel_index_eq_map_mul_ker => (σ ^ (rel_index_eq_map_mul_ker.1 : ℕ)) (w rel_index_eq_map_mul_ker.2))
  have h_le_1564 : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) =
      Ψ.p * S.ω.g + (n + 1) * (S.r + 1) + 1 := by simp
  obtain ⟨m, Ω₁, _, _, _, W, T', hgm, h_measurable_43, hspec, hbasis, hsize, h_loc_3318⟩ :=
    h_loc_23519 (2 * Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) + g) _ S.E SiegelGeometryCoreHypotheses (by omega)
  let _ : Algebra S.k Ω₁ := ((algebraMap S.E Ω₁).comp (algebraMap S.k S.E)).toAlgebra
  have : IsScalarTower S.k S.E Ω₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero Ω₁ := charZero_of_injective_algebraMap (algebraMap S.E Ω₁).injective
  have commute_adjoin_of_commute_pow : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) ≤ m := by omega
  have h_le_2360 : g ≤ m := by omega
  have hrm : S.r + 1 ≤ m := by omega
  have h_loc_5998 : Fintype.card T' ≤ m := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ T').trans commute_adjoin_of_commute_pow
  have h_le_7103 : 2 * Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) + g ≤ G'^[6] g := by
    rw [h_le_1564]
    have h1 : Ψ.p * S.ω.g ≤ G'^[1] g := hG'.mat_101 (i := 0) hpg h_le_6218
    have h2 : (n + 1) * (S.r + 1) ≤ G'^[2] g :=
      hG'.mat_101 (i := 1) (by have := hG'.add_le_iterate_succ_of_le_iterate_2 1 g; omega) (by have := hG'.add_le_iterate_succ_of_le_iterate_2 1 g; omega)
    have h3 : Ψ.p * S.ω.g + (n + 1) * (S.r + 1) ≤ G'^[3] g := hG'.lev_100 (hG'.up h1 (by norm_num)) h2
    have h4 : Ψ.p * S.ω.g + (n + 1) * (S.r + 1) + 1 ≤ G'^[4] g :=
      hG'.lev_100 h3 (by have := hG'.add_le_iterate_succ_of_le_iterate_2 3 g; omega)
    have h5 : 2 * (Ψ.p * S.ω.g + (n + 1) * (S.r + 1) + 1) ≤ G'^[5] g :=
      hG'.mat_101 (by have := hG'.add_le_iterate_succ_of_le_iterate_2 4 g; omega) h4
    exact hG'.lev_100 h5 (hG'.le_iterate_of_growth 5 g)
  have h_le_1496 : m ≤ G'^[7] g := by
    have h1 := hG.le_iterate_of_growth 50 m
    have h2 : G' (2 * Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) + g) ≤
        G'^[7] g := by
      have := hG'.1 h_le_7103
      rwa [← Function.iterate_succ_apply' G' 6 g] at this
    omega
  have h_loc_11490 : ∀ k b, G^[k] b ≤ G'^[k] b := by
    intro k
    induction k with
    | zero => intro b; exact le_rfl
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hGG' _).trans (hG'.1 (ih b))
  have hbound : ∀ k, k ≤ 80 → G^[k] m ≤ G'' g := by
    intro k hk
    have h1 : G^[k] m ≤ G'^[k + 7] g := by
      rw [Function.iterate_add_apply]; exact (h_loc_11490 k m).trans (hG'.iterate_le_size_add_mul le_rfl h_le_1496)
    have h2 : G'^[k + 7] g ≤ w_arith.V.EffectiveForm_1.jump_1 G' g :=
      hG'.iterate_le_jump_2 (by have := hG'.add_le_iterate_succ_of_le_iterate_2 99 g; have := hG'.le_iterate_of_growth 99 g; omega)
    exact h1.trans (h2.trans (by simpa using hJ'.2 g))
  have hrel : ∀ h : MvPolynomial _ ℤ, Bounded_1 (G^[50] m) h → aeval SiegelGeometryCoreHypotheses h = 0 → aeval W h = 0 :=
    fun h hb h0 => by_contra fun eva_108 => h_loc_3318 h hb eva_108 h0
  have h_loc_6808 : AlgebraicIndependent S.E fun t : T' => W t := hbasis.1
  have h_loc_16367 : AlgebraicIndependent ℚ fun t : T' => W t := (S.algebraic_independent_iff_rat _).1 h_loc_6808
  have h_le_6590 : g ≤ G^[50] m := h_le_2360.trans (hG.le_iterate_of_growth 50 m)
  have h_loc_7050 : W none = algebraMap S.k Ω₁ θ := by
    rw [specialization_of_bounded_relations W SiegelGeometryCoreHypotheses hspec hrel none (by
      obtain ⟨μ, hμ0, h_loc_15469, h_loc_16723⟩ := hμ
      refine ⟨μ, hμ0, h_loc_15469.mono h_le_6590, ?_⟩
      change aeval (algebraMap S.k S.E ∘ fun _ : Unit => θ) μ = 0
      rw [aeval_algebraMap_apply, h_loc_16723, map_zero])]
    exact (IsScalarTower.algebraMap_apply S.k S.E Ω₁ θ).symm
  have h_loc_20531 : ∀ b a, W (some (Sum.inl (b, a))) = algebraMap S.E Ω₁ (Ψ.lam b a) := fun b a =>
    specialization_of_bounded_relations W SiegelGeometryCoreHypotheses hspec hrel _
      ((Ψ.constants.1.2 _ (Ψ.constants.2.2 b a)).mono h_le_6590)
  let slice_intersection_dimension_bound : Fin (n + 1) → Fin (S.r + 1) → Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) :=
    fun i l => some (Sum.inr (i, l))
  have hwo : S.ω.projective_chart_condition_1 o w := chart_condition_of_specialization S Ψ.sized.1 hgen.1
  have h_loc_23015 : ∀ i, S.ω.projective_chart_condition_1 o fun l => SiegelGeometryCoreHypotheses (slice_intersection_dimension_bound i l) := fun i => projective_chart_map S (σ ^ (i : ℕ)) hwo
  have h_loc_22970 : ∀ i, S.ω.projective_chart_condition_1 o fun l => W (slice_intersection_dimension_bound i l) := fun i =>
    transfer_bounded_polynomial_relations S hS W SiegelGeometryCoreHypotheses (by have := hG.add_le_iterate_succ_of_le_iterate_2 50 m; omega) hrel none h_loc_7050 rfl (slice_intersection_dimension_bound i) (h_loc_23015 i)
  have h_exists_26 : ∀ i, ∃ Z : S.G.FieldValuedPoint Ω₁, Z.BaseChangeCompatibility fun l => W (slice_intersection_dimension_bound i l) := fun i =>
    HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero S.homogeneous (h_loc_22970 i).2.2 ⟨o, (h_loc_22970 i).1, by rw [(h_loc_22970 i).2.1]; exact one_ne_zero⟩
  choose WittCoordinateLift h_loc_11712 using h_exists_26
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ i : Fin (n + 1), ((S.arithmeticAction_1 σ ^ (i : ℕ)) x).BaseChangeCompatibility fun l => SiegelGeometryCoreHypotheses (slice_intersection_dimension_bound i l) := fun i => by
    rw [tensor_action_pow]; exact base_change_arithmetic_action S _ hxw
  have h_loc_12861 : ∑ i : Fin (n + 1), Φ.coeff i • (S.arithmeticAction_1 σ ^ (i : ℕ)) x ∈ Ψ.H := by
    have e : Polynomial.aeval (S.arithmeticAction_1 σ) Φ x = ∑ i : Fin (n + 1), Φ.coeff i • (S.arithmeticAction_1 σ ^ (i : ℕ)) x := by
      rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, Fin.sum_univ_eq_sum_range
        (fun i => Φ.coeff i • (S.arithmeticAction_1 σ ^ i) x)]
      simp only [LinearMap.smul_apply]
      rfl
    exact e ▸ h_diff_47
  have h_loc_10957 : ∀ (D : Derivation S.E Ω₁ Ω₁) (b : Fin Ψ.p),
      ∑ i : Fin (n + 1), (Φ.coeff i : Ω₁) * ∑ a, Ψ.lam b a • S.point_derivation_coordinate D (WittCoordinateLift i) a = 0 :=
    fun D b => specialization_of_valuation_bounds h_loc_17145 hG h_ne_zero_522 submodule_integrality S g θ hS Ψ W T' SiegelGeometryCoreHypotheses m h_loc_6808 hsize hspec h_loc_3318 commute_adjoin_of_commute_pow h_le_2360
      (by omega) WittCoordinateLift (fun i => (S.arithmeticAction_1 σ ^ (i : ℕ)) x) slice_intersection_dimension_bound h_loc_11712 exists_ad_nilpotent_eigenvector_of_row_pairings (fun i => Φ.coeff i)
      (fun i => (hΦs.2 i).trans h_le_2360) h_loc_12861 D b
  let a : Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1)) →
      Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) :=
    Option.map (Sum.map id fun rel_index_eq_map_mul_ker => (rel_index_eq_map_mul_ker.1.castSucc, rel_index_eq_map_mul_ker.2))
  let b : Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1)) →
      Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) :=
    Option.map (Sum.map id fun rel_index_eq_map_mul_ker => (rel_index_eq_map_mul_ker.1.succ, rel_index_eq_map_mul_ker.2))
  have hab : ∀ j, SiegelGeometryCoreHypotheses (b j) = σ.toRingEquiv (SiegelGeometryCoreHypotheses (a j)) := by
    rintro (_ | (bounded_aeval_int | rel_index_eq_map_mul_ker))
    · exact (σ.commutes θ).symm
    · exact (h_le_1695 _ (Ψ.constants.2.2 _ _)).symm
    · change (σ ^ ((rel_index_eq_map_mul_ker.1.succ : Fin (n + 1)) : ℕ)) (w rel_index_eq_map_mul_ker.2) = σ ((σ ^ ((rel_index_eq_map_mul_ker.1.castSucc : Fin (n + 1)) : ℕ)) (w rel_index_eq_map_mul_ker.2))
      rw [Fin.val_succ, Fin.val_castSucc, pow_succ', AlgEquiv.mul_apply]
  have h_le_3811 : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1))) ≤ m := by
    have : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1))) =
        Ψ.p * S.ω.g + n * (S.r + 1) + 1 := by simp
    rw [this]; rw [h_le_1564] at commute_adjoin_of_commute_pow; nlinarith
  obtain ⟨s₀, hs₀⟩ := exists_subset_shift_of_norm_le hG h_loc_2340 W T' h_loc_16367 m hsize h_loc_5998 h_le_3811 SiegelGeometryCoreHypotheses hspec hrel σ.toRingEquiv a b hab
  have h_loc_5820 : s₀ (algebraMap S.k Ω₁ θ) = algebraMap S.k Ω₁ θ := by rw [← h_loc_7050]; exact hs₀ none
  have h_loc_23785 : ∀ c : S.k, s₀ (algebraMap S.k Ω₁ c) = algebraMap S.k Ω₁ c := by
    intro c
    have hc : c ∈ IntermediateField.adjoin ℚ {θ} := h_loc_15361 ▸ IntermediateField.mem_top
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact h_loc_5820
    | algebraMap x => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  let s : Ω₁ ≃ₐ[S.k] Ω₁ := AlgEquiv.ofRingEquiv (f := s₀) h_loc_23785
  obtain ⟨τ, hτ⟩ := exists_descended_action (E := S.E) s₀
  have h_loc_17322 : ∀ b a, τ (Ψ.lam b a) = Ψ.lam b a := fun b' a' => (algebraMap S.E Ω₁).injective (by
    rw [← hτ, ← h_loc_20531]; exact hs₀ (some (Sum.inl (b', a'))))
  have hshift : ∀ i : Fin n, S.G.map S.homogeneous (s : Ω₁ →ₐ[S.k] Ω₁) (WittCoordinateLift i.castSucc) = WittCoordinateLift i.succ := fun i =>
    HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext (S.G.base_change_compatibility_map S.homogeneous _ (h_loc_11712 i.castSucc)) (by
      convert h_loc_11712 i.succ using 1
      funext l
      exact hs₀ (some (Sum.inr (i, l))))
  have hV := homogeneous_presentation_root_family S Ψ.lam Φ hn WittCoordinateLift s τ hτ h_loc_17322 hshift h_loc_10957
  obtain ⟨h_loc_230, Q₀, h_monic_37, h_arg_6743, h_loc_21458, h_loc_5765, hframe, h_linIndep_14, h_arg_4155⟩ := field_point_growth_bound_1 hG hT h_ne_zero_522 S g Ψ W T' SiegelGeometryCoreHypotheses m
    h_loc_6808 hsize hspec h_loc_3318 commute_adjoin_of_commute_pow h_le_2360 hrm (slice_intersection_dimension_bound 0) (WittCoordinateLift 0) (h_loc_11712 0) (h_loc_22970 0) x w hxw (fun l => by simp [SiegelGeometryCoreHypotheses, slice_intersection_dimension_bound])
    (hbound 1 (by norm_num)) hgen
  obtain ⟨q, e, h_loc_7525, h_mem_1664, h_loc_19121, hlo_136, hquot⟩ := homogeneous_presentation_growth_bound hG hT S hS (W ∘ a) (fun t : T' => W t) h_loc_16367 m
    h_le_2360 (by
      have h1 : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1))) ≤
          Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) := by
        rw [h_le_1564]; simp
      have h2 : Fintype.card T' ≤ Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) := by
        rw [Fintype.card_coe]; exact Finset.card_le_univ T'
      omega) (fun j => hsize (a j)) none h_loc_7050 Ψ.lam (fun b' a' => some (Sum.inl (b', a'))) (fun b' a' => h_loc_20531 b' a')
    o (fun i : Fin n => WittCoordinateLift i.castSucc) (fun i l => some (Sum.inr (i, l))) (fun i => h_loc_11712 i.castSucc)
    (fun i => h_loc_22970 i.castSucc)
  have h_loc_18405 : (⟨0, hn⟩ : Fin n).castSucc = 0 := Fin.ext rfl
  have h_loc_8844 : ∀ l, IsAlgebraic (gen fun inu_100 : Fin q × (Fin n × Fin Ψ.p) => e inu_100.1 inu_100.2) (h_loc_230 l) := fun l =>
    local_valuation_lift_family h_arg_13460 S hn Ψ.lam (fun i : Fin n => WittCoordinateLift i.castSucc) (by simpa [h_loc_18405] using hframe) e h_loc_7525 h_mem_1664
      hlo_136 (h_loc_230 l) fun D hD => h_loc_5765 D (by simpa [h_loc_18405] using hD) l
  obtain ⟨rational_box_approximation_of_common_zeros, M, hxq, first_period_eq, h_loc_14898, hMq⟩ := tower_family_bound hG hT h_loc_3734 S W T' SiegelGeometryCoreHypotheses m h_loc_16367 hsize hspec h_loc_3318 commute_adjoin_of_commute_pow
    hrm σ s₀ a b hab hs₀ (finite_place_condition_3.exists_conjugate_companion_of_trace_zero Φ Ψ.p) (finite_place_condition_3.is_unit_of_constant_coeff_ne_zero Ψ.p h0) _ hV e
    h_loc_7525 h_mem_1664 h_loc_19121 hlo_136 hquot (slice_intersection_dimension_bound 0) (WittCoordinateLift 0) (h_loc_11712 0) h_loc_230 Q₀ h_monic_37 h_arg_6743 Ψ.H h_loc_21458 T h_linIndep_14 h_le_2360 h_arg_4155 h_loc_8844 x
    (by simpa [SiegelGeometryCoreHypotheses, slice_intersection_dimension_bound] using hxw)
  refine ⟨rational_box_approximation_of_common_zeros, M, hxq, first_period_eq, h_loc_14898.trans ?_, hMq⟩
  have h_loc_4948 : Fintype.card (Fin n × Fin Ψ.p) ≤ G^[1] m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hG.mat_101 (i := 0) (hng.trans h_le_2360) (hpg.trans h_le_2360)
  have h1 : G (Fintype.card (Fin n × Fin Ψ.p)) ≤ G^[30] m := hG.up (hG.apply_le_iterate_succ h_loc_4948) (by norm_num)
  have h2 : G (Fintype.card (Fin n × Fin Ψ.p)) + G^[30] m ≤ G'' g :=
    (hG.lev_100 h1 le_rfl).trans (hbound 31 (by norm_num))
  exact (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial h2)

end Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
