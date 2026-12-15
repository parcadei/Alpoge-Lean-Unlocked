module
public import P.RationalEvalOfProjectiveValuation_M45519
public import P.OneMatrixAction_M60378

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem point_specialization_mono {S : SmoothHomogeneousPresentation} {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    {A B : Set (S.G.FieldValuedPoint S.E)} (hAB : A ⊆ B) {δ : S.G.FieldValuedPoint K} (h : S.point_specialization_condition A δ) :
    S.point_specialization_condition B δ :=
  fun q e hq h0 => h q e hq fun p hp => h0 p (hAB hp)

theorem specialization_of_valuation_bounds (h_loc_17145 : theta_embedding_of_point_specialization) {G : ℕ → ℕ} (hG : Num_100 G) (h_ne_zero_522 : is_finite_valuation G)
    (submodule_integrality : has_bounded_valuations G) (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k) (hS : S.homogeneous_chart_data g θ) {Ω : Type} [Field Ω]
    [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.FieldValuedPoint Ω}
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))} (Ψ : S.PointSubgroupData g P o ξ T)
    {Ω₁ : Type} [Field Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁] [IsScalarTower S.k S.E Ω₁]
    {ι : Type} [Fintype ι] (W : ι → Ω₁) (T' : Finset ι) (SiegelGeometryCoreHypotheses : ι → S.E) (m : ℕ)
    (hind : AlgebraicIndependent S.E fun t : T' => W t) (hsize : ∀ i, Alg_102 m (fun t : T' => W t) (W i))
    (hspec : is_specialization_over S.E W SiegelGeometryCoreHypotheses)
    (h_loc_3318 : ∀ h : MvPolynomial ι ℤ, Bounded_1 (G^[50] m) h → aeval W h ≠ 0 → aeval SiegelGeometryCoreHypotheses h ≠ 0)
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) {N : ℕ} (hN : N ≤ m) (WittCoordinateLift : Fin (N + 1) → S.G.FieldValuedPoint Ω₁)
    (pt : Fin (N + 1) → S.G.FieldValuedPoint S.E) (slice_intersection_dimension_bound : Fin (N + 1) → Fin (S.r + 1) → ι)
    (h_loc_11712 : ∀ i, (WittCoordinateLift i).BaseChangeCompatibility fun l => W (slice_intersection_dimension_bound i l)) (exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ i, (pt i).BaseChangeCompatibility fun l => SiegelGeometryCoreHypotheses (slice_intersection_dimension_bound i l))
    (c : Fin (N + 1) → ℤ) (hc : ∀ i, (c i).natAbs ≤ m) (h_loc_9134 : ∑ i, c i • pt i ∈ Ψ.H)
    (D : Derivation S.E Ω₁ Ω₁) (b : Fin Ψ.p) :
    ∑ i, (c i : Ω₁) * ∑ a, Ψ.lam b a • S.point_derivation_coordinate D (WittCoordinateLift i) a = 0 := by
  classical
  obtain ⟨φ, hφ⟩ := intermediate_field_condition_108.exists_range_hom (E := S.E) W SiegelGeometryCoreHypotheses hspec
  obtain ⟨J, blo_104, -⟩ := S.exists_joint_measure_of_steps (K := Ω₁) (L := S.E)
    (aeval W : MvPolynomial ι S.E →ₐ[S.E] Ω₁).range.val Subtype.val_injective φ
  have h_mem_332 : ∀ q : MvPolynomial ι S.E, φ ((aeval W : MvPolynomial ι S.E →ₐ[S.E] Ω₁).rangeRestrict q) = aeval SiegelGeometryCoreHypotheses q := by
    intro q
    have h : φ.comp (aeval W : MvPolynomial ι S.E →ₐ[S.E] Ω₁).rangeRestrict = aeval SiegelGeometryCoreHypotheses := by
      refine MvPolynomial.algHom_ext fun l => ?_
      rw [AlgHom.comp_apply, aeval_X, ← hφ l]
      congr 1
      exact Subtype.ext (by simp)
    exact AlgHom.congr_fun h q
  have hmem : ∀ i, (WittCoordinateLift i, pt i) ∈ J := by
    intro i
    refine (blo_104 _ _).2 ⟨fun l => ⟨W (slice_intersection_dimension_bound i l), X (slice_intersection_dimension_bound i l), aeval_X W _⟩, h_loc_11712 i, ?_⟩
    convert exists_ad_nilpotent_eigenvector_of_row_pairings i using 2 with l
    exact hφ _
  set δ := ∑ i, c i • WittCoordinateLift i with hδ
  set y := ∑ i, c i • pt i with hy
  have h_loc_12127 : (δ, y) ∈ J := by
    have e : (δ, y) = ∑ i, c i • (WittCoordinateLift i, pt i) := Prod.ext (by simp [δ, Prod.fst_sum]) (by simp [y, Prod.snd_sum])
    rw [e]
    exact J.sum_mem fun i _ => J.zsmul_mem (hmem i) _
  obtain ⟨z, h_loc_19274, hzy⟩ := (blo_104 δ y).1 h_loc_12127
  choose q hq using fun l => (AlgHom.mem_range _).1 (z l).2
  have h_lt_850 : δ.BaseChangeCompatibility fun l => aeval W (q l) := by
    convert h_loc_19274 using 2 with l
    exact hq l
  have h_loc_20036 : y.BaseChangeCompatibility fun l => aeval SiegelGeometryCoreHypotheses (q l) := by
    convert hzy using 2 with l
    rw [← h_mem_332]
    congr 1
    exact Subtype.ext (by simp [hq])
  have par_101 : m ≤ 2 * m := by omega
  have hme_102 : Fintype.card T' + N ≤ 2 * m := by
    have : Fintype.card T' ≤ Fintype.card ι := by rw [Fintype.card_coe]; exact Finset.card_le_univ T'
    omega
  obtain ⟨-, b₁, -, h_le_140, hb₁⟩ := submodule_integrality S (2 * m) θ (hS.mono (by omega)) Ω₁ T' (fun t : T' => W t) N WittCoordinateLift
    (fun i l => W (slice_intersection_dimension_bound i l)) c hme_102 hind fun i =>
      ⟨h_loc_11712 i, (hc i).trans par_101, fun l => (hsize (slice_intersection_dimension_bound i l)).mono par_101⟩
  have h_loc_6888 : 2 * m ≤ G^[1] m := hG.lev_100 (i := 0) (le_refl m) (le_refl m) |>.trans_eq' (by ring)
  have hg₁ : G (2 * m) ≤ G^[2] m := hG.apply_le_iterate_succ h_loc_6888
  have hgg : G (G (2 * m)) ≤ G^[50] m := hG.up (hG.apply_le_iterate_succ hg₁) (by norm_num)
  have exists_homogeneous_specialization : 2 * m ≤ G (2 * m) := (hG.weight_lt_of_boundary_bound _).le
  obtain ⟨o', b', T'', log_height_le_of_size_bound⟩ := Ψ.alg_of_size_sub
  have hr : S.r + 1 ≤ G (2 * m) := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1.trans (by omega)
  have hgen : projective_valuation_matrix_condition (G (G (2 * m))) W T' SiegelGeometryCoreHypotheses :=
    projective_condition_of_nonvanishing hspec hind fun h hb h0 =>
      h_loc_3318 h ⟨hb.1.trans hgg, hb.2.trans (Nat.pow_le_pow_right two_pos hgg)⟩ h0
  have h_mem_995 : y ∈ S.binary_witt_polynomials (P - Ψ.Q) := by
    rw [Ψ.polynomial_component_1]
    exact h_loc_9134
  have h_loc_5419 : (P - Ψ.Q).Specialises_1 S.E δ :=
    h_ne_zero_522 S (G (2 * m)) Ω Ω₁ (P - Ψ.Q) o' b' T'' hr (log_height_le_of_size_bound.mono (by omega)) ι W T' SiegelGeometryCoreHypotheses (hcard.trans (by omega)) hind
      hgen δ y q b₁ h_lt_850 h_loc_20036 h_le_140 hb₁ h_mem_995
  have nonvanishing_on_closed_ball_of_frequently : S.point_specialization_condition (S.point_subgroup P : Set (S.G.FieldValuedPoint S.E)) δ := by
    have h := (S.point_condition_iff_specialises _ _).2 h_loc_5419
    rw [Ψ.polynomial_component_1] at h
    exact point_specialization_mono (fun x hx => Ψ.le hx) h
  obtain ⟨K₀, P₀, h_arg_12296, hP₀⟩ := S.exists_field_of_definition P
  have hloc : S.binary_witt_polynomials P = S.binary_witt_polynomials P₀ := by rw [← hP₀, S.witt_polynomials_map_invariant]
  have hstab : S.point_subgroup P = S.point_subgroup P₀ := by
    unfold SmoothHomogeneousPresentation.point_subgroup
    rw [hloc]
  have dependent_of_height_axioms : S.ThetaRelationEmbedding P₀ δ := h_loc_17145 S K₀ Ω₁ P₀ δ h_arg_12296 (hstab ▸ nonvanishing_on_closed_ball_of_frequently)
  have hsum := dependent_of_height_axioms (Ψ.lam b) (fun v wed_100 => by
    have h1 := (S.homogeneous_eval_iff_derivation K₀.val P₀ v).2 wed_100
    rw [hP₀] at h1
    exact (Ψ.frame v).2 h1 b) D
  have wed_100 : ∀ a, S.point_derivation_coordinate D δ a = ∑ i, (c i : Ω₁) * S.point_derivation_coordinate D (WittCoordinateLift i) a := by
    intro a
    simp only [δ, SmoothHomogeneousPresentation.point_derivation_coordinate, map_sum, map_zsmul, zsmul_eq_mul]
  rw [← hsum]
  simp only [wed_100, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [Algebra.smul_def]
  ring

end Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
