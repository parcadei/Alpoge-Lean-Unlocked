module
public import P.WittGaloisParameters_M21911
public import P.BilinearFormLowerBound_M42036
public import P.PolarFamilyComparison_M02951
public import P.ResidueMapPreservesInvariants_M93060

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.NumberFieldMeasure_4
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.GaloisAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem witt_galois_distance_bound : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r : ℕ) (F : ℕ → BlowupSequenceOpenCover.PolynomialListBounds L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.filtered_submodule_condition m r F → ∀ (cF : ℕ) (K : WittGaloisParameters E m r F cF),
      dist (E.S.dist_le_of_rare_residue_error (galois_weight_series E.ℛ K.G K.C.frame_vanishing_and_independence))
          (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun i : {k : Fin K.G.n // 1 ≤ k.1} => K.C.frame_vanishing_and_independence (K.G.n - i.1.1))
            (fun i => K.G.MonotoneOrbitBounds i.1.1) fun i => K.G.X i.1.1)) ≤
        Real.sqrt (galois_weight_pairing_2 m (E.exists_multiple_of_eigenvalue_mem (F r)) (E.exists_multiple_of_eigenvalue_mem (F r))) + (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨2 * k + 2, ?_⟩
  intro E hE m r F hm1 h_loc_17113 hmn hr1 h_linIndep_34 hch cF K
  classical
  set G := K.G with h_loc_7129
  set n := G.n with h_arg_14238
  have hn : n = r := K.n_eq
  have hnpos : 0 < n := by omega
  set computable_growth_bound : ℕ → E.w.W.M.F := fun j => E.ℛ.pow_100 (K.C.frame_vanishing_and_independence (n - j)) (G.MonotoneOrbitBounds j) (G.X j) with h_le_2894
  have h_le_4924 : ∀ j, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (K.C.frame_vanishing_and_independence (n - j)) := fun j => K.inertia_action_of_finite_order _ (Nat.sub_le _ _)
  have h_loc_10274 : siegel_uniformization_1 fun o (j : Fin n) => G.X j o := by
    have h0 := G.eventually_norm_sub_fderiv_le_second_variable.comp (prime_condition_of_surjective (AddMonoidHom.fst _ _) Prod.fst_surjective)
    exact h0
  obtain ⟨hu, hI⟩ := (joint_iff_marginals_and_independence (E := fun j : Fin n => G.X j)).1 h_loc_10274
  have valuation_test_element : ∀ j : Fin n, SmallRangeSequence E.w E.sc m (G.MonotoneOrbitBounds j) := fun j => (K.adm j j.2).1
  haveI := E.w.toExt.is_dense_of_hypotheses
  obtain ⟨𝒦, hK, hlo_123, -⟩ := exists_pairing_cone_subset_polar (W := E.w.W) hI (x := fun j : Fin n => computable_growth_bound j)
    (fun j => ⟨E.ℛ.preserved_under_nonneg_shift _ (h_le_4924 j) (valuation_test_element j) (hu j), E.ℛ.fix _ (h_le_4924 j) (valuation_test_element j) (hu j)⟩)
  have h_lt_678 : ∀ j < n, computable_growth_bound j ∈ 𝒦 := fun j hj => hlo_123 ⟨j, hj⟩
  let emb : {j : Fin n // 1 ≤ j.1} ↪ ℕ := ⟨fun i => i.1.1, fun i i' h => Subtype.ext (Fin.ext h)⟩
  set s : Finset ℕ := (Finset.univ : Finset {j : Fin n // 1 ≤ j.1}).map emb with hs
  have h0s : (0 : ℕ) ∉ s := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
    have : 1 ≤ i.1.1 := i.2
    have hi' : i.1.1 = 0 := hi
    omega
  have hrange : Finset.range n = insert 0 s := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert]
    constructor
    · intro hj
      by_cases h0 : j = 0
      · exact Or.inl h0
      · refine Or.inr (Finset.mem_map.2 ⟨⟨⟨j, hj⟩, Nat.one_le_iff_ne_zero.2 h0⟩, Finset.mem_univ _, rfl⟩)
    · rintro (h0 | h)
      · omega
      · obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
        rw [← hi]
        exact i.1.2
  have hsplit : galois_weight_series E.ℛ G K.C.frame_vanishing_and_independence = computable_growth_bound 0 ⊞₂ prime_power_fiber_scaling_finset_sum s computable_growth_bound := by
    show prime_power_fiber_scaling_finset_sum (Finset.range n) computable_growth_bound = _
    rw [hrange]
    exact Ari_102.PrimeLocalAnalysis.uniformized_polar_family_bound hK h0s fun j hj => h_lt_678 j (by
      rw [← hrange] at hj
      exact Finset.mem_range.1 hj)
  have h_mem_588 : E.residue_family_element (fun i : {j : Fin n // 1 ≤ j.1} => K.C.frame_vanishing_and_independence (n - i.1.1)) (fun i => G.MonotoneOrbitBounds i.1.1)
      (fun i => G.X i.1.1) = prime_power_fiber_scaling_finset_sum s computable_growth_bound := by
    rw [hs, Ari_102.PrimeLocalAnalysis.PrimeAverages.sum_character_map hK emb (fun i _ => h_lt_678 _ i.1.2)]
    rfl
  rw [h_mem_588, hsplit]
  refine (com_125.Field.GradedCoefficientSystem.dist_residue_map_le_1 E.S.res _ _).trans ?_
  have height_bound_scaled_monomial : dist (computable_growth_bound 0 ⊞₂ prime_power_fiber_scaling_finset_sum s computable_growth_bound) (prime_power_fiber_scaling_finset_sum s computable_growth_bound) ≤ isi_100 (computable_growth_bound 0) := by
    have h := dist_translate_scaled_sum (computable_growth_bound 0) (prime_power_fiber_scaling_finset_sum s computable_growth_bound) 0 (prime_power_fiber_scaling_finset_sum s computable_growth_bound)
    rw [zero_box_add_1, dist_self, add_zero] at h
    exact h
  refine height_bound_scaled_monomial.trans ?_
  have nor_101 : 2 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have hP : K.C.frame_vanishing_and_independence (n - 0) = E.exists_multiple_of_eigenvalue_mem (F r) := by
    rw [Nat.sub_zero, K.frame_eq_eigenvalue_data n le_rfl, hn]
  have h1 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.siegel_coordinate_bound E.ℛ (by omega) nor_101 (h_le_4924 0) (h_le_4924 0) (valuation_test_element ⟨0, hnpos⟩)
    (hu ⟨0, hnpos⟩)
  rw [MetricCone.pairing_self_eq_norm_sq] at h1
  have h_loc_21736 := (abs_le.mp h1).2
  change isi_100 (computable_growth_bound 0) ≤ _
  have h2 : isi_100 (computable_growth_bound 0) ^ 2 - galois_weight_pairing_2 m (E.exists_multiple_of_eigenvalue_mem (F r)) (E.exists_multiple_of_eigenvalue_mem (F r)) ≤ E.sc.e * E.sc.T ^ 2 := by
    have h3 : isi_100 (computable_growth_bound 0) ^ 2 - galois_weight_pairing_2 m (K.C.frame_vanishing_and_independence (n - 0)) (K.C.frame_vanishing_and_independence (n - 0)) ≤ E.sc.e * E.sc.T ^ 2 := h_loc_21736
    rwa [hP] at h3
  have int_109 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have hZT : E.Z ≤ E.sc.T := by
    have h2 : E.Z ^ (2 * k + 2) ≤ E.sc.T := hE.2.1
    have h3 : E.Z ≤ E.Z ^ (2 * k + 2) := le_self_pow₀ int_109 (by omega)
    linarith
  have h_loc_18580 : 0 < E.sc.T := lt_of_lt_of_le one_pos pol_110
  have h_lt_1098 : 0 < E.Z ^ k := pow_pos (lt_of_lt_of_le one_pos int_109) k
  have h_loc_6344 : E.sc.e * E.sc.T ^ 2 ≤ ((E.Z ^ k)⁻¹) ^ 2 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
    have hme_102 : 0 < E.sc.T ^ E.nat_matrix_to_real := pow_pos h_loc_18580 _
    have h_loc_18699 : 0 < (E.Z ^ k) ^ 2 := pow_pos h_lt_1098 2
    have hle : E.sc.T ^ 2 * (E.Z ^ k) ^ 2 ≤ E.sc.T ^ E.nat_matrix_to_real := by
      have a1 : (E.Z ^ k) ^ 2 ≤ (E.sc.T ^ k) ^ 2 :=
        pow_le_pow_left₀ h_lt_1098.le (pow_le_pow_left₀ (by linarith) hZT k) 2
      have a2 : E.sc.T ^ 2 * (E.sc.T ^ k) ^ 2 = E.sc.T ^ (2 * k + 2) := by ring
      have a3 : E.sc.T ^ (2 * k + 2) ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ pol_110 hE.1
      nlinarith [pow_pos h_loc_18580 2]
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (sq_nonneg _)
      _ = E.sc.T ^ 2 / E.sc.T ^ E.nat_matrix_to_real := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ ((E.Z ^ k) ^ 2)⁻¹ := by
          rw [div_le_iff₀ hme_102, inv_mul_eq_div, le_div_iff₀ h_loc_18699]
          exact hle
      _ = ((E.Z ^ k)⁻¹) ^ 2 := (inv_pow _ _).symm
  set g := galois_weight_pairing_2 m (E.exists_multiple_of_eigenvalue_mem (F r)) (E.exists_multiple_of_eigenvalue_mem (F r))
  set ε := (E.Z ^ k)⁻¹
  have hε : 0 ≤ ε := inv_nonneg.2 h_lt_1098.le
  have hsq : isi_100 (computable_growth_bound 0) ^ 2 ≤ (Real.sqrt g + ε) ^ 2 := by
    have hg : g ≤ Real.sqrt g ^ 2 := by
      rcases le_or_gt 0 g with h | h
      · rw [Real.sq_sqrt h]
      · nlinarith [sq_nonneg (Real.sqrt g)]
    nlinarith [Real.sqrt_nonneg g, h2, h_loc_6344]
  exact (pow_le_pow_iff_left₀ (MetricCone.matrix_norm_nonneg _) (add_nonneg (Real.sqrt_nonneg g) hε) two_ne_zero).1 hsq

end ExtendedRiemannHypothesis_1.NumberFieldMeasure_4

end
