module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.Core_M99929
public import P.NumField_Measure_M01237
public import P.ResidueFrobeniusPowSmul_M13864
public import P.NondivisibilityIndexBound_M49432
public import P.PolynomialListPairBound_M86260
public import P.GaloisFieldMeasureCondition_M09036
public import P.SemilinearDegreeTransfer_M66125
public import P.IntegralCoordinateCompatibility_M26011
public import P.EncodingBoundsOfSmallRange_M23469

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasure_3
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem mab_100 (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → PolynomialListBounds L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.filtered_submodule_condition m r₁ F → E.filtered_submodule_condition m r₂ F' → E.compatible_polynomial_bounds (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.RelativeDifferentialPointData m (r₁ + r₂) Q →
      E.RelativeDifferentialPointData m (r₁ + r₂) (Q * E.Υ ^ 2) → E.RelativeDifferentialPointData m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, SmallRangeSequence E.w E.sc m (q z)) → E.coordinate_extension_condition X → j₁ < E.preserves_product_and_polynomial → j₂ < E.preserves_product_and_polynomial →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∀ v : 𝓞 L, E.p.1.ι (τ • v) = 0 → E.p.1.ι (τ' • v) = 1 → NumberField.house (v : L) ≤ E.sc.T ^ 62 →
      dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q (Function.update X x (E.w.galois_translate 1 (X x) fun o => v * E.w.conjugate_integer_family 1 (X y) o))))
          (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X)) ≤ (E.Z ^ k)⁻¹ ∧
      dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q (Function.update X x (E.w.galois_translate 1 (X x) fun o => v * E.w.conjugate_integer_family 1 (X y) o))))
          (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q (Function.update X x (E.w.galois_translate 1 (X x) fun o => (1 : 𝓞 L) * E.w.conjugate_integer_family 1 (X y) o)))) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨nat_matrix_to_real, hR⟩ := polynomial_list_pair_bound hH κ
  obtain ⟨tot_100, hC⟩ := conjugate_kernel_equality (L := L)
  refine ⟨nat_matrix_to_real + tot_100 + (k + 1) + 1, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 h_loc_17113 hmn hr hF hF' h_mem_380 hxy htx h_loc_18247 hle hQ hS1
    hS2 integral_polynomial_data_1 h_loc_6467 hqz h_loc_5708 blo_104 hj₁ hj₂ hFi h_le_4490 exists_det_difference_representation v height_cons_one_le_sum hv1 h_loc_18591
  have h_loc_852 : ∀ c' : ℕ, c' ≤ nat_matrix_to_real + tot_100 + (k + 1) + 1 → E.AffineRelationSystem c' := fun _ h => hE.mono h
  have h_le_5451 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  obtain ⟨C, _, _, c₀, v₁, ul, adjoint_intertwiner_rigidity, h_loc_19773, h_loc_16043, h_le_3236, hinj, -, hneg, -, h_loc_2879⟩ :=
    hC E (h_loc_852 tot_100 (by omega)) τ τ rfl
  obtain ⟨C', _, _, h_loc_21981, v₁', h_loc_594, h_arg_10779, h_arg_136, h_arg_5167, h_mem_1807, h_inj_67, -, h_gt_3, -, h_arg_6879⟩ :=
    hC E (h_loc_852 tot_100 (by omega)) τ' τ' rfl
  have hi : i + 1 ≤ r₁ := by have h := (hle x).1; rw [htx] at h; exact h
  have hj : j + 1 ≤ r₂ := by have h := (hle x).2; rw [htx] at h; exact h
  have hbF : ∀ n, n ≤ r₁ → ∀ σ j', F n σ j' ≤ m := fun n hn σ j' => hF.2.2 n hn σ j'
  have h_mem_1465 : ∀ n, n ≤ r₂ → ∀ σ j', F' n σ j' ≤ m := fun n hn σ j' => hF'.2.2 n hn σ j'
  have h_loc_15316 : ∀ (f : PolynomialListBounds L) (z : ι), (∀ σ j', f σ j' ≤ m) → E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem f) (q z) :=
    fun f z hf => E.encoding_bounds_of_small_range f hf hm1 hmn h_loc_17113 (h_loc_5708 z)
  have h_loc_17091 : E.RelativeDifferentialPointData m 0 Q := by
    obtain ⟨h1, h2, h3⟩ := hS1
    refine ⟨h1, le_trans ?_ h2, h3⟩
    have : 0 < E.P := E.p.1.P.prop.pos
    simp only [pow_zero, one_mul]
    exact Nat.le_mul_of_pos_left _ (pow_pos this _)
  obtain ⟨D, -, -, -, -, -, h_loc_13017, -, -, -, h_arg_4905, hDF, -, -, -, h_arg_5742, -⟩ :=
    hR E (h_loc_852 nat_matrix_to_real (by omega)) m i F (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) x y Q q X τ j₁ C c₀ ul {τ • v} hcard hm1 h_loc_17113 hmn
      hxy hj₁ hFi (hbF (i + 1) hi) (by simp only [htx]) (by simp only [h_loc_18247]) hQ h_loc_6467 hqz h_loc_17091
      (fun z => h_loc_15316 _ z (hbF _ (hle z).1)) (by simp only [h_loc_18247]; exact h_loc_15316 _ x (hbF i (by omega)))
      (by simp only [htx]; exact h_loc_15316 _ y (hbF (i + 1) hi)) blo_104 (by simp) adjoint_intertwiner_rigidity h_loc_16043 h_le_3236 hinj hneg h_loc_2879
  obtain ⟨G, -, -, -, -, -, h_loc_4488, -, -, -, h_arg_2866, h_loc_23403, -, -, -, h_arg_3042, -⟩ :=
    hR E (h_loc_852 nat_matrix_to_real (by omega)) m j F' (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y Q q X τ' j₂ C' h_loc_21981 h_loc_594 {τ' • v} hcard hm1
      h_loc_17113 hmn hxy hj₂ h_le_4490 (h_mem_1465 (j + 1) hj) (by simp only [htx]) (by simp only [h_loc_18247]) hQ h_loc_6467 hqz h_loc_17091
      (fun z => h_loc_15316 _ z (h_mem_1465 _ (hle z).2)) (by simp only [h_loc_18247]; exact h_loc_15316 _ x (h_mem_1465 j (by omega)))
      (by simp only [htx]; exact h_loc_15316 _ y (h_mem_1465 (j + 1) hj)) blo_104 (by simp) h_arg_10779 h_arg_5167 h_mem_1807 h_inj_67 h_gt_3 h_arg_6879
  have exh_100 : ∀ u : 𝓞 L, NumberField.house (u : L) ≤ E.sc.T ^ 62 →
      Real.log (1 + NumberField.house (u : L)) ≤ (RationalUltrascale.depth E.sc m).T ^ 2 := by
    intro u hu
    change Real.log (1 + NumberField.house (u : L)) ≤ E.sc.T ^ 2
    have h_loc_22210 : (100 : ℝ) ≤ E.sc.T := le_trans h_le_5451 (le_trans (le_self_pow₀ (by linarith) (by omega))
      (h_loc_852 (k + 1) (by omega)).2.1)
    have h0 : 0 ≤ NumberField.house (u : L) := NumberField.house_nonneg _
    have hpos : 0 < 1 + NumberField.house (u : L) := by linarith
    have h_le_5537 : (1 : ℝ) ≤ E.sc.T ^ 62 := one_le_pow₀ pol_110
    calc Real.log (1 + NumberField.house (u : L)) ≤ Real.log (E.sc.T ^ 63) := by
          apply Real.log_le_log hpos
          have : E.sc.T ^ 63 = E.sc.T * E.sc.T ^ 62 := by ring
          rw [this]; nlinarith
      _ = 63 * Real.log E.sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 63 * E.sc.T := by have := Real.log_le_sub_one_of_pos (by linarith : 0 < E.sc.T); linarith
      _ ≤ E.sc.T ^ 2 := by nlinarith
  have hlo_101 : 4 * E.sc.T ^ (-9 : ℤ) + 4 * E.sc.T ^ (-9 : ℤ) ≤ (E.Z ^ k)⁻¹ := by
    have h_lt_1098 : E.Z ^ (k + 1) ≤ E.sc.T := (h_loc_852 (k + 1) (by omega)).2.1
    have h_loc_102 : E.sc.T ≤ E.sc.T ^ 9 := by simpa using pow_le_pow_right₀ pol_110 (show 1 ≤ 9 by norm_num)
    have hpos : 0 < E.sc.T ^ 9 := by positivity
    have integral_linear_independence : 0 < E.Z ^ k := pow_pos h_diff k
    rw [zpow_neg, zpow_ofNat, show 4 * (E.sc.T ^ 9)⁻¹ + 4 * (E.sc.T ^ 9)⁻¹ = 8 / E.sc.T ^ 9 by ring,
      div_le_iff₀ hpos, ← div_eq_inv_mul, le_div_iff₀ integral_linear_independence]
    calc 8 * E.Z ^ k ≤ E.Z * E.Z ^ k := by nlinarith
      _ = E.Z ^ (k + 1) := by ring
      _ ≤ E.sc.T := h_lt_1098
      _ ≤ E.sc.T ^ 9 := h_loc_102
  have h_loc_19411 : D.residue_measure_scale = 4 * E.sc.T ^ (-9 : ℤ) := rfl
  have h_le_351 : G.residue_measure_scale = 4 * E.sc.T ^ (-9 : ℤ) := rfl
  have h_ne_204 : ∀ v', D.integer_index_set.τ • v ≠ (D.cur.cN v' : 𝓞 L) := by
    intro v' h
    apply D.cur.placewise_bound v'
    rw [← h, hDF, h_loc_13017]
    exact Finset.mem_singleton_self _
  obtain ⟨V₁, hV₁, h_arg_9968, hx₁⟩ := h_arg_5742 v h_loc_18591
  have h1 := GaloisAction.ResidueMeasureParameters.integral_coordinate_compatibility (D := D) v h_ne_204 (exh_100 v h_loc_18591) c₀
    (by rw [h_loc_13017, h_arg_4905, adjoint_intertwiner_rigidity, _root_.smul_zero, map_zero]; exact height_cons_one_le_sum) V₁ hV₁ h_arg_9968 _ hx₁
  obtain ⟨V₂, hV₂, h_loc_16659, hx₂⟩ := h_arg_5742 (ul c₀) (h_loc_2879 c₀)
  have h2 := GaloisAction.ResidueMeasureParameters.integral_coordinate_compatibility (D := D) (ul c₀) (by rw [← h_arg_4905]; exact D.off c₀)
    (exh_100 _ (h_loc_2879 c₀)) c₀ (by rw [h_arg_4905]) V₂ hV₂ h_loc_16659 _ hx₂
  rw [adjoint_intertwiner_rigidity, (show (E.w.galois_translate 1 (X x) fun o => (0 : 𝓞 L) * E.w.conjugate_integer_family 1 (X y) o) = X x by
    funext o j; simp [translate_coordinates, basis_coordinates_mod]), Function.update_eq_self] at h2
  have h_ne_103 : ∀ v', G.integer_index_set.τ • v ≠ (G.cur.cN v' : 𝓞 L) := by
    intro v' h
    apply G.cur.placewise_bound v'
    rw [← h, h_loc_23403, h_loc_4488]
    exact Finset.mem_singleton_self _
  obtain ⟨V₃, hV₃, h_arg_13378, hx₃⟩ := h_arg_3042 v h_loc_18591
  have h3 := GaloisAction.ResidueMeasureParameters.integral_coordinate_compatibility (D := G) v h_ne_103 (exh_100 v h_loc_18591) v₁'
    (by rw [h_loc_4488, h_arg_2866, h_arg_136, MulSemiringAction.smul_one, map_one]; exact hv1) V₃ hV₃ h_arg_13378 _ hx₃
  obtain ⟨V₄, h_arg_1493, h_arg_1905, h_loc_5082⟩ := h_arg_3042 (h_loc_594 v₁') (h_arg_6879 v₁')
  have h4 := GaloisAction.ResidueMeasureParameters.integral_coordinate_compatibility (D := G) (h_loc_594 v₁') (by rw [← h_arg_2866]; exact G.off v₁')
    (exh_100 _ (h_arg_6879 v₁')) v₁' (by rw [h_arg_2866]) V₄ h_arg_1493 h_arg_1905 _ h_loc_5082
  rw [h_arg_136] at h4
  refine ⟨?_, ?_⟩
  · calc _ ≤ _ := dist_triangle _ (D.coordinate_derivation.exi_113 (D.field_range_le_of_ratios_generate c₀)) _
      _ ≤ D.residue_measure_scale + D.residue_measure_scale := add_le_add (by rw [dist_comm]; exact h1) h2
      _ ≤ (E.Z ^ k)⁻¹ := by rw [h_loc_19411]; exact hlo_101
  · calc _ ≤ _ := dist_triangle _ (G.coordinate_derivation.exi_113 (G.field_range_le_of_ratios_generate v₁')) _
      _ ≤ G.residue_measure_scale + G.residue_measure_scale := add_le_add (by rw [dist_comm]; exact h3) h4
      _ ≤ (E.Z ^ k)⁻¹ := by rw [h_le_351]; exact hlo_101

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasure_3

end
