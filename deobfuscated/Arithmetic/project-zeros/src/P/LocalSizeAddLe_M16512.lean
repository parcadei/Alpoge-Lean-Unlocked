module
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.BoundedProductAdd_M23111
public import P.UniformizedPolarFamilyBound_M00967
public import P.PolarFamilyComparison_M02951
public import P.ResidueAlgebraMapMul_M37888
public import P.DifferentBoundLeScale_M81243

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArithmeticCover

def split_two_coordinates_equiv {ν : Type} [DecidableEq ν] (C : ν → Type) (Γ : Type) (i₀ : ν) :
    Γ × (∀ i, C i) ≃ C i₀ × (Γ × ∀ j : {i // i ≠ i₀}, C j.1) where
  toFun p := (p.2 i₀, p.1, fun j => p.2 j.1)
  invFun r := (r.2.1, fun i => if h : i = i₀ then cast (congrArg C h.symm) r.1 else r.2.2 ⟨i, h⟩)
  left_inv p := by
    obtain ⟨g, f⟩ := p
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases h : i = i₀
    · subst h; simp
    · simp [h]
  right_inv r := by
    obtain ⟨x, g, f⟩ := r
    refine Prod.ext (by simp) (Prod.ext rfl (funext fun j => ?_))
    simp [j.2]

theorem local_size_add_le {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (x y : X) :
    isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  have h1 := MetricCone.norm_add_sq_1 x y
  have h2 := MetricCone.abs_bilinear_form_le_1 x y
  have h3 := MetricCone.matrix_norm_nonneg x
  have h4 := MetricCone.matrix_norm_nonneg y
  have h5 := MetricCone.matrix_norm_nonneg (x ⊞₂ y)
  have abv_100 : isi_100 (x ⊞₂ y) ^ 2 ≤ (isi_100 x + isi_100 y) ^ 2 := by nlinarith [le_abs_self (matrix_family_bilinear_form x y)]
  exact (pow_le_pow_iff_left₀ h5 (by positivity) two_ne_zero).1 abv_100

theorem bounded_product_ring_mono {h : Ext L} {ρ ρ' o o' : ℝ} {z : h.W.M.F} (hz : BoundedProductRing h ρ o z) (hρ : ρ ≤ ρ') (ho : o ≤ o') :
    BoundedProductRing h ρ' o' z := by
  obtain ⟨z', hz', hd⟩ := hz
  exact ⟨z', hz'.mono hρ, hd.trans ho⟩

end ArithmeticCover

open ArithmeticCover

theorem exists_affine_relation_threshold : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (b : ν → galois_weight_type L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (sequence_index_bound : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) {Γ : Type} [Fintype Γ] (T' : characteristic_locus → Γ) (v : E.S.R.F),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.EncodingSizeBounds m (b i) (q i)) →
      siegel_uniformization_1 (fun ω => (T' ω, fun i => sequence_index_bound i ω)) → bou_100 T' v →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q sequence_index_bound)) v ≤ isi_100 v * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cS, hS⟩ := encoding_size_estimate (L := L) (κ + 3) (k + κ)
  obtain ⟨nat_matrix_to_real, hR⟩ := power_basis_bounded_product (L := L)
  obtain ⟨eq_zero_of_forall_lie_eq_zero, hT⟩ := joint_coordinate_measure (L := L) κ
  obtain ⟨cN, hN⟩ := WittRootBounds.different_bound_le_scale (L := L)
  refine ⟨cS + nat_matrix_to_real + eq_zero_of_forall_lie_eq_zero + cN + κ + 2, ?_⟩
  intro E hE ν _ _ m b q _ sequence_index_bound Γ _ T' v hν hb hU wed_100
  have ok : ∀ c' : ℕ, c' ≤ cS + nat_matrix_to_real + eq_zero_of_forall_lie_eq_zero + cN + κ + 2 → E.AffineRelationSystem c' := fun c' h => BlowupSequenceOpenCover.AffineRelationSystem.mono h hE
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos map_zeta_ratio
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos pol_110
  have hZT : E.Z ^ κ ≤ E.sc.T :=
    le_trans (pow_le_pow_right₀ map_zeta_ratio (by omega : κ ≤ cS + nat_matrix_to_real + eq_zero_of_forall_lie_eq_zero + cN + κ + 2)) hE.2.1
  have h_loc_6837 : E.S.dist_le_of_rare_residue_error (0 : E.w.W.M.F) = 0 := by
    have h : E.S.dist_le_of_rare_residue_error ((0 : ℝ≥0) • (0 : E.w.W.M.F)) = (0 : ℝ≥0) • E.S.dist_le_of_rare_residue_error 0 :=
      ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.residue_algebra_map_mul E.S _ _
    rw [MetricCone.nnreal_zero_smul, MetricCone.nnreal_zero_smul] at h
    exact h
  have key : ∀ n : ℕ, ∀ (μ : Type) [Fintype μ] [DecidableEq μ], Fintype.card μ = n →
      ∀ (b : μ → galois_weight_type L) (q : μ → ℕ) [∀ i, NeZero (q i)] (sequence_index_bound : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)),
      (Fintype.card μ : ℝ) ≤ E.Z ^ κ → (∀ i, E.EncodingSizeBounds m (b i) (q i)) →
      siegel_uniformization_1 (fun ω => (T' ω, fun i => sequence_index_bound i ω)) →
      isi_100 (E.residue_family_element b q sequence_index_bound) ≤ Fintype.card μ * E.Z ^ 2 ∧
      (0 < Fintype.card μ → BoundedProductRing E.w.toExt (Fintype.card μ * Real.sqrt E.sc.T)
        (Fintype.card μ * (E.sc.T ^ 3)⁻¹) (E.residue_family_element b q sequence_index_bound)) ∧
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q sequence_index_bound)) v ≤ Fintype.card μ * (isi_100 v * (E.Z ^ (k + κ))⁻¹) := by
    intro n
    induction n with
    | zero =>
      intro μ _ _ hμ b q _ sequence_index_bound _ _ _
      have h_loc_1940 : E.residue_family_element b q sequence_index_bound = 0 := by
        have h := Finset.univ_eq_empty_iff.2 (Fintype.card_eq_zero_iff.1 hμ)
        simp [BlowupSequenceOpenCover.residue_family_element, prime_power_fiber_scaling_finset_sum, h]
      refine ⟨?_, fun h => by omega, ?_⟩
      · rw [h_loc_1940, hμ]; simp
      · rw [h_loc_1940, h_loc_6837, hμ]; simp
    | succ n ih =>
      intro μ _ _ hμ b q _ sequence_index_bound hcard hb hU
      obtain ⟨i₀⟩ : Nonempty μ := Fintype.card_pos_iff.1 (by omega)
      have h_loc_11165 : Fintype.card {i : μ // i ≠ i₀} = n := by
        have h := Fintype.card_congr (Equiv.optionSubtypeNe i₀)
        rw [Fintype.card_option] at h
        omega
      have h_loc_14222 : (Fintype.card {i : μ // i ≠ i₀} : ℝ) ≤ E.Z ^ κ := by
        refine le_trans ?_ hcard
        rw [h_loc_11165, hμ]
        push_cast
        linarith
      have h_loc_3113 : ∀ i, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (b i) := fun i =>
        ⟨(hb i).1, (hb i).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (hb i).2.2.2.1⟩
      have szp_100 : siegel_uniformization_1 (fun ω i => sequence_index_bound i ω) := FiniteMeasureModels.uniformization_right (E := T') hU
      have h_loc_24473 : ∀ i, siegel_uniformization_1 (sequence_index_bound i) := fun i => (joint_iff_marginals_and_independence.1 szp_100).1 i
      have hy : ∀ i, mem_polar_cone_1 (E.ℛ.pow_100 (b i) (q i) (sequence_index_bound i)) := fun i =>
        E.ℛ.preserved_under_nonneg_shift (sequence_index_bound i) (h_loc_3113 i) (hb i).2.2.2.2 (h_loc_24473 i)
      have hf : ∀ i, bou_100 (sequence_index_bound i) (E.ℛ.pow_100 (b i) (q i) (sequence_index_bound i)) := fun i =>
        E.ℛ.fix (sequence_index_bound i) (h_loc_3113 i) (hb i).2.2.2.2 (h_loc_24473 i)
      let e : Option {i : μ // i ≠ i₀} ≃ μ := Equiv.optionSubtypeNe i₀
      have hA : siegel_uniformization_1 (fun o (j : Option {i : μ // i ≠ i₀}) => sequence_index_bound (e j) o) :=
        FiniteMeasureModels.siegel_uniformization_comp_equiv szp_100 (Equiv.piCongrLeft' (fun i => mem_of_coordinate_extension E.w.D (q i)) e.symm)
      have hC : siegel_uniformization_1 (fun ω => (sequence_index_bound i₀ ω, (T' ω, fun j : {i : μ // i ≠ i₀} => sequence_index_bound j.1 ω))) :=
        FiniteMeasureModels.siegel_uniformization_comp_equiv hU (split_two_coordinates_equiv (fun i => mem_of_coordinate_extension E.w.D (q i)) Γ i₀)
      have hB : siegel_uniformization_1 (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => sequence_index_bound j.1 ω)) :=
        FiniteMeasureModels.uniformization_right hC
      obtain ⟨z, h_arg_1171⟩ : ∃ z, z = E.residue_family_element (fun j : {i : μ // i ≠ i₀} => b j.1) (fun j => q j.1)
          (fun j => sequence_index_bound j.1) := ⟨_, rfl⟩
      have hsplit : E.residue_family_element b q sequence_index_bound = E.ℛ.pow_100 (b i₀) (q i₀) (sequence_index_bound i₀) ⊞₂ z := by
        rw [h_arg_1171]
        unfold BlowupSequenceOpenCover.residue_family_element
        rw [← EquivariantArithmeticFamily.bounded_polar_family szp_100 (fun i => E.ℛ.pow_100 (b i) (q i) (sequence_index_bound i)) hy hf e]
        rw [EquivariantArithmeticFamily.bounded_parameter_estimate (X := fun j o => sequence_index_bound (e j) o) hA ((fun i => E.ℛ.pow_100 (b i) (q i) (sequence_index_bound i)) ∘ e)
          (fun j => hy (e j)) (fun j => hf (e j))]
        all_goals rfl
      obtain ⟨h_arg_11791, h_arg_12872, h_arg_4062⟩ := ih {i : μ // i ≠ i₀} h_loc_11165 (fun j => b j.1) (fun j => q j.1)
        (fun j => sequence_index_bound j.1) h_loc_14222 (fun j => hb j.1) hB
      rw [← h_arg_1171] at h_arg_11791 h_arg_12872 h_arg_4062
      have h_loc_8439 : Fintype.card {i : μ // i ≠ i₀} = 0 → z = 0 := fun h0 => by
        have h := Finset.univ_eq_empty_iff.2 (Fintype.card_eq_zero_iff.1 h0)
        rw [h_arg_1171]
        simp [BlowupSequenceOpenCover.residue_family_element, prime_power_fiber_scaling_finset_sum, h]
      have hR₀ := hR E (ok _ (by omega)) m (q i₀) (b i₀) (sequence_index_bound i₀) (hb i₀) (h_loc_24473 i₀)
      have h_loc_13816 := hT E (ok _ (by omega)) (ν := {i : μ // i ≠ i₀}) (μ := Empty) m (fun j => b j.1)
        (fun j => q j.1) (fun j => sequence_index_bound j.1) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun j => j.elim)
        h_loc_14222 (by rw [Fintype.card_eq_zero]; simpa using pow_nonneg h_diff.le κ) (fun j => hb j.1)
        (fun j => h_loc_24473 j.1) (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
      have h_loc_6865 : E.ultrafilter_bounded z := by
        rw [h_arg_1171]
        simpa [prime_power_fiber_scaling_finset_sum, BlowupSequenceOpenCover.residue_family_element, one_smul] using h_loc_13816
      have h_le_7404 : isi_100 z ≤ E.Z ^ (κ + 3) := by
        calc isi_100 z ≤ _ := h_arg_11791
          _ ≤ E.Z ^ κ * E.Z ^ 2 := mul_le_mul_of_nonneg_right h_loc_14222 (by positivity)
          _ ≤ E.Z ^ (κ + 3) := by rw [← pow_add]; exact pow_le_pow_right₀ map_zeta_ratio (by omega)
      have h_loc_4323 : BoundedProductRing E.w.toExt (E.Z ^ (κ + 3) * Real.sqrt E.sc.T) (E.sc.T ^ 2)⁻¹ z := by
        rcases Nat.eq_zero_or_pos (Fintype.card {i : μ // i ≠ i₀}) with h0 | hpos
        · have h1 := EquivariantArithmeticFamily.bounded_product_smul (κ := 0) zero_le_one hR₀
          rw [MetricCone.nnreal_zero_smul, ← h_loc_8439 h0] at h1
          exact bounded_product_ring_mono h1 (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ map_zeta_ratio))
            (inv_anti₀ (pow_pos adj_101 2) (pow_le_pow_right₀ pol_110 (by norm_num)))
        · refine bounded_product_ring_mono (h_arg_12872 hpos) ?_ ?_
          · exact mul_le_mul_of_nonneg_right (le_trans h_loc_14222 (pow_le_pow_right₀ map_zeta_ratio (by omega)))
              (Real.sqrt_nonneg _)
          · have hc : (Fintype.card {i : μ // i ≠ i₀} : ℝ) ≤ E.sc.T := le_trans h_loc_14222 hZT
            have h3 : E.sc.T * (E.sc.T ^ 3)⁻¹ = (E.sc.T ^ 2)⁻¹ := by
              field_simp
            rw [← h3]
            exact mul_le_mul_of_nonneg_right hc (inv_nonneg.2 (pow_nonneg adj_101.le 3))
      have h_loc_4810 : siegel_uniformization_1 (fun ω (j : {i : μ // i ≠ i₀}) => sequence_index_bound j.1 ω) := FiniteMeasureModels.uniformization_right hB
      have hfz : bou_100 (fun ω (j : {i : μ // i ≠ i₀}) => sequence_index_bound j.1 ω) z := by
        rw [h_arg_1171]
        exact EquivariantArithmeticFamily.bounded_parameter_set_family h_loc_4810 (fun j => E.ℛ.pow_100 (b j.1) (q j.1) (sequence_index_bound j.1)) (fun j => hy j.1)
          (fun j => hf j.1)
      have h_loc_4150 : bou_100 (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => sequence_index_bound j.1 ω)) z :=
        hfz.mono (fun ω ω' h => congrArg Prod.snd h)
      have h_loc_15202 : bou_100 (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => sequence_index_bound j.1 ω)) v :=
        wed_100.mono (fun ω ω' h => congrArg Prod.fst h)
      have exists_square_parameter_configuration := hS E (ok _ (by omega)) m (q i₀) (b i₀) (sequence_index_bound i₀)
        (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => sequence_index_bound j.1 ω)) z v (hb i₀) hC h_loc_4150 h_loc_15202 h_loc_6865.1.1 h_le_7404 h_loc_4323
      have h_loc_5416 : (Fintype.card μ : ℝ) = Fintype.card {i : μ // i ≠ i₀} + 1 := by
        rw [hμ, h_loc_11165]; push_cast; ring
      rw [hsplit, h_loc_5416]
      refine ⟨?_, fun _ => ?_, ?_⟩
      · calc isi_100 (E.ℛ.pow_100 (b i₀) (q i₀) (sequence_index_bound i₀) ⊞₂ z)
            ≤ isi_100 (E.ℛ.pow_100 (b i₀) (q i₀) (sequence_index_bound i₀)) + isi_100 z := local_size_add_le _ _
          _ ≤ E.Z ^ 2 + Fintype.card {i : μ // i ≠ i₀} * E.Z ^ 2 :=
            add_le_add (hN E (ok _ (by omega)) m (q i₀) (b i₀) (sequence_index_bound i₀) (hb i₀) (h_loc_24473 i₀)) h_arg_11791
          _ = (Fintype.card {i : μ // i ≠ i₀} + 1) * E.Z ^ 2 := by ring
      · rcases Nat.eq_zero_or_pos (Fintype.card {i : μ // i ≠ i₀}) with h0 | hpos
        · rw [h_loc_8439 h0, MetricCone.box_zero_eq_top, h0]
          simpa using hR₀
        · exact bounded_product_ring_mono (EquivariantArithmeticFamily.bounded_product_add hR₀ (h_arg_12872 hpos)) (le_of_eq (by ring)) (le_of_eq (by ring))
      · calc _ ≤ matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error z) v + isi_100 v * (E.Z ^ (k + κ))⁻¹ := exists_square_parameter_configuration
          _ ≤ Fintype.card {i : μ // i ≠ i₀} * (isi_100 v * (E.Z ^ (k + κ))⁻¹) + isi_100 v * (E.Z ^ (k + κ))⁻¹ := by
            linarith [h_arg_4062]
          _ = (Fintype.card {i : μ // i ≠ i₀} + 1) * (isi_100 v * (E.Z ^ (k + κ))⁻¹) := by ring
  obtain ⟨-, -, hI⟩ := key _ ν rfl b q sequence_index_bound hν hb hU
  have h_loc_21909 : 0 ≤ isi_100 v * (E.Z ^ (k + κ))⁻¹ :=
    mul_nonneg (MetricCone.matrix_norm_nonneg v) (inv_nonneg.2 (pow_nonneg h_diff.le _))
  calc _ ≤ Fintype.card ν * (isi_100 v * (E.Z ^ (k + κ))⁻¹) := hI
    _ ≤ E.Z ^ κ * (isi_100 v * (E.Z ^ (k + κ))⁻¹) := mul_le_mul_of_nonneg_right hν h_loc_21909
    _ = isi_100 v * (E.Z ^ k)⁻¹ := by
      have h1 := pow_pos h_diff κ
      have h2 := pow_pos h_diff k
      rw [pow_add]
      field_simp

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_1

end
