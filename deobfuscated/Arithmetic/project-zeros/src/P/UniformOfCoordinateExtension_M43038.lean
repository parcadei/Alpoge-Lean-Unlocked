module
public import P.CombineCoordinateFamilies_M58192
public import P.BilinearFormLowerBound_M42036
public import P.ResidueMapPreservesInvariants_M93060
public import P.BinarySumComm_M19347
public import P.MatrixFamilyPairingComm_M50574

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace FieldVolume_1

theorem pairing_le_sum_of_mem {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type} (t : Finset σ)
    (f : σ → X) (z : X) : ∑ q ∈ t, matrix_family_bilinear_form (f q) z ≤ matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum t f) z := by
  have key : ∀ l : List σ, (l.map fun q => matrix_family_bilinear_form (f q) z).sum ≤ matrix_family_bilinear_form ((l.map f).foldr (· ⊞₂ ·) 0) z := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      have h := pairing_box_add_of_opposite z (f q) ((l.map f).foldr (· ⊞₂ ·) 0)
      rw [matrix_family_pairing_comm z (f q), matrix_family_pairing_comm z, matrix_family_pairing_comm z] at h
      linarith
  have e : ∑ q ∈ t, matrix_family_bilinear_form (f q) z = (t.toList.map fun q => matrix_family_bilinear_form (f q) z).sum := by
    exact (Finset.sum_map_toList t _).symm
  rw [e]
  exact key t.toList

theorem uniform_of_coordinate_extension (E : BlowupSequenceOpenCover L) {ν : Type} [Fintype ν] [DecidableEq ν] {q : ν → ℕ}
    [∀ i, NeZero (q i)] (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (h : E.coordinate_extension_condition X) (i : ν) : siegel_uniformization_1 (X i) :=
  Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.comp h (f := fun x : (∀ j, mem_of_coordinate_extension E.w.D (q j)) => x i)
    (Ari_102.PrimeLocalAnalysis.prime_condition_of_surjective (Pi.evalAddMonoidHom (fun j => mem_of_coordinate_extension E.w.D (q j)) i) (Function.surjective_eval i))

theorem scaled_error_mul_pow_le_one (E : BlowupSequenceOpenCover L) (k κ : ℕ) (hE : E.AffineRelationSystem (k + 2 * κ + 2)) :
    E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ) ≤ 1 := by
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
  have he0 := E.sc.ramification_index_pos
  have hZT : E.Z ≤ E.sc.T := by
    have h1 : E.Z ≤ E.Z ^ (k + 2 * κ + 2) := le_self_pow₀ (by linarith) (by omega)
    exact le_trans h1 hE.2.1
  have h1 : E.Z ^ (k + 2 * κ) ≤ E.sc.T ^ (k + 2 * κ) := pow_le_pow_left₀ (by linarith) hZT _
  have h2 : E.sc.T ^ (k + 2 * κ + 2) ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ (by linarith) hE.1
  have h3 : E.sc.e * E.sc.T ^ E.nat_matrix_to_real ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]; exact he
  calc E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ) ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ (k + 2 * κ) := by gcongr
    _ = E.sc.e * E.sc.T ^ (k + 2 * κ + 2) := by ring
    _ ≤ E.sc.e * E.sc.T ^ E.nat_matrix_to_real := by gcongr
    _ ≤ 1 := h3

theorem galois_weight_family_comparison : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (m : ℕ) (a : ι → galois_weight_type L)
      (b : ι' → galois_weight_type L) (q : ι → ℕ) (q' : ι' → ℕ) [∀ i, NeZero (q i)] [∀ j, NeZero (q' j)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (Y : ∀ j, characteristic_locus → mem_of_coordinate_extension E.w.D (q' j)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (Fintype.card ι' : ℝ) ≤ E.Z ^ κ → (∀ i, E.EncodingSizeBounds m (a i) (q i)) →
      (∀ j, E.EncodingSizeBounds m (b j) (q' j)) → E.coordinate_extension_condition X → E.coordinate_extension_condition Y →
      -(E.Z ^ k)⁻¹ ≤ matrix_family_bilinear_form (E.residue_family_element a q X) (E.residue_family_element b q' Y) := by
  intro κ k
  refine ⟨k + 2 * κ + 2, ?_⟩
  intro E hE ι ι' _ _ _ _ m a b q q' _ _ X Y hι hι' hFa h_ne_zero_193 hX hY
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have hg : ∀ i j, -(E.sc.e * E.sc.T ^ 2) ≤ matrix_family_bilinear_form (E.ℛ.pow_100 (a i) (q i) (X i)) (E.ℛ.pow_100 (b j) (q' j) (Y j)) := by
    intro i j
    have global_bound_of_local_estimates : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (a i) :=
      ⟨(hFa i).1, (hFa i).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (hFa i).2.2.2.1⟩
    have denominator_mul_height_le_prod : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (b j) :=
      ⟨(h_ne_zero_193 j).1, (h_ne_zero_193 j).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (h_ne_zero_193 j).2.2.2.1⟩
    exact ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.galois_pair_comparison E.ℛ hc1 global_bound_of_local_estimates denominator_mul_height_le_prod (hFa i).2.2.2.2 (h_ne_zero_193 j).2.2.2.2
      (uniform_of_coordinate_extension E X hX i) (uniform_of_coordinate_extension E Y hY j)
  have height_bihomogeneous_le : ∀ i, -((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
      matrix_family_bilinear_form (E.ℛ.pow_100 (a i) (q i) (X i)) (E.residue_family_element b q' Y) := by
    intro i
    have h := pairing_le_sum_of_mem Finset.univ (fun j => E.ℛ.pow_100 (b j) (q' j) (Y j)) (E.ℛ.pow_100 (a i) (q i) (X i))
    have hs : ∑ _j : ι', -(E.sc.e * E.sc.T ^ 2) ≤
        ∑ j : ι', matrix_family_bilinear_form (E.ℛ.pow_100 (b j) (q' j) (Y j)) (E.ℛ.pow_100 (a i) (q i) (X i)) :=
      Finset.sum_le_sum fun j _ => by rw [matrix_family_pairing_comm]; exact hg i j
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    rw [matrix_family_pairing_comm]
    show _ ≤ matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun j => E.ℛ.pow_100 (b j) (q' j) (Y j)) _
    linarith
  have szp_100 : -((Fintype.card ι : ℝ) * ((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2))) ≤
      matrix_family_bilinear_form (E.residue_family_element a q X) (E.residue_family_element b q' Y) := by
    have h := pairing_le_sum_of_mem Finset.univ (fun i => E.ℛ.pow_100 (a i) (q i) (X i)) (E.residue_family_element b q' Y)
    have hs : ∑ _i : ι, -((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
        ∑ i : ι, matrix_family_bilinear_form (E.ℛ.pow_100 (a i) (q i) (X i)) (E.residue_family_element b q' Y) :=
      Finset.sum_le_sum fun i _ => height_bihomogeneous_le i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    show _ ≤ matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun i => E.ℛ.pow_100 (a i) (q i) (X i)) _
    linarith
  have h_loc_18716 := scaled_error_mul_pow_le_one E k κ hE
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by have := E.sc.ramification_index_pos; positivity
  have h_lt_1098 : 0 < E.Z ^ k := by positivity
  have hcc : (Fintype.card ι : ℝ) * (Fintype.card ι' : ℝ) ≤ E.Z ^ κ * E.Z ^ κ :=
    mul_le_mul hι hι' (by positivity) (by positivity)
  have hlo_102 : (Fintype.card ι : ℝ) * ((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ (E.Z ^ k)⁻¹ := by
    have h1 : (Fintype.card ι : ℝ) * ((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
        E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcc hε0
    have h2 : E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) =
        (E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ)) / E.Z ^ k := by
      field_simp; ring
    rw [h2] at h1
    calc _ ≤ _ := h1
      _ ≤ 1 / E.Z ^ k := div_le_div_of_nonneg_right h_loc_18716 h_lt_1098.le
      _ = (E.Z ^ k)⁻¹ := one_div _
  linarith

theorem exists_witt_pair_exponent : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (m : ℕ) (a : ι → galois_weight_type L)
      (b : ι' → galois_weight_type L) (q : ι → ℕ) (q' : ι' → ℕ) [∀ i, NeZero (q i)] [∀ j, NeZero (q' j)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (Y : ∀ j, characteristic_locus → mem_of_coordinate_extension E.w.D (q' j)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (Fintype.card ι' : ℝ) ≤ E.Z ^ κ → (∀ i, E.EncodingSizeBounds m (a i) (q i)) →
      (∀ j, E.EncodingSizeBounds m (b j) (q' j)) → E.coordinate_extension_condition X → E.coordinate_extension_condition Y →
      -(E.Z ^ k)⁻¹ ≤ matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q' Y)) := by
  intro κ k
  obtain ⟨c, h⟩ := galois_weight_family_comparison (L := L) κ k
  refine ⟨c, fun E hE ι ι' _ _ _ _ m a b q q' _ _ X Y hι hι' hFa h_ne_zero_193 hX hY => ?_⟩
  have h1 := h E hE m a b q q' X Y hι hι' hFa h_ne_zero_193 hX hY
  have h2 := com_125.Field.GradedCoefficientSystem.pairing_le_residue_pairing E.S.res (E.residue_family_element a q X) (E.residue_family_element b q' Y)
  exact le_trans h1 h2

theorem abs_sq_sub_sq_le_1 {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |a - b| ≤ δ) :
    |a ^ 2 - b ^ 2| ≤ δ * (2 * a + δ) := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) h
  have h1 : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [h1, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  have hb' : b ≤ a + δ := by linarith [(abs_le.mp h).1]
  calc |a - b| * (a + b) ≤ δ * (a + b) := mul_le_mul_of_nonneg_right h (add_nonneg ha hb)
    _ ≤ δ * (2 * a + δ) := mul_le_mul_of_nonneg_left (by linarith) hδ

theorem pairing_perturbation_lower_bound {X : Type*} [MetricSpace X] [MetricCone X] {x y y' : X} {δ : ℝ} (h : dist y y' ≤ δ) :
    matrix_family_bilinear_form x y - δ * (isi_100 x + 2 * isi_100 y + δ) ≤ matrix_family_bilinear_form x y' := by
  have hn : |isi_100 y - isi_100 y'| ≤ δ := by
    unfold isi_100; exact le_trans (abs_dist_sub_le y y' 0) h
  have hd : |dist x y - dist x y'| ≤ δ := by
    rw [dist_comm x y, dist_comm x y']; exact le_trans (abs_dist_sub_le y y' x) h
  have hx : 0 ≤ isi_100 x := dist_nonneg
  have hy : 0 ≤ isi_100 y := dist_nonneg
  have h1 := abs_sq_sub_sq_le_1 hy (dist_nonneg : (0 : ℝ) ≤ dist y' 0) hn
  have h2 := abs_sq_sub_sq_le_1 (dist_nonneg : (0 : ℝ) ≤ dist x y) dist_nonneg hd
  have hxy : dist x y ≤ isi_100 x + isi_100 y := by
    unfold isi_100; calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
      _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
  have hδ : 0 ≤ δ := le_trans dist_nonneg h
  have h2' : |dist x y ^ 2 - dist x y' ^ 2| ≤ δ * (2 * (isi_100 x + isi_100 y) + δ) :=
    le_trans h2 (mul_le_mul_of_nonneg_left (by linarith) hδ)
  unfold matrix_family_bilinear_form
  have e1 := (abs_le.mp h1).2
  have e2 := (abs_le.mp h2').1
  unfold isi_100 at e1 e2 ⊢
  nlinarith [e1, e2]

end FieldVolume_1

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
