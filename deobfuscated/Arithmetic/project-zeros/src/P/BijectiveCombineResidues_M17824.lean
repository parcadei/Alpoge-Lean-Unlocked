module
public import P.FiniteMeasureScaleBounds_M03453
public import P.RootCertificateAffineRelations_M94009
public import P.ScaleRootAffineRelationSystem_M49854
public import P.OperatorCoordinateWeightLeOne_M04210
public import P.CombineResiduesProd_M36381
public import P.LiftingDegreeDecomposition_M02878
public import P.InvariantPairMidpointEstimate_M69813
public import P.SiegelUniformizationFstOfProd_M67785
public import P.SiegelUniformizationFstOfProd_M63204
public import P.SquareCornerBoundsMono_M22631
public import P.FinsetSumMem_M44888
public import P.EquivariantFamilyEstimate_M50305
public import P.SiegelUniformizationCoordinate_M48199

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteProbability_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

def residue_approximation_condition : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q₁' : ℕ} [NeZero q] [NeZero q₁] [NeZero q₁'] {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e : ℝ} {Θ z h_arg_10194 US zc : ℝ},
    FiniteScaleParameters h η β r k₀ →
    ∀ s : matrix_family_prime_weight_condition.RootScaleBounds w sc h η β r Φ q q₁ h_loc_23096 k₀ D R o ν lo U δ δ₁ S Λ e,
    FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc δ δ₁ o e Λ →
    Real.log q ≤ z → (q₁' : ℝ) * sc.T ^ c ≤ q₁ → zc ≤ Real.log q₁' →
    Real.log (∏ _x : AdmissibleScale Φ β r, (q : ℝ)) ≤ S →
    ∀ h_loc_21672 : ∀ x : AdmissibleScale Φ β r, ResidueCellEstimate w sc q₁' ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η), (∀ x, prime_power_residue_family_condition.ResidueMomentBounds (h_loc_21672 x)) →
      Le combine_residue_families_1 (admissible_scale_preimage_shear (β := β) s.y) (Inv_100.wei_100 fun x => (h_loc_21672 x).toInv_100)
        ((2 * δ₁ + C * prime_power_residue_family_condition.neg_mul_error_bound sc 8 + C * (coordinates_of_weight_operator β r + 1) * (e + Λ * com_125.int_to_lex_product (sc.T ^ (-3 : ℝ)) S)) *
          Real.sqrt (Fintype.card (AdmissibleScale Φ β r)))

variable {w : com_125.FlatUltrafilterModel}

private theorem operator_coefficient_le_one {β : ℝ} {r : ℕ} (l : Fin (coordinates_of_weight_operator β r + 1)) : operator_coordinate_weight β r l ≤ 1 := by
  unfold operator_coordinate_weight scale_threshold
  apply div_le_one_of_le₀ _ (by positivity)
  exact Nat.cast_le.mpr (by omega)

private theorem invariant_box_estimate_1 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q q : ℕ} [NeZero Q]
    [NeZero q] {ξ : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => Q)}
    {y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q)} {δ : ℝ} (hδ : 0 ≤ δ) (h : Le combine_residue_families_1 ξ y δ) :
    Le combine_residue_families_1 (admissible_scale_preimage_shear (β := β) ξ) (admissible_scale_preimage_shear (β := β) y) (δ * Real.sqrt (coordinates_of_weight_operator β r + 1)) := by
  have hl : ∀ l : Fin (coordinates_of_weight_operator β r + 1), Le combine_residue_families_1 (ξ.smul (operator_coordinate_weight β r l)) (y.smul (operator_coordinate_weight β r l)) δ := by
    intro l
    refine FiniteIndexData.family_le_mono (FiniteIndexData.le_smul h _) ?_
    have h1 : ((operator_coordinate_weight β r l : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast operator_coefficient_le_one l
    have h0 : (0 : ℝ) ≤ operator_coordinate_weight β r l := (operator_coordinate_weight β r l).2
    nlinarith
  have hc := FiniteIndexData.family_le_reindex (FiniteIndexData.action_le_reindex (FiniteIndexData.weighted_product_estimate_1 hl)
    (FiniteIndexData.uniform_fibers_of_equiv (scale_box_equiv (Φ := Φ) (β := β) (r := r) q))) (scale_box_equiv (Φ := Φ) (β := β) (r := r) Q)
  refine FiniteIndexData.family_le_mono hc (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg δ),
    Real.sqrt_sq hδ, mul_comm]
  push_cast
  ring_nf

private theorem square_corner_bounds_shear {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q : ℕ} [NeZero Q]
    (F : Φ × Fin (r + 1) → Inv_100 w (ZMod Q)) :
    SquareCornerBounds (admissible_scale_preimage_shear (β := β) (Inv_100.wei_100 F)) (Inv_100.wei_100 fun x : AdmissibleScale Φ β r => (F x.1).smul (operator_coordinate_weight β r x.2)) 0 := by
  classical
  intro X hX
  have h_loc_12542 : ∀ x : AdmissibleScale Φ β r, siegel_uniformization_1 fun o => X o x := fun x =>
    siegel_uniformization_coordinate_3 (q := fun _ => Q) (X := fun x o => X o x) hX x
  have hind : joint_observable_condition fun (x : AdmissibleScale Φ β r) (o : characteristic_locus) => X o x := (joint_iff_marginals_and_independence.mp hX).2
  obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar hind
    (x := fun x : AdmissibleScale Φ β r => operator_coordinate_weight β r x.2 • (F x.1).Y fun o => X o x) fun x =>
      ⟨mem_polar_cone_of_action_eq_zero (((F x.1).smul (operator_coordinate_weight β r x.2)).mean _ (h_loc_12542 x)),
        ((F x.1).smul (operator_coordinate_weight β r x.2)).fix _ (h_loc_12542 x)⟩
  have heq : (admissible_scale_preimage_shear (β := β) (Inv_100.wei_100 F)).Y X =
      (Inv_100.wei_100 fun x : AdmissibleScale Φ β r => (F x.1).smul (operator_coordinate_weight β r x.2)).Y X := by
    show prime_power_fiber_scaling_finset_sum Finset.univ (fun l => operator_coordinate_weight β r l • prime_power_fiber_scaling_finset_sum Finset.univ fun α => (F α).Y fun o => X o (α, l)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun x : AdmissibleScale Φ β r => operator_coordinate_weight β r x.2 • (F x.1).Y fun o => X o x
    rw [sum_character_prod_univ_right hK _ hmem]
    simp only [smul_finset_sum]
  rw [heq, dist_self]

private theorem square_corner_bounds_symm {Γ : Type} [Fintype Γ] {y y' : Inv_100 w Γ} {e : ℝ} (h : SquareCornerBounds y y' e) :
    SquareCornerBounds y' y e := fun X hX => (dist_comm _ _).trans_le (h X hX)

private theorem concatenate_smul (P : RootEnumerationCertificate) (c : ℝ≥0) (h η : ℝ) :
    RootEnumerationCertificate.concatenate_intervals (fun j k => c * P j k) h η = c • P.concatenate_intervals h η := by
  funext j μ
  simp only [RootEnumerationCertificate.concatenate_intervals, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem affine_relation_smul {P : RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AffineRelationSystem m k₀ k₁) {c : ℝ≥0} (hc : c ≤ 1) :
    RootEnumerationCertificate.AffineRelationSystem (fun j k => c * P j k) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · exact mul_le_mul_of_nonneg_left (h1 k hab) (by positivity)
  · calc c * P j k ≤ 1 * 1 := mul_le_mul' hc (h2 j k)
      _ = 1 := one_mul 1
  · simp [h3 j k hj]
  · exact h4 j k fun h0 => eva_108 (by simp [h0])

private theorem pair_approximation_transfer {c₀ : ℕ}
    (hcc : ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {a b : ℕ → ℝ → ℝ≥0},
      (∀ m μ, a m μ ≤ b m μ) → ∀ {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q] (_J : w.InvariantPairApproximation sc Q a)
      (_J' : w.InvariantPairApproximation sc Q b) {Q₂ : ℕ} [NeZero Q₂] (h_arg_3066 : w.InvariantPairApproximation sc Q₂ a) {ζ : ResidueCellEstimate w sc q a}
      {ζ' : ResidueCellEstimate w sc q' b}, prime_power_residue_family_condition.ResidueMomentBounds ζ → prime_power_residue_family_condition.ResidueMomentBounds ζ' →
      (q' : ℝ) * sc.T ^ c₀ ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → (Q : ℝ) * sc.T ^ 10 ≤ Q₂ →
      Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc →
      Le (prime_power_residue_family_condition.residue_shift_2 q q') ζ.toInv_100 ζ'.toInv_100 (prime_power_residue_family_condition.neg_mul_error_bound sc 2))
    {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {h η lo U zc : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    (hS : ScaledFiltrationCompatibility.finite_ball_condition w sc h η m k₀ k₁ lo U zc) {P Int_100 : RootEnumerationCertificate} (hP : P.AffineRelationSystem m k₀ k₁) (hPb : Int_100.AffineRelationSystem m k₀ k₁)
    {c : ℝ≥0} (hc : c ≤ 1) (hle : ∀ j k, c * P j k ≤ Int_100 j k)
    {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
    (h_loc_22856 : zc ≤ Real.log q) (h_mem_2319 : Real.log q ≤ U) (hlo : lo ≤ Real.log Q) (h_loc_969 : Q ≤ Q₂)
    (h_le_68 : Real.log Q₂ ≤ U) (hUT : U ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq' : (q' : ℝ) * sc.T ^ c₀ ≤ q) (h_loc_1783 : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂)
    (h_arg_12272 : ResidueCellEstimate w sc q (P.concatenate_intervals h η)) (h_lt_688 : prime_power_residue_family_condition.ResidueMomentBounds h_arg_12272)
    (h_loc_3898 : ResidueCellEstimate w sc q' (Int_100.concatenate_intervals h η)) (h_mem_1387 : prime_power_residue_family_condition.ResidueMomentBounds h_loc_3898) :
    Le (prime_power_residue_family_condition.residue_shift_2 q q') (h_arg_12272.toInv_100.smul c) h_loc_3898.toInv_100 (5 * prime_power_residue_family_condition.neg_mul_error_bound sc 2) := by
  have hPc : RootEnumerationCertificate.AffineRelationSystem (fun j k => c * P j k) m k₀ k₁ := affine_relation_smul hP hc
  have h_loc_542 : RootEnumerationCertificate.AffineRelationSystem (fun j k => (1 / 2 : ℝ≥0) * (P j k + c * P j k)) m k₀ k₁ := ModularAverages.affine_relations_midpoint hP hPc
  have aev_102 : RootEnumerationCertificate.concatenate_intervals (fun j k => c * P j k) h η = c • P.concatenate_intervals h η := concatenate_smul P c h η
  have eval2_smul_of_is_homogeneous : RootEnumerationCertificate.concatenate_intervals (fun j k => (1 / 2 : ℝ≥0) * (P j k + c * P j k)) h η =
      (1 / 2 : ℝ≥0) • (P.concatenate_intervals h η + c • P.concatenate_intervals h η) := by
    rw [ModularAverages.concatenate_intervals_add_min P (fun j k => c * P j k), aev_102]
  have h_lt_421 : (0 : ℝ) < Q := Nat.cast_pos.2 (NeZero.pos Q)
  have hQQ' : (Q : ℝ) ≤ Q₂ := by exact_mod_cast h_loc_969
  have h_loc_3196 : Real.log Q ≤ U := (Real.log_le_log h_lt_421 hQQ').trans h_le_68
  have h_loc_19705 : lo ≤ Real.log Q₂ := hlo.trans (Real.log_le_log h_lt_421 hQQ')
  obtain ⟨MatrixParameterBounds⟩ := (hS P hP).1 Q hlo h_loc_3196
  obtain ⟨SiegelAnalyticHypotheses⟩ := (hS Int_100 hPb).1 Q hlo h_loc_3196
  have h_loc_14717 := (hS _ hPc).1 Q hlo h_loc_3196
  rw [aev_102] at h_loc_14717
  obtain ⟨h_arg_954⟩ := h_loc_14717
  have h_le_2898 := (hS _ hPc).1 Q₂ h_loc_19705 h_le_68
  rw [aev_102] at h_le_2898
  obtain ⟨J₂⟩ := h_le_2898
  have h_mem_2078 := (hS _ h_loc_542).1 Q hlo h_loc_3196
  rw [eval2_smul_of_is_homogeneous] at h_mem_2078
  obtain ⟨coordinate_relation_set⟩ := h_mem_2078
  have h_loc_11079 := (hS _ hPc).2 q h_loc_22856 h_mem_2319
  rw [aev_102] at h_loc_11079
  obtain ⟨h_arg_6642, hca⟩ := h_loc_11079
  have h_loc_3135 := (hS _ h_loc_542).2 q h_loc_22856 h_mem_2319
  rw [eval2_smul_of_is_homogeneous] at h_loc_3135
  obtain ⟨h_arg_13010, hm⟩ := h_loc_3135
  have h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_loc_3196.trans hUT
  have h_le_3885 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := h_le_68.trans hUT
  have hn := prime_power_residue_family_condition.invariant_pair_midpoint_estimate c h_loc_1783 h_loc_21966 hT MatrixParameterBounds h_arg_954 coordinate_relation_set hm h_lt_688 hca
  have hab : ∀ j μ, (c • P.concatenate_intervals h η) j μ ≤ Int_100.concatenate_intervals h η j μ := by
    intro j μ
    simp only [RootEnumerationCertificate.concatenate_intervals, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · exact hle _ _
    · simp
  have hl := hcc hab h_arg_954 SiegelAnalyticHypotheses J₂ hca h_mem_1387 hq' h_loc_1783 hQ₂ h_le_3885 h_loc_21966 hT
  refine FiniteIndexData.family_le_mono (FiniteIndexData.action_bound_of_square_error hl (square_corner_bounds_symm hn)) ?_
  have h_loc_18580 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have he : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_nonneg h_loc_18580.le _
  have hc' : ((c : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := c.2
  nlinarith

private theorem int_to_lex_product_mono {τ τ' S : ℝ} (h0 : 0 ≤ τ) (h : τ ≤ τ') (hS : 0 ≤ S) :
    com_125.int_to_lex_product τ S ≤ com_125.int_to_lex_product τ' S := by
  unfold com_125.int_to_lex_product
  apply Real.sqrt_le_sqrt
  have h1 := Real.rpow_le_rpow h0 h (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have h2 := mul_le_mul_of_nonneg_right h hS
  linarith

private theorem scaled_filtration_invariant_family {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {q q' : ℕ} [NeZero q] [NeZero q']
    (hE : ¬ Nonempty (AdmissibleScale Φ β r)) (ξ : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => q))
    (y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => q')) {δ : ℝ} (hδ : 0 ≤ δ) : Le combine_residue_families_1 ξ y δ := by
  have local_valuation_transfer_of_variable_family : ∀ (a : ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => q) (d : ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => q'),
      combine_residue_families_1 a d = a := fun a d => funext fun x => (hE ⟨x⟩).elim
  refine ⟨fun d => ?_, fun A X _ => ?_⟩
  · have hf : (fun a => combine_residue_families_1 a d) = id := funext fun a => local_valuation_transfer_of_variable_family a d
    rw [hf]; exact Function.bijective_id
  · have hf : (fun o => combine_residue_families_1 (A o) (X o)) = A := funext fun o => local_valuation_transfer_of_variable_family _ _
    rw [hf, dist_self]
    exact hδ

private theorem bijective_combine_residues {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => combine_residue_families_1 a d := by
  have hf : (fun a : (∀ α, ZMod (Q α)) => combine_residue_families_1 a d) = fun a => a + fun α => ((d α).val : ZMod (Q α)) :=
    rfl
  rw [hf]; exact (Equiv.addRight _).bijective

private theorem modular_scale_estimate_1 {T lo : ℝ} (hT : 1 ≤ T) (q₁ : ℕ) [NeZero q₁] :
    ∃ Q Q₂ : ℕ, NeZero Q ∧ NeZero Q₂ ∧ Q ≤ Q₂ ∧ (q₁ : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      lo ≤ Real.log Q ∧ Real.log Q₂ ≤ Real.log q₁ + max 0 lo + 20 * Real.log T + 2 := by
  have h_loc_18580 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hT
  have h_loc_4601 : 0 ≤ Real.log T := Real.log_nonneg hT
  have hx₁ : 0 ≤ max 0 lo + 10 * Real.log T := add_nonneg (le_max_left _ _) (by positivity)
  obtain ⟨N₁, hN₁, h_arg_14046, h_arg_14597⟩ := ModularAverages.exists_nat_exp_le_log_le hx₁
  obtain ⟨N₂, hN₂, h_arg_8692, h_arg_9659⟩ := ModularAverages.exists_nat_exp_le_log_le (x := 10 * Real.log T) (by positivity)
  have hq₁ : (1 : ℝ) ≤ q₁ := Nat.one_le_cast.2 (NeZero.pos q₁)
  have hN₁' : (1 : ℝ) ≤ N₁ := Nat.one_le_cast.2 hN₁
  have hN₂' : (1 : ℝ) ≤ N₂ := Nat.one_le_cast.2 hN₂
  have h_ne_zero_1243 : Real.exp (10 * Real.log T) = T ^ 10 := by
    rw [show (10 : ℝ) * Real.log T = Real.log (T ^ 10) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have h_loc_9427 : T ^ 10 ≤ (N₁ : ℝ) := by
    rw [← h_ne_zero_1243]
    exact (Real.exp_le_exp.2 (by linarith [le_max_left 0 lo])).trans h_arg_14046
  have h_loc_11752 : T ^ 10 ≤ (N₂ : ℝ) := by rw [← h_ne_zero_1243]; exact h_arg_8692
  have hl₁ : max 0 lo + 10 * Real.log T ≤ Real.log N₁ := by
    rw [← Real.log_exp (max 0 lo + 10 * Real.log T)]
    exact Real.log_le_log (Real.exp_pos _) h_arg_14046
  refine ⟨q₁ * N₁, q₁ * N₁ * N₂, ⟨Nat.mul_ne_zero (NeZero.ne q₁) (by omega)⟩,
    ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne q₁) (by omega)) (by omega)⟩,
    Nat.le_mul_of_pos_right _ (by omega), ?_, ?_, ?_, ?_⟩
  · push_cast
    exact mul_le_mul_of_nonneg_left h_loc_9427 (by positivity)
  · push_cast
    exact mul_le_mul_of_nonneg_left h_loc_11752 (by positivity)
  · push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    have := Real.log_nonneg hq₁
    linarith [le_max_right 0 lo]
  · push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    linarith

theorem finite_residue_condition_2 : residue_approximation_condition := by
  obtain ⟨c₀, hcc⟩ := prime_power_residue_family_condition.ResidueUltralimit.exists_pair_approximation_exponent
  refine ⟨c₀ + 4, 10, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q₁' _ _ _ h_loc_23096 k₀ D R o ν lo U δ δ₁ S Λ e Θ z h_arg_10194 US zc hN s hR hqz h_mem_1130 bounded_integral_weighted_coeff
    hS h_loc_21672 h_mem_989
  have hT := hR.env.exists_small_power_specialization
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_loc_18580 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have h_loc_3903 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le h_loc_18580]
    have h3 := Real.exp_one_lt_d9
    have h5 : (3 : ℝ) ≤ sc.T :=
      le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
    linarith
  have intertwine_transformed_operator : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_nonneg h_loc_18580.le _
  have h_le_2562 : prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 8 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hS0 : 0 ≤ S := by
    refine le_trans (Real.log_nonneg ?_) hS
    rw [Finset.prod_const]
    exact one_le_pow₀ (Nat.one_le_cast.2 (NeZero.pos q))
  have matrix_comparison_of_local_data : 0 ≤ com_125.int_to_lex_product (sc.T ^ (-3 : ℝ)) S := by unfold com_125.int_to_lex_product; exact Real.sqrt_nonneg _
  have hbase : 0 ≤ 2 * δ₁ + 10 * prime_power_residue_family_condition.neg_mul_error_bound sc 8 +
      10 * (coordinates_of_weight_operator β r + 1) * (e + Λ * com_125.int_to_lex_product (sc.T ^ (-3 : ℝ)) S) := by
    have := hR.delta_nonneg_2; have := hR.nonneg_of_box_bound; have := hR.lambda_nonneg
    have : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 8 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_nonneg h_loc_18580.le _
    positivity
  by_cases hNe : Nonempty (AdmissibleScale Φ β r)
  swap
  · exact scaled_filtration_invariant_family (w := w) (Φ := Φ) (β := β) (r := r) (q := q) (q' := q₁') hNe (admissible_scale_preimage_shear (β := β) s.y)
      (Inv_100.wei_100 fun x => (h_loc_21672 x).toInv_100) (mul_nonneg hbase (Real.sqrt_nonneg _))
  have hM1 : (1 : ℝ) ≤ Fintype.card (AdmissibleScale Φ β r) := by exact_mod_cast Fintype.card_pos
  have hA1 : 1 ≤ Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := Real.one_le_sqrt.2 hM1
  have h_lt_915 : (0 : ℝ) < q₁ := Nat.cast_pos.2 (NeZero.pos q₁)
  have h_loc_24623 : (0 : ℝ) < q₁' := Nat.cast_pos.2 (NeZero.pos q₁')
  have hme_102 : (1 : ℝ) ≤ sc.T ^ (c₀ + 4) := one_le_pow₀ pol_110
  have h_loc_9452 : (q₁' : ℝ) ≤ q₁ := le_trans (le_mul_of_one_le_right h_loc_24623.le hme_102) h_mem_1130
  have h_loc_4636 : (q₁ : ℝ) ≤ q :=
    le_trans (le_mul_of_one_le_right h_lt_915.le (one_le_pow₀ pol_110)) s.family_eq
  have h_le_3366 : zc ≤ Real.log q₁ := bounded_integral_weighted_coeff.trans (Real.log_le_log h_loc_24623 h_loc_9452)
  have h_le_6038 : Real.log q₁ ≤ z := (Real.log_le_log h_lt_915 h_loc_4636).trans hqz
  have h_le_1310 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg h_loc_18580.le _
  have h_loc_5331 := hR.hundred_le_u_of_scale_separation; have h_loc_8711 := hR.log_margin_le
  have h_le_8685 : Real.log q₁ ≤ US := by linarith
  have hq₀ : (q₁' : ℝ) * sc.T ^ c₀ ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by omega)) h_loc_24623.le) h_mem_1130
  obtain ⟨Q, Q₂, h_ne_zero_368, h_loc_5132, h_loc_969, h_loc_1783, hQ₂, hlo, h_arg_4254⟩ := modular_scale_estimate_1 (lo := h_arg_10194) pol_110 q₁
  have h_le_68 : Real.log Q₂ ≤ US := by
    have := max_le h_le_1310 hR.threshold_le_root
    linarith
  have hcell : ∀ α : Φ × Fin (r + 1), ∃ ζ : ResidueCellEstimate w sc q₁ ((matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ α.2).concatenate_intervals h η),
      prime_power_residue_family_condition.ResidueMomentBounds ζ := fun α => (hR.exists_uniform_prime_thresholds _ (FiniteWeights_7.scale_root_affine_relation_system hN α.2)).2 q₁ h_le_3366 h_le_8685
  choose h_loc_22486 h_loc_16132 using hcell
  have h₁ := invariant_box_estimate_1 (β := β) (mul_nonneg hR.delta_nonneg_2 (Real.sqrt_nonneg _)) (s.upper h_loc_22486 h_loc_16132)
  have hx : ∀ x : AdmissibleScale Φ β r, Le (prime_power_residue_family_condition.residue_shift_2 q₁ q₁') ((h_loc_22486 x.1).toInv_100.smul (operator_coordinate_weight β r x.2))
      (h_loc_21672 x).toInv_100 (5 * prime_power_residue_family_condition.neg_mul_error_bound sc 2) := fun x =>
    pair_approximation_transfer hcc hT hR.exists_uniform_prime_thresholds (FiniteWeights_7.scale_root_affine_relation_system hN x.1.2) (root_certificate_affine_relations hN x.1.2 (Nat.lt_succ_iff.1 x.2.2))
      (operator_coefficient_le_one x.2) (fun j k => scale_root_certificate_bound hN x.1.2 x.2 j k) h_le_3366 h_le_8685 hlo h_loc_969 h_le_68 hR.small_scale_le
      hq₀ h_loc_1783 hQ₂ (h_loc_22486 x.1) (h_loc_16132 x.1) (h_loc_21672 x) (h_mem_989 x)
  have h₂ := FiniteIndexData.action_bound_of_square_error (FiniteIndexData.weighted_product_estimate_1 hx)
    (square_corner_bounds_symm (square_corner_bounds_shear (β := β) fun α => (h_loc_22486 α).toInv_100))
  have orbit_height := analytic_matrix_bounds_estimate (β := β) hR.lambda_nonneg hR.nonneg_of_box_bound s.mod
  have hτ := combine_residues_prod (σ := AdmissibleScale Φ β r) (Q := fun _ => q) (q := fun _ => q₁) (p := fun _ => q₁')
  have h_le_4907 : (0 : ℝ) ≤ ∑ _x : AdmissibleScale Φ β r, (q₁' : ℝ) / q₁ := by positivity
  have hsum : ∑ _x : AdmissibleScale Φ β r, (q₁' : ℝ) / q₁ = Fintype.card (AdmissibleScale Φ β r) * ((q₁' : ℝ) / q₁) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_loc_12721 : (q₁' : ℝ) / q₁ ≤ (sc.T ^ (c₀ + 4))⁻¹ := by
    rw [div_le_iff₀ h_lt_915, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact h_mem_1130
  have h_loc_25005 : (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ sc.T := by
    refine hR.card_le.trans ?_
    calc sc.T ^ (1 / 100000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have ten_101 : sc.T * sc.T ^ 3 ≤ sc.T ^ (c₀ + 4) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ pol_110 (by omega)
  have hlo_102 : sc.T * (sc.T ^ (c₀ + 4))⁻¹ ≤ (sc.T ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact ten_101
  have combined_bound_eq : sc.T ^ (-3 : ℝ) = (sc.T ^ 3)⁻¹ := by
    rw [Real.rpow_neg h_loc_18580.le]
    norm_cast
  have h_le_2088 : ∑ _x : AdmissibleScale Φ β r, (q₁' : ℝ) / q₁ ≤ sc.T ^ (-3 : ℝ) := by
    rw [hsum, combined_bound_eq]
    refine le_trans ?_ hlo_102
    exact mul_le_mul h_loc_25005 h_loc_12721 (by positivity) h_loc_18580.le
  have hτ1 : ∑ _x : AdmissibleScale Φ β r, (q₁' : ℝ) / q₁ ≤ 1 :=
    h_le_2088.trans (Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num))
  refine FiniteIndexData.family_le_mono (FiniteIndexData.shift_box_relation_comp (h_arg_9646 := combine_residue_families_1) h₁ h₂ (fun d => bijective_combine_residues d) h_le_4907 hτ1 ?_ orbit_height) ?_
  · convert hτ using 3
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  · have h_loc_2935 : (Fintype.card (AdmissibleScale Φ β r) : ℝ) =
        Fintype.card (Φ × Fin (r + 1)) * ((coordinates_of_weight_operator β r : ℝ) + 1) := by
      simp only [AdmissibleScale, Fintype.card_prod, Fintype.card_fin]
      push_cast
      ring
    have h_loc_10296 : Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) =
        Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by
      rw [h_loc_2935, Real.sqrt_mul (Nat.cast_nonneg _)]
    have h_le_6222 : Real.sqrt (∑ _x : AdmissibleScale Φ β r, (5 * prime_power_residue_family_condition.neg_mul_error_bound sc 2) ^ 2) =
        5 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (by positivity), mul_comm]
    have h_le_4696 := int_to_lex_product_mono h_le_4907 h_le_2088 hS0
    have val_151 : 0 ≤ com_125.int_to_lex_product (∑ _x : AdmissibleScale Φ β r, (q₁' : ℝ) / q₁) S := by
      unfold com_125.int_to_lex_product; exact Real.sqrt_nonneg _
    rw [mul_assoc δ₁, h_loc_10296, h_le_6222]
    set A := Real.sqrt (Fintype.card (AdmissibleScale Φ β r))
    set b : ℝ := (coordinates_of_weight_operator β r : ℝ) + 1
    have hb : 1 ≤ b := by simp only [b]; linarith [(Nat.cast_nonneg (coordinates_of_weight_operator β r) : (0 : ℝ) ≤ coordinates_of_weight_operator β r)]
    have he := hR.nonneg_of_box_bound; have hΛ := hR.lambda_nonneg
    have h1 : b * e ≤ 10 * b * e * A := by
      have hX : 0 ≤ b * e := by positivity
      calc b * e = (b * e) * 1 := by ring
        _ ≤ (b * e) * (10 * A) := mul_le_mul_of_nonneg_left (by linarith) hX
        _ = 10 * b * e * A := by ring
    have h2 : b * Λ * com_125.int_to_lex_product (∑ _x : AdmissibleScale Φ β r, (q₁' : ℝ) / q₁) S ≤
        10 * b * Λ * com_125.int_to_lex_product (sc.T ^ (-3 : ℝ)) S * A := by
      have h_loc_23906 : 0 ≤ b * Λ := by positivity
      have hX : 0 ≤ b * Λ * com_125.int_to_lex_product (sc.T ^ (-3 : ℝ)) S := by positivity
      calc b * Λ * com_125.int_to_lex_product (∑ _x : AdmissibleScale Φ β r, (q₁' : ℝ) / q₁) S
          ≤ b * Λ * com_125.int_to_lex_product (sc.T ^ (-3 : ℝ)) S := mul_le_mul_of_nonneg_left h_le_4696 h_loc_23906
        _ = (b * Λ * com_125.int_to_lex_product (sc.T ^ (-3 : ℝ)) S) * 1 := by ring
        _ ≤ (b * Λ * com_125.int_to_lex_product (sc.T ^ (-3 : ℝ)) S) * (10 * A) :=
          mul_le_mul_of_nonneg_left (by linarith) hX
        _ = 10 * b * Λ * com_125.int_to_lex_product (sc.T ^ (-3 : ℝ)) S * A := by ring
    have h3 : 5 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 * A ≤ 5 * prime_power_residue_family_condition.neg_mul_error_bound sc 8 * A := by
      have := mul_le_mul_of_nonneg_right h_le_2562 (by positivity : (0 : ℝ) ≤ 5 * A)
      linarith
    have hfin : (2 * δ₁ + 10 * prime_power_residue_family_condition.neg_mul_error_bound sc 8 + 10 * b * (e + Λ * com_125.int_to_lex_product (sc.T ^ (-3 : ℝ)) S)) * A =
        2 * (δ₁ * A) + 2 * (5 * prime_power_residue_family_condition.neg_mul_error_bound sc 8 * A) + 10 * b * e * A +
          10 * b * Λ * com_125.int_to_lex_product (sc.T ^ (-3 : ℝ)) S * A := by ring
    rw [hfin]
    linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteProbability_1
