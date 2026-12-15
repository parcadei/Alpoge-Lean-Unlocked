module

public import P.FieldTowerDerivationPropertyOfUniformi_M38292
public import P.BoundedAndZeroSmul_M44795

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
open MetricCone

variable {K : Type} [Field K] [Infinite K]

section Sums
variable {M : Fin_101.{0} K} {hM : M.paired_integrals_eq_diagonal = 1} {L : RankPreservingEvaluation M hM} {u : ℕ → Mri_100 L.S} {R D : ℝ}

theorem zero_mem_filtration_zero {S : Type*} [CompleteValuedLattice S] : filtration_level_condition (0 : Mri_100 S) 0 :=
  ⟨Mri_100.const_step_eq_top neg_zero.le, fun _ ha => Mri_100.const_step_eq_bot_of_lt ha⟩

theorem eval_bind_zero (L : RankPreservingEvaluation M hM) (s : K) : L.eval_bind_1 s 0 = 0 := by simpa using L.eval_bind_smul s 0 0

theorem zero_filtration_mass (L : RankPreservingEvaluation M hM) : L.filtration_mass 0 = 0 := by simpa using L.filtration_mass_smul 0 0

theorem filtration_mass_finite_and_le (hR : 0 ≤ R) (hu : ∀ l, filtration_level_condition (u l) R ∧ L.filtration_mass (u l) ≠ ∞ ∧ (L.filtration_mass (u l)).toReal ≤ D) (k : ℕ) :
    filtration_level_condition (large_parameter_bound_add u k) (k * R) ∧ L.filtration_mass (large_parameter_bound_add u k) ≠ ∞ ∧ (L.filtration_mass (large_parameter_bound_add u k)).toReal ≤ k * D := by
  induction k with
  | zero => simpa [large_parameter_bound_add, zero_filtration_mass] using zero_mem_filtration_zero
  | succ k ih =>
    have h_loc_23798 : 0 ≤ k * R := by positivity
    have dg := filtration_mass_add_le_1 (R := k * R + R) (ih.1.mono (by linarith)) ((hu k).1.mono (by linarith)) ih.2.1
      (hu k).2.1
    rw [large_parameter_bound_add, Nat.cast_succ, add_one_mul, add_one_mul]
    exact ⟨ih.1.box (hu k).1, dg.1, dg.2.trans (add_le_add ih.2.2 (hu k).2.2)⟩

variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π ε : ℝ}

theorem partial_family_weight_bound (hν : IntegralZeroSetBounds ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, filtration_level_condition (u l) R ∧ L.filtration_mass (u l) ≠ ∞ ∧ (L.filtration_mass (u l)).toReal ≤ D) {N : ℕ} (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) {k : ℕ} (hk : k ≤ N) :
    family_weight_1 (fun i => dist (L.eval_bind_1 (ν i) (large_parameter_bound_add u k)) (large_parameter_bound_add (fun l => L.eval_bind_1 (ν i) (u l)) k)) ≤ k * ε := by
  induction k with
  | zero => simp [large_parameter_bound_add, eval_bind_zero, family_weight_1]
  | succ k ih =>
    have h_loc_21313 : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans (hu 0).2.2
    obtain ⟨range, fin, dg⟩ := filtration_mass_finite_and_le hR hu k
    have step := family_weight_bound_of_mass_estimate (R := N * R) (ε := ε) hν (by positivity) (range.mono (by gcongr; linarith))
      ((hu k).1.mono (le_mul_of_one_le_left hR (by linarith [k.cast_nonneg (α := ℝ)]))) fin (hu k).2.1 hε₀ <| by
        have : (L.filtration_mass (large_parameter_bound_add u k)).toReal + (L.filtration_mass (u k)).toReal ≤ N * D := by nlinarith [(hu k).2.2]
        calc _ ≤ 2 * (π * (2 * (N * R) * (N * D))) := by gcongr
          _ = 4 * π * N ^ 2 * R * D := by ring
          _ ≤ ε ^ 2 := hε
    refine ((family_weight_mono (fun _ => dist_nonneg) fun i => ?_).trans (family_weight_add_le _ _)).trans
      ((add_le_add step (ih (by omega))).trans_eq (by push_cast; ring))
    refine (dist_triangle _ (L.eval_bind_1 (ν i) (large_parameter_bound_add u k) ⊞₂ L.eval_bind_1 (ν i) (u k)) _).trans (add_le_add le_rfl ?_)
    simpa [large_parameter_bound_add] using dist_translate_scaled_sum (L.eval_bind_1 (ν i) (large_parameter_bound_add u k)) (L.eval_bind_1 (ν i) (u k))
      (large_parameter_bound_add (fun l => L.eval_bind_1 (ν i) (u l)) k) (L.eval_bind_1 (ν i) (u k))

theorem average_filtration_mass_bound (hν : IntegralZeroSetBounds ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, filtration_level_condition (u l) R ∧ L.filtration_mass (u l) ≠ ∞ ∧ (L.filtration_mass (u l)).toReal ≤ D) {N : ℕ} (hN : 0 < N) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) : L.filtration_mass (finite_sequence_average u N) ≠ ∞ ∧ (L.filtration_mass (finite_sequence_average u N)).toReal ≤ D ∧
    family_weight_1 (fun i => dist (L.eval_bind_1 (ν i) (finite_sequence_average u N)) (finite_sequence_average (fun l => L.eval_bind_1 (ν i) (u l)) N)) ≤ ε := by
  obtain ⟨-, fin, dg⟩ := filtration_mass_finite_and_le hR hu N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [finite_sequence_average, L.filtration_mass_smul, L.eval_bind_smul, MetricCone.dist_smul_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv,
    NNReal.coe_natCast]
  refine ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top fin, (inv_mul_le_iff₀ hN').2 dg, ?_⟩
  rw [family_weight_nonneg_smul (by positivity), inv_mul_le_iff₀ hN']
  exact partial_family_weight_bound hν hπ hR hu hε₀ hε le_rfl
end Sums

variable {W : NormalizedMeasureAction K}

theorem base_preserving_action_on_lattice (L : RankPreservingEvaluation W.M W.mass) (g : residue_coordinate_space) : ∃ Ψ : Mri_100 L.S → Mri_100 L.S,
    (∀ ζ s, L.eval_bind_1 s (Ψ ζ) = g • L.eval_bind_1 s ζ) ∧ (∀ ζ, L.filtration_mass (Ψ ζ) ≤ L.filtration_mass ζ) ∧ (∀ ζ R, filtration_level_condition ζ R → filtration_level_condition (Ψ ζ) R) ∧
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → W.M.F) (ζ ζ' : Mri_100 L.S), 0 ≤ ϑ →
      L.weighted_filtration_condition ν ϑ z ζ → L.weighted_filtration_condition ν ϑ (fun i => g • z i) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, -, h⟩ := L.measure_bound_all_submodules (W.act.hom g) (W.act.hom g⁻¹) (W.ratio_multiplier_eq g) (W.ratio_multiplier_eq g⁻¹) fun A => by
    rw [← W.act.mul, inv_mul_cancel, W.act.one]
  exact ⟨Ψ, h⟩

variable [W.IsDense] {Γ Δ : Type} {E : characteristic_locus → Γ} {Z : characteristic_locus → Δ}

omit [Infinite K] in
theorem orbit_average_distance_bound {matrix_pair_compatible_1 : ℕ → characteristic_locus → Γ} {g : ℕ → residue_coordinate_space} (h : ResidueStabilizerSequence Z matrix_pair_compatible_1 g) (hi : Indep (matrix_pair_compatible_1 0) Z) {x z : W.M.F}
    (hN : mem_polar_cone_1 x) (hx : bou_100 (matrix_pair_compatible_1 0) x) (hz : bou_100 Z z) {N : ℕ} (hN₀ : 0 < N) :
    dist (finite_sequence_average (fun l => g l • (x ⊞₂ z)) N) z ^ 2 ≤ isi_100 (x ⊞₂ z) ^ 2 / N := by
  have fix : bou_100 (exi_114 Z (matrix_pair_compatible_1 0)) (x ⊞₂ z) :=
    exists_uniform_witt_bound_1 (hx.mono fun _ _ e => congrArg Prod.snd e) (hz.mono fun _ _ e => congrArg Prod.fst e)
  have mean := (orbit_average_sq_dist_le h fix).1 N hN₀
  rwa [filtration_add_independent hi (fun _ _ e => e) hN hx hz, filtration_map_eq_self hz] at mean

theorem rank_preserving_evaluation_bound [Fintype Γ] (L : RankPreservingEvaluation W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K}
    {ϑ π R A τ κ ε : ℝ} {x definable_exists_of_reindexing z : ι → W.M.F} {ξ : Mri_100 L.S} (hν : IntegralZeroSetBounds ν π) (hπ : 0 ≤ π) (theta_pos_1 : 0 ≤ ϑ) (hR : 0 ≤ R)
    (hE : siegel_uniformization_1 E) (hi : Indep E Z) (hx : ∀ i, mem_polar_cone_1 (x i) ∧ bou_100 E (x i) ∧ dist (definable_exists_of_reindexing i) (x i) ≤ τ) (hz : ∀ i, bou_100 Z (z i))
    (hA : ∀ i, isi_100 (definable_exists_of_reindexing i ⊞₂ z i) ≤ A) (h : L.weighted_filtration_condition ν ϑ (fun i => definable_exists_of_reindexing i ⊞₂ z i) ξ) (hξ : filtration_level_condition ξ R) {N : ℕ}
    (hN : 0 < N) (h_ne_zero_697 : 0 ≤ κ) (hκ : (A + τ) ^ 2 / N ≤ κ ^ 2) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * (L.filtration_mass ξ).toReal ≤ ε ^ 2) : ∃ ζ, L.filtration_mass ζ ≠ ∞ ∧
      L.period_endomorphism_algebra ν ϑ z ζ ≤ L.period_endomorphism_algebra ν ϑ (fun i => definable_exists_of_reindexing i ⊞₂ z i) ξ + A * (τ + κ + ε) + (τ + κ + ε) ^ 2 / 2 := by
  obtain ⟨matrix_pair_compatible_1, g, rfl, h_arg_7186⟩ := exists_residue_stabilizer_sequence hE hi
  choose Ψ ev dg range _ using fun l => base_preserving_action_on_lattice L (g l)
  obtain ⟨fin, h_arg_6185, fib⟩ := average_filtration_mass_bound (u := fun l => Ψ l ξ) hν hπ hR (fun l => ⟨range l ξ R hξ,
    ne_top_of_le_ne_top h.1 (dg l ξ), ENNReal.toReal_mono h.1 (dg l ξ)⟩) hN hε₀ hε
  have hτ : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2
  have h_loc_11527 : ∀ i, dist (x i ⊞₂ z i) (definable_exists_of_reindexing i ⊞₂ z i) ≤ τ := fun i =>
    (dist_translate_scaled_sum _ _ _ _).trans (by simpa [dist_comm] using (hx i).2.2)
  refine ⟨_, fin, ?_⟩
  have exi_200 : field_tower_derivation_property_of_uniformity L ν z (finite_sequence_average (fun l => Ψ l ξ) N) ≤ field_tower_derivation_property_of_uniformity L ν (fun i => definable_exists_of_reindexing i ⊞₂ z i) ξ + (τ + κ + ε) := by
    refine (family_weight_le_of_pointwise_error (add_nonneg hτ h_ne_zero_697) (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add_right (add_le_add_right fib _) _)
    have long : isi_100 (x i ⊞₂ z i) ≤ A + τ := by linarith [size_le_dist_add_size (x i ⊞₂ z i) (definable_exists_of_reindexing i ⊞₂ z i), h_loc_11527 i, hA i]
    have filtration_pair_component : dist (finite_sequence_average (fun l => g l • (x i ⊞₂ z i)) N) (z i) ≤ κ := by
      refine (abs_le_of_sq_le_sq' ((orbit_average_distance_bound h_arg_7186 hi (hx i).1 (hx i).2.1 (hz i) hN).trans (le_trans ?_ hκ)) h_ne_zero_697).2
      gcongr
      exact matrix_norm_nonneg _
    have fiber_card_prod_le_card_fin : dist (finite_sequence_average (fun l => g l • (x i ⊞₂ z i)) N) (finite_sequence_average (fun l => L.eval_bind_1 (ν i) (Ψ l ξ)) N) ≤
        τ + dist (definable_exists_of_reindexing i ⊞₂ z i) (L.eval_bind_1 (ν i) ξ) := dist_average_le _ _ _ (by positivity) fun l _ => by
      rw [ev, _root_.dist_smul]
      linarith [dist_triangle (x i ⊞₂ z i) (definable_exists_of_reindexing i ⊞₂ z i) (L.eval_bind_1 (ν i) ξ), h_loc_11527 i]
    beta_reduce
    linarith [dist_triangle4_left (finite_sequence_average (fun l => g l • (x i ⊞₂ z i)) N) (finite_sequence_average (fun l => L.eval_bind_1 (ν i) (Ψ l ξ)) N) (z i)
      (L.eval_bind_1 (ν i) (finite_sequence_average (fun l => Ψ l ξ) N)), dist_comm (L.eval_bind_1 (ν i) (finite_sequence_average (fun l => Ψ l ξ) N))
      (finite_sequence_average (fun l => L.eval_bind_1 (ν i) (Ψ l ξ)) N)]
  have sq := pow_le_pow_left₀ (family_weight_nonneg _) exi_200 2
  have cross := mul_le_mul_of_nonneg_right (torsion_and_mass_bounds h theta_pos_1 hA).1 (show 0 ≤ τ + κ + ε by positivity)
  have h_loc_9063 := mul_le_mul_of_nonneg_left h_arg_6185 theta_pos_1
  rw [kernel_quadratic_upper_bound, kernel_quadratic_upper_bound]
  linarith

end Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
