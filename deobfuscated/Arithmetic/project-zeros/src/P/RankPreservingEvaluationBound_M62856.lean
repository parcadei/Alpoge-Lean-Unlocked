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
  ⟨by simp [Mri_100.zero_step], fun _ ha => by simp [Mri_100.zero_step, not_le.2 ha]⟩

theorem eval_bind_zero (L : RankPreservingEvaluation M hM) (s : K) : L.eval_bind_1 s 0 = 0 := by
  simpa only [zero_smul'] using L.eval_bind_smul s 0 0

theorem zero_filtration_mass (L : RankPreservingEvaluation M hM) : L.filtration_mass 0 = 0 := by
  simpa only [zero_smul', ENNReal.coe_zero, zero_mul] using L.filtration_mass_smul 0 0

theorem filtration_mass_finite_and_le (hR : 0 ≤ R)
    (hu : ∀ l, filtration_level_condition (u l) R ∧ L.filtration_mass (u l) ≠ ∞ ∧ (L.filtration_mass (u l)).toReal ≤ D) (k : ℕ) :
    filtration_level_condition (large_parameter_bound_add u k) (k * R) ∧ L.filtration_mass (large_parameter_bound_add u k) ≠ ∞ ∧
      (L.filtration_mass (large_parameter_bound_add u k)).toReal ≤ k * D := by
  induction k with
  | zero => simpa [large_parameter_bound_add, zero_filtration_mass] using zero_mem_filtration_zero
  | succ k ih =>
    obtain ⟨r, f, d⟩ := hu k
    have le : (k : ℝ) * R ≤ (k + 1 : ℕ) * R := by gcongr; simp
    have sum := filtration_mass_add_le_1 (ih.1.mono le)
      (r.mono (show R ≤ (k + 1 : ℕ) * R by push_cast; nlinarith)) ih.2.1 f
    simp only [large_parameter_bound_add]
    refine ⟨by simpa [add_mul] using ih.1.box r, sum.1, ?_⟩
    push_cast; linarith [sum.2, ih.2.2]

variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π ε : ℝ}

theorem partial_family_weight_bound (hν : IntegralZeroSetBounds ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, filtration_level_condition (u l) R ∧ L.filtration_mass (u l) ≠ ∞ ∧ (L.filtration_mass (u l)).toReal ≤ D) {N : ℕ} (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) {k : ℕ} (hk : k ≤ N) :
    family_weight_1 (fun i => dist (L.eval_bind_1 (ν i) (large_parameter_bound_add u k)) (large_parameter_bound_add (fun l => L.eval_bind_1 (ν i) (u l)) k)) ≤
      k * ε := by
  induction k with
  | zero => simp [large_parameter_bound_add, eval_bind_zero, family_weight_const]
  | succ k ih =>
    obtain ⟨r, f, d⟩ := hu k
    obtain ⟨r', f', d'⟩ := filtration_mass_finite_and_le hR hu k
    have hN : (k + 1 : ℝ) ≤ N := by exact_mod_cast hk
    have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans d
    have s : (L.filtration_mass (large_parameter_bound_add u k)).toReal + (L.filtration_mass (u k)).toReal ≤ N * D := by nlinarith
    have one := family_weight_bound_of_mass_estimate (R := N * R) hν (by positivity) (r'.mono (by nlinarith))
      (r.mono (by nlinarith)) f' f hε₀ <| by
        nlinarith [mul_le_mul_of_nonneg_left s (by positivity : (0 : ℝ) ≤ 4 * π * N * R)]
    refine (family_weight_le_of_pointwise_error le_rfl (fun _ => dist_nonneg) fun i => ?_).trans
      ((add_le_add (ih (by omega)) (add_le_add le_rfl one)).trans (by push_cast; linarith))
    have := dist_translate_scaled_sum (L.eval_bind_1 (ν i) (large_parameter_bound_add u k)) (L.eval_bind_1 (ν i) (u k))
      (large_parameter_bound_add (fun l => L.eval_bind_1 (ν i) (u l)) k) (L.eval_bind_1 (ν i) (u k))
    rw [dist_self, add_zero] at this
    simp only [large_parameter_bound_add]
    linarith [dist_triangle (L.eval_bind_1 (ν i) (large_parameter_bound_add u k ⊞₂ u k))
      (L.eval_bind_1 (ν i) (large_parameter_bound_add u k) ⊞₂ L.eval_bind_1 (ν i) (u k))
      (large_parameter_bound_add (fun l => L.eval_bind_1 (ν i) (u l)) k ⊞₂ L.eval_bind_1 (ν i) (u k))]

theorem average_filtration_mass_bound (hν : IntegralZeroSetBounds ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, filtration_level_condition (u l) R ∧ L.filtration_mass (u l) ≠ ∞ ∧ (L.filtration_mass (u l)).toReal ≤ D) {N : ℕ} (hN : 0 < N)
    (hε₀ : 0 ≤ ε) (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) :
    L.filtration_mass (finite_sequence_average u N) ≠ ∞ ∧ (L.filtration_mass (finite_sequence_average u N)).toReal ≤ D ∧
    family_weight_1 (fun i => dist (L.eval_bind_1 (ν i) (finite_sequence_average u N)) (finite_sequence_average (fun l => L.eval_bind_1 (ν i) (u l)) N)) ≤ ε := by
  obtain ⟨-, f, d⟩ := filtration_mass_finite_and_le hR hu N
  have matrix_map_mul_1 := partial_family_weight_bound hν hπ hR hu hε₀ hε le_rfl
  have pos : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [finite_sequence_average, RankPreservingEvaluation.eval_bind_smul, RankPreservingEvaluation.filtration_mass_smul, dist_smul_smul_1, family_weight_nonneg_smul (NNReal.coe_nonneg _)]
  refine ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top f, ?_, ?_⟩
  · rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ pos]
  · rwa [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ pos]

end Sums

variable {W : NormalizedMeasureAction K}

theorem base_preserving_action_on_lattice (L : RankPreservingEvaluation W.M W.mass) (g : residue_coordinate_space) : ∃ Ψ : Mri_100 L.S → Mri_100 L.S,
    (∀ ζ s, L.eval_bind_1 s (Ψ ζ) = g • L.eval_bind_1 s ζ) ∧ (∀ ζ, L.filtration_mass (Ψ ζ) ≤ L.filtration_mass ζ) ∧
    (∀ ζ R, filtration_level_condition ζ R → filtration_level_condition (Ψ ζ) R) ∧
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → W.M.F) (ζ ζ' : Mri_100 L.S),
      0 ≤ ϑ → L.weighted_filtration_condition ν ϑ z ζ → L.weighted_filtration_condition ν ϑ (fun i => g • z i) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, -, ev, dg, range, min⟩ := L.measure_bound_all_submodules (W.act.hom g) (W.act.hom g⁻¹) (W.ratio_multiplier_eq g)
    (W.ratio_multiplier_eq g⁻¹) fun A => by rw [← W.act.mul, inv_mul_cancel, W.act.one]
  exact ⟨Ψ, ev, dg, range, min⟩

variable [W.IsDense] {Γ Δ : Type} {E : characteristic_locus → Γ} {Z : characteristic_locus → Δ}

omit [Infinite K] in
theorem orbit_average_distance_bound {matrix_pair_compatible_1 : ℕ → characteristic_locus → Γ} {g : ℕ → residue_coordinate_space} (h : ResidueStabilizerSequence Z matrix_pair_compatible_1 g) (hi : Indep (matrix_pair_compatible_1 0) Z)
    {x z : W.M.F} (hN : mem_polar_cone_1 x) (hx : bou_100 (matrix_pair_compatible_1 0) x) (hz : bou_100 Z z) {N : ℕ} (hN₀ : 0 < N) :
    dist (finite_sequence_average (fun l => g l • (x ⊞₂ z)) N) z ^ 2 ≤ isi_100 (x ⊞₂ z) ^ 2 / N := by
  have fix : bou_100 (exi_114 Z (matrix_pair_compatible_1 0)) (x ⊞₂ z) := exists_uniform_witt_bound_1 (hx.mono fun _ _ e => congrArg Prod.snd e)
      (hz.mono fun _ _ e => congrArg Prod.fst e)
  have mab_100 := (orbit_average_sq_dist_le h fix).1 N hN₀
  rwa [filtration_add_independent hi (fun _ _ e => e) hN hx hz, filtration_map_eq_self hz] at mab_100

theorem rank_preserving_evaluation_bound [Fintype Γ] (L : RankPreservingEvaluation W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K}
    {ϑ π R A τ κ ε : ℝ} {x definable_exists_of_reindexing z : ι → W.M.F} {ξ : Mri_100 L.S} (hν : IntegralZeroSetBounds ν π) (hπ : 0 ≤ π)
    (theta_pos_1 : 0 ≤ ϑ) (hR : 0 ≤ R) (hE : siegel_uniformization_1 E) (hi : Indep E Z)
    (hx : ∀ i, mem_polar_cone_1 (x i) ∧ bou_100 E (x i) ∧ dist (definable_exists_of_reindexing i) (x i) ≤ τ) (hz : ∀ i, bou_100 Z (z i))
    (hA : ∀ i, isi_100 (definable_exists_of_reindexing i ⊞₂ z i) ≤ A) (h : L.weighted_filtration_condition ν ϑ (fun i => definable_exists_of_reindexing i ⊞₂ z i) ξ) (hξ : filtration_level_condition ξ R)
    {N : ℕ} (hN : 0 < N) (h_ne_zero_697 : 0 ≤ κ) (hκ : (A + τ) ^ 2 / N ≤ κ ^ 2) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * (L.filtration_mass ξ).toReal ≤ ε ^ 2) : ∃ ζ, L.filtration_mass ζ ≠ ∞ ∧
      L.period_endomorphism_algebra ν ϑ z ζ ≤ L.period_endomorphism_algebra ν ϑ (fun i => definable_exists_of_reindexing i ⊞₂ z i) ξ + A * (τ + κ + ε) + (τ + κ + ε) ^ 2 / 2 := by
  obtain ⟨matrix_pair_compatible_1, g, rfl, h_arg_7186⟩ := exists_residue_stabilizer_sequence hE hi
  choose Ψ ev dg range _ using fun l => base_preserving_action_on_lattice L (g l)
  have hτ : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2
  obtain ⟨fin, deg, fib⟩ := average_filtration_mass_bound (u := fun l => Ψ l ξ) hν hπ hR (fun l => ⟨range l ξ R hξ,
    ne_top_of_le_ne_top h.1 (dg l ξ), ENNReal.toReal_mono h.1 (dg l ξ)⟩) hN hε₀ hε
  simp only [ev, dist_comm (L.eval_bind_1 _ _)] at fib
  refine ⟨_, fin, ?_⟩
  have field_tower_derivation_property_of_uniformity : field_tower_derivation_property_of_uniformity L ν z (finite_sequence_average (fun l => Ψ l ξ) N) ≤
      field_tower_derivation_property_of_uniformity L ν (fun i => definable_exists_of_reindexing i ⊞₂ z i) ξ + (τ + κ + ε) := by
    refine (family_weight_le_of_pointwise_error (by positivity) (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add le_rfl (add_le_add le_rfl fib))
    obtain ⟨n, f, d⟩ := hx i
    have move : dist (x i ⊞₂ z i) (definable_exists_of_reindexing i ⊞₂ z i) ≤ τ := by
      simpa [dist_comm] using (dist_translate_scaled_sum (x i) (z i) (definable_exists_of_reindexing i) (z i)).trans
          (by simpa [dist_comm] using d)
    have weighted_product_bound_2 := orbit_average_distance_bound h_arg_7186 hi n f (hz i) hN
    have exists_uniform_weight_power_bound : isi_100 (x i ⊞₂ z i) ≤ A + τ := by
      linarith [size_le_dist_add_size (x i ⊞₂ z i) (definable_exists_of_reindexing i ⊞₂ z i), hA i]
    have first : dist (finite_sequence_average (fun l => g l • (x i ⊞₂ z i)) N) (z i) ≤ κ := (abs_le_of_sq_le_sq'
      (weighted_product_bound_2.trans <| (div_le_div_of_nonneg_right (pow_le_pow_left₀ (matrix_norm_nonneg _) exists_uniform_weight_power_bound 2)
        (Nat.cast_nonneg N)).trans hκ) h_ne_zero_697).2
    have second := dist_average_le (fun l => g l • (x i ⊞₂ z i)) (fun l => g l • L.eval_bind_1 (ν i) ξ) N
      (δ := τ + dist (definable_exists_of_reindexing i ⊞₂ z i) (L.eval_bind_1 (ν i) ξ)) (by positivity) fun l _ => by
        rw [_root_.dist_smul]; linarith [dist_triangle (x i ⊞₂ z i) (definable_exists_of_reindexing i ⊞₂ z i) (L.eval_bind_1 (ν i) ξ)]
    rw [dist_comm] at first
    linarith [dist_triangle4 (z i) (finite_sequence_average (fun l => g l • (x i ⊞₂ z i)) N)
      (finite_sequence_average (fun l => g l • L.eval_bind_1 (ν i) ξ) N) (L.eval_bind_1 (ν i) (finite_sequence_average (fun l => Ψ l ξ) N))]
  have G := (torsion_and_mass_bounds h theta_pos_1 hA).1
  rw [kernel_quadratic_upper_bound, kernel_quadratic_upper_bound]
  nlinarith [pow_le_pow_left₀ (family_weight_nonneg _) field_tower_derivation_property_of_uniformity 2, mul_le_mul_of_nonneg_left deg theta_pos_1,
    mul_le_mul_of_nonneg_right G (by positivity : 0 ≤ τ + κ + ε)]
end Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
