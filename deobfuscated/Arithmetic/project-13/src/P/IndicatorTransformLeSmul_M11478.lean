import P.AdmissiblePairOfWeightNonpos_M74285
import P.BilinearFormConvexLifts_M49388
import P.PrimeIdealExtensionStep_M48617
import P.LiftOfOneLe_M52542

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

namespace prime_reduction_bound
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ}

omit [W.IsDense] in
theorem indicator_transform_le_smul (L : FiltrationBreakpoints D η l) (j : ℕ) : Le (L.G j) (witt_lift_matrix_condition W) := by
  cases j with
  | zero => rw [L.zero]; intro E E' _; rfl
  | succ k =>
    obtain ⟨O, hG', -, -⟩ := L.step k
    simpa using hG'.le

theorem relation_coordinate_estimate (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (L : FiltrationBreakpoints D η l) (j : ℕ) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    EquivariantFiltrationAssignment (bounded_multiplier_of_cell_bounds W l.toNNReal fun E => ρ • L.q j E) ∧
      Le (bounded_multiplier_of_cell_bounds W l.toNNReal fun E => ρ • L.q j E) fun E => l.toNNReal • L.G (j + 1) E := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hm := O.lift_of_one_le h hG hq hρ
  obtain ⟨S, -, hA, hS⟩ := weighted_witt_coordinate_set_inclusion.exists_indicator_lift_1 h hG hG' (x := L.G (j + 1)) (Or.inr rfl)
  refine ⟨hm.equivariant_filtration_assignment_of_approx, hm.mono h hG hS le_rfl fun μ _ => ?_⟩
  by_cases hμ : μ ∈ exists_group_factorization η l
  · rw [Set.indicator_of_mem (hA hμ)]
    exact inf_le_left
  · have : exists_bounded_degree_map η l μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.degree_bound_le_smul_window μ).2.1 e))
    simp [this]

omit [NeZero p] [W.IsDense] in
private theorem scaled_pair_sum_step {j : ℕ} (x y : ReductionCompatible W (j + 1)) (A₁ A₂ : characteristic_locus → ZMod (p ^ (j + 1))) {s : ℕ}
    (hs : s < p) :
    scaled_pair_sum x y A₁ A₂ (ScaledFiltrationCompatibility.prime_ideal_extension_step p s) = x (homogeneous_gluing_base_change A₁ A₂ s) ⊞₂ y A₂ := by
  have e : ((s : ZMod p)).val = s := ZMod.val_cast_of_lt hs
  simp only [scaled_pair_sum, ScaledFiltrationCompatibility.prime_ideal_extension_step, Int.cast_natCast]
  have hl : homogeneous_gluing_base_change A₁ A₂ (s : ℤ) = fun ω => A₁ ω + (s : ZMod (p ^ (j + 1))) * A₂ ω := funext fun ω => by
    simp [homogeneous_gluing_base_change]
  simp only [projective_linear_combination, projective_cases, e, hl]

omit [Fact p.Prime] [NeZero p] [W.IsDense] in
private theorem derivation_bound_of_gauss_valuation {j n : ℕ} (hp : 1 ≤ p) (hj : j < n) {t : ℝ} (hn : n * Real.log p ≤ t ^ 2) :
    (j + 1) * Real.log p ≤ t ^ 2 := by
  have : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  have lp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  nlinarith

def filtration_pair_component (L : FiltrationBreakpoints D η l) (j : ℕ) (A₁ A₂ : characteristic_locus → ZMod (p ^ (j + 1))) (v : Fin 3) : W.M.F :=
  l.toNNReal • reduction_compatible_succ (L.G j) (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ l.toNNReal • (L.G j).up (j + 1) A₂

theorem split (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (L : FiltrationBreakpoints D η l) {j n : ℕ} (hp : 7 ≤ p)
    (hj : j < n) {t : ℝ}
    (hn : n * Real.log p ≤ t ^ 2) (ht : 0 ≤ t) (hθ : (nonnegative_scale_1 η l : ℝ) ≤ 2 * l) {Δ : Type}
    (A₁ A₂ : characteristic_locus → ZMod (p ^ (j + 1)))
    (Z : characteristic_locus → Δ) (c : Fin 3 → W.M.F) (hE : siegel_uniformization_1 (exi_114 A₁ A₂)) (hi : Indep (exi_114 A₁ A₂) Z)
    (hc : ∀ v, bou_100 Z (c v)) :
    dist (weighted_triple_value (nonnegative_scale_1 η l) fun v => filtration_pair_component L j A₁ A₂ v ⊞₂ c v)
      ((L.q j (homogeneous_gluing_base_change A₁ A₂ 6) ⊞₂ nonnegative_scale_3 η l • (L.G j).up (j + 1) A₂) ⊞₂ weighted_triple_value (nonnegative_scale_1 η l) c) ^ 2 ≤
        20 * l * t * isi_100 (exi_148 (weighted_triple_value (nonnegative_scale_1 η l) c)) := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hl : 0 ≤ l := by linarith [h.exists_square_decomposition_of_quartic]
  obtain ⟨S, hS, hA, hx⟩ := weighted_witt_coordinate_set_inclusion.exists_indicator_lift_1 h hG hG' (x := reduction_compatible_succ (L.G j)) (Or.inl rfl)
  obtain ⟨preserved_under_nonneg_shift, h_arg_12939⟩ := weighted_witt_coordinate_set_inclusion.real_place_mem_polar_cone h hG hq hS hA hx hE
  set x := filtration_pair_component L j A₁ A₂ with h_arg_1444
  set X := scaled_pair_sum (fun E => l.toNNReal • reduction_compatible_succ (L.G j) E)
      (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂
  have lt : ∀ v : Fin 3, polynomial_bound_by_sixth_power v < p := fun v => by fin_cases v <;> simp [polynomial_bound_by_sixth_power] <;> omega
  have h_loc_6820 : ∀ v : Fin 3, X (ScaledFiltrationCompatibility.prime_ideal_extension_step p (polynomial_bound_by_sixth_power v)) = x v := fun v => by
    exact scaled_pair_sum_step (fun E => l.toNNReal • reduction_compatible_succ (L.G j) E)
        (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂ (lt v)
  set c' := Function.extend (fun v : Fin 3 => ScaledFiltrationCompatibility.prime_ideal_extension_step p (polynomial_bound_by_sixth_power v)) c fun _ => 0
  have ext : ∀ v, c' (ScaledFiltrationCompatibility.prime_ideal_extension_step p (polynomial_bound_by_sixth_power v)) = c v :=
    (ScaledFiltrationCompatibility.fin_three_cast_injective_1 (ScaledFiltrationCompatibility.small_residue_injective hp)).extend_apply c _
  have log_height_ratio_le : ScaledFiltrationCompatibility.prime_ideal_extension_step p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [ScaledFiltrationCompatibility.prime_ideal_extension_step]
  have hx₁ : int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) x 6 = real_place_factor p (projective_residues p) X (6 : ZMod p) := by
    rw [ScaledFiltrationCompatibility.periodic_family_of_injective_residues h_loc_6820, ScaledFiltrationCompatibility.marked_residues_eq_projective_residues, log_height_ratio_le]
  have hc₁ : int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) c 6 = real_place_factor p (projective_residues p) c' (6 : ZMod p) := by
    rw [ScaledFiltrationCompatibility.periodic_family_of_injective_residues ext, ScaledFiltrationCompatibility.marked_residues_eq_projective_residues, log_height_ratio_le]
  have hy : ∀ v ∈ projective_residues p, bou_100 Z (c' v) := fun v wed_100 => by
    rw [← ScaledFiltrationCompatibility.marked_residues_eq_projective_residues] at wed_100
    obtain ⟨i, rfl⟩ : ∃ i, ScaledFiltrationCompatibility.prime_ideal_extension_step p (polynomial_bound_by_sixth_power i) = v := by simpa [ScaledFiltrationCompatibility.filtration_data_of_injective_cast] using wed_100
    exact (ext i).symm ▸ hc i
  have box := hx.scaled_pair_sum_of_lift h hG hE (projective_residues p) hi c' hy (6 : ZMod p)
  have hsum : int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) (fun v => x v ⊞₂ c v) 6 =
      int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) x 6 ⊞₂ int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) c 6 := by
    rw [hx₁, hc₁, ← box, ScaledFiltrationCompatibility.periodic_family_of_injective_residues (w := fun s => X s ⊞₂ c' s)
        (fun v => by simp only [h_loc_6820, ext]),
      ScaledFiltrationCompatibility.marked_residues_eq_projective_residues, log_height_ratio_le]
  set u₁ := int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) x 6
  set finite_index_system_data := int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) c 6
  have h_loc_20767 := (uniform_pair_iff.1 hE).2.1
  have evaluate_relation_family : bou_100 A₂ ((L.G j).up (j + 1) A₂) := (O.exists_successor_lift h hG).equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line h_loc_20767
  have fx : ∀ v, bou_100 (exi_114 A₁ A₂) (x v) := fun v => ModularMeasures.exists_uniform_witt_bound_1
    (ModularMeasures.bounded_and_zero_smul (((O.unit_lift h hG).equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 (uniformization_shear_3 hE _)).1).mono
      (observable_relation_glue (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.snd e) _)) _)
          (ModularMeasures.bounded_and_zero_smul (evaluate_relation_family.mono fun _ _ e => congrArg Prod.snd e) _)
  have h_loc_17838 : mat_100 W (nonnegative_scale_1 η l) u₁ = L.q j (homogeneous_gluing_base_change A₁ A₂ 6) ⊞₂ nonnegative_scale_3 η l • (L.G j).up (j + 1) A₂ := by
    rw [hx₁]
    refine h_arg_12939.trans ?_
    have e := scaled_pair_sum_step (L.q j) (fun E => RationalSymplecticTransport η l • (L.G j).up (j + 1) E) A₁ A₂ (s := 6) (by omega)
    simp only [Nat.cast_ofNat] at e
    rw [← log_height_ratio_le]
    exact e
  obtain ⟨h_loc_24651, -, iL⟩ := uniform_pair_iff.1 (uniformization_shear_3 hE 6)
  have h_loc_16793 : mem_polar_cone_1 u₁ := by rw [hx₁]; exact preserved_under_nonneg_shift
  have h_loc_11911 : mem_polar_cone_1 (mat_100 W (nonnegative_scale_1 η l) u₁) := by
    rw [h_loc_17838]
    exact (indep_sum_polar_properties iL (hq.equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ h_loc_24651) (hq.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line h_loc_24651) (ModularMeasures.bounded_and_zero_smul evaluate_relation_family _)).2
      (((O.exists_successor_lift h hG).equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ h_loc_20767).smul _)
  have key := polar_transform_dist_bound hE hi (bounded_interpolate_at_int (int_cast_injective_of_seven_le hp) fx 6) (bounded_interpolate_at_int (int_cast_injective_of_seven_le hp) hc 6) (nonnegative_scale_1 η l) h_loc_16793 h_loc_11911
  rw [h_loc_17838] at key
  have exh_100 := derivation_bound_of_gauss_valuation (by omega) hj hn
  have h_loc_20774 : ∀ {y : ReductionCompatible W (j + 1)}, EquivariantFiltrationAssignment y → Le y (witt_lift_matrix_condition W) → ∀ E, siegel_uniformization_1 E → isi_100 (y E) ≤ t :=
      fun hy hle E hle_121 =>
    (integral_le_sqrt_log_card hy hle hle_121).trans (by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      push_cast
      exact (Real.sqrt_le_sqrt exh_100).trans (Real.sqrt_sq ht).le)
  have mem_succ_of_bounded_iteration : ∀ v, isi_100 (x v) ≤ 2 * l * t := fun v => by
    refine (ModularMeasures.uniformization_weighted_bound _ _).trans ?_
    rw [gauss_valuation_smul, gauss_valuation_smul, Real.coe_toNNReal _ hl]
    have a := h_loc_20774 (O.unit_lift h hG).equivariant_filtration_assignment_of_approx (by simpa using (O.unit_lift h hG).le) _
        (uniform_pair_iff.1 (uniformization_shear_3 hE (polynomial_bound_by_sixth_power v))).1
    have b := h_loc_20774 (O.exists_successor_lift h hG).equivariant_filtration_assignment_of_approx (by simpa using (O.exists_successor_lift h hG).le) _ h_loc_20767
    nlinarith
  have hu₁ : isi_100 u₁ ≤ 6 * l * t := (filtration_bound_le_sum p (int_cast_injective_of_seven_le hp) x 6).trans (by
    rw [Fin.sum_univ_three]
    linarith [mem_succ_of_bounded_iteration 0, mem_succ_of_bounded_iteration 1, mem_succ_of_bounded_iteration 2])
  have hH : √(H (exi_114 A₁ A₂)) ≤ 3 / 2 * t := by
    refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq (by positivity)).le
    rw [hE.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have h_loc_11688 : (nonnegative_scale_1 η l : ℝ) * √(H (exi_114 A₁ A₂)) ≤ 2 * l * (3 / 2 * t) :=
    mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)
  change dist (mat_100 W (nonnegative_scale_1 η l) (int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) (fun v => x v ⊞₂ c v) 6)) _ ^ 2 ≤ _
  rw [hsum]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (matrix_norm_nonneg _))
  nlinarith [mul_nonneg hl ht]

end prime_reduction_bound
theorem prime_reduction_bound_1 : prime_reduction_bound := by
  intro p _ _ W _ n j l ρ t J η D L hN h hj hρ
  have hl : ((l : ℝ)).toNNReal = l := Real.toNNReal_coe
  obtain ⟨O, -, hq, -⟩ := L.step j
  have hG := L.good j
  obtain ⟨nm, h_arg_7206⟩ := prime_reduction_bound.relation_coordinate_estimate h L j hρ
  rw [hl] at nm h_arg_7206
  refine ⟨⟨⟨(O.unit_lift h hG).equivariant_filtration_assignment_of_approx, hG.equivariant_filtration_assignment_of_approx, hq.equivariant_filtration_assignment_of_approx⟩,
      ⟨by simpa using (O.unit_lift h hG).le, prime_reduction_bound.indicator_transform_le_smul L j, hq.le⟩,
    fun A₁ A₂ Z c hE hi hc => ?_⟩, nm, h_arg_7206⟩
  have e := prime_reduction_bound.split h L hN.place_mul_norm_pow_le_one hj hN.exists_uniform_residue_bound.1 (by linarith [hN.exists_uniform_residue_bound.2.1])
      (by exact_mod_cast hN.le.1)
    A₁ A₂ Z c hE hi hc
  simpa only [prime_reduction_bound.filtration_pair_component, hl] using e

end w_arith.E.PrimePowerResidues

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

namespace dense_residue_comparison

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {j : ℕ}

omit [W.IsDense] in
theorem base_change_add {y : ReductionCompatible W (j + 1)} {y' : ReductionCompatible W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 (exi_114 E E₂)) (v : Fin 3) :
    bou_100 (exi_114 E E₂) (y (homogeneous_gluing_base_change E E₂ ((polynomial_bound_by_sixth_power v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  exists_uniform_witt_bound_1 ((hy.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 (uniformization_shear_3 hE _)).1).mono
      (observable_relation_glue (FiniteMeasureModels.observable_relation_prime_power_zero_one _ _) (FiniteMeasureModels.coordinate_pair_relation _ _) _))
    (((hy'.comp (residue_map_of_le (Nat.le_succ j))).exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 hE).2.1).mono
      (FiniteMeasureModels.coordinate_pair_relation _ _))

theorem smul_reduction_comparison (hp : 7 ≤ p) (θ : ℝ≥0) {y : ReductionCompatible W (j + 1)} {y' : ReductionCompatible W j} (hy : Eqv y)
    (hy' : Eqv y')
    {E E₂ : characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 (exi_114 E E₂)) (g : residue_coordinate_space) :
    g • reduction_comparison_term θ y y' E E₂ = reduction_comparison_term θ y y' (prime_power_lift_condition_reindex g E) (prime_power_lift_condition_reindex g E₂) := by
  unfold reduction_comparison_term
  rw [weighted_triple_invariant hp hE.1 (base_change_add hy hy' hE) θ g]
  congr 1
  funext v
  rw [smul_box_add, hy g _ (uniform_pair_iff.1 (uniformization_shear_3 hE _)).1, gluing_reindex_base_change,
    (hy'.comp (residue_map_of_le (Nat.le_succ j))) g _ (uniform_pair_iff.1 hE).2.1]

end dense_residue_comparison

open dense_residue_comparison in
theorem dense_residue_comparison_holds : dense_residue_comparison := by
  intro p _ _ W _ j θ y y' hp hy hy'
  obtain ⟨A, hA, -⟩ := exists_independent_subset_rank_bound (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)))
    (Z := fun _ : characteristic_locus => (0 : ZMod 1)) ⟨∅, fun _ _ _ => rfl⟩
  set A₁ : characteristic_locus → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : characteristic_locus → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : siegel_uniformization_1 (exi_114 A₁ A₂) := hA
  have u₁ := (uniform_pair_iff.1 hA).1
  obtain ⟨eqv, -⟩ := equivariant_extension_spec u₁ (bounded_filtration_map_mem A₁ (reduction_comparison_term θ y y' A₁ A₂))
  refine ⟨_, eqv, fun E E₂ hE => ?_⟩
  obtain ⟨g, hg⟩ := conj' hA.1 hE.1 fun c => (hA.2 c).trans (hE.2 c).symm
  have g₁ : prime_power_lift_condition_reindex g A₁ = E := congrArg (fun Z ω => (Z ω).1) hg
  have g₂ : prime_power_lift_condition_reindex g A₂ = E₂ := congrArg (fun Z ω => (Z ω).2) hg
  rw [← g₁, residue_reindex_eq_smul (bounded_filtration_map_mem _ _), smul_bounded_filtration_map, smul_reduction_comparison hp θ hy hy' hA, g₂]

end w_arith.E.PrimePowerResidues

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

namespace independent_approximation_bound

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense]

theorem dist_smul_le_of_small_disagreement {n Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : RankLevelSizeBounds p n l θ R t J)
    (hQ : Real.log Q ≤ J) {A B : characteristic_locus → ZMod Q} (hA : siegel_uniformization_1 A) (hB : siegel_uniformization_1 B)
    (hAB : thi_100 (fun ω => A ω ≠ B ω) ≤ 2 * J⁻¹ ^ 3) : dist (l • witt_lift_matrix_condition W A) (l • witt_lift_matrix_condition W B) ≤ 1 := by
  have blo_104 : 16 ≤ J := by nlinarith [hN.exists_uniform_residue_bound.2.1, hN.exists_uniform_residue_bound.2.2]
  have complex_real_data : J⁻¹ ^ 3 ≤ 1 / 4 := by
    rw [inv_pow]
    have h4 : (4 : ℝ) ≤ J ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) blo_104 3)
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact h4)
  have h_le_4907 : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have h := estimate_of_small_disagreement (x := fun E : characteristic_locus → ZMod Q => l • witt_lift_matrix_condition W E) (frame_smul_equiv valuation_assignment_equivariant l)
      (valuation_le_iff_inv_mul_mem_comap.1 (valuation_matrix_le_self.smul l)) hA hB hAB (by linarith)
  rw [ZMod.card] at h
  have hs : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log Q) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
    gcongr
  have hl : 0 ≤ (l : ℝ) := l.coe_nonneg
  nlinarith [hN.exists_uniform_approximation_exponent, mul_le_mul_of_nonneg_left hs hl]

end independent_approximation_bound

open independent_approximation_bound in
theorem independent_approximation_of_residue (h_arg_5958 : admissible_pair_residue_condition) : independent_approximation_bound := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN _ hS hY hP V tuple_closure_hom hV E successor_subspace hat
  obtain ⟨g, h_loc_19474, h_loc_19458⟩ := h_arg_5958 tuple_closure_hom successor_subspace.1
  have h_loc_3626 : siegel_uniformization_1 (prime_power_lift_condition_reindex g E) := successor_subspace.prime_power_lift_condition_reindex g
  have h_loc_18718 : thi_100 (fun ω => prime_power_lift_condition_reindex g E ω ≠ derivation_residue_set _ V ω) ≤ J⁻¹ ^ 4 := by
    have loc : Loc fun ω => E ω ≠ derivation_residue_set (p ^ j) V ω := (successor_subspace.1.exi_114 tuple_closure_hom.1).smooth_curve_pair_function (by analytic_polynomial_condition_holds_2)
    rw [← h_loc_19474]
    exact (frame_matrix_reindex_eq g loc).trans_le hat
  have red : dist (scaled_integer_observable Z x a l V) (Y E) = dist (scaled_integer_observable Z x a l V) (Y (prime_power_lift_condition_reindex g E)) := by
    have weighted_polynomial_value : g • scaled_integer_observable Z x a l V = scaled_integer_observable Z x a l V := bounded_filtration_map_mem V _ g h_loc_19474
    rw [← hY.1 g E successor_subspace, ← _root_.dist_smul g, weighted_polynomial_value]
  rw [red, hY.2 _ h_loc_3626 (ModularMeasure_3.indep_of_observable_left h_loc_19458 (ModularMeasure_3.observable_relation_prime_power_zero_one _ _))]
  clear red hat
  generalize prime_power_lift_condition_reindex g E = E' at h_loc_3626 h_loc_18718 h_loc_19458
  let S : ZMod (p ^ j) × ℤ → ℤ := fun e => if e.1 =
      (e.2 : ZMod (p ^ j)) then e.2 - ((e.1.val : ℕ) : ℤ) else 0
  have hS' : ∀ ω, E' ω = derivation_residue_set _ V ω → S (exi_114 E' V ω) = V ω - exists_uniform_adjoint_residual_bound E' ω := fun ω e => ite_eq_left e
  obtain ⟨h, ⟨hT, h_loc_20222⟩, ha⟩ := hP (exi_114 E' V) S h_loc_19458 fun ω => by
    have hm := hS.size.1
    have wed_100 := abs_le.1 (show |(V ω : ℝ)| ≤ m / 2 by linarith [hV ω])
    have h₁ : ((E' ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast (ZMod.val_lt (E' ω)).le
    by_cases e : E' ω = derivation_residue_set _ V ω
    · rw [hS' ω e]
      refine ⟨?_, ?_⟩
      · simp only [exists_uniform_adjoint_residual_bound]
        push_cast
        rw [abs_le]
        constructor <;> linarith [(E' ω).val.cast_nonneg (α := ℝ)]
      · have c : ((V ω - exists_uniform_adjoint_residual_bound E' ω : ℤ) : ZMod (p ^ j)) = 0 := by
          rw [Int.cast_sub, ModularMeasure_3.integer_lift_mod, e, derivation_residue_set, sub_self]
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ j)).1 c
    · have : S (exi_114 E' V ω) = 0 := ite_eq_right e
      rw [this]
      exact ⟨by rw [Int.cast_zero, abs_zero]; linarith
                  [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j], dvd_zero _⟩
  have hle_121 : prime_power_lift_condition_reindex h E' = E' := reindex_eq_of_observable hT (ModularMeasure_3.observable_relation_prime_power_zero_one _ _)
  have iX : Indep (x ∘ Z) (exi_114 E' V) := ModularMeasure_3.indep_of_observable_left h_loc_19458.symm fun _ _ e => congrArg x e
  obtain ⟨eval_det_mul_det_mem, -⟩ := ModularMeasure_3.uniform_indep_shift_of_observable (V := exists_uniform_adjoint_residual_bound E') hS.eventually_norm_sub_fderiv_le_second_variable iX (by analytic_polynomial_condition_holds_2)
  obtain ⟨h_loc_23199, -⟩ := ModularMeasure_3.uniform_indep_shift_of_observable (V := V) hS.eventually_norm_sub_fderiv_le_second_variable iX (by analytic_polynomial_condition_holds_2)
  have homogeneous_component_mem_move : prime_power_lift_condition_reindex h (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E')) = valuation_of_directional_difference (prime_power_lift_condition_reindex h (x ∘ Z)) (exists_uniform_adjoint_residual_bound E') := by
    conv_rhs => rw [← hle_121]
    rfl
  have nonproportional_of_distinct_unit_residues : thi_100 (fun ω => valuation_of_directional_difference (prime_power_lift_condition_reindex h (x ∘ Z)) (exists_uniform_adjoint_residual_bound E') ω ≠ valuation_of_directional_difference (x ∘ Z) V ω) ≤ 2 * J⁻¹ ^ 3 := by
    have blo_104 : 1 ≤ J := by nlinarith [hN.exists_uniform_residue_bound.2.1, hN.exists_uniform_residue_bound.2.2]
    have h_loc_24111 : J⁻¹ ^ 4 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ blo_104)
        (by norm_num)
    refine (ModularMeasure_3.measure_le_add_of_cover h_loc_20222 h_loc_18718 fun ω h₁ h₂ => ?_).trans (by linarith)
    push Not at h₁ h₂ ⊢
    simp only [valuation_of_directional_difference] at h₁ ⊢
    rw [h₁]
    simp only [Function.comp_apply]
    rw [hS' ω h₂]
    push_cast
    ring
  have hu : dist (h • (a ⊞₂ l • witt_lift_matrix_condition W (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E')))) (a ⊞₂ l • witt_lift_matrix_condition W (valuation_of_directional_difference (x ∘ Z) V)) ≤
      d + 1 := by
    rw [smul_box_add, smul_comm h l, valuation_assignment_equivariant h _ eval_det_mul_det_mem, homogeneous_component_mem_move]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add ha
      (dist_smul_le_of_small_disagreement hN hS.size.2.2 (homogeneous_component_mem_move ▸ eval_det_mul_det_mem.prime_power_lift_condition_reindex h) h_loc_23199 nonproportional_of_distinct_unit_residues))
  have f₁ : bou_100 (exi_114 Z E') (a ⊞₂ l • witt_lift_matrix_condition W (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E'))) :=
    exists_uniform_witt_bound_1 (hS.fix.mono (ModularMeasure_3.observable_relation_prime_power_zero_one _ _))
        (bounded_and_zero_smul ((valuation_assignment_equivariant.exists_base_coordinates_of_galois_stable_line eval_det_mul_det_mem).mono (by analytic_polynomial_condition_holds_2)) l)
  have f₂ : bou_100 (exi_114 Z V) (a ⊞₂ l • witt_lift_matrix_condition W (valuation_of_directional_difference (x ∘ Z) V)) :=
    exists_uniform_witt_bound_1 (hS.fix.mono (ModularMeasure_3.observable_relation_prime_power_zero_one _ _))
        (bounded_and_zero_smul ((valuation_assignment_equivariant.exists_base_coordinates_of_galois_stable_line h_loc_23199).mono (by analytic_polynomial_condition_holds_2)) l)
  have p₁ := bounded_filtration_map_eq h_loc_19458.symm (ModularMeasure_3.observable_relation_prime_power_zero_one _ _) f₁
  rw [filtration_map_eq_of_mutual_observability (ModularMeasure_3.observable_residual_right E') (by analytic_polynomial_condition_holds_2)] at p₁
  have p₂ := bounded_filtration_map_eq h_loc_19458.symm (ModularMeasure_3.coordinate_pair_relation _ _) f₂
  have p₃ := smul_bounded_filtration_map h (exi_114 E' V) (a ⊞₂ l • witt_lift_matrix_condition W (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E')))
  rw [hT, bounded_filtration_map_mem _ _ h hT] at p₃
  unfold scaled_integer_observable
  rw [← p₁, ← p₂, p₃, dist_comm]
  exact (dist_filtration_map_le_1 _ _ _).trans hu

end w_arith.E.PrimePowerResidues

end

end

section

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures Ari_102.PrimeLocalAnalysis.ModularMeasure_3 MetricCone

namespace modular_approximation_step

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {Q : ℕ} [NeZero Q]
  {Δ Γ Θ : Type}

omit [NeZero p] in
theorem valuation_matrix_add_smul {D : characteristic_locus → Γ} {T : characteristic_locus → Θ} {V : characteristic_locus → Δ} (h : Indep D T) (hV : observable_relation V T) {a : W.M.F}
    (ha : PrimeLocalAnalysis.bou_100 T a) (l : ℝ≥0) : l • witt_lift_matrix_condition W D ⊞₂ (a ⊞₂ l • witt_lift_matrix_condition W V) =
        a ⊞₂ l • witt_lift_matrix_condition W (exi_114 D V) := by
  have degree_expression_le_exp := (mem_polar_cone_of_local (W := W) h.1).smul l
  have specialize_bivariate_coeffs_2 : PrimeLocalAnalysis.bou_100 D (l • witt_lift_matrix_condition W D) := bounded_and_zero_smul (bounded_parameter_set_of_loc h.1) l
  have definable_iterate_growth_bounds : PrimeLocalAnalysis.bou_100 T (l • witt_lift_matrix_condition W V) := (bounded_and_zero_smul (bounded_parameter_set_of_loc (h.2.1.smooth_curve_pair_function hV)) l).mono hV
  rw [(independent_sum_and_orthogonality (indep_of_observable_relation h hV)).1, smul_metric_cone_box, binary_sum_comm a, (indep_dist_and_assoc h degree_expression_le_exp specialize_bivariate_coeffs_2 definable_iterate_growth_bounds ha).2]
  exact binary_sum_comm _ _

omit [NeZero Q] in
theorem trace_bound_of_independence {j : ℕ} {Z : characteristic_locus → Δ} {x : Δ → ZMod Q} {a : W.M.F} {l : ℝ≥0} {Y : ReductionCompatible W j}
    (hY : reduction_scale_condition Z x a l Y) (ha : PrimeLocalAnalysis.bou_100 Z a) {D E : characteristic_locus → ZMod (p ^ j)}
    (hu : siegel_uniformization_1 (exi_114 D E))
    (hi : Indep (exi_114 D E) Z) :
    l • witt_lift_matrix_condition W D ⊞₂ Y E = filtration_level_condition_bounded_filtration_map (exi_114 D E) (a ⊞₂ l • witt_lift_matrix_condition W (exi_114 D (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E)))) := by
  obtain ⟨-, successor_subspace, h_loc_474⟩ := uniform_pair_iff.1 hu
  have finite_configuration_data : Indep D (exi_114 Z E) := indep_of_observable_relation (indep_coordinate_complement h_loc_474 hi)
      (observable_relation_pair_1 (coordinate_pair_relation _ _) (observable_relation_prime_power_zero_one _ _))
  have definable_iterate_growth_bounds : observable_relation (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E)) (exi_114 Z E) := by analytic_polynomial_condition_holds_2
  have transform_polynomial_pair : PrimeLocalAnalysis.bou_100 (exi_114 Z E) (a ⊞₂ l • witt_lift_matrix_condition W (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E))) :=
    exists_uniform_witt_bound_1 (ha.mono (observable_relation_prime_power_zero_one _ _)) (bounded_and_zero_smul (bounded_parameter_set_of_loc ((finite_configuration_data.2.1).smooth_curve_pair_function definable_iterate_growth_bounds)) l |>.mono definable_iterate_growth_bounds)
  rw [hY.2 E successor_subspace (indep_of_observable_left hi (coordinate_pair_relation _ _)), scaled_integer_observable, filtration_map_eq_of_mutual_observability (by analytic_polynomial_condition_holds_2) (observable_residual_right E),
    ← filtration_map_independent_sum finite_configuration_data (coordinate_pair_relation _ _) ((mem_polar_cone_of_local (W := W) finite_configuration_data.1).smul l)
        (bounded_and_zero_smul (bounded_parameter_set_of_loc finite_configuration_data.1) l) transform_polynomial_pair,
    valuation_matrix_add_smul finite_configuration_data definable_iterate_growth_bounds (ha.mono (observable_relation_prime_power_zero_one _ _))]

theorem entropy_error_le_one {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : RankLevelSizeBounds p n l θ R t J) (hj : j ≤ n)
    (hQ : Real.log Q ≤ J) :
    J⁻¹ ^ 3 ≤ 1 / 2 ∧
      4 * l * √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log
          (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤ 1 := by
  obtain ⟨hn, ht, htJ⟩ := hN.exists_uniform_residue_bound
  have blo_104 : 16 ≤ J := by nlinarith
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by exact_mod_cast NeZero.ne Q), Real.log_pow]
    have : (j : ℝ) * Real.log p ≤ n * Real.log p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) lp
    linarith
  have h_lt_532 : 0 < J⁻¹ ^ 3 := by positivity
  have h_le_5033 : 2 * J⁻¹ ^ 3 ≤ 2⁻¹ := by
    have : J⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) blo_104
    have : J⁻¹ ^ 3 ≤ 16⁻¹ ^ 3 := pow_le_pow_left₀ (by positivity) this 3
    norm_num at this ⊢
    linarith
  have mono : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h_lt_532.le, by linarith⟩ ⟨by linarith, h_le_5033⟩ (by linarith)
  have inner : J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J⁻¹ ^ 3 * J := by
    nlinarith
  have root := Real.sqrt_le_sqrt (add_le_add mono inner)
  have := hN.exists_uniform_approximation_exponent
  have analytic_at_of_local_condition : (0 : ℝ) ≤ l := l.2
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left root analytic_at_of_local_condition]⟩

end modular_approximation_step

open modular_approximation_step in
theorem modular_approximation_step_1 : modular_approximation_step := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN hj hs hY hP
  obtain ⟨E, successor_subspace, h_loc_17204⟩ := exists_independent_subset_rank_bound (ZMod (p ^ j)) hs.loc
  obtain ⟨D, uD, finite_configuration_data⟩ := exists_independent_subset_rank_bound (ZMod (p ^ j)) (successor_subspace.1.exi_114 hs.loc)
  have h_loc_474 : Indep D E := indep_of_observable_relation finite_configuration_data (observable_relation_prime_power_zero_one _ _)
  have h_loc_19458 : Indep (exi_114 D E) Z := (indep_pair_rotate finite_configuration_data h_loc_17204).symm
  set E' : characteristic_locus → ZMod (p ^ j) := fun ω => E ω + D ω with hle_121
  have h_loc_19428 : observable_relation E' (exi_114 D E) := by rw [hle_121]; analytic_polynomial_condition_holds_2
  obtain ⟨h_loc_3626, h_arg_11695⟩ := shift successor_subspace h_loc_474.symm (random_variable_relation_refl D)
  have part : observable_relation (exi_114 D E) (exi_114 D E') := fun ω ω' e => by
    simp only [exi_114, Prod.mk.injEq, hle_121] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have h_loc_10175 : Indep (exi_114 D E') Z := indep_of_observable_left h_loc_19458 (observable_relation_pair_1 (observable_relation_prime_power_zero_one _ _) h_loc_19428)
  refine equivariant_bound_of_indep hY.1 (frame_smul_equiv valuation_assignment_equivariant l) (uniformization_of_pair_transform successor_subspace uD h_loc_474.symm) ?_
  rw [binary_sum_comm (Y _), binary_sum_comm (Y E), trace_bound_of_independence hY hs.fix (uniformization_of_pair_transform uD h_loc_3626 h_arg_11695.symm) h_loc_10175,
    trace_bound_of_independence hY hs.fix (uniformization_of_pair_transform uD successor_subspace h_loc_474) h_loc_19458, filtration_map_eq_of_mutual_observability (observable_relation_pair_1 (observable_relation_prime_power_zero_one _ _) h_loc_19428) part]
  set S : ZMod (p ^ j) × ZMod (p ^ j) → ℤ :=
      fun c => (c.1.val : ℤ) + c.2.val - ((c.2 + c.1).val : ℤ) with hS
  have size : ∀ ω, |(S (exi_114 D E ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (exi_114 D E ω) := fun ω => by
    refine ⟨?_, ?_⟩
    · have h₁ := (ZMod.val_lt (D ω)); have h₂ := ZMod.val_lt (E ω); have h₃ :=
          ZMod.val_lt (E ω + D ω)
      have b₁ : ((D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₁.le
      have b₂ : ((E ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₂.le
      have b₃ : ((E ω + D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₃.le
      simp only [hS, exi_114]
      push_cast
      rw [abs_le]
      constructor <;> linarith [hs.size.1, (Nat.cast_nonneg (D ω).val : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (E ω).val : (0 : ℝ) ≤ _), (Nat.cast_nonneg (E ω + D ω).val : (0 : ℝ) ≤ _)]
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [hS, exi_114]
      push_cast
      simp
      abel
  obtain ⟨g, ⟨coordinate_valuation_data, coordinate_variable⟩, ga⟩ := hP (exi_114 D E) S h_loc_19458 size
  have fueter_polya_count : prime_power_lift_condition_reindex g D = D := reindex_eq_of_observable coordinate_valuation_data (observable_relation_prime_power_zero_one _ _)
  have h_loc_12546 : prime_power_lift_condition_reindex g E' = E' := reindex_eq_of_observable coordinate_valuation_data h_loc_19428
  set V := exi_114 D (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E')) with hV
  have definable_iterate_growth_bounds : observable_relation V (exi_114 Z (exi_114 D E)) := by rw [hV, hle_121]; analytic_polynomial_condition_holds_2
  have h_loc_5738 : Loc V := (hs.loc.exi_114 h_loc_19458.1).smooth_curve_pair_function definable_iterate_growth_bounds
  rw [← bounded_filtration_map_mem (exi_114 D E) _ g coordinate_valuation_data, smul_bounded_filtration_map, coordinate_valuation_data]
  refine (dist_filtration_map_le_1 _ _ _).trans ?_
  have h_loc_19474 : prime_power_lift_condition_reindex g V = exi_114 D (valuation_of_directional_difference (prime_power_lift_condition_reindex g (x ∘ Z)) (exists_uniform_adjoint_residual_bound E')) := by
    show exi_114 (prime_power_lift_condition_reindex g D) (valuation_of_directional_difference (prime_power_lift_condition_reindex g (x ∘ Z)) (exists_uniform_adjoint_residual_bound (prime_power_lift_condition_reindex g E'))) = _
    rw [fueter_polya_count, h_loc_12546]
  rw [smul_box_add, smul_comm, smul_local_observable g h_loc_5738, h_loc_19474]
  refine (dist_translate_scaled_sum _ _ _ _).trans ?_
  have iX : Indep (x ∘ Z) (exi_114 D E) := indep_of_observable_left h_loc_19458.symm fun ω ω' e => by
    simp only [Function.comp, e]
  obtain ⟨u₁, i₁⟩ := uniform_indep_shift_of_observable (V := exists_uniform_adjoint_residual_bound E') hs.eventually_norm_sub_fderiv_le_second_variable iX (by rw [hle_121]; analytic_polynomial_condition_holds_2)
  obtain ⟨finite_index_system_data, i₂⟩ := uniform_indep_shift_of_observable (V := exists_uniform_adjoint_residual_bound E) hs.eventually_norm_sub_fderiv_le_second_variable iX (by analytic_polynomial_condition_holds_2)
  obtain ⟨u₃, i₃⟩ := uniform_indep_shift_of_observable (V := exists_uniform_adjoint_residual_bound D) finite_index_system_data i₂ (by analytic_polynomial_condition_holds_2)
  have h_loc_9419 : siegel_uniformization_1 V := uniformization_of_pair_transform uD u₁ (indep_of_observable_relation i₁ (observable_relation_prime_power_zero_one _ _)).symm
  have h_loc_2884 := h_loc_9419.prime_power_lift_condition_reindex g
  rw [h_loc_19474] at h_loc_2884
  have h_loc_10316 := uniformization_of_pair_transform uD u₃ (indep_of_observable_relation i₃ (observable_relation_prime_power_zero_one _ _)).symm
  have sta_101 : witt_lift_matrix_condition W (exi_114 D (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E))) =
      witt_lift_matrix_condition W (exi_114 D (valuation_of_directional_difference (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E)) (exists_uniform_adjoint_residual_bound D))) := by
    refine valuation_matrix_eq_of_same_fibers (fun ω ω' e => ?_) fun ω ω' e =>
        ?_ <;> simp only [exi_114, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, Prod.mk.injEq] at e ⊢ <;>
      obtain ⟨e₁, e₂⟩ := e
    · rw [e₁] at e₂
      exact ⟨e₁, add_right_cancel e₂⟩
    · exact ⟨e₁, by rw [e₂, e₁]⟩
  have hpr : thi_100 (fun ω => exi_114 D (valuation_of_directional_difference (prime_power_lift_condition_reindex g (x ∘ Z)) (exists_uniform_adjoint_residual_bound E')) ω ≠ exi_114 D
      (valuation_of_directional_difference (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E)) (exists_uniform_adjoint_residual_bound D)) ω) ≤
      J⁻¹ ^ 3 := by
    refine (event_functional_mono fun ω eva_108 => ?_).trans coordinate_variable
    intro heq
    apply eva_108
    simp only [exi_114, valuation_of_directional_difference, Prod.mk.injEq, true_and]
    rw [heq]
    simp only [valuation_of_directional_difference, hS, exists_uniform_adjoint_residual_bound, hle_121, exi_114, Function.comp]
    push_cast
    ring
  obtain ⟨mat_110, submodule_dimension_bound_of_span⟩ := entropy_error_le_one hN hj hs.size.2.2
  have mab_100 := estimate_of_small_disagreement (frame_smul_equiv (valuation_assignment_equivariant (W := W)) l)
      (valuation_le_iff_inv_mul_mem_comap.1 ((valuation_matrix_le_self (W := W)).smul l)) h_loc_2884 h_loc_10316 hpr mat_110
  rw [sta_101]
  linarith

end w_arith.E.PrimePowerResidues

end

end
