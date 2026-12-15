import P.AdmissiblePairOfWeightNonpos_M74285
import P.BilinearFormConvexLifts_M49388
import P.PrimeIdealExtensionStep_M48617
import P.LiftOfOneLe_M52542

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
private theorem scaled_pair_sum_step {j : ℕ} (x y : ReductionCompatible W (j + 1)) (A₁ A₂ : characteristic_locus → ZMod (p ^ (j + 1))) {s : ℕ} (hs : s < p) :
    scaled_pair_sum x y A₁ A₂ (ScaledFiltrationCompatibility.prime_ideal_extension_step p s) = x (homogeneous_gluing_base_change A₁ A₂ s) ⊞₂ y A₂ := by
  have e : ((s : ZMod p)).val = s := ZMod.val_cast_of_lt hs
  simp only [scaled_pair_sum, ScaledFiltrationCompatibility.prime_ideal_extension_step, Int.cast_natCast]
  have hl : homogeneous_gluing_base_change A₁ A₂ (s : ℤ) = fun ω => A₁ ω + (s : ZMod (p ^ (j + 1))) * A₂ ω := funext fun ω => by simp [homogeneous_gluing_base_change]
  simp only [projective_linear_combination, projective_cases, e, hl]

omit [Fact p.Prime] [NeZero p] [W.IsDense] in
private theorem derivation_bound_of_gauss_valuation {j n : ℕ} (hp : 1 ≤ p) (hj : j < n) {t : ℝ} (hn : n * Real.log p ≤ t ^ 2) :
    (j + 1) * Real.log p ≤ t ^ 2 := by
  have : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  have lp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  nlinarith

def filtration_pair_component (L : FiltrationBreakpoints D η l) (j : ℕ) (A₁ A₂ : characteristic_locus → ZMod (p ^ (j + 1))) (v : Fin 3) : W.M.F :=
  l.toNNReal • reduction_compatible_succ (L.G j) (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ l.toNNReal • (L.G j).up (j + 1) A₂

theorem split (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (L : FiltrationBreakpoints D η l) {j n : ℕ} (hp : 7 ≤ p) (hj : j < n) {t : ℝ}
    (hn : n * Real.log p ≤ t ^ 2) (ht : 0 ≤ t) (hθ : (nonnegative_scale_1 η l : ℝ) ≤ 2 * l) {Δ : Type} (A₁ A₂ : characteristic_locus → ZMod (p ^ (j + 1)))
    (Z : characteristic_locus → Δ) (c : Fin 3 → W.M.F) (hE : siegel_uniformization_1 (exi_114 A₁ A₂)) (hi : Indep (exi_114 A₁ A₂) Z) (hc : ∀ v, bou_100 Z (c v)) :
    dist (weighted_triple_value (nonnegative_scale_1 η l) fun v => filtration_pair_component L j A₁ A₂ v ⊞₂ c v)
      ((L.q j (homogeneous_gluing_base_change A₁ A₂ 6) ⊞₂ nonnegative_scale_3 η l • (L.G j).up (j + 1) A₂) ⊞₂ weighted_triple_value (nonnegative_scale_1 η l) c) ^ 2 ≤
        20 * l * t * isi_100 (exi_148 (weighted_triple_value (nonnegative_scale_1 η l) c)) := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hl : 0 ≤ l := by linarith [h.exists_square_decomposition_of_quartic]
  obtain ⟨S, hS, hA, hx⟩ := weighted_witt_coordinate_set_inclusion.exists_indicator_lift_1 h hG hG' (x := reduction_compatible_succ (L.G j)) (Or.inl rfl)
  obtain ⟨preserved_under_nonneg_shift, h_arg_12939⟩ := weighted_witt_coordinate_set_inclusion.real_place_mem_polar_cone h hG hq hS hA hx hE
  set x := filtration_pair_component L j A₁ A₂ with h_arg_1444
  set X := scaled_pair_sum (fun E => l.toNNReal • reduction_compatible_succ (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂
  have lt : ∀ v : Fin 3, polynomial_bound_by_sixth_power v < p := fun v => by fin_cases v <;> simp [polynomial_bound_by_sixth_power] <;> omega
  have h_loc_6820 : ∀ v : Fin 3, X (ScaledFiltrationCompatibility.prime_ideal_extension_step p (polynomial_bound_by_sixth_power v)) = x v := fun v => by
    exact scaled_pair_sum_step (fun E => l.toNNReal • reduction_compatible_succ (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂ (lt v)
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
    rw [hx₁, hc₁, ← box, ScaledFiltrationCompatibility.periodic_family_of_injective_residues (w := fun s => X s ⊞₂ c' s) (fun v => by simp only [h_loc_6820, ext]),
      ScaledFiltrationCompatibility.marked_residues_eq_projective_residues, log_height_ratio_le]
  set u₁ := int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) x 6
  set finite_index_system_data := int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) c 6
  have h_loc_20767 := (uniform_pair_iff.1 hE).2.1
  have evaluate_relation_family : bou_100 A₂ ((L.G j).up (j + 1) A₂) := (O.exists_successor_lift h hG).equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line h_loc_20767
  have fx : ∀ v, bou_100 (exi_114 A₁ A₂) (x v) := fun v => ModularMeasures.exists_uniform_witt_bound_1
    (ModularMeasures.bounded_and_zero_smul (((O.unit_lift h hG).equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 (uniformization_shear_3 hE _)).1).mono
      (observable_relation_glue (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.snd e) _)) _) (ModularMeasures.bounded_and_zero_smul (evaluate_relation_family.mono fun _ _ e => congrArg Prod.snd e) _)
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
  have h_loc_20774 : ∀ {y : ReductionCompatible W (j + 1)}, EquivariantFiltrationAssignment y → Le y (witt_lift_matrix_condition W) → ∀ E, siegel_uniformization_1 E → isi_100 (y E) ≤ t := fun hy hle E hle_121 =>
    (integral_le_sqrt_log_card hy hle hle_121).trans (by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      push_cast
      exact (Real.sqrt_le_sqrt exh_100).trans (Real.sqrt_sq ht).le)
  have mem_succ_of_bounded_iteration : ∀ v, isi_100 (x v) ≤ 2 * l * t := fun v => by
    refine (ModularMeasures.uniformization_weighted_bound _ _).trans ?_
    rw [gauss_valuation_smul, gauss_valuation_smul, Real.coe_toNNReal _ hl]
    have a := h_loc_20774 (O.unit_lift h hG).equivariant_filtration_assignment_of_approx (by simpa using (O.unit_lift h hG).le) _ (uniform_pair_iff.1 (uniformization_shear_3 hE (polynomial_bound_by_sixth_power v))).1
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
  refine ⟨⟨⟨(O.unit_lift h hG).equivariant_filtration_assignment_of_approx, hG.equivariant_filtration_assignment_of_approx, hq.equivariant_filtration_assignment_of_approx⟩, ⟨by simpa using (O.unit_lift h hG).le, prime_reduction_bound.indicator_transform_le_smul L j, hq.le⟩,
    fun A₁ A₂ Z c hE hi hc => ?_⟩, nm, h_arg_7206⟩
  have e := prime_reduction_bound.split h L hN.place_mul_norm_pow_le_one hj hN.exists_uniform_residue_bound.1 (by linarith [hN.exists_uniform_residue_bound.2.1]) (by exact_mod_cast hN.le.1)
    A₁ A₂ Z c hE hi hc
  simpa only [prime_reduction_bound.filtration_pair_component, hl] using e

end w_arith.E.PrimePowerResidues
