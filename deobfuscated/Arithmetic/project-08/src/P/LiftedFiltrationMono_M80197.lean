module

public import P.ExistsUniformIndepResiduePair_M47297

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.weighted_witt_coordinate_set_inclusion
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {i j n : ℕ}

def valuation_coordinate_map (h : j ≤ n) : ZMod (p ^ n) →+ ZMod (p ^ j) := AddMonoidHom.mk' (dist_le_of_rare_residue_error p j) (residue_reduction_add h)
theorem valuation_coordinate_surjective (h : j ≤ n) : Function.Surjective (valuation_coordinate_map (p := p) h) := fun y =>
  (ZMod.castHom_surjective (pow_dvd_pow p h) y).imp fun x hx => (prime_power_reduction_eq_cast_hom h x).trans hx
theorem valuation_coordinate_eq_zero_iff (h : j ≤ n) (x : ZMod (p ^ n)) : valuation_coordinate_map h x = 0 ↔ (p : ZMod (p ^ n)) ^ j ∣ x := by
  rw [← map_zero (valuation_coordinate_map h), ← sub_zero x, ← witt_reduction_eq_iff h, sub_zero]
  rfl
theorem residue_reduction_nat_cast (h : j ≤ n) (m : ℕ) : dist_le_of_rare_residue_error p j (m : ZMod (p ^ n)) = m := by rw [prime_power_reduction_eq_cast_hom h, map_natCast]

variable {E E' : characteristic_locus → ZMod (p ^ n)}
theorem uniform_reduce_prime_power (h : j ≤ n) (hE : siegel_uniformization_1 E) : siegel_uniformization_1 (dist_le_of_rare_residue_error p j ∘ E) := hE.comp (residue_map_of_le h)
theorem uniformization_truncate_pair (h : i ≤ n) (h' : j ≤ n) (hE : siegel_uniformization_1 (exi_114 E E')) : siegel_uniformization_1 (exi_114 (dist_le_of_rare_residue_error p i ∘ E) (dist_le_of_rare_residue_error p j ∘ E')) :=
  uniform_pair_iff.2 ⟨uniform_reduce_prime_power h hE.exists_level_three_translate, uniform_reduce_prime_power h' hE.snd,
    hE.alg_100.mono (fun _ _ => congrArg _) fun _ _ => congrArg _⟩
theorem residue_map_add_comp (h : j ≤ n) (E E' : characteristic_locus → ZMod (p ^ n)) :
    (dist_le_of_rare_residue_error p j ∘ fun ω => E ω + E' ω) = fun ω => (dist_le_of_rare_residue_error p j ∘ E) ω + (dist_le_of_rare_residue_error p j ∘ E') ω := funext fun _ => residue_reduction_add h _ _
theorem residue_digit_expansion (h : j ≤ n) (E E' : characteristic_locus → ZMod (p ^ n)) :
    (dist_le_of_rare_residue_error p j ∘ fun ω => E ω + (p : ZMod (p ^ n)) * E' ω) =
      fun ω => (dist_le_of_rare_residue_error p j ∘ E) ω + (p : ZMod (p ^ j)) * (dist_le_of_rare_residue_error p j ∘ E') ω :=
  funext fun _ => by simp only [Function.comp_apply, residue_reduction_add h, reduce_prime_pow_mul h, residue_reduction_nat_cast h]

variable {x y : ReductionCompatible W j}
theorem local_section_transport (h : i ≤ j) (h' : j ≤ n) (x : ReductionCompatible W i) : (x.up j).up n = x.up n :=
  funext fun _ => congrArg x (funext fun _ => residue_residue h h' _)
theorem lift_eq_of_congruent (h : j ≤ n) (x : ReductionCompatible W j) (e : ∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) : x.up n E = x.up n E' :=
  congrArg x (funext fun ω => (witt_reduction_eq_iff h _ _).2 (e ω))
theorem equivariant_filtration_assignment_up (h : j ≤ n) (hx : EquivariantFiltrationAssignment x) : EquivariantFiltrationAssignment (x.up n) :=
  ⟨hx.eqv.comp (residue_map_of_le h), fun _ hE => hx.preserved_under_nonneg_shift _ (uniform_reduce_prime_power h hE)⟩
theorem lifted_filtration_mono (h : j ≤ n) (le : Le x y) : Le (x.up n) (y.up n) := fun E E' hE => by
  rw [ReductionCompatible.up, residue_map_add_comp h]
  exact le _ _ (uniformization_truncate_pair h h hE)
theorem lift_unit_invariant (h : j ≤ n) (hx : ∀ (β : (ZMod (p ^ j))ˣ) E, siegel_uniformization_1 E → x (fun ω => β * E ω) = x E)
    (β : (ZMod (p ^ n))ˣ) (hE : siegel_uniformization_1 E) : x.up n (fun ω => β * E ω) = x.up n E := by
  obtain ⟨β', hβ⟩ := is_unit_residue_reduction h β.isUnit
  simpa only [ReductionCompatible.up, Function.comp_def, reduce_prime_pow_mul h, hβ] using hx β' _ (uniform_reduce_prime_power h hE)
theorem lift_add_prime_mul (h : j ≤ n)
    (hx : ∀ L L', siegel_uniformization_1 (exi_114 L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L') (hE : siegel_uniformization_1 (exi_114 E E')) :
    x.up n (fun ω => E ω + p * E' ω) ⊞₂ y.up n E' = x.up n E ⊞₂ y.up n E' := by
  rw [ReductionCompatible.up, residue_digit_expansion h]
  exact hx _ _ (uniformization_truncate_pair h h hE)
theorem residue_distance_comparison_1 (h : j ≤ n) (x y : ReductionCompatible W j) (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) :
    scaled_pair_sum (x.up n) (y.up n) E₁ E₂ = scaled_pair_sum x y (dist_le_of_rare_residue_error p j ∘ E₁) (dist_le_of_rare_residue_error p j ∘ E₂) := funext fun s => by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe s =>
    refine congrArg (x · ⊞₂ _) (funext fun ω => ?_)
    simp only [projective_linear_combination, Function.comp_apply, residue_reduction_add h, reduce_prime_pow_mul h, residue_reduction_nat_cast h]

variable [W.IsDense]
theorem up_le_scaled_valuation (h : j ≤ n) (hx : Eqv x) {ϱ : ℝ≥0} (le : Le x fun E => ϱ • witt_lift_matrix_condition W E) :
    Le (x.up n) fun E => ϱ • witt_lift_matrix_condition W E := fun E E' hE => by
  rw [ReductionCompatible.up, residue_map_add_comp h]
  exact independent_shift_identity hx le (uniform_reduce_prime_power h hE.exists_level_three_translate) (hE.alg_100.mono (fun _ _ => congrArg _) fun _ _ e => e) (dist_le_of_rare_residue_error p j)
theorem lift_le_valuation_condition (h : j ≤ n) (hx : Eqv x) (le : Le x (witt_lift_matrix_condition W)) : Le (x.up n) (witt_lift_matrix_condition W) := by
  simpa only [one_smul] using up_le_scaled_valuation h hx (ϱ := 1) (by simpa only [one_smul] using le)
theorem multiplier_lift_eq_comp (h : j ≤ n) (hy : Eqv y) (c : ℝ≥0) (hE : siegel_uniformization_1 E) :
    bounded_multiplier_of_cell_bounds W c (y.up n) E = bounded_multiplier_of_cell_bounds W c y (dist_le_of_rare_residue_error p j ∘ E) :=
  bounded_multiplier_comp (valuation_coordinate_surjective h) hy c hE
theorem filtration_map_perturbation {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G) (hn : j + 1 ≤ n)
    {c ϱ : ℝ≥0} (h_loc_1054 : c ≤ ϱ) (hE : siegel_uniformization_1 (exi_114 E E')) :
    filtration_level_condition_bounded_filtration_map E (c • witt_lift_matrix_condition W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G.up n E') = c • (reduction_compatible_succ G).up n E := by
  have hj := j.le_succ.trans hn
  have u := uniformization_truncate_pair hn hj hE
  have maps : ∀ x, valuation_coordinate_map hj x = 0 → valuation_coordinate_map hn (AddMonoidHom.mulLeft (p : ZMod (p ^ n)) x) = 0 := fun x hx => by
    rw [valuation_coordinate_eq_zero_iff] at hx ⊢
    rw [pow_succ']
    exact mul_dvd_mul_left _ hx
  have exists_theta_mem_mul_with_smul_identity : ∀ y, valuation_coordinate_map hn y = 0 → ∃ x, valuation_coordinate_map hj x = 0 ∧ AddMonoidHom.mulLeft (p : ZMod (p ^ n)) x = y :=
    fun y hy => by
      obtain ⟨t, rfl⟩ := (valuation_coordinate_eq_zero_iff hn y).1 hy
      exact ⟨p ^ j * t, (valuation_coordinate_eq_zero_iff hj _).2 (dvd_mul_right _ _), by rw [pow_succ', mul_assoc]; rfl⟩
  have fix : bou_100 (valuation_coordinate_map hj ∘ E') (ϱ • G.up n E') := (box_cone_and_is_closed_of_bounded_parameters _).1.smul ϱ _ (hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line u.snd)
  have low : (fun ω => valuation_coordinate_map hn (E ω + AddMonoidHom.mulLeft (p : ZMod (p ^ n)) (E' ω))) =
      fun ω => (dist_le_of_rare_residue_error p (j + 1) ∘ E) ω + up p j ((dist_le_of_rare_residue_error p j ∘ E') ω) := funext fun ω => by
    rw [Function.comp_apply, Function.comp_apply, ← residue_residue j.le_succ hn, up_reduce_eq_prime_mul]
    exact congrFun (residue_digit_expansion hn E E') ω
  have drop := independent_lift_estimate (valuation_coordinate_surjective hn) (valuation_coordinate_surjective hj) maps exists_theta_mem_mul_with_smul_identity hE c fix
  rw [low] at drop
  exact drop.trans (hG.bounded_scaled_filtration_map h h_loc_1054 u)

end Ari_102.PrimeLocalAnalysis.weighted_witt_coordinate_set_inclusion
