module

public import P.FiltrationBreakpoints_M71507
import P.LiftedFiltrationMono_M80197
import P.BilinearFormConvexLifts_M49388

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p}

def exists_iterate_close_to_constant {n : ℕ} (x y : ReductionCompatible W n) (α : ℝ≥0) : ReductionCompatible W n := fun E => (1 - α) • x E ⊞₂ α • y E
abbrev ReductionCompatible.mul {n : ℕ} (c : ℝ≥0) (x : ReductionCompatible W n) : ReductionCompatible W n := fun E => c • x E

structure SubobjectIntervalQuotient (D : CommonMeasureFamily W) (n : ℕ) (η l : ℝ) where
  G : ℕ → ReductionCompatible W n
  f : ℕ → ReductionCompatible W n
  q : ℕ → ReductionCompatible W n
  residue_sum_zero_index : ∀ E, G 0 E = 0
  equivariant_filtration_of_le : ∀ j ≤ n, EquivariantFiltrationAssignment (G j)
  congr_mod_prime_pow : ∀ j ≤ n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) → G j E = G j E'
  unit_mul_invariant : ∀ j ≤ n, ∀ (β : (ZMod (p ^ n))ˣ) E, siegel_uniformization_1 E → G j (fun ω => β * E ω) = G j E
  g_mono_of_inseparable_residue_comparison : ∀ j j', j ≤ j' → j' ≤ n → Le (G j) (G j')
  le_smul_of_weight_le : ∀ j ≤ n, Le (G j) (witt_lift_matrix_condition W)
  pairing_eq_index_mul : ∀ j ≤ n, ∀ E, siegel_uniformization_1 E → matrix_family_bilinear_form (witt_lift_matrix_condition W E) (G j E) = j * det_scaled_evaluations_eq_smul η ∧ isi_100 (G j E) ^ 2 = j * det_scaled_evaluations_eq_smul η
  square_corner_bounds_of_inseparable : ∀ j ≤ n, ∀ E, siegel_uniformization_1 E →
    SquareCornerBounds (invariant_form_matrix W n E) (G j E) (residue_profile_mem D n (fun i => if i < j then window_indicator η l else 0) E)
  uniformization_compatibility : ∀ j < n, ∀ L L', siegel_uniformization_1 (exi_114 L L') →
    G (j + 1) (fun ω => L ω + p * L' ω) ⊞₂ G j L' = G (j + 1) L ⊞₂ G j L'
  filtration_assignment_equivariant : ∀ j < n, EquivariantFiltrationAssignment (f j)
  measure_le_matrix_condition : ∀ j < n, Le (f j) (witt_lift_matrix_condition W)
  measure_identity : ∀ j < n, ∀ E, siegel_uniformization_1 E → isi_100 (f j E) ^ 2 = Real.log p + j * det_scaled_evaluations_eq_smul η
  f_eq_of_congr_pow : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → f j E = f j E'
  le_refl_2 : ∀ j < n, Le (f j) (f j)
  add_prime_mul_boxplus_up : ∀ j < n, ∀ L L', siegel_uniformization_1 (exi_114 L L') → f j (fun ω => L ω + p * L' ω) ⊞₂ G j L' = f j L ⊞₂ G j L'
  succ_le_f : ∀ j < n, Le (G (j + 1)) (f j)
  transfer_eq : ∀ j < n, EquivariantFiltrationAssignment (q j)
  q_eq_of_congr_pow : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → q j E = q j E'
  is_unit_mk_of_eval_ne_zero : ∀ j < n, ∀ (β : (ZMod (p ^ n))ˣ) E, siegel_uniformization_1 E → q j (fun ω => β * E ω) = q j E
  q_le_self : ∀ j < n, Le (q j) (q j)
  conjugate_diagonal_quadratic_le : ∀ j < n, Le (q j) fun E => RationalSymplecticTransport η l • witt_lift_matrix_condition W E
  prime_measure_identity : ∀ j < n, ∀ E, siegel_uniformization_1 E → isi_100 (q j E) ≤ 2 * l * √(n + 1)
  uniform_trace_compat : ∀ j < n, ∀ L L', siegel_uniformization_1 (exi_114 L L') →
    q j (fun ω => L ω + p * L' ω) ⊞₂ RationalSymplecticTransport η l • G j L' = q j L ⊞₂ RationalSymplecticTransport η l • G j L'
  equivariant_intermediate_filtration : ∀ j < n, ∀ α ≤ 1, EquivariantFiltrationAssignment (exists_iterate_close_to_constant (G j) (G (j + 1)) α) ∧ Le (exists_iterate_close_to_constant (G j) (G (j + 1)) α) (witt_lift_matrix_condition W) ∧
    Le (G j) (exists_iterate_close_to_constant (G j) (G (j + 1)) α)
  bilinear_form_iterates : ∀ j < n, ∀ α ≤ 1, ∀ α' ≤ 1, ∀ E, siegel_uniformization_1 E →
    matrix_family_bilinear_form (exists_iterate_close_to_constant (G j) (G (j + 1)) α E) (exists_iterate_close_to_constant (G j) (G (j + 1)) α' E) = (j + α * α') * det_scaled_evaluations_eq_smul η
  sum_eq_of_add_prime_smul : ∀ j < n, ∀ α ≤ 1, ∀ L L', siegel_uniformization_1 (exi_114 L L') →
    exists_iterate_close_to_constant (G j) (G (j + 1)) α (fun ω => L ω + p * L' ω) ⊞₂ G j L' = exists_iterate_close_to_constant (G j) (G (j + 1)) α L ⊞₂ G j L'
  integrable_character_sum : ∀ j < n, ∀ α ≤ 1, ∀ E E', siegel_uniformization_1 (exi_114 E E') → filtration_integrability_condition (exists_iterate_close_to_constant (G j) (G (j + 1)) α E) ∧ filtration_integrability_condition (q j E) ∧
    filtration_integrability_condition (exists_iterate_close_to_constant (G j) (G (j + 1)) α E ⊞₂ G j E') ∧ filtration_integrability_condition (q j E ⊞₂ RationalSymplecticTransport η l • G j E')
  lift_comparison : ∀ j < n, ∀ x, x = f j ∨ x = G (j + 1) → ∀ E₁ E₂, siegel_uniformization_1 (exi_114 E₁ E₂) →
    let X := scaled_pair_sum (ReductionCompatible.mul l.toNNReal x) (ReductionCompatible.mul l.toNNReal (G j)) E₁ E₂
    (∀ {Δ : Type} (Z : characteristic_locus → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (exi_114 E₁ E₂) Z → (∀ v ∈ C, bou_100 Z (y v)) →
      real_place_factor p C (fun v => X v ⊞₂ y v) s = real_place_factor p C X s ⊞₂ real_place_factor p C y s) ∧
    mem_polar_cone_1 (real_place_factor p (projective_residues p) X (6 : ZMod p)) ∧
    mat_100 W (exists_aeval_compatible_specialization η l) (real_place_factor p (projective_residues p) X (6 : ZMod p)) = scaled_pair_sum (q j) (ReductionCompatible.mul (RationalSymplecticTransport η l) (G j)) E₁ E₂ (6 : ZMod p)
  equivariant_assignment_of_dist_bound : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → EquivariantFiltrationAssignment (bounded_multiplier_of_cell_bounds W l.toNNReal (ReductionCompatible.mul ρ (q j))) ∧ ∀ E, siegel_uniformization_1 E →
    dist (bounded_multiplier_of_cell_bounds W l.toNNReal (ReductionCompatible.mul ρ (q j)) E) (l.toNNReal • G (j + 1) E) ^ 2 ≤ l ^ 2 / ρ
  trace_comparison : ∀ j < n, ∀ c ϱ : ℝ≥0, c ≤ ϱ → ∀ E E' : characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 (exi_114 E E') →
    filtration_level_condition_bounded_filtration_map E (c • witt_lift_matrix_condition W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G j E') = c • f j E
  estimate_of_card_lower_bound : ∀ j < n, ∀ α : ℝ≥0, α ≤ 1 → ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, siegel_uniformization_1 (exi_114 E₁ E₂) →
    2 * Real.exp (det_scaled_evaluations_eq_smul η) ≤ C.card * (α : ℝ) →
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • scaled_pair_sum (exists_iterate_close_to_constant (G j) (G (j + 1)) α) (G j) E₁ E₂ v
    isi_100 (real_place_factor p C x s) ^ 2 = C.card ^ 2 * isi_100 (x s) ^ 2 - 2 * C.card * α * lo η l * (specialize_at_vanishing_parameter η l - lo η l) +
      (specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) ∧
    dist (real_place_factor p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • real_place_factor p C x s)
      (scaled_pair_sum (exists_iterate_close_to_constant (G j) (G (j + 1)) (α - (C.card : ℝ≥0)⁻¹)) (exists_iterate_close_to_constant (G j) (G (j + 1)) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * det_scaled_evaluations_eq_smul η) / C.card
  projective_set_estimate : ∀ j < n, ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, siegel_uniformization_1 (exi_114 E₁ E₂) → 3 ≤ C.card →
    let Φ := scaled_pair_sum (q j) (ReductionCompatible.mul (RationalSymplecticTransport η l) (G j)) E₁ E₂
    dist (real_place_factor p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(det_scaled_evaluations_eq_smul η)

open weighted_witt_coordinate_set_inclusion in
private theorem FiltrationBreakpoints.lifted_filtration_mono [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) (T : FiltrationBreakpoints D η l) {n j j' : ℕ}
    (hj : j ≤ j') (hn : j' ≤ n) : Le ((T.G j).up n) ((T.G j').up n) := by
  induction j', hj using Nat.le_induction with
  | base => exact weighted_witt_coordinate_set_inclusion.lifted_filtration_mono hn (T.good j).flat
  | succ i hi ih =>
    obtain ⟨O, hG', -⟩ := T.step i
    have hi' := i.le_succ.trans hn
    have step := weighted_witt_coordinate_set_inclusion.lifted_filtration_mono hn ((O.exists_successor_lift h (T.good i)).mono h (T.good i) hG' le_rfl fun _ _ => zero_le)
    rw [local_section_transport i.le_succ hn] at step
    exact Le.trans (equivariant_filtration_assignment_up (hi.trans hi') (T.good j).equivariant_filtration_assignment_of_approx).eqv (equivariant_filtration_assignment_up hi' (T.good i).equivariant_filtration_assignment_of_approx)
      (equivariant_filtration_assignment_up hn (T.good (i + 1)).equivariant_filtration_assignment_of_approx).eqv (ih hi') step
namespace weighted_witt_coordinate_set_inclusion
variable {j n : ℕ}
private theorem iterate_interpolation_up (x y : ReductionCompatible W j) (α : ℝ≥0) : exists_iterate_close_to_constant (x.up n) (y.up n) α = (exists_iterate_close_to_constant x y α).up n := rfl
private theorem mul_up_of_intertwines (c : ℝ≥0) (x : ReductionCompatible W j) : ReductionCompatible.mul c (x.up n) = (ReductionCompatible.mul c x).up n := rfl

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j} {O : PrimeLinearModel D η l G} (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
  (hj : j + 1 ≤ n) {G' q x : ReductionCompatible W (j + 1)} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}
include h hG hj
private theorem exponential_coordinate_bound {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) :
    x.up n (fun ω => E₁ ω + p * E₂ ω) ⊞₂ ϱ • G.up n E₂ = x.up n E₁ ⊞₂ ϱ • G.up n E₂ := by
  rw [← local_section_transport j.le_succ hj G]
  exact lift_add_prime_mul (y := ReductionCompatible.mul ϱ (G.up (j + 1))) hj (fun _ _ => hx.shift h hG le_rfl) hE
private theorem integrable_lift_and_shift {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) :
    filtration_integrability_condition (x.up n E₁) ∧ filtration_integrability_condition (x.up n E₁ ⊞₂ ϱ • G.up n E₂) := by
  rw [← local_section_transport j.le_succ hj G]
  exact hx.integrable_character_sum h hG (O.lift_smul_up h hG ϱ) (uniformization_truncate_pair hj hj hE)
private theorem exists_lift_window_indicator (hG' : O.Lift 1 (window_indicator η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ x, O.Lift 1 (α • window_indicator η l) x ∧ exists_iterate_close_to_constant (G.up n) (G'.up n) α = x.up n :=
  ⟨_, lift_convex_combination h hG hG' hα, by rw [← local_section_transport j.le_succ hj G, iterate_interpolation_up]; rfl⟩

variable (hG' : O.Lift 1 (window_indicator η l) G') (hq : O.Lift (RationalSymplecticTransport η l) (exists_bounded_degree_map η l) q)
section h_arg_8235
variable {α α' : ℝ≥0} (hα : α ≤ 1)
include hG' hα
private theorem equivariant_intermediate_filtration : EquivariantFiltrationAssignment (exists_iterate_close_to_constant (G.up n) (G'.up n) α) ∧ Le (exists_iterate_close_to_constant (G.up n) (G'.up n) α) (witt_lift_matrix_condition W) ∧
    Le (G.up n) (exists_iterate_close_to_constant (G.up n) (G'.up n) α) := by
  obtain ⟨x, hx, e⟩ := exists_lift_window_indicator h hG hj hG' hα
  rw [e, ← local_section_transport j.le_succ hj G]
  exact ⟨equivariant_filtration_assignment_up hj hx.equivariant_filtration_assignment_of_approx, lift_le_valuation_condition hj hx.equivariant_filtration_assignment_of_approx.eqv (by simpa only [one_smul] using hx.le),
    lifted_filtration_mono hj ((O.exists_successor_lift h hG).mono h hG hx le_rfl fun _ _ => zero_le)⟩
private theorem bilinear_form_iterates (hα' : α' ≤ 1) (hE : siegel_uniformization_1 E₁) :
    matrix_family_bilinear_form (exists_iterate_close_to_constant (G.up n) (G'.up n) α E₁) (exists_iterate_close_to_constant (G.up n) (G'.up n) α' E₁) = (j + α * α') * det_scaled_evaluations_eq_smul η := by
  rw [← local_section_transport j.le_succ hj G]
  exact bilinear_form_convex_lifts h hG hG' hα hα' (uniform_reduce_prime_power hj hE)
private theorem sum_eq_of_add_prime_smul (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) :
    exists_iterate_close_to_constant (G.up n) (G'.up n) α (fun ω => E₁ ω + p * E₂ ω) ⊞₂ G.up n E₂ = exists_iterate_close_to_constant (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂ := by
  obtain ⟨x, hx, e⟩ := exists_lift_window_indicator h hG hj hG' hα
  simpa only [one_smul, e] using exponential_coordinate_bound h hG hj hx hE
include hq in
private theorem integrable_character_sum (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) : filtration_integrability_condition (exists_iterate_close_to_constant (G.up n) (G'.up n) α E₁) ∧ filtration_integrability_condition (q.up n E₁) ∧
    filtration_integrability_condition (exists_iterate_close_to_constant (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂) ∧ filtration_integrability_condition (q.up n E₁ ⊞₂ RationalSymplecticTransport η l • G.up n E₂) := by
  obtain ⟨x, hx, e⟩ := exists_lift_window_indicator h hG hj hG' hα
  have sub := integrable_lift_and_shift h hG hj hx hE
  rw [one_smul, ← e] at sub
  exact ⟨sub.1, (integrable_lift_and_shift h hG hj hq hE).1, sub.2, (integrable_lift_and_shift h hG hj hq hE).2⟩
private theorem estimate_of_card_lower_bound (C : Finset (OnePoint (ZMod p))) (s) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (hC : 2 * Real.exp (det_scaled_evaluations_eq_smul η) ≤ C.card * (α : ℝ)) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • scaled_pair_sum (exists_iterate_close_to_constant (G.up n) (G'.up n) α) (G.up n) E₁ E₂ v
    isi_100 (real_place_factor p C x s) ^ 2 = C.card ^ 2 * isi_100 (x s) ^ 2 - 2 * C.card * α * lo η l * (specialize_at_vanishing_parameter η l - lo η l) +
      (specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) ∧
    dist (real_place_factor p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • real_place_factor p C x s) (scaled_pair_sum (exists_iterate_close_to_constant (G.up n) (G'.up n) (α - (C.card : ℝ≥0)⁻¹))
      (exists_iterate_close_to_constant (G.up n) (G'.up n) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤ η * √(2 * det_scaled_evaluations_eq_smul η) / C.card := by
  rw [← local_section_transport j.le_succ hj G, iterate_interpolation_up, iterate_interpolation_up, iterate_interpolation_up, residue_distance_comparison_1 hj, residue_distance_comparison_1 hj]
  exact hG'.scaled_reduction_bound h hG (uniformization_truncate_pair hj hj hE) C hα hC s
end h_arg_8235

include hq
include hG' in
private theorem lift_comparison {x : ReductionCompatible W n} (hx : x = (reduction_compatible_succ G).up n ∨ x = G'.up n) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) :
    let X := scaled_pair_sum (ReductionCompatible.mul l.toNNReal x) (ReductionCompatible.mul l.toNNReal (G.up n)) E₁ E₂
    (∀ {Δ : Type} (Z : characteristic_locus → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (exi_114 E₁ E₂) Z → (∀ v ∈ C, bou_100 Z (y v)) →
      real_place_factor p C (fun v => X v ⊞₂ y v) s = real_place_factor p C X s ⊞₂ real_place_factor p C y s) ∧
    mem_polar_cone_1 (real_place_factor p (projective_residues p) X (6 : ZMod p)) ∧ mat_100 W (exists_aeval_compatible_specialization η l) (real_place_factor p (projective_residues p) X (6 : ZMod p)) =
      scaled_pair_sum (q.up n) (ReductionCompatible.mul (RationalSymplecticTransport η l) (G.up n)) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨x', rfl, hx'⟩ : ∃ x' : ReductionCompatible W (j + 1), x = x'.up n ∧ (x' = reduction_compatible_succ G ∨ x' = G') :=
    hx.elim (⟨_, ·, .inl rfl⟩) (⟨_, ·, .inr rfl⟩)
  obtain ⟨S, hS, hA, lift⟩ := exists_indicator_lift_1 h hG hG' hx'
  have u := uniformization_truncate_pair hj hj hE
  have low : observable_relation (exi_114 (dist_le_of_rare_residue_error p (j + 1) ∘ E₁) (dist_le_of_rare_residue_error p (j + 1) ∘ E₂)) (exi_114 E₁ E₂) := fun _ _ e =>
    congrArg (fun a : ZMod (p ^ n) × ZMod (p ^ n) => (dist_le_of_rare_residue_error p (j + 1) a.1, dist_le_of_rare_residue_error p (j + 1) a.2)) e
  rw [← local_section_transport j.le_succ hj G, mul_up_of_intertwines _ x', mul_up_of_intertwines l.toNNReal (G.up _), mul_up_of_intertwines (RationalSymplecticTransport η l), residue_distance_comparison_1 hj, residue_distance_comparison_1 hj]
  exact ⟨fun Z y C s int_109 hy => lift.scaled_pair_sum_of_lift h hG u C (int_109.mono low fun _ _ e => e) y hy s, real_place_mem_polar_cone h hG hq hS hA lift u⟩
private theorem equivariant_assignment_of_dist_bound {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (mab_100 : ∀ L, siegel_uniformization_1 L →
      dist (bounded_multiplier_of_cell_bounds W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ) :
    EquivariantFiltrationAssignment (bounded_multiplier_of_cell_bounds W l.toNNReal (ReductionCompatible.mul ρ (q.up n))) ∧ ∀ E, siegel_uniformization_1 E →
      dist (bounded_multiplier_of_cell_bounds W l.toNNReal (ReductionCompatible.mul ρ (q.up n)) E) (l.toNNReal • G'.up n E) ^ 2 ≤ l ^ 2 / ρ := by
  have eqv : Eqv (ReductionCompatible.mul ρ q) := hq.equivariant_filtration_assignment_of_approx.eqv.smul ρ
  rw [mul_up_of_intertwines]
  refine ⟨⟨equiv_bounded_multiplier (eqv.comp (residue_map_of_le hj)) _, fun E hE => ?_⟩, fun E hE => ?_⟩ <;> rw [multiplier_lift_eq_comp hj eqv _ hE]
  exacts [(O.lift_of_one_le h hG hq hρ).equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ (uniform_reduce_prime_power hj hE), mab_100 _ (uniform_reduce_prime_power hj hE)]
private theorem projective_set_estimate (C : Finset (OnePoint (ZMod p))) (s) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (hC : 3 ≤ C.card) :
    let Φ := scaled_pair_sum (q.up n) (ReductionCompatible.mul (RationalSymplecticTransport η l) (G.up n)) E₁ E₂
    dist (real_place_factor p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(det_scaled_evaluations_eq_smul η) := by
  rw [← local_section_transport j.le_succ hj G, mul_up_of_intertwines, residue_distance_comparison_1 hj]
  exact hq.lift_cardinality_estimate h hG (uniformization_truncate_pair hj hj hE) C hC s
end weighted_witt_coordinate_set_inclusion

end Ari_102.PrimeLocalAnalysis
