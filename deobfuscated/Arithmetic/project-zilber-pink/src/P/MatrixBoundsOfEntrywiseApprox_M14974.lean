module

public import P.BoundedMultiplierOfCellBounds_M26407
public import P.ObservableRelationPrimePowerZeroOne_M72875

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 ModularMeasure_3
variable {Γ Δ Θ Λ : Type}
theorem dist_filtration_map_le {K : Type} [Field K] {W : NormalizedMeasureAction K} (Z : characteristic_locus → Γ) (x : W.M.F) {δ : ℝ}
    (h : ∀ g : residue_coordinate_space, prime_power_lift_condition_reindex g Z = Z → dist (g • x) x ≤ δ) :
    dist x (filtration_level_condition_bounded_filtration_map Z x) ≤ δ := by
  let S := trace_span_of_paired_scalars (Setoid.ker Z)
  have : IsIsometricSMul S W.M.F := ⟨fun s => isometry_smul W.M.F s.1⟩
  obtain ⟨p, hp, hd⟩ := exists_invariant_representative (G := S) x δ fun g => h g.1 (reindex_eq_self_iff_mem_stabilizer.2 g.2)
  have cc := (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2
  exact (dist_proj_le cc x fun g hg => hp ⟨g, reindex_eq_self_iff_mem_stabilizer.1 hg⟩).trans (dist_comm x p ▸ hd)

namespace ModularMeasures
theorem reindex_eq_of_observable {g : residue_coordinate_space} {Z : characteristic_locus → Γ} {V : characteristic_locus → Δ} (h : prime_power_lift_condition_reindex g Z = Z) (hV : observable_relation V Z) :
    prime_power_lift_condition_reindex g V = V := funext fun ω => hV _ _ (congrFun h ω)
theorem reindex_inv_cancel_1 (g : residue_coordinate_space) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex g⁻¹ Z) = Z :=
  FiniteMeasureModels.reindex_inv_cancel g Z
theorem reindex_inv_reindex (g : residue_coordinate_space) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex g⁻¹ (prime_power_lift_condition_reindex g Z) = Z := by
  simpa only [inv_inv] using reindex_inv_cancel_1 g⁻¹ Z
theorem exists_group_morphism_mul [Fintype Γ] [AddCommGroup Γ] {E f : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E)
    (h : Indep E Z) (hf : observable_relation f Z) :
    ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g E = (fun ω => E ω + f ω) ∧ prime_power_lift_condition_reindex g Z = Z := by
  obtain ⟨κ, hκ⟩ := exists_uniform_section_witness hf
  obtain ⟨g, hg, keep⟩ := exists_reindex_of_indep hE h fun z => Equiv.addRight (κ z)
  exact ⟨g, hg.trans (funext fun ω => by simp [hκ]), keep⟩
theorem exists_common_residue_reindex [Fintype Γ] [AddCommGroup Γ] {E₁ E₂ f₁ f₂ : characteristic_locus → Γ} {Z : characteristic_locus → Δ}
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (h : Indep (exi_114 E₁ E₂) Z) (h₁ : observable_relation f₁ Z) (h₂ : observable_relation f₂ Z) :
    ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g E₁ = (fun ω => E₁ ω + f₁ ω) ∧ prime_power_lift_condition_reindex g E₂ = (fun ω => E₂ ω + f₂ ω) ∧
      prime_power_lift_condition_reindex g Z = Z := by
  obtain ⟨g, hg, keep⟩ := exists_group_morphism_mul hE h (observable_relation_pair_1 h₁ h₂)
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω),
    funext fun ω => congrArg Prod.snd (congrFun hg ω), keep⟩
theorem exists_disjoint_reindexing [Fintype Γ] {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (h' : siegel_uniformization_1 E') :
    ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g E = E' := conj' h.1 h'.1 (uniformizations_equivalent h h')
theorem uniformization_add_left [Fintype Γ] [AddCommGroup Γ] {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 E E')) :
    siegel_uniformization_1 fun ω => E ω + E' ω := by
  obtain ⟨-, u', i⟩ := uniform_pair_iff.1 h
  simpa only [add_comm] using (shift u' i.symm (random_variable_relation_refl E)).1
theorem indep_coordinate_complement {A : characteristic_locus → Γ} {B : characteristic_locus → Δ} {Z : characteristic_locus → Θ} (hAB : Indep A B)
    (h : Indep (exi_114 A B) Z) : Indep A (exi_114 B Z) :=
  (h.symm.indep_pair_reassoc hAB).2.mono (random_variable_relation_refl A) (observable_relation_pair_1 (coordinate_pair_relation Z B) (observable_relation_prime_power_zero_one Z B))

variable {K : Type} [Field K] {W : NormalizedMeasureAction K}
theorem frame_smul_equiv [Fintype Γ] {x : (characteristic_locus → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) :
    Eqv fun E => c • x E := fun g E hE => by rw [smul_comm, h g E hE]
theorem exists_uniform_witt_bound_1 {Z : characteristic_locus → Γ} {x y : W.M.F} (hx : bou_100 Z x) (hy : bou_100 Z y) : bou_100 Z (x ⊞₂ y) :=
  (box_cone_and_is_closed_of_bounded_parameters Z).1.box _ hx _ hy
theorem bounded_and_zero_smul {Z : characteristic_locus → Γ} {x : W.M.F} (hx : bou_100 Z x) (c : ℝ≥0) : bou_100 Z (c • x) :=
  (box_cone_and_is_closed_of_bounded_parameters Z).1.smul c _ hx
theorem bounded_filtration_map_mem (Z : characteristic_locus → Γ) (u : W.M.F) : bou_100 Z (filtration_level_condition_bounded_filtration_map Z u) :=
  proj_mem ((box_cone_and_is_closed_of_bounded_parameters Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2) u
theorem dist_filtration_map_le_1 (Z : characteristic_locus → Γ) (u u' : W.M.F) : dist (filtration_level_condition_bounded_filtration_map Z u) (filtration_level_condition_bounded_filtration_map Z u') ≤ dist u u' := by
  have := (lipschitz_with_proj ((box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2)).dist_le_mul u u'
  rwa [NNReal.coe_one, one_mul] at this
theorem projector_value_le_add_dist (u u' : W.M.F) : isi_100 (exi_148 u) ≤ isi_100 (exi_148 u') + dist u u' := by
  have exists_eval_growth_lipschitz := (lipschitz_with_proj ((isc_100 (X := W.M.F)).1.clo_100 isc_100.2)).dist_le_mul u u'
  rw [NNReal.coe_one, one_mul] at exists_eval_growth_lipschitz
  have exi_200 := dist_triangle (exi_148 u) (exi_148 u') 0
  change isi_100 (exi_148 u) ≤ dist (exi_148 u) (exi_148 u') + isi_100 (exi_148 u') at exi_200
  change dist (exi_148 u) (exi_148 u') ≤ _ at exists_eval_growth_lipschitz
  linarith
theorem dist_add_right_le (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using dist_translate_scaled_sum x y x' y
theorem uniform_pair_bounded_comparison (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  simpa using dist_translate_scaled_sum x y x y'
theorem uniformization_weighted_bound (x y : W.M.F) : isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  have := dist_translate_scaled_sum x y 0 0
  rwa [box_zero_eq_top] at this
theorem dist_smul_filtration_le {g : residue_coordinate_space} {Z : characteristic_locus → Γ} (h : observable_relation (prime_power_lift_condition_reindex g Z) Z) (h' : observable_relation Z (prime_power_lift_condition_reindex g Z))
    (u : W.M.F) : dist (g • filtration_level_condition_bounded_filtration_map Z u) (filtration_level_condition_bounded_filtration_map Z u) ≤ dist (g • u) u := by
  rw [smul_bounded_filtration_map, filtration_map_eq_of_mutual_observability h h']; exact dist_filtration_map_le_1 Z _ _
theorem bounded_filtration_map_eq {Z : characteristic_locus → Γ} {V : characteristic_locus → Δ} {E : characteristic_locus → Θ} (h : Indep V Z) (hE : observable_relation E Z)
    {u : W.M.F} (hu : bou_100 (exi_114 V E) u) : filtration_level_condition_bounded_filtration_map Z u = filtration_level_condition_bounded_filtration_map E u := adjoint_commutator_estimate (observable_trace_bound h hE) hE hu

section Order
variable [Fintype Γ]
theorem dist_eq_of_siegel_uniformization {x y : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : characteristic_locus → Γ}
    (hE : siegel_uniformization_1 E) (hle_121 : siegel_uniformization_1 E') : dist (x E') (y E') = dist (x E) (y E) := by
  obtain ⟨g, rfl⟩ := exists_disjoint_reindexing hE hle_121
  rw [← hx g E hE, ← hy g E hE, _root_.dist_smul]
variable [AddCommGroup Γ]
theorem equivariant_bound_of_indep {δ : ℝ} {x y : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : characteristic_locus → Γ}
    (hE : siegel_uniformization_1 (exi_114 E E'))
    (h : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : observable_family_close δ x y := by
  intro F F' hF
  obtain ⟨g, hg⟩ := exists_disjoint_reindexing hE hF
  obtain ⟨u, u', -⟩ := uniform_pair_iff.1 hE
  have e₁ : F = prime_power_lift_condition_reindex g E := funext fun ω => (congrArg Prod.fst (congrFun hg ω)).symm
  have e₂ : F' = prime_power_lift_condition_reindex g E' := funext fun ω => (congrArg Prod.snd (congrFun hg ω)).symm
  subst e₁ e₂
  rwa [show (fun ω => prime_power_lift_condition_reindex g E ω + prime_power_lift_condition_reindex g E' ω) = prime_power_lift_condition_reindex g fun ω => E ω + E' ω from rfl,
    ← hx g _ (uniformization_add_left hE), ← hx g E u, ← hy g E' u', ← smul_box_add, ← smul_box_add, _root_.dist_smul]
theorem residue_approximation_smul {δ : ℝ} {x : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) {Z : characteristic_locus → Δ} {f : Δ → Γ}
    {y : W.M.F} (h : finite_group_approximation_condition δ x Z f y) (g : residue_coordinate_space) : finite_group_approximation_condition δ x (prime_power_lift_condition_reindex g Z) f (g • y) := by
  intro E hE hi
  have u := hE.prime_power_lift_condition_reindex g⁻¹
  have i := hi.prime_power_lift_condition_reindex g⁻¹
  rw [reindex_inv_reindex] at i
  have e : prime_power_lift_condition_reindex g (fun ω => prime_power_lift_condition_reindex g⁻¹ E ω + f (Z ω)) = fun ω => E ω + f (prime_power_lift_condition_reindex g Z ω) :=
    funext fun ω => congrArg (· + f (prime_power_lift_condition_reindex g Z ω)) (congrFun (reindex_inv_cancel_1 g E) ω)
  have := h _ u i
  have s := (shift u i fun _ _ e => congrArg f e).1
  rwa [← _root_.dist_smul g, smul_box_add, smul_box_add, hx g _ u,
    hx g (fun ω => prime_power_lift_condition_reindex g⁻¹ E ω + f (Z ω)) s, e, reindex_inv_cancel_1] at this
variable [W.IsDense]
theorem estimate_of_small_disagreement {δ τ : ℝ} {x : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : observable_family_close δ x fun E => ϱ • witt_lift_matrix_condition W E) {E E' : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) (hle_121 : siegel_uniformization_1 E')
    (hτ : thi_100 (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤
      2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) := by
  have exists_uniform_approximation_exponent := entropy_le_bin_entropy_add_mul_log ((hE.1.exi_114 hle_121.1).comp fun p : Γ × Γ => p.1 - p.2) 0
  have sta_101 : (thi_100 fun ω => ((fun p : Γ × Γ => p.1 - p.2) ∘ exi_114 E E') ω ≠ 0) =
      thi_100 fun ω => E ω ≠ E' ω := frame_matrix_congr fun ω => sub_ne_zero
  rw [sta_101] at exists_uniform_approximation_exponent
  have p0 := FiniteMeasureModels.frame_weight_nonneg fun ω => E ω ≠ E' ω
  have mono := Real.binEntropy_strictMonoOn.monotoneOn ⟨p0, by linarith⟩
    ⟨p0.trans hτ, by linarith⟩ hτ
  have log := Real.log_natCast_nonneg (Fintype.card Γ)
  have bound : √(H fun ω => E ω - E' ω) ≤
      √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) :=
    Real.sqrt_le_sqrt (exists_uniform_approximation_exponent.trans (by nlinarith))
  have := dist_le_of_observable_family_close hx h hE hle_121
  nlinarith [ϱ.2]
theorem integral_le_sqrt_log_card {x : (characteristic_locus → Γ) → W.M.F} (hx : EquivariantFiltrationAssignment x) (h : Le x (witt_lift_matrix_condition W)) {E : characteristic_locus → Γ}
    (hE : siegel_uniformization_1 E) : isi_100 (x E) ≤ √(Real.log (Fintype.card Γ)) := by
  have := equivariant_filtration_integral_bound hx.eqv (equivariant_valuation_assignment (W := W)) (valuation_le_iff_inv_mul_mem_comap.1 h) hE
  rw [(mem_polar_cone_iff_pairing_eq_zero (x E)).1 (hx.preserved_under_nonneg_shift E hE), prime_local_map_zero, add_zero, add_zero] at this
  rwa [← hE.H, ← local_value_sq_eq (W := W) hE.1, Real.sqrt_sq (matrix_norm_nonneg _)]
end Order
def finite_alphabet_entropy_bound (Γ : Type) [Fintype Γ] (τ κ : ℝ) : Prop :=
  τ ≤ 1 / 2 ∧ 4 * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) ≤ κ
variable [W.IsDense]
theorem finite_alphabet_entropy_bound.mab_100 [Fintype Γ] [AddCommGroup Γ] {τ κ δ : ℝ} (hF : finite_alphabet_entropy_bound Γ τ κ)
    {x : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : observable_family_close δ x fun E => ϱ • witt_lift_matrix_condition W E)
    {E E' : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) (hle_121 : siegel_uniformization_1 E') (hτ : thi_100 (fun ω => E ω ≠ E' ω) ≤ τ) :
    dist (x E) (x E') ≤ 2 * δ + ϱ * κ := by
  linarith [estimate_of_small_disagreement hx h hE hle_121 hτ hF.1, mul_le_mul_of_nonneg_left hF.2 ϱ.coe_nonneg]
theorem finite_alphabet_entropy_bound.uniformized_family_estimate [Fintype Γ] [AddCommGroup Γ] {τ κ : ℝ} (hF : finite_alphabet_entropy_bound Γ τ κ)
    {x : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : Le x fun E => ϱ • witt_lift_matrix_condition W E)
    {E E' : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) (hle_121 : siegel_uniformization_1 E') (hτ : thi_100 (fun ω => E ω ≠ E' ω) ≤ τ) :
    dist (x E) (x E') ≤ ϱ * κ := by
  simpa using hF.mab_100 hx (valuation_le_iff_inv_mul_mem_comap.1 h) hE hle_121 hτ

theorem independent_parameter_bound {A : characteristic_locus → Γ} {B : characteristic_locus → Δ} {Z : characteristic_locus → Θ} (hAB : Indep A B)
    (h : Indep (exi_114 A B) Z) {a b c d : W.M.F} (nonarchimedean_sum_le_one_mul : mem_polar_cone_1 a) (fa : bou_100 A a) (nb : mem_polar_cone_1 b)
    (fb : bou_100 B b) (trace_mul_nilpotent_eq_zero : bou_100 Z c) (fd : bou_100 Z d) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (b ⊞₂ d) ⊞₂ (a ⊞₂ c) := by
  have iA := indep_coordinate_complement hAB h
  have gb := fb.mono (observable_relation_prime_power_zero_one B Z)
  have gc := trace_mul_nilpotent_eq_zero.mono (coordinate_pair_relation B Z)
  have g_of_lefschetz_and_symmetric_operators := fd.mono (coordinate_pair_relation B Z)
  rw [← (indep_dist_and_assoc iA nonarchimedean_sum_le_one_mul fa gb (exists_uniform_witt_bound_1 gc g_of_lefschetz_and_symmetric_operators)).2, binary_sum_comm (b ⊞₂ d),
    ← (indep_dist_and_assoc iA nonarchimedean_sum_le_one_mul fa gc (exists_uniform_witt_bound_1 gb g_of_lefschetz_and_symmetric_operators)).2, binary_sum_comm c d,
    (indep_dist_and_assoc (indep_of_observable_left h (coordinate_pair_relation A B)) nb fb fd trace_mul_nilpotent_eq_zero).2, binary_sum_comm _ c]
theorem bounded_polar_pair_condition {A : characteristic_locus → Γ} {B : characteristic_locus → Δ} {Z : characteristic_locus → Θ} {C : characteristic_locus → Λ}
    (hAB : Indep A B) (h : Indep (exi_114 A B) Z) (hC : observable_relation C Z) {a b u : W.M.F} (nonarchimedean_sum_le_one_mul : mem_polar_cone_1 a)
    (fa : bou_100 A a) (nb : mem_polar_cone_1 b) (fb : bou_100 B b) (hu : bou_100 Z u) :
    filtration_level_condition_bounded_filtration_map (exi_114 A C) ((a ⊞₂ b) ⊞₂ u) = a ⊞₂ filtration_level_condition_bounded_filtration_map C u := by
  have iA := indep_coordinate_complement hAB h
  rw [← (indep_dist_and_assoc iA nonarchimedean_sum_le_one_mul fa (fb.mono (observable_relation_prime_power_zero_one B Z)) (hu.mono (coordinate_pair_relation B Z))).2]
  exact polar_pair_parameter_bound iA (indep_of_observable_left h (coordinate_pair_relation A B)) hC nonarchimedean_sum_le_one_mul fa nb fb hu
end ModularMeasures
end Ari_102.PrimeLocalAnalysis
