module

public import P.FiltrationBreakpoints_M71507

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.weighted_witt_coordinate_set_inclusion
open MetricCone Had_100
variable {Γ Δ Θ : Type} [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]

private theorem exists_uniform_indep_residue_pair (φ : Γ →+ Δ) (hφ : Function.Surjective φ) : ∃ (s : Δ → Γ) (ψ : Γ → φ.ker),
    (∀ x, s (φ x) + ψ x = x) ∧ (∀ x (k : φ.ker), ψ (x + k) = k + ψ x) ∧ Function.Bijective fun x => (ψ x, φ x) := by
  obtain ⟨s, hs⟩ := hφ.hasRightInverse
  have ker : ∀ k : φ.ker, φ k = 0 := fun k => k.2
  refine ⟨s, fun x => ⟨x - s (φ x), by simp [hs _]⟩, fun x => by simp, fun x k => Subtype.ext ?_,
    fun x y e => ?_, fun ⟨k, a⟩ => ⟨k + s a, ?_⟩⟩
  · simp only [map_add, ker, add_zero, AddSubgroup.coe_add]
    abel
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact sub_left_injective ((congrArg Subtype.val e₁).trans (congrArg (y - s ·) e₂.symm))
  · simp [ker, hs _]

variable [Fintype Γ] [Fintype Δ] [Fintype Θ] {E E' : characteristic_locus → Γ}
omit [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ] in
private theorem siegel_uniformization_indep_comp (hE : siegel_uniformization_1 E) {ψ : Γ → Θ} {φ : Γ → Δ} (bij : Function.Bijective fun x => (ψ x, φ x))
    {Λ : Type} {Z : characteristic_locus → Λ} (h : Indep Z E) : siegel_uniformization_1 (ψ ∘ E) ∧ Indep (ψ ∘ E) (exi_114 Z (φ ∘ E)) := by
  have parts : siegel_uniformization_1 (exi_114 (ψ ∘ E) (φ ∘ E)) := hE.comp (uniform_fibers_of_equiv (Equiv.ofBijective _ bij))
  exact ⟨parts.exists_level_three_translate, ((h.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (ψ x, φ x)) e).indep_pair_reassoc parts.alg_100).2⟩

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense]
theorem independent_lift_estimate {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {χ : Γ →+ Θ} (hχ : Function.Surjective χ) {μ : Γ →+ Γ}
    (maps : ∀ x, χ x = 0 → φ (μ x) = 0) (exists_theta_mem_mul_with_smul_identity : ∀ y, φ y = 0 → ∃ x, χ x = 0 ∧ μ x = y) (hE : siegel_uniformization_1 (exi_114 E E'))
    (c : ℝ≥0) {y : W.M.F} (hy : bou_100 (χ ∘ E') y) : filtration_level_condition_bounded_filtration_map E (c • witt_lift_matrix_condition W (fun ω => E ω + μ (E' ω)) ⊞₂ y) =
      filtration_level_condition_bounded_filtration_map (φ ∘ E) (c • witt_lift_matrix_condition W (fun ω => φ (E ω + μ (E' ω))) ⊞₂ y) := by
  classical
  obtain ⟨s, ψ, -, add, bij⟩ := exists_uniform_indep_residue_pair φ hφ
  obtain ⟨s', ψ', sum, -, h_arg_7343⟩ := exists_uniform_indep_residue_pair χ hχ
  let μ' : χ.ker →+ φ.ker := (μ.comp χ.ker.subtype).codRestrict φ.ker fun x => maps x x.2
  have polynomial_from_coefficients : Function.Surjective μ' := fun y =>
    let ⟨x, hx, e⟩ := exists_theta_mem_mul_with_smul_identity y y.2
    ⟨⟨x, hx⟩, Subtype.ext e⟩
  obtain ⟨u', bounded_decomposition_of_component_bounds⟩ := siegel_uniformization_indep_comp hE.snd h_arg_7343 hE.alg_100
  have high : Indep (fun ω => ψ (E ω + μ (E' ω))) (exi_114 E (χ ∘ E')) := by
    convert ((bounded_decomposition_of_component_bounds.mono (fun _ _ e => congrArg μ' e) fun _ _ e => e).finite_polynomial_system_estimate (u'.comp (prime_condition_of_surjective μ' polynomial_from_coefficients))
      fun a => Equiv.addRight (ψ (a.1 + μ (s' a.2)))).2 using 2 with ω
    conv_lhs => rw [← sum (E' ω), map_add, ← add_assoc]
    exact add _ (μ' (ψ' (E' ω)))
  have low : observable_relation (fun ω => φ (E ω + μ (E' ω))) (exi_114 (χ ∘ E') (φ ∘ E)) := fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    have := maps (E' ω - E' ω') (by rw [map_sub]; exact sub_eq_zero.2 e₁)
    rw [map_sub, map_sub, sub_eq_zero] at this
    simp only [map_add, this]
    exact congrArg (· + _) e₂
  have etale_solution_of_valuation_le : observable_relation (exi_114 (χ ∘ E') (φ ∘ E)) (exi_114 E (χ ∘ E')) := fun _ _ e =>
    congrArg (fun a => (a.2, φ a.1)) e
  have split : witt_lift_matrix_condition W (fun ω => E ω + μ (E' ω)) =
      witt_lift_matrix_condition W (fun ω => ψ (E ω + μ (E' ω))) ⊞₂ witt_lift_matrix_condition W fun ω => φ (E ω + μ (E' ω)) := by
    rw [← (independent_sum_and_orthogonality (high.mono (fun _ _ e => e) fun _ _ e => low _ _ (etale_solution_of_valuation_le _ _ e))).1]
    exact valuation_matrix_eq_of_same_fibers (fun _ _ e => bij.1 e) fun _ _ e => congrArg (fun x => (ψ x, φ x)) e
  have ind := (siegel_uniformization_indep_comp hE.exists_level_three_translate bij (hE.alg_100.symm.mono (fun _ _ e => congrArg χ e) fun _ _ e => e)).2
  have mem_subfield_of_fixed_by_aut := (box_cone_and_is_closed_of_bounded_parameters _).1.smul c _ ((bounded_parameter_set_of_loc (W := W) (ind.2.1.smooth_curve_pair_function low)).mono low)
  have h_loc_4226 : bou_100 (exi_114 (χ ∘ E') (φ ∘ E)) y := hy.mono fun _ _ e => congrArg Prod.fst e
  have fix := (box_cone_and_is_closed_of_bounded_parameters _).1.box _ mem_subfield_of_fixed_by_aut _ h_loc_4226
  have preserved_under_nonneg_shift := (mem_polar_cone_of_local (W := W) high.1).smul c
  have fix' := (box_cone_and_is_closed_of_bounded_parameters _).1.smul c _ (bounded_parameter_set_of_loc (W := W) high.1)
  have zero : mem_polar_cone_1 (0 : W.M.F) := fun u _ => (bilinear_form_zero_left u).le
  have drop := filtration_map_independent_sum (Z := φ ∘ E) ind (fun _ _ e => congrArg Prod.snd e) zero (box_cone_and_is_closed_of_bounded_parameters _).1.zero fix
  rw [zero_box_add_1, zero_box_add_1] at drop
  rw [split, smul_metric_cone_box, ← (indep_dist_and_assoc high preserved_under_nonneg_shift fix' (bou_100.mono mem_subfield_of_fixed_by_aut etale_solution_of_valuation_le) (h_loc_4226.mono etale_solution_of_valuation_le)).2,
    filtration_add_independent high (fun _ _ e => congrArg Prod.fst e) preserved_under_nonneg_shift fix' (bou_100.mono fix etale_solution_of_valuation_le), ← drop]
  exact filtration_map_eq_of_mutual_observability (fun _ _ e => bij.1 e) (fun _ _ e => congrArg (fun x => (ψ x, φ x)) e) _

theorem bounded_multiplier_comp {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {y : (characteristic_locus → Δ) → W.M.F} (hy : Eqv y) (c : ℝ≥0)
    (hE : siegel_uniformization_1 E) : bounded_multiplier_of_cell_bounds W c (fun E => y (φ ∘ E)) E = bounded_multiplier_of_cell_bounds W c y (φ ∘ E) := by
  obtain ⟨E', hle_121, ind⟩ := exists_independent_subset_rank_bound Γ hE.1
  have bal := prime_condition_of_surjective φ hφ
  have u : siegel_uniformization_1 (exi_114 E E') := uniform_pair_iff.2 ⟨hE, hle_121, ind.symm⟩
  have u' : siegel_uniformization_1 (exi_114 (φ ∘ E) (φ ∘ E')) := uniform_pair_iff.2 ⟨hE.comp bal, hle_121.comp bal,
    ind.symm.mono (fun _ _ e => congrArg φ e) fun _ _ e => congrArg φ e⟩
  have := independent_lift_estimate (μ := AddMonoidHom.id Γ) hφ hφ (fun _ e => e) (fun y e => ⟨y, e, rfl⟩) u c (hy.exists_base_coordinates_of_galois_stable_line u'.snd)
  rw [equivariant_transport_eq (hy.comp bal) c u, equivariant_transport_eq hy c u', binary_sum_comm, binary_sum_comm (y _)]
  simpa only [AddMonoidHom.id_apply, map_add, Function.comp_apply] using this

end Ari_102.PrimeLocalAnalysis.weighted_witt_coordinate_set_inclusion
