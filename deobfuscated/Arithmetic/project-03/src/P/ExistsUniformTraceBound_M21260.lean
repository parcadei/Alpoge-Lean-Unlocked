module

public import P.CanonicalDeterminantEquations_M61107
public import P.ExistsBoundedIntEvalNeZero_M71008
public import P.EventuallyAndOfFieldExtensions_M61225
public import P.CompletionLimitOfLieRelations_M83425
public import P.MapSubSumZsmul_M66472

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open prime_power_bound_condition

private theorem box_parametrization_map {α β : Type} {q : β → Prop} {f : α → β} {x : BoundedLatticePairs α} (h : x.box_parametrization_principle fun a => q (f a)) :
    (x.map f).box_parametrization_principle q := BoundedLatticePairs.box_parametrization_principle.is_homogeneous_bind_bihomogeneous (q := fun a => q (f a)) (q' := q) (g := fun a => .atom (f a)) (fun _ ha => ha) h

private theorem affine_relations_map_1 {V V' : Type} (f : V → V') {a : SevenIndexConstraint V} (h : a.AffineRelationSystem) : (a.map f).AffineRelationSystem := by
  cases a <;> exact h

private theorem fil_101 {ρ a : ℝ} : ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : number_field_zeta_condition.IndependentSum W n} {σ : ℝ}
  {E : NormalizedWeightCoordinates n → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)} (d : ModularDivisibilityData ζ (σ ^ 2) (transform_germ_unique (Pri_101.PolynomialElimination_2.seven_component_weight n)) (characteristic_coordinate_map E)) {P : HomogeneousEliminationData}

private theorem exists_projective_data (ok : P.AffineRelationSystem (transform_germ_unique (Pri_101.PolynomialElimination_2.seven_component_weight n)) (σ ^ 2)) (h_loc_11894 : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : dist_le_of_observable_family_close d.exists_iterate_stable_prime_subset P D), Nonempty (PolynomialProjectionFamily p (dep := Pri_101.PolynomialElimination_2.seven_component_weight n) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.eventually_nonempty_witt_unit_family hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (eventually_matrix_bounds_of_witt_units d.exists_iterate_stable_prime_subset ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.exi_138)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.discriminant_eq ▸ hΔ)
  exact ⟨D, m, relation_term_divisibility_bound (dep := Pri_101.PolynomialElimination_2.seven_component_weight n) m.a.rep (fun I β => m.mat_100 h_loc_11894 I β) (by linarith [ok.five_mul_le_radius])⟩

variable (ok : P.AffineRelationSystem (transform_germ_unique (Pri_101.PolynomialElimination_2.seven_component_weight n)) (σ ^ 2)) (h_loc_11894 : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : dist_le_of_observable_family_close d.exists_iterate_stable_prime_subset P D}
  (h : PolynomialProjectionFamily p (dep := Pri_101.PolynomialElimination_2.seven_component_weight n) m.a.T D P.N)
abbrev prime_power_bound_condition.iterated_derivation_1 : LocalMatrixApproximation (Pri_101.PolynomialElimination_2.seven_component_weight n) := ⟨p, W.M, σ ^ 2, d.exists_iterate_stable_prime_subset, P, ok, D, m, h_loc_11894, h⟩

private theorem exi_114 (hn : 0 < n) {s : RationalUltrascale} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
    (a : SevenIndexConstraint (WittCoordinateLift (ZMod (p ^ n)))) (ha : a.AffineRelationSystem) :
    (iterated_derivation_1 d ok h_loc_11894 h).Pair ((s.S n a).eval (independent_residue_weight ζ E σ)) (constraint_submodule_1 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n P.N a) := by
  cases a with
  | t z T θ => exact .inl ⟨fun l => ((z l).val : ℤ), T, θ * P.N, seven_component_extension_nonempty hn ha.1, eva_107 d hA hN hΔ z T θ, rfl⟩
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    obtain ⟨β, rfl⟩ := exists_tensor_power_bound_of_monotone hn l
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨β, hl⟩, eval_weighted_constraint d hA hN hΔ ω γ, rfl⟩
end Prime

theorem polynomial_bound_of_canonical_heights : determinant_residue_condition canonical_determinant_equations prime_residue_parameter := by
  intro n V 𝒲 η hn h_loc_2816 hη
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := abs_rel_eval_sub_bound (PolynomialElimination_2.seven_component_weight n)
  set k : ℝ := (𝒲.map fun q => ((matrix_list_prod_bound q.1 : ℝ) + matrix_list_prod_bound q.2)).sum with hk
  have hk₀ : ∀ x ∈ 𝒲.map fun q => ((matrix_list_prod_bound q.1 : ℝ) + matrix_list_prod_bound q.2), 0 ≤ x := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have h_le_5788 : ∀ q ∈ 𝒲, ((matrix_list_prod_bound q.1 : ℝ) + matrix_list_prod_bound q.2) ≤ k := fun q hq =>
    List.single_le_sum hk₀ _ (List.mem_map_of_mem hq)
  have hk₁ : 0 ≤ k := List.sum_nonneg hk₀
  set b : ℝ := (Fintype.card (PolynomialElimination_2.RelationTerm (PolynomialElimination_2.seven_component_weight n)) : ℝ) with hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * k + 1))) with hε
  have εpos : 0 < ε := by positivity
  have h_le_2882 : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have h_le_4056 : C * k * ε ≤ η := by
    have : ε ≤ η / (C * k + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, wed_100, par⟩ := exists_scaled_affine_parameters (transform_germ_unique (PolynomialElimination_2.seven_component_weight n)) εpos h_le_2882
  obtain ⟨σ₁, h_loc_6297⟩ := fil_101 (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, by positivity, ?_⟩
  intro p _ _ W ζ σ E y ex eventually_norm_sub_fderiv_le_second_variable hσ hp val h_loc_1138
  obtain ⟨P, modular_divisibility, finite_residue_type, analytic_family_algebra, h_arg_12469, ok, compact_chart_density_gluing⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := h_loc_6297 σ ((le_max_right _ _).trans hσ)
  have h_loc_9563 : P.Δ = ε * P.N := h_arg_12469 ▸ ok.discriminant_eq
  have h_loc_11894 : P.R + P.Δ + 3 ≤ p := by
    rw [analytic_family_algebra, h_loc_9563, finite_residue_type, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  obtain ⟨block_diagonal_adjoint⟩ := BlockNormalForm.blocks ex (transform_germ_unique (Pri_101.PolynomialElimination_2.seven_component_weight n)) (characteristic_coordinate_map E) (transform_germ_lt hn) (siegel_uniformization_mod eventually_norm_sub_fderiv_le_second_variable)
  let d : ModularDivisibilityData ζ (σ ^ 2) (transform_germ_unique (Pri_101.PolynomialElimination_2.seven_component_weight n)) (characteristic_coordinate_map E) := ⟨ex, transform_germ_lt hn, siegel_uniformization_mod eventually_norm_sub_fderiv_le_second_variable, block_diagonal_adjoint⟩
  obtain ⟨D, m, ⟨h⟩⟩ := exists_projective_data d ok h_loc_11894 hp2
  let S := iterated_derivation_1 d ok h_loc_11894 h
  have analytic_at_of_local_condition : h_loc_1138 = S.X.analytic_at_of_local_condition S.P := congrArg₂ Con_101.rel (eval_prime_model d modular_divisibility) (eval_polynomial_atlas d modular_divisibility finite_residue_type h_loc_9563)
  have pair := exi_114 d ok h_loc_11894 h hn (s := ⟨A, ε, hA, εpos⟩) modular_divisibility finite_residue_type h_loc_9563
  refine ⟨?_, fun q hq => ?_⟩
  · have mab_100 := (abs_le.1 S.volume_error_bound).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [h_arg_12469]; nlinarith
    have pos : 0 ≤ P.r * volume.real (bounded_real_vectors (Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n)) P.N) := wed_100.le.trans compact_chart_density_gluing
    rw [analytic_at_of_local_condition]
    change -(10 * b * P.ε * (P.r * volume.real (bounded_real_vectors _ P.N))) ≤ S.X.analytic_at_of_local_condition S.P - P.r * volume.real (bounded_real_vectors _ P.N) at mab_100
    nlinarith
  · have key := H S (h_arg_12469.le.trans (min_le_left _ _)) _ (fun a => (RationalUltrascale.S ⟨A, ε, hA, εpos⟩ n a).eval (independent_residue_weight ζ E σ))
      (constraint_submodule_1 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n P.N) (q.1.map (SevenIndexConstraint.map y)) (q.2.map (SevenIndexConstraint.map y))
      (box_parametrization_map ((h_loc_2816 q hq).1.mono fun a ha => pair _ (affine_relations_map_1 y ha)))
      (box_parametrization_map ((h_loc_2816 q hq).2.mono fun a ha => pair _ (affine_relations_map_1 y ha)))
    have h_loc_1729 : RationalUltrascale.N ⟨A, ε, hA, εpos⟩ * σ = P.N := finite_residue_type.symm
    simp only [val, BoundedLatticePairs.eval_bind_2]
    rw [h_loc_1729, analytic_at_of_local_condition]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.analytic_parameter_pos.le)
    rw [list_prod_bound_map, list_prod_bound_map]
    change C * _ * P.ε ≤ η
    rw [h_arg_12469]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h_le_5788 q hq) hC) εpos.le).trans h_le_4056

end Ari_102.Pri_101
