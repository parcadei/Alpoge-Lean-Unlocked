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

private theorem box_parametrization_map {α β : Type} {q : β → Prop} {f : α → β} {x : BoundedLatticePairs α}
    (h : x.box_parametrization_principle fun a => q (f a)) :
    (x.map f).box_parametrization_principle q :=
  BoundedLatticePairs.box_parametrization_principle.is_homogeneous_bind_bihomogeneous (q := fun a => q (f a)) (g := fun a => .atom (f a)) (fun _ ha => ha) h
private theorem affine_relations_map_1 {V V' : Type} (f : V → V') {a : SevenIndexConstraint V} (h : a.AffineRelationSystem) : (a.map f).AffineRelationSystem := by
  cases a <;> exact h
private theorem fil_101 {ρ a : ℝ} :
    ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨|ρ| + |a| + 3, fun σ hσ => ?_⟩
  have h3 : 3 ≤ σ := by linarith [abs_nonneg ρ, abs_nonneg a]
  have sq := mul_le_mul_of_nonneg_right hσ (by linarith : (0 : ℝ) ≤ σ)
  have mem_of_coordinate_extension : σ * σ ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith [le_abs_self ρ, le_abs_self a]
section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ}
  {ζ : number_field_zeta_condition.IndependentSum W n} {σ : ℝ}
  {E : NormalizedWeightCoordinates n → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)}
  (d : ModularDivisibilityData ζ (σ ^ 2) (transform_germ_unique (Pri_101.PolynomialElimination_2.seven_component_weight n)) (characteristic_coordinate_map E)) {P : HomogeneousEliminationData}

private theorem exists_projective_data (ok : P.AffineRelationSystem (transform_germ_unique (Pri_101.PolynomialElimination_2.seven_component_weight n)) (σ ^ 2))
    (h_loc_11894 : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : dist_le_of_observable_family_close d.exists_iterate_stable_prime_subset P D),
      Nonempty (PolynomialProjectionFamily p (dep := Pri_101.PolynomialElimination_2.seven_component_weight n) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.eventually_nonempty_witt_unit_family hp
  obtain ⟨D, hD, hw⟩ := ((eventually_matrix_bounds_of_witt_units d.exists_iterate_stable_prime_subset ok c).and hc).exists
  obtain ⟨m⟩ := hD hw
  have hΔ : 0 < P.Δ := pos_of_mul_pos_right (by linarith [ok.exi_138]) ok.ε_pos.le
  have hN : 0 < P.N := pos_of_mul_pos_right (by rw [← ok.discriminant_eq]; exact hΔ) ok.ε_pos.le
  exact ⟨D, m, relation_term_divisibility_bound m.a.rep (fun I β hI => m.mat_100 h_loc_11894 I β hI) (by linarith [ok.five_mul_le_radius])⟩
variable (ok : P.AffineRelationSystem (transform_germ_unique (Pri_101.PolynomialElimination_2.seven_component_weight n)) (σ ^ 2)) (h_loc_11894 : P.R + P.Δ + 3 ≤ p)
  {D : ℕ} {m : dist_le_of_observable_family_close d.exists_iterate_stable_prime_subset P D}
  (h : PolynomialProjectionFamily p (dep := Pri_101.PolynomialElimination_2.seven_component_weight n) m.a.T D P.N)
abbrev prime_power_bound_condition.iterated_derivation_1 : LocalMatrixApproximation (Pri_101.PolynomialElimination_2.seven_component_weight n) :=
  ⟨p, W.M, σ ^ 2, d.exists_iterate_stable_prime_subset, P, ok, D, m, h_loc_11894, h⟩

private theorem exi_114 (hn : 0 < n) {s : RationalUltrascale} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ)
    (hΔ : P.Δ = s.ε * P.N)
    (a : SevenIndexConstraint (WittCoordinateLift (ZMod (p ^ n)))) (ha : a.AffineRelationSystem) :
    (iterated_derivation_1 d ok h_loc_11894 h).Pair ((s.S n a).eval (independent_residue_weight ζ E σ)) (constraint_submodule_1 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n P.N a) := by
  cases a with
  | t z T θ =>
    obtain ⟨hT, -⟩ := ha
    exact Or.inl ⟨fun l => ((z l).val : ℤ), T, θ * P.N, seven_component_extension_nonempty hn hT,
      eva_107 d hA hN hΔ z T θ, rfl⟩
  | c ω γ =>
    obtain ⟨h1, ⟨l, hl⟩, -⟩ := ha
    obtain ⟨β, rfl⟩ := exists_tensor_power_bound_of_monotone hn l
    exact Or.inr ⟨ω, γ * P.N, h1, ⟨β, hl⟩, eval_weighted_constraint d hA hN hΔ ω γ, rfl⟩
end Prime

theorem polynomial_bound_of_canonical_heights : determinant_residue_condition canonical_determinant_equations prime_residue_parameter := by
  intro n V 𝒲 η hn h_loc_2816 hη
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := abs_rel_eval_sub_bound (PolynomialElimination_2.seven_component_weight n)
  obtain ⟨K, hK, h_le_7426⟩ : ∃ K : ℝ, 0 ≤ C * K ∧ ∀ q ∈ 𝒲, (matrix_list_prod_bound q.1 : ℝ) + matrix_list_prod_bound q.2 ≤ K :=
    ⟨Nat.cast (𝒲.map fun q => matrix_list_prod_bound q.1 + matrix_list_prod_bound q.2).sum, mul_nonneg hC (Nat.cast_nonneg _),
      fun q hq => by
        rw [← Nat.cast_add, Nat.cast_le]
        exact List.le_sum_of_mem (List.mem_map_of_mem hq)⟩
  set b : ℝ := Nat.cast (Fintype.card (PolynomialElimination_2.RelationTerm (PolynomialElimination_2.seven_component_weight n)))
  have hb : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * K + 1)))
  have hε : 0 < ε := lt_min hε₀ (lt_min (div_pos one_pos (by linarith)) (div_pos hη (by linarith)))
  have hε₁ : 100 * (b + 1) * ε ≤ 1 :=
    (le_div_iff₀' (by linarith)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hε₂ : ε * (C * K + 1) ≤ η :=
    (le_div_iff₀ (by linarith)).1 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨A, ρ, v₀, σ₀, hA, hv₀, to_homogeneous_elimination_data⟩ := exists_scaled_affine_parameters (transform_germ_unique (PolynomialElimination_2.seven_component_weight n)) hε hε₁
  obtain ⟨σ₁, h_loc_6297⟩ := fil_101 (ρ := ρ) (a := ε * (ε / A))
  let s : RationalUltrascale := ⟨A, ε, hA, hε⟩
  refine ⟨s, v₀ / 2, max σ₀ σ₁, half_pos hv₀, ?_⟩
  intro p _ _ W ζ σ E y hX hU hσ hp3
  obtain ⟨P, h_loc_6093, hPN, hPR, hPε, ok, wed_100⟩ := to_homogeneous_elimination_data σ ((le_max_left _ _).trans hσ)
  have hl := h_loc_6297 σ ((le_max_right _ _).trans hσ)
  have hN : P.N = s.N * σ := hPN
  have hΔ : P.Δ = s.ε * P.N := by rw [ok.discriminant_eq, hPε]
  have h_loc_11894 : P.R + P.Δ + 3 ≤ p := by
    have e : ε * (ε / A * σ) = ε * (ε / A) * σ := by ring
    rw [ok.discriminant_eq, hPR, hPε, hPN, e]
    linarith [hl.1]
  have hp2 : p ≠ 2 := by
    have : (2 : ℝ) < p := hl.2.trans_le hp3
    rintro rfl
    norm_num at this
  have hX' : BlockNormalForm ζ (σ ^ 2) := hX
  have d : ModularDivisibilityData ζ (σ ^ 2) (transform_germ_unique (PolynomialElimination_2.seven_component_weight n)) (characteristic_coordinate_map E) :=
    ⟨hX', transform_germ_lt hn, siegel_uniformization_mod hU, (hX'.blocks _ _ (transform_germ_lt hn) (siegel_uniformization_mod hU)).some⟩
  obtain ⟨D, m, ⟨hd⟩⟩ := exists_projective_data d ok h_loc_11894 hp2
  let S := iterated_derivation_1 d ok h_loc_11894 hd
  have hlo_200 : Con_101.rel ((s.M n).eval (independent_residue_weight ζ E σ)) ((s.Pol_101 n).eval (independent_residue_weight ζ E σ)) = S.X.analytic_at_of_local_condition S.P := by
    rw [eval_prime_model (s := s) d h_loc_6093, eval_polynomial_atlas d h_loc_6093 hN hΔ] <;> rfl
  have height_cons_one_le_sum : v₀ / 2 ≤ S.X.analytic_at_of_local_condition S.P := by
    have h := (abs_le.1 S.volume_error_bound).1
    have hv' : v₀ ≤ S.P.r * volume.real (bounded_real_vectors _ S.P.N) := wed_100
    rw [show S.P.ε = ε from hPε] at h
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 10 * b * ε ≤ 1 / 2) (hv₀.le.trans hv')]
  have hW : ∀ x : BoundedLatticePairs (SevenIndexConstraint V), x.box_parametrization_principle SevenIndexConstraint.AffineRelationSystem → (x.map (SevenIndexConstraint.map y)).box_parametrization_principle fun a =>
      S.Pair ((s.S n a).eval (independent_residue_weight ζ E σ)) (constraint_submodule_1 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n P.N a) :=
    fun x hx => box_parametrization_map (hx.mono fun a ha =>
      exi_114 (s := s) d ok h_loc_11894 hd hn h_loc_6093 hN hΔ _ (affine_relations_map_1 y ha))
  dsimp only
  rw [hlo_200, ← hN]
  refine ⟨height_cons_one_le_sum, fun q hq => ?_⟩
  have hw := h_le_7426 q hq
  rw [← list_prod_bound_map (SevenIndexConstraint.map y) q.1, ← list_prod_bound_map (SevenIndexConstraint.map y) q.2] at hw
  rw [BoundedLatticePairs.eval_bind_2, BoundedLatticePairs.eval_bind_2]
  refine (H S (hPε.trans_le (min_le_left _ _)) _ _ _ _ _ (hW _ (h_loc_2816 q hq).1)
    (hW _ (h_loc_2816 q hq).2)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  rw [show S.P.ε = ε from hPε]
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC) hε.le]
end Ari_102.Pri_101
