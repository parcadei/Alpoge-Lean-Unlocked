import P.HasPointCoordinates_M99558
import P.ExistsUniformTraceBound_M21260

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.G
open Ari_102 Ari_102.number_field_zeta_condition
open Ari_102.Pri_101 (BoundedLatticePairs determinant_product_equations RationalUltrascale subspace_distance_3)
open Ari_102.Pri_101.prime_power_bound_condition (ModularDivisibilityData LocalMatrixApproximation HomogeneousEliminationData dist_le_of_observable_family_close PolynomialProjectionFamily transform_germ_unique exists_field_extension_of_integral exists_bounded_eliminant_of_invariant_family abs_rel_eval_sub_bound exists_scaled_affine_parameters eventually_matrix_bounds_of_witt_units relation_term_divisibility_bound matrix_list_prod_bound list_prod_bound_map
  one_le_list_prod_bound)

structure PrimeResiduePrinciples : Prop where
  eval_prime_model : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : number_field_zeta_condition.IndependentSum W n} {κ : ℝ} {E : NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)}
    (d : ModularDivisibilityData ζ κ (transform_germ_unique dep) E) {σ : ℝ} {s : RationalUltrascale} {P : HomogeneousEliminationData}, Nonempty (FilteredNilpotentGenerators dep) → P.A = s.A * σ →
      (RationalUltrascale.M dep s (V := ι → ZMod (p ^ n))).eval (independent_residue_weight ζ E σ) = d.exists_iterate_stable_prime_subset.M P
  eval_polynomial_atlas : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : number_field_zeta_condition.IndependentSum W n} {κ : ℝ} {E : NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)}
    (d : ModularDivisibilityData ζ κ (transform_germ_unique dep) E) {σ : ℝ} {s : RationalUltrascale} {P : HomogeneousEliminationData}, Nonempty (FilteredNilpotentGenerators dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
      (RationalUltrascale.Pol_101 dep s (V := ι → ZMod (p ^ n))).eval (independent_residue_weight ζ E σ) = d.exists_iterate_stable_prime_subset.Pol_101 P
  eva_107 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : number_field_zeta_condition.IndependentSum W n} {κ : ℝ} {E : NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)}
    (d : ModularDivisibilityData ζ κ (transform_germ_unique dep) E) {σ : ℝ} {s : RationalUltrascale} {P : HomogeneousEliminationData}, Nonempty (FilteredNilpotentGenerators dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ),
      (RationalUltrascale.S dep s (.t z T θ)).eval (independent_residue_weight ζ E σ) =
        d.exists_iterate_stable_prime_subset.M P ⊓ d.exists_iterate_stable_prime_subset.Y (fun β => ((z β.1.1).val : ℤ)) (exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T)) 0
          ((exists_field_extension_of_integral dep T).card * P.A - θ * P.N) ⊔ d.exists_iterate_stable_prime_subset.Pol_101 P
  eval_weighted_constraint : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : number_field_zeta_condition.IndependentSum W n} {κ : ℝ} {E : NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)}
    (d : ModularDivisibilityData ζ κ (transform_germ_unique dep) E) {σ : ℝ} {s : RationalUltrascale} {P : HomogeneousEliminationData}, Nonempty (FilteredNilpotentGenerators dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (ω : ι → ℝ≥0) (γ : ℝ),
      (RationalUltrascale.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (independent_residue_weight ζ E σ) =
        d.exists_iterate_stable_prime_subset.M P ⊓ d.exists_iterate_stable_prime_subset.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.exists_iterate_stable_prime_subset.Pol_101 P
  elimination_submodule_eq : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] {n : ℕ},
    (∀ l, dep l ≤ n) → ∀ (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ),
      Pri_101.PolynomialElimination_2.weight_filtration_submodule dep (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pri_101.PolynomialElimination_2.integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) y) w θ =
        Pri_101.PolynomialElimination_2.weight_filtration_submodule dep (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (Pri_101.PolynomialElimination_2.integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) fun l => (((y l : ZMod (p ^ n))).val : ℤ)) w θ

private theorem fil_101 {ρ a : ℝ} : ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : number_field_zeta_condition.IndependentSum W n} {κ : ℝ}
  {E : NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)} (d : ModularDivisibilityData ζ κ (transform_germ_unique dep) E) {P : HomogeneousEliminationData}

private theorem exists_projective_data (ok : P.AffineRelationSystem (transform_germ_unique dep) κ) (h_loc_11894 : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : dist_le_of_observable_family_close d.exists_iterate_stable_prime_subset P D), Nonempty (PolynomialProjectionFamily p (dep := dep) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.eventually_nonempty_witt_unit_family hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (eventually_matrix_bounds_of_witt_units d.exists_iterate_stable_prime_subset ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.exi_138)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.discriminant_eq ▸ hΔ)
  exact ⟨D, m, relation_term_divisibility_bound (dep := dep) m.a.rep (fun I β => m.mat_100 h_loc_11894 I β) (by linarith [ok.five_mul_le_radius])⟩

variable (ok : P.AffineRelationSystem (transform_germ_unique dep) κ) (h_loc_11894 : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : dist_le_of_observable_family_close d.exists_iterate_stable_prime_subset P D}
  (h : PolynomialProjectionFamily p (dep := dep) m.a.T D P.N)
abbrev local_matrix_approximation : LocalMatrixApproximation dep := ⟨p, W.M, κ, d.exists_iterate_stable_prime_subset, P, ok, D, m, h_loc_11894, h⟩

private theorem affine_constraint_evaluation (hB : PrimeResiduePrinciples) (h_linIndep_45 : ∀ l, 0 < dep l ∧ dep l ≤ n) {s : RationalUltrascale} {σ : ℝ}
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {k : ℕ} {V : Type} (y : V → ι → ℤ)
    (a : SevenIndexConstraint ι V) (ha : a.AffineRelationSystem k) :
    (local_matrix_approximation d ok h_loc_11894 h).Pair ((RationalUltrascale.S dep s (map_weierstrass_point (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (independent_residue_weight ζ E σ))
      (w_arith.constraint_submodule_1 p dep P.N y a) := by
  cases a with
  | t z T θ =>
    obtain ⟨l, hl⟩ := ha.1
    refine .inl ⟨fun l => (((y z l : ℤ) : ZMod (p ^ n)).val : ℤ), T, θ * P.N,
      ⟨⟨(l, 0), (h_linIndep_45 l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, hB.eva_107 d ⟨⟨(l, 0), (h_linIndep_45 l).1⟩⟩ hA hN hΔ _ T θ, ?_⟩
    change Pri_101.PolynomialElimination_2.exists_bounded_integral_polynomial p dep _ P.N _ = Pri_101.PolynomialElimination_2.exists_bounded_integral_polynomial p dep _ P.N _
    rw [hB.elimination_submodule_eq (n := n) (fun l => (h_linIndep_45 l).2)]
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨⟨(l, 0), (h_linIndep_45 l).1⟩, hl⟩, hB.eval_weighted_constraint d ⟨⟨(l, 0), (h_linIndep_45 l).1⟩⟩ hA hN hΔ ω γ, rfl⟩
end Prime

theorem prime_power_residue_of_principles (hB : PrimeResiduePrinciples) : determinant_product_condition_3 Pri_101.canonical_determinant_equations := by
  intro ι _ _ dep n k V 𝒲 η _hne h_linIndep_45 h_loc_2816 hη
  have hne' : Nonempty (FilteredNilpotentGenerators dep) := ⟨⟨(_hne.some, 0), (h_linIndep_45 _hne.some).1⟩⟩
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := abs_rel_eval_sub_bound dep
  set kw : ℝ := (𝒲.map fun q => ((matrix_list_prod_bound q.1 : ℝ) + matrix_list_prod_bound q.2)).sum with h_le_3285
  have hk₀ : ∀ x ∈ 𝒲.map fun q => ((matrix_list_prod_bound q.1 : ℝ) + matrix_list_prod_bound q.2), 0 ≤ x := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have h_le_5788 : ∀ q ∈ 𝒲, ((matrix_list_prod_bound q.1 : ℝ) + matrix_list_prod_bound q.2) ≤ kw := fun q hq =>
    List.single_le_sum hk₀ _ (List.mem_map_of_mem hq)
  have hk₁ : 0 ≤ kw := List.sum_nonneg hk₀
  set b : ℝ := (Fintype.card (Pri_101.PolynomialElimination_2.RelationTerm dep) : ℝ) with hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * kw + 1))) with hε
  have εpos : 0 < ε := by positivity
  have h_le_2882 : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have h_le_4056 : C * kw * ε ≤ η := by
    have : ε ≤ η / (C * kw + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, wed_100, par⟩ := exists_scaled_affine_parameters (transform_germ_unique dep) εpos h_le_2882
  obtain ⟨σ₁, h_loc_6297⟩ := fil_101 (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, by positivity, ?_⟩
  intro p _ _ W ζ σ E y ex eventually_norm_sub_fderiv_le_second_variable hσ hp
  obtain ⟨P, modular_divisibility, finite_residue_type, analytic_family_algebra, h_arg_12469, ok, compact_chart_density_gluing⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := h_loc_6297 σ ((le_max_right _ _).trans hσ)
  have h_loc_9563 : P.Δ = ε * P.N := h_arg_12469 ▸ ok.discriminant_eq
  have h_loc_11894 : P.R + P.Δ + 3 ≤ p := by
    rw [analytic_family_algebra, h_loc_9563, finite_residue_type, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have ex' : Pri_101.BlockNormalForm ζ (σ ^ 2) := ex
  have lt : ∀ β : Pri_101.PolynomialElimination_2.RelationTerm dep, transform_germ_unique dep β < n := fun β => lt_of_lt_of_le β.2 (h_linIndep_45 β.1.1).2
  obtain ⟨block_diagonal_adjoint⟩ := ex'.blocks (transform_germ_unique dep) E lt eventually_norm_sub_fderiv_le_second_variable
  let d : ModularDivisibilityData ζ (σ ^ 2) (transform_germ_unique dep) E := ⟨ex', lt, eventually_norm_sub_fderiv_le_second_variable, block_diagonal_adjoint⟩
  obtain ⟨D, m, ⟨h⟩⟩ := exists_projective_data d ok h_loc_11894 hp2
  let S := local_matrix_approximation d ok h_loc_11894 h
  have analytic_at_of_local_condition : weighted_residue_sum ⟨A, ε, hA, εpos⟩ ζ E σ = S.X.analytic_at_of_local_condition S.P :=
    congrArg₂ Con_101.rel (hB.eval_prime_model d hne' modular_divisibility) (hB.eval_polynomial_atlas d hne' modular_divisibility finite_residue_type h_loc_9563)
  refine ⟨?_, fun q hq => ?_⟩
  · have mab_100 := (abs_le.1 S.volume_error_bound).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [h_arg_12469]; nlinarith
    have pos : 0 ≤ P.r * volume.real (Pri_101.prime_power_bound_condition.bounded_real_vectors (Pri_101.PolynomialElimination_2.RelationTerm dep) P.N) := wed_100.le.trans compact_chart_density_gluing
    rw [analytic_at_of_local_condition]
    change -(10 * b * P.ε * (P.r * volume.real (Pri_101.prime_power_bound_condition.bounded_real_vectors _ P.N))) ≤
      S.X.analytic_at_of_local_condition S.P - P.r * volume.real (Pri_101.prime_power_bound_condition.bounded_real_vectors _ P.N) at mab_100
    nlinarith
  · have pr := affine_constraint_evaluation d ok h_loc_11894 h hB h_linIndep_45 (s := ⟨A, ε, hA, εpos⟩) modular_divisibility finite_residue_type h_loc_9563 (k := k) y
    have key := H S (h_arg_12469.le.trans (min_le_left _ _)) (SevenIndexConstraint ι V)
      (fun a => (RationalUltrascale.S dep ⟨A, ε, hA, εpos⟩ (map_weierstrass_point (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (independent_residue_weight ζ E σ))
      (w_arith.constraint_submodule_1 p dep P.N y) q.1 q.2
      ((h_loc_2816 q hq).1.mono fun a ha => pr a ha) ((h_loc_2816 q hq).2.mono fun a ha => pr a ha)
    have h_loc_1729 : RationalUltrascale.N ⟨A, ε, hA, εpos⟩ * σ = P.N := finite_residue_type.symm
    simp only [residue_weighted_subobject, Pri_101.BoundedLatticePairs.eval_bind_2]
    rw [h_loc_1729, analytic_at_of_local_condition]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.analytic_parameter_pos.le)
    change C * _ * P.ε ≤ η
    rw [h_arg_12469]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h_le_5788 q hq) hC) εpos.le).trans h_le_4056

end w_arith.G
