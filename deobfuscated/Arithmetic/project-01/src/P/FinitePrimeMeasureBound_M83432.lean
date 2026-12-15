import P.PairingAndFueterPolyaErrorBounds_M09089

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.ConstantFamily_1
open Ari_102 Ari_102.number_field_zeta_condition
open w_arith.G
open Ari_102.Pri_101 (BoundedLatticePairs determinant_product_equations RationalUltrascale subspace_distance_3)
open Ari_102.Pri_101.prime_power_bound_condition (ModularDivisibilityData LocalMatrixApproximation HomogeneousEliminationData dist_le_of_observable_family_close PolynomialProjectionFamily transform_germ_unique exists_field_extension_of_integral exists_bounded_eliminant_of_invariant_family eventually_matrix_bounds_of_witt_units relation_term_divisibility_bound matrix_list_prod_bound)

theorem linear_expression_le_cube {ρ a : ℝ} (σ : ℝ) (h : max 2 (|ρ + a| + 2) ≤ σ) : ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : number_field_zeta_condition.IndependentSum W n} {κ : ℝ}
  {E : NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)} (d : ModularDivisibilityData ζ κ (transform_germ_unique dep) E) {P : HomogeneousEliminationData}

theorem nonempty_polynomial_projection_family (ok : P.AffineRelationSystem (transform_germ_unique dep) κ) (h_loc_11894 : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : dist_le_of_observable_family_close d.exists_iterate_stable_prime_subset P D), Nonempty (PolynomialProjectionFamily p (dep := dep) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.eventually_nonempty_witt_unit_family hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (eventually_matrix_bounds_of_witt_units d.exists_iterate_stable_prime_subset ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.exi_138)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.discriminant_eq ▸ hΔ)
  exact ⟨D, m, relation_term_divisibility_bound (dep := dep) m.a.rep (fun I β => m.mat_100 h_loc_11894 I β) (by linarith [ok.five_mul_le_radius])⟩

variable (ok : P.AffineRelationSystem (transform_germ_unique dep) κ) (h_loc_11894 : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : dist_le_of_observable_family_close d.exists_iterate_stable_prime_subset P D}
  (h : PolynomialProjectionFamily p (dep := dep) m.a.T D P.N)

theorem seven_index_affine_identity (hB : PrimeResiduePrinciples) (h_linIndep_45 : ∀ l, 0 < dep l ∧ dep l ≤ n) {s : RationalUltrascale} {σ : ℝ}
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {k : ℕ} {V : Type} (y : V → ι → ℤ)
    (a : SevenIndexConstraint ι V) (ha : a.AffineRelationSystem k) :
    (w_arith.G.local_matrix_approximation d ok h_loc_11894 h).Pair ((RationalUltrascale.S dep s (map_weierstrass_point (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (independent_residue_weight ζ E σ))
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

theorem finite_prime_measure_bound : prime_measure_condition_3 := by
  intro hB ι _ _ dep n k eva_108 h_linIndep_45 h_arg_9723 C ε hε hC h_loc_10521 congruent_one_pow h_le_2882 h_le_7483 A ρ v₀ σ₀ hA wed_100 par
  have hne' : Nonempty (FilteredNilpotentGenerators dep) := ⟨⟨(eva_108.some, 0), (h_linIndep_45 eva_108.some).1⟩⟩
  set b : ℝ := (Fintype.card (Pri_101.PolynomialElimination_2.RelationTerm dep) : ℝ) with hb
  have h_le_6043 : 100 * (b + 1) * ε ≤ 1 := h_le_2882
  intro p _ _ W ζ σ E V y ex eventually_norm_sub_fderiv_le_second_variable hσ hp
  obtain ⟨P, modular_divisibility, finite_residue_type, analytic_family_algebra, h_arg_12469, ok, compact_chart_density_gluing⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := linear_expression_le_cube (ρ := ρ) (a := ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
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
  obtain ⟨D, m, ⟨h⟩⟩ := nonempty_polynomial_projection_family d ok h_loc_11894 hp2
  let S := w_arith.G.local_matrix_approximation d ok h_loc_11894 h
  have analytic_at_of_local_condition : weighted_residue_sum ⟨A, ε, hA, hε⟩ ζ E σ = S.X.analytic_at_of_local_condition S.P :=
    congrArg₂ Con_101.rel (hB.eval_prime_model d hne' modular_divisibility) (hB.eval_polynomial_atlas d hne' modular_divisibility finite_residue_type h_loc_9563)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · have mab_100 := (abs_le.1 S.volume_error_bound).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [h_arg_12469]; nlinarith
    have pos : 0 ≤ P.r * volume.real (Pri_101.prime_power_bound_condition.bounded_real_vectors (Pri_101.PolynomialElimination_2.RelationTerm dep) P.N) := wed_100.le.trans compact_chart_density_gluing
    rw [analytic_at_of_local_condition]
    change -(10 * b * P.ε * (P.r * volume.real (Pri_101.prime_power_bound_condition.bounded_real_vectors _ P.N))) ≤
      S.X.analytic_at_of_local_condition S.P - P.r * volume.real (Pri_101.prime_power_bound_condition.bounded_real_vectors _ P.N) at mab_100
    nlinarith
  · have pr := seven_index_affine_identity d ok h_loc_11894 h hB h_linIndep_45 (s := ⟨A, ε, hA, hε⟩) modular_divisibility finite_residue_type h_loc_9563 (k := k) y
    have key := h_loc_10521 S ((le_of_eq h_arg_12469).trans congruent_one_pow) (SevenIndexConstraint ι V)
      (fun a => (RationalUltrascale.S dep ⟨A, ε, hA, hε⟩ (map_weierstrass_point (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (independent_residue_weight ζ E σ))
      (w_arith.constraint_submodule_1 p dep P.N y) x x'
      (hx.mono fun a ha => pr a ha) (hx'.mono fun a ha => pr a ha)
    have h_loc_1729 : RationalUltrascale.N ⟨A, ε, hA, hε⟩ * σ = P.N := finite_residue_type.symm
    simp only [residue_weighted_subobject, Pri_101.BoundedLatticePairs.eval_bind_2]
    rw [h_loc_1729, analytic_at_of_local_condition]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.analytic_parameter_pos.le)
    change C * _ * P.ε ≤ 1 / (k : ℝ)
    rw [h_arg_12469]
    have hw' : ((matrix_list_prod_bound x : ℝ) + matrix_list_prod_bound x') ≤ k := by exact_mod_cast hw
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hC) hε.le).trans h_le_7483

end w_arith.E.ConstantFamily_1
