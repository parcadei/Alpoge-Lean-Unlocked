import P.PrimePowerEvaluation_M69035
import P.PrimeIndexCountEqCard_M04007

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (prime_measure_space_2)

section Points
variable {ι V : Type} {p : ℕ} [Fact p.Prime]

open Classical in
private def lattice_term_vectors (y : V → ι → witt_vector_ring p) : BoundedLatticePairs (SevenIndexConstraint ι V) → Finset (ι → witt_vector_ring p)
  | .atom (.t v _ _) => {y v}
  | .atom (.c _ _) => ∅
  | .sup x x' => lattice_term_vectors y x ∪ lattice_term_vectors y x'
  | .inf x x' => lattice_term_vectors y x ∪ lattice_term_vectors y x'

private theorem atom_membership_condition (y : V → ι → witt_vector_ring p) {q : SevenIndexConstraint ι V → Prop} {s : Finset (ι → witt_vector_ring p)} :
    ∀ {x : BoundedLatticePairs (SevenIndexConstraint ι V)}, x.box_parametrization_principle q → lattice_term_vectors y x ⊆ s →
      x.box_parametrization_principle fun a => q a ∧ ∀ v T θ, a = .t v T θ → y v ∈ s
  | .atom (.t v T θ), hx, hs => ⟨hx, fun v' T' θ' e => by
      cases e
      exact hs (by simp [lattice_term_vectors])⟩
  | .atom (.c _ _), hx, _ => ⟨hx, fun _ _ _ e => by cases e⟩
  | .sup _ _, hx, hs => ⟨atom_membership_condition y hx.1 (fun _ h => hs (by simp [lattice_term_vectors, h])),
      atom_membership_condition y hx.2 (fun _ h => hs (by simp [lattice_term_vectors, h]))⟩
  | .inf _ _, hx, hs => ⟨atom_membership_condition y hx.1 (fun _ h => hs (by simp [lattice_term_vectors, h])),
      atom_membership_condition y hx.2 (fun _ h => hs (by simp [lattice_term_vectors, h]))⟩
end Points

theorem prime_measure_theorem_1 : prime_measure_of_evaluation_and_specialization := by
  classical
  intro h_loc_10521 house_zero_2 com_102 h_le_1890 h_loc_11455 ι _ _ dep n k eva_108 h_linIndep_45 h_arg_9723 ε hε congruent_one_pow h_le_2882 h_le_7483 A ρ v₀ σ₀ hA wed_100 par
  have hne' : Nonempty (G.FilteredNilpotentGenerators dep) := ⟨⟨(eva_108.some, 0), (h_linIndep_45 eva_108.some).1⟩⟩
  set b : ℝ := (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ)
  have h_le_6043 : 100 * (b + 1) * ε ≤ 1 := h_le_2882
  intro p _ _ W ζ ξ σ l E V y hC hU hσ hp
  obtain ⟨P, modular_divisibility, finite_residue_type, analytic_family_algebra, h_arg_12469, ok, compact_chart_density_gluing⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := w_arith.E.ConstantFamily_1.linear_expression_le_cube (ρ := ρ) (a := ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
  have h_loc_9563 : P.Δ = ε * P.N := h_arg_12469 ▸ ok.discriminant_eq
  have h_loc_11894 : P.R + P.Δ + 3 ≤ p := by
    rw [analytic_family_algebra, h_loc_9563, finite_residue_type, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have hdn : ∀ i, dep i ≤ n := fun i => (h_linIndep_45 i).2
  have base : ∀ (d : ModularDivisibilityData ζ (σ ^ 2) (transform_germ_unique dep) E) (D : ℕ) (m : dist_le_of_observable_family_close d.exists_iterate_stable_prime_subset P D) (h : PolynomialProjectionFamily p (dep := dep) m.a.T D P.N),
      ultrascale_value ξ E (exists_unit_coords_same_valuation dep p) σ ⟨A, ε, hA, hε⟩ = (G.local_matrix_approximation d ok h_loc_11894 h).X.analytic_at_of_local_condition (G.local_matrix_approximation d ok h_loc_11894 h).P := by
    intro d D m h
    rw [(house_zero_2 dep p W n ζ ξ (σ ^ 2) l E hC hU σ ⟨A, ε, hA, hε⟩).2.2.1]
    exact congrArg₂ Con_101.rel (G.prime_residue_principles.eval_prime_model d hne' modular_divisibility) (G.prime_residue_principles.eval_polynomial_atlas d hne' modular_divisibility finite_residue_type h_loc_9563)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · obtain ⟨d, D, m, h, -⟩ := h_loc_10521 dep p W n ζ ξ (σ ^ 2) l E P ok h_loc_11894 ∅ hp2 hdn hC hU
    let S := G.local_matrix_approximation d ok h_loc_11894 h
    have mab_100 := (abs_le.1 S.volume_error_bound).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [h_arg_12469]; nlinarith
    have pos : 0 ≤ P.r * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) P.N) := wed_100.le.trans compact_chart_density_gluing
    rw [base d D m h]
    change -(10 * b * P.ε * (P.r * volume.real (bounded_real_vectors _ P.N))) ≤
      S.X.analytic_at_of_local_condition S.P - P.r * volume.real (bounded_real_vectors _ P.N) at mab_100
    nlinarith
  · obtain ⟨d, D, m, h, h_cont_63⟩ := h_loc_10521 dep p W n ζ ξ (σ ^ 2) l E P ok h_loc_11894 (lattice_term_vectors y x ∪ lattice_term_vectors y x') hp2 hdn
      hC hU
    let S := G.local_matrix_approximation d ok h_loc_11894 h
    have pr : ∀ a : SevenIndexConstraint ι V, (a.AffineRelationSystem k ∧ ∀ v T θ, a = .t v T θ → y v ∈ lattice_term_vectors y x ∪ lattice_term_vectors y x') →
        ConjugateTorusForms S ((G.RationalUltrascale.S dep ⟨A, ε, hA, hε⟩ (G.map_weierstrass_point (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
          (weighted_residue_subobject ξ E (exists_unit_coords_same_valuation dep p) σ)) (constraint_submodule p dep P.N y a) := fun a ha =>
      h_le_1890 dep p W n ζ ξ (σ ^ 2) l E d P ok h_loc_11894 D m h ⟨A, ε, hA, hε⟩ σ k y a house_zero_2 com_102 hC h_linIndep_45 modular_divisibility finite_residue_type h_loc_9563 ha.1
        fun v T θ e hT => h_cont_63 _ (ha.2 v T θ e) T hT
    have key := h_loc_11455 dep S ((le_of_eq h_arg_12469).trans congruent_one_pow) (SevenIndexConstraint ι V)
      (fun a => (G.RationalUltrascale.S dep ⟨A, ε, hA, hε⟩ (G.map_weierstrass_point (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
        (weighted_residue_subobject ξ E (exists_unit_coords_same_valuation dep p) σ)) (constraint_submodule p dep P.N y) x x'
      ((atom_membership_condition y hx Finset.subset_union_left).mono pr)
      ((atom_membership_condition y hx' Finset.subset_union_right).mono pr)
    have h_loc_1729 : RationalUltrascale.N ⟨A, ε, hA, hε⟩ * σ = P.N := finite_residue_type.symm
    simp only [lattice_pair_element, lattice_pair_comparison, BoundedLatticePairs.eval_bind_2]
    rw [h_loc_1729, base d D m h]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.analytic_parameter_pos.le)
    change w_arith.E.ConstantFamily_1.pairing_bound_1 (w_arith.E.ConstantFamily_1.o097893 dep) * _ * P.ε ≤ 1 / (k : ℝ)
    rw [h_arg_12469]
    have hw' : ((matrix_list_prod_bound x : ℝ) + matrix_list_prod_bound x') ≤ k := by exact_mod_cast hw
    have hw0 : (0 : ℝ) ≤ (matrix_list_prod_bound x : ℝ) + matrix_list_prod_bound x' := by positivity
    rcases le_or_gt 0 (w_arith.E.ConstantFamily_1.pairing_bound_1 (w_arith.E.ConstantFamily_1.o097893 dep)) with analytic_geometry | analytic_geometry
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' analytic_geometry) hε.le).trans h_le_7483
    · have : w_arith.E.ConstantFamily_1.pairing_bound_1 (w_arith.E.ConstantFamily_1.o097893 dep) * ((matrix_list_prod_bound x : ℝ) + matrix_list_prod_bound x') * ε ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg analytic_geometry.le hw0) hε.le
      exact this.trans (by positivity)

end w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
