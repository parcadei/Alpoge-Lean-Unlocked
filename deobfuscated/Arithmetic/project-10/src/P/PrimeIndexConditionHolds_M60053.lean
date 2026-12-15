import P.ExistsDvdOfBoxDimension_M16726
import P.MemIffSupportWeightLe_M28137
import P.ExistsUniformTraceBound_M44118

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → ℤ}

theorem constraint_le_dual_annihilator_1 (x : BoundedLatticePairs (SevenIndexConstraint ι V)) :
    x.eval (constraint_submodule_1 p dep N y) ≤ (dual_lattice_submodule p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (constraint_submodule_1 p dep N y) ⊔ x'.eval (constraint_submodule_1 p dep N y) ≤ (dual_lattice_submodule p dep N y x ⊓ dual_lattice_submodule p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (constraint_submodule_1 p dep N y) ⊓ x'.eval (constraint_submodule_1 p dep N y) ≤ (dual_lattice_submodule p dep N y x ⊔ dual_lattice_submodule p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem lattice_evaluation_constraint (x : BoundedLatticePairs (SevenIndexConstraint ι V)) :
    (dual_lattice_submodule p dep N y x).map (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype ≤
      homogeneous_dehomogenization_bound p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N (x.eval (constraint_submodule_1 p dep N y)) := by
  have h := dehomogenization_bound_antitone.1 (constraint_le_dual_annihilator_1 (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (dual_lattice_submodule p dep N y x).dualAnnihilator =
      exists_bounded_integral_polynomial p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N ((dual_lattice_submodule p dep N y x).map (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype) := by
    rw [exists_bounded_integral_polynomial, Submodule.comap_map_eq_of_injective (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).injective_subtype]
  rw [e, polynomial_submodule_eq_inf]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {K : Type} [Field K]

theorem weight_filtration_finrank_le {b : Submodule K (height_parameter_space p dep K N)} {F : Pol_101 K dep} {z : WittCoordinateLift p ι K} {θ : ℝ}
    (hF : ev K dep z F ≠ 0) (hb : ∀ Q ∈ weight_filtration p dep K 1 θ, F * Q ∈ homogeneous_dehomogenization_bound p dep K N b) :
    (Module.finrank K (weight_filtration p dep K 1 θ) : ℝ) ≤ subspace_distance_3 (exists_bounded_integral_polynomial p dep K N (weight_filtration_submodule dep K z (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun a b h => mul_left_cancel₀ hF0 h
  have h1 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset ι) = 1 := by
    funext l
    simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
  have := finrank_add_le_finrank_sup (a := exists_bounded_integral_polynomial p dep K N (weight_filtration_submodule dep K z (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero Finset.univ) θ)) (b := b)
    (M := (weight_filtration p dep K 1 θ).map (LinearMap.mulLeft K F)) (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ) (by
      rw [polynomial_submodule_eq_inf, h1, Submodule.disjoint_def]
      rintro _ ⟨Q, hQ, rfl⟩ ⟨h2, -⟩
      have h3 : trdeg_of_independent_coordinate_polynomials dep K z Q ∈ weighted_polynomial_space p dep K 1 θ := mem_weight_filtration_of_mul_1 hF h2
      have h4 := weight_filtration_preserved (fun _ => zero_le_one) z hQ
      have h5 : trdeg_of_independent_coordinate_polynomials dep K z Q = 0 := by
        by_contra abv_100
        obtain ⟨a, ha⟩ := support_nonempty.2 abv_100
        exact lt_asymm (mem_weight_submodule_iff.1 h3 a ha) (mem_weighted_submodule_iff_support.1 h4 a ha)
      have h7 := period_uniformization_add (-z) z Q
      rw [h5, map_zero, neg_add_cancel, period_action_zero] at h7
      simp [show Q = 0 from h7])
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq] at this
  rw [subspace_distance_3, le_sub_iff_add_le]
  exact_mod_cast this
end

theorem eval_atom_full_constraint {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} (v : V) (θ : ℝ) :
    (BoundedLatticePairs.atom (SevenIndexConstraint.t v Finset.univ θ) : BoundedLatticePairs (SevenIndexConstraint ι V)).eval (constraint_submodule_1 p dep N y) =
      exists_bounded_integral_polynomial p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N (weight_filtration_submodule dep (PrimeLocalAnalysis.padic_matrix_set_transform p) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (y v)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero Finset.univ) (θ * N)) :=
  rfl

theorem prime_index_condition_holds : term_presentation_condition := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ weight_filtration p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (θ * N),
      F * Q ∈ homogeneous_dehomogenization_bound p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N (x'.eval (constraint_submodule_1 p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype) hA
    exact lattice_evaluation_constraint x' hm
  have key := weight_filtration_finrank_le (N := N) (b := x'.eval (constraint_submodule_1 p dep N y)) (θ := θ * N) hF hb
  rw [← eval_atom_full_constraint (N := N) (y := y) v θ] at key
  rw [bounded_complexity_of_uniform_implication]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end w_arith.ConstantTuple_1
