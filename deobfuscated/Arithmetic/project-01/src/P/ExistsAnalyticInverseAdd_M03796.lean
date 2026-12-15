import P.ArithmeticGrowthOfAuxiliaryBounds_M40018
import P.ExistsUniformValuationBoundOfIsAlgebra_M90557
import P.ExistsUniformAdjointResidualBound_M16656
set_option autoImplicit false

namespace SmoothHypersurfaces_1.EffectiveForm_1.entry_condition
open estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions
variable (K : NormalLevelSubgroup) {Γ : BoundedCoefficientFamily} {p : Γ.α → ℕ}
include K
theorem exi_104 {F : Γ.α → ℂ} (h : IsTerm Γ F) : IsTerm Γ fun a => (F a)⁻¹ := by
  have f : IsTerm (Γ.valuation_nat_eq_one_of_comap_eq fun _ => Unit) fun z => F z.1 := matrix_tuple_value K (stable_under_fiber_extension K Γ fun _ => Unit) h
  have s : IsTerm (Γ.valuation_nat_eq_one_of_comap_eq fun _ => Unit) fun z => z.2 () := (is_term_eval_section K (torsion_valuation_of_unit_order K Γ fun _ => Unit) (bounded_polynomial_projection _ ()) :)
  exact symplectic_similitude_restriction (definable_formula_or_1 K (eq K (exists_bounded_conjugate_cocharacter K f s) (affine_height_le_of_pullback_vanishes K _)) (ana_103 K (eq K f (adjoint_relation_of_comparison K _)) (eq K s (adjoint_relation_of_comparison K _)))) fun z => exists_uniform_adjoint_residual_bound (z.2 ()) (F z.1)
theorem hol_100 {F G : Γ.α → ℂ} (h : IsTerm Γ F) (h' : IsTerm Γ G) : IsTerm Γ fun a => F a / G a := is_term_congr (exists_bounded_conjugate_cocharacter K h (exi_104 K h')) fun a => div_eq_mul_inv (F a) (G a)
theorem derivation_valuation_bound_mono {n : Γ.α → ℕ} (h : GeometricallyPrimeLinearPresentation Γ n) : IsTerm Γ fun a => ((n a : ℤ) : ℂ) := K.homogeneous_term_weight.2.1 Γ (fun a => (n a : ℤ)) (K.num.1 Γ n n h h).2.2.1
theorem exists_computable_phase_bound (hp : GeometricallyPrimeLinearPresentation Γ p) {u : ∀ a, Fin (p a) → ℂ} (h : complex_coordinate_condition Γ u) : IsTerm Γ fun a => (Matrix.vandermonde (u a)).det := by
  have w := eq_of_pairing_eq_on_submodule K Γ fun a => Fin (p a) × Fin (p a)
  obtain ⟨d1, d2⟩ := ((K.prime_power_move_estimate (Γ.reindex_sigma_of_admissible fun a => Fin (p a) × Fin (p a)) (fun z => Fin (p z.1)) (fun z => Fin (p z.1)) fun _ => 0).2.2.2.2.1 fun z => z.2).1
    (is_hypersurface_presentation_snd K Γ fun a => Fin (p a) × Fin (p a))
  have a1 : IsTerm (Γ.reindex_sigma_of_admissible fun a => Fin (p a) × Fin (p a)) fun z => u z.1 z.2.2 - u z.1 z.2.1 := (exists_injective_matrix_extension K (is_term_of_coordinate_selection K w h d2) (is_term_of_coordinate_selection K w h d1) :)
  have a2 : DefinableFormula (Γ.reindex_sigma_of_admissible fun a => Fin (p a) × Fin (p a)) fun z => (z.2.1 : ℕ) + 1 ≤ z.2.2 := (padic_inv_norm_le_of_dvd K (prime_linear_presentation_add K (pri_104 K d1) (bounded_polynomial_projection _ 1)) (pri_104 K d2) :)
  have a3 : IsTerm (Γ.reindex_sigma_of_admissible fun a => Fin (p a) × Fin (p a)) fun z => if (z.2.1 : ℕ) + 1 ≤ z.2.2 then u z.1 z.2.2 - u z.1 z.2.1 else 1 :=
    (K.homogeneous_term_weight.1 _ _ _ a1 (affine_height_le_of_pullback_vanishes K _)).2.2.2.2.2 (fun z => (z.2.1 : ℕ) + 1 ≤ z.2.2) a2
  exact is_term_congr (thi_100 K (pri_110 K (analytic_relation_fraction K hp) (analytic_relation_fraction K hp)) a3) fun a => exists_orbit_parameters (u a)
theorem det (hp : GeometricallyPrimeLinearPresentation Γ p) {M : ∀ a, Fin (p a) × Fin (p a) → ℂ} (h : complex_coordinate_condition Γ M) : IsTerm Γ fun a => (Matrix.of fun i j => M a (i, j)).det := by
  have w := eq_of_pairing_eq_on_submodule K Γ fun a => Fin (p a) → Fin (p a)
  have w' := eq_of_pairing_eq_on_submodule K (Γ.reindex_sigma_of_admissible fun a => Fin (p a) → Fin (p a)) fun s => Fin (p s.1)
  have i := is_hypersurface_presentation_snd K (Γ.reindex_sigma_of_admissible fun a => Fin (p a) → Fin (p a)) fun s => Fin (p s.1)
  have d : IsHypersurfacePresentation ((Γ.reindex_sigma_of_admissible fun a => Fin (p a) → Fin (p a)).reindex_sigma_of_admissible fun s => Fin (p s.1)) (ι := fun r => Fin (p r.1.1)) fun r => r.1.2 r.2 :=
    (K.prime_power_move_estimate ((Γ.reindex_sigma_of_admissible fun a => Fin (p a) → Fin (p a)).reindex_sigma_of_admissible fun s => Fin (p s.1)) (fun r => Fin (p r.1.1)) (fun r => Fin (p r.1.1)) fun r => p r.1.1).2.2.2.2.2.1
      (fun r => r.1.2) (fun r => r.2) (map_polynomial_coefficients_2 K w' (is_hypersurface_presentation_snd K Γ fun a => Fin (p a) → Fin (p a)) :) i
  have d' : IsHypersurfacePresentation ((Γ.reindex_sigma_of_admissible fun a => Fin (p a) → Fin (p a)).reindex_sigma_of_admissible fun s => Fin (p s.1)) (ι := fun r => Fin (p r.1.1) × Fin (p r.1.1)) fun r => (r.2, r.1.2 r.2) := bounded_bilinear_relation_complexity K i d
  have m : DifferentialLieComparison Γ ((Γ.reindex_sigma_of_admissible fun a => Fin (p a) → Fin (p a)).reindex_sigma_of_admissible fun s => Fin (p s.1)) fun r => r.1.1 := com_124 K w w'
  have hp' : GeometricallyPrimeLinearPresentation (Γ.reindex_sigma_of_admissible fun a => Fin (p a) → Fin (p a)) fun s => p s.1 := (map_polynomial_coefficients_2 K w hp :)
  have p0 := is_term_of_coordinate_selection K m h (v := fun r => (r.2, r.1.2 r.2)) d'
  have a1 : IsTerm (Γ.reindex_sigma_of_admissible fun a => Fin (p a) → Fin (p a)) fun s => ∏ j, M s.1 (j, s.2 j) := (thi_100 K (analytic_relation_fraction K hp') p0 :)
  have a2 : IsTerm (Γ.reindex_sigma_of_admissible fun a => Fin (p a) → Fin (p a)) fun s => (Matrix.vandermonde fun j => (((s.2 j : ℕ) : ℤ) : ℂ)).det :=
    exists_computable_phase_bound K (Γ := Γ.reindex_sigma_of_admissible fun a => Fin (p a) → Fin (p a)) (p := fun s => p s.1) hp' (u := fun s j => (((s.2 j : ℕ) : ℤ) : ℂ)) (derivation_valuation_bound_mono K (pri_104 K d) :)
  have a3 : IsTerm Γ fun a => (Matrix.vandermonde fun j : Fin (p a) => (((j : ℕ) : ℤ) : ℂ)).det :=
    exists_computable_phase_bound K hp (u := fun a j => (((j : ℕ) : ℤ) : ℂ)) (derivation_valuation_bound_mono K (pri_104 K (is_hypersurface_presentation_snd K Γ fun a => Fin (p a))) :)
  have t : SelfAdjointLieProjection Γ fun a => Fin (p a) → Fin (p a) := ((K.prime_power_move_estimate Γ (fun a => Fin (p a)) (fun a => Fin (p a)) p).2.2.1 (analytic_relation_fraction K hp)).2.1 hp
  exact is_term_congr (hol_100 K (cont_diff_at_smul_fderiv_apply K t (exists_bounded_conjugate_cocharacter K a1 a2)) a3) fun a => det_eq_vandermonde_sum (M a)
end SmoothHypersurfaces_1.EffectiveForm_1.entry_condition

open estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions in
theorem SmoothHypersurfaces_1.EffectiveForm_1.arithmetic_geometry_of_subgroup : NormalLevelSubgroup → SmoothHypersurfaces_1.EffectiveForm_1.laurent_arithmetic_geometry_condition := fun K =>
  ⟨fun _ _ _ h h' => ⟨definable_formula_or_1 K h h', res_100 K h h'⟩, fun _ _ _ h h' => ⟨entry_condition.exi_104 K h, entry_condition.hol_100 K h h'⟩,
    fun _ _ _ _ t => ⟨fun _ h => (exists_extension_of_transcendence_basis K t h :), fun _ h => (exists_complex_absolute_value K t h :)⟩, fun _ _ _ hp h => entry_condition.det K hp h⟩
