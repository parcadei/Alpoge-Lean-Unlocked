module
public import P.ConstantHasDegreeZero_M75388
public import P.AevalScaledAlgebraMapOfHomogeneous_M28587

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

def SmoothDomainSurjection.combine_domain_surjections {M : ℕ} (Γ Γ' : SmoothDomainSurjection g M) : SmoothDomainSurjection g M :=
  have hact : ∀ τ, Siegel_1 τ → Siegel_1 (Γ'.act τ) := fun τ hτ => by
    obtain ⟨y, hy, -⟩ := exists_siegel_lift_with_value hτ 1
    rw [← hy, ← Γ'.matrix_symmetry y]
    exact Γ'.mapsTo y.2
  { map := Γ.map ∘ Γ'.map
    contDiffOn := Γ.contDiffOn.comp Γ'.contDiffOn Γ'.mapsTo
    mapsTo := Γ.mapsTo.comp Γ'.mapsTo
    surjOn := Γ.surjOn.comp Γ'.surjOn
    act := Γ.act ∘ Γ'.act
    factor τ := Γ'.factor τ * Γ.factor (Γ'.act τ)
    matrix_symmetry := fun x => by
      rw [Function.comp_apply, Γ.matrix_symmetry ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩, Γ'.matrix_symmetry x,
        Function.comp_apply]
    map_none := fun x => by
      have h := Γ.map_none ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩
      dsimp only at h
      rw [Function.comp_apply, h, Γ'.map_none x, Γ'.matrix_symmetry x, mul_assoc]
    scalar_ne_zero_of_coord_ne_zero := fun τ hτ => mul_ne_zero (Γ'.scalar_ne_zero_of_coord_ne_zero τ hτ) (Γ.scalar_ne_zero_of_coord_ne_zero _ (hact τ hτ))
    perm := Γ'.perm.trans Γ.perm
    prod_equiv_1 := Γ'.prod_equiv_1.trans Γ.prod_equiv_1
    exponent a := Γ'.exponent a + Γ.exponent (Γ'.perm a)
    det_cases_1 := Γ'.det_cases_1 + Γ.det_cases_1
    determinant_correction_eq := Γ'.determinant_correction_eq + Γ.determinant_correction_eq
    indexed_residue_compatibility := fun a s h => Γ.indexed_residue_compatibility _ _ (Γ'.indexed_residue_compatibility a s h)
    coordinate_compatibility := fun a b h => Γ.coordinate_compatibility _ _ (Γ'.coordinate_compatibility a b h)
    theta_value_eq_phase_mul := fun τ hτ a => by
      rw [Γ'.theta_value_eq_phase_mul τ hτ a, Γ.theta_value_eq_phase_mul _ (hact τ hτ), Equiv.trans_apply,
        Function.comp_apply, pow_add]
      ring
    matrix_relation_of_row_factorization := fun τ hτ E => by
      rw [Γ'.matrix_relation_of_row_factorization τ hτ E, Γ.matrix_relation_of_row_factorization _ (hact τ hτ), Function.comp_apply,
        Finset.sum_add_distrib]
      have hp : Γ.perm ∘ Γ'.perm ∘ E = (Γ'.perm.trans Γ.perm) ∘ E := rfl
      have hs : ∑ i, Γ.exponent ((Γ'.perm ∘ E) i) = ∑ i, Γ.exponent (Γ'.perm (E i)) := rfl
      rw [hp, hs, pow_add, pow_add, pow_add, mul_pow]
      ring
    pointwise_residue_condition := fun x => by
      have h := fderiv_comp x.1
        ((Γ.contDiffOn.contDiffAt ((complex_coordinate_domain g).isOpen.mem_nhds (Γ'.mapsTo x.2))).differentiableAt (by simp))
        ((Γ'.contDiffOn.contDiffAt ((complex_coordinate_domain g).isOpen.mem_nhds x.2)).differentiableAt (by simp))
      rw [h, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, Γ'.pointwise_residue_condition x,
        Γ.pointwise_residue_condition ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩, Γ'.matrix_symmetry x, pow_add, mul_pow]
      ring }

theorem SmoothDomainSurjection.torus_transform_comp {M : ℕ} (Γ Γ' : SmoothDomainSurjection g M) (F : polynomial_index_space_1 g) :
    (Γ.combine_domain_surjections Γ').torus_approximation_of_linear_maps F = Γ'.torus_approximation_of_linear_maps (Γ.torus_approximation_of_linear_maps F) :=
  rfl

private theorem residue_character_ne_zero (M : ℕ) : residue_character_component M ≠ 0 := exp_ne_zero _

theorem SmoothDomainSurjection.torus_approximation_injective {M : ℕ} (Γ : SmoothDomainSurjection g M) : Function.Injective Γ.torus_approximation_of_linear_maps := by
  refine (injective_iff_map_eq_zero Γ.torus_approximation_of_linear_maps).2 fun G hG => ?_
  obtain ⟨t, ht⟩ := siegel_coordinates_nonempty (g := g)
  let x : complex_coordinate_domain g := ⟨fun o => o.elim 0 t, ht⟩
  have hd : (fderiv ℂ Γ.map x.1).det ≠ 0 := by
    change LinearMap.det (fderiv ℂ Γ.map x.1 : (polynomial_grid g → ℂ) →ₗ[ℂ] polynomial_grid g → ℂ) ≠ 0
    rw [Γ.pointwise_residue_condition x]
    exact mul_ne_zero (pow_ne_zero _ (residue_character_ne_zero M)) (pow_ne_zero _ (Γ.scalar_ne_zero_of_coord_ne_zero _ x.2))
  have hs : HasStrictFDerivAt Γ.map
      ((fderiv ℂ Γ.map x.1).toContinuousLinearEquivOfDetNeZero hd : _ →L[ℂ] _) x.1 := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (Γ.contDiffOn.contDiffAt ((complex_coordinate_domain g).isOpen.mem_nhds x.2)).hasStrictFDerivAt (by simp)
  have hn := hs.map_nhds_eq_of_equiv
  have hz : ∀ᶠ y in nhds x.1, holomorphic_subalgebra.exists_countable_compatible_extension G (Γ.map y) = 0 := by
    filter_upwards [(complex_coordinate_domain g).isOpen.mem_nhds x.2] with y hy
    rw [holomorphic_subalgebra.extend_apply_coe_1 G ⟨Γ.map y, Γ.mapsTo hy⟩]
    exact congrArg (fun H : polynomial_index_space_1 g => H.1 ⟨y, hy⟩) hG
  have hz' : ∀ᶠ z in nhds (Γ.map x.1), holomorphic_subalgebra.exists_countable_compatible_extension G z = 0 := by
    rw [← hn]
    exact hz
  refine holomorphic_subalgebra.eq_zero_of_eventually_zero_1
    (fun y hy z hz a b ha hb hab => convex_siegel_domain_1 hy hz ha hb hab) G ⟨Γ.map x.1, Γ.mapsTo x.2⟩ ?_
  rw [nhds_subtype_eq_comap, Filter.eventually_comap]
  filter_upwards [hz'] with z hz y hy
  rw [← holomorphic_subalgebra.extend_apply_coe_1 G y, hy]
  exact hz

theorem SmoothDomainSurjection.period_degree_transform {M d : ℕ} (Γ : SmoothDomainSurjection g M) {F : polynomial_index_space_1 g}
    (hF : period_degree_condition d F) : period_degree_condition d (Γ.torus_approximation_of_linear_maps F) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun τ => Γ.factor τ ^ d * f (Γ.act τ), fun x => ?_⟩
  change F.1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ = _
  have h := hf ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  dsimp only at h
  rw [h, Γ.map_none x, Γ.matrix_symmetry x, mul_pow, mul_assoc]

theorem SmoothDomainSurjection.theta_norm_invariant {M : ℕ} (Γ : SmoothDomainSurjection g M) (x : complex_coordinate_domain g) :
    ‖fun a => (theta_constant M a).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩‖ = ‖fun a => (theta_constant M a).1 x‖ := by
  have hr : ‖residue_character_component M‖ = 1 := by
    have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [residue_character_component, h, norm_exp_ofReal_mul_I]
  have he : ∀ a, ‖(theta_constant M a).1 x‖ =
      ‖(theta_constant M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩‖ := fun a => by
    have h := congrArg (fun H : polynomial_index_space_1 g => H.1 x) (Γ.theta_constant_transformation a)
    change (theta_constant M a).1 x =
      residue_character_component M ^ Γ.exponent a * (theta_constant M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ at h
    rw [h, norm_mul, norm_pow, hr, one_pow, one_mul]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_)
  · have hb := he (Γ.perm.symm b)
    rw [Equiv.apply_symm_apply] at hb
    rw [← hb]
    exact norm_le_pi_norm (fun a => (theta_constant M a).1 x) _
  · rw [he a]
    exact norm_le_pi_norm (fun a => (theta_constant M a).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩) _

end w_arith.AbelianHeights_1
