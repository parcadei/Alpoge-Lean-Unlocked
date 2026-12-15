import P.MemOfCoordinateExtension_M00794

set_option autoImplicit false
noncomputable section
namespace Sym_100.SymplecticLieSubspaces
open Matrix Complex differential_continuity_condition Finset Sym_100.B Sym_100.SymplecticSubspaces
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation GermExpressionBound Lie power_series_order_ideal arithmeticAction_1 den is_compatible_complex_structure_1 exists_uniform_specialization_bounds exi_130 complex_of_rooted_direction_system toR exists_derivation_over_algebraic_extension SmallRangeSequence dyadic_quadratic_valuation_bound derivation_residue_set dist_le_of_approximates_linear PlaceSpecialization coefficientNorm_1 nondegenerate_matrix_conditions period_coordinate_list exponential_coordinate_list polynomial_continuity_condition_17 small_range_lie_subspace_laws root_pairing_trichotomy_2 finite_type_of_open_fiber_point lie_subspace_compatible analytic_sequence_of_auxiliary_hypotheses)
open finite_scale_index (IntegralLieBracket ad scaled_mul_mem_filtration homogeneous_system_of_integral_extension prime_quotient_substitution_relations mollify_support_and_fderiv DifferentialGeneratingSystem IntegralDifferentialBasis real_matrix_condition is_arithmetic_subgroup)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : IntegralLieBracket n} {J₀ : Fin n → ℝ} (c : SeparatingFormFamily L J₀ g m) (h₀ : J₀ ∈ homogeneous_system_of_integral_extension L)

theorem period_mem_substitution_relations (l1 : coefficientNorm_1) {𝔨 : Lie g} {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : τ ∈ exists_uniform_specialization_bounds 𝔨 ↔ complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔨 :=
  ⟨fun ⟨_, _, a, b⟩ => (((l1 g).1 τ h).2.2.2.2 _).1 b ▸ a, fun a => ⟨h, _, a, (((l1 g).1 τ h).2.2.2.2 _).2 rfl⟩⟩

abbrev map_aeval_eq_zero_of_ker_le (U : Submodule ℚ (Fin n → ℚ)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))

theorem rat_cast_int_matrix_mul_vec (X : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℚ) :
    (fun i => ((X.map (Int.cast : ℤ → ℚ) *ᵥ x) i : ℝ)) = X.map (Int.cast : ℤ → ℝ) *ᵥ fun i => (x i : ℝ) :=
  funext fun i => by simp [mulVec, dotProduct]

include h₀
theorem addition_formula_derivatives {𝔨 : Lie g} {U : Submodule ℚ (Fin n → ℚ)} (h1 : ∀ A ∈ 𝔨, ∃ x ∈ U, ∃ w, A = real_linear_combination ℚ c x + residue_subspace_element ℚ c w)
    (h2 : ∀ x ∈ U, ∃ w, real_linear_combination ℚ c x + residue_subspace_element ℚ c w ∈ 𝔨) (x : Fin n → ℝ) : x ∈ map_aeval_eq_zero_of_ker_le U ↔ ∃ w, real_linear_combination ℝ c x + residue_subspace_element ℝ c w ∈ derivation_residue_set 𝔨 := by
  refine ⟨fun h => ?_, fun ⟨w, h⟩ => ?_⟩
  · have : map_aeval_eq_zero_of_ker_le U ≤ (derivation_residue_set 𝔨 ⊔ (residue_subspace_element ℝ c).range).comap (real_linear_combination ℝ c) := Submodule.span_le.2 (by
      rintro _ ⟨x, a, rfl⟩
      obtain ⟨w, b⟩ := h2 x a
      refine Submodule.mem_sup.2 ⟨toR _, Submodule.subset_span ⟨_, b, rfl⟩, _, ⟨-fun i => (w i : ℝ), rfl⟩, ?_⟩
      rw [to_real_add, coe_linear_combination, to_real_residue_subspace, map_neg, add_neg_cancel_right])
    obtain ⟨A, a, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 (this h)
    exact ⟨-w, by rwa [← e, map_neg, add_neg_cancel_right]⟩
  · have : derivation_residue_set 𝔨 ≤ (map_aeval_eq_zero_of_ker_le U).map (real_linear_combination ℝ c) ⊔ (residue_subspace_element ℝ c).range := Submodule.span_le.2 (by
      rintro _ ⟨A, a, rfl⟩
      obtain ⟨x, b, w, rfl⟩ := h1 A a
      exact Submodule.mem_sup.2 ⟨_, ⟨_, Submodule.subset_span ⟨x, b, rfl⟩, (coe_linear_combination c x).symm⟩, _, ⟨_, (to_real_residue_subspace c w).symm⟩,
        (to_real_add _ _).symm⟩)
    obtain ⟨_, ⟨y, b, rfl⟩, _, ⟨w', rfl⟩, e⟩ := Submodule.mem_sup.1 (this h)
    exact eq_of_coordinates c h₀ (coordinate_operators_commute c w') (coordinate_operators_commute c w) e ▸ b

theorem linear_chart_automorphism (l1 : coefficientNorm_1) (p : etale_solution_specialization_lift) {𝔨 : Lie g} {U : Submodule ℚ (Fin n → ℚ)}
    (k : ∀ x, x ∈ map_aeval_eq_zero_of_ker_le U ↔ ∃ w, real_linear_combination ℝ c x + residue_subspace_element ℝ c w ∈ derivation_residue_set 𝔨) {τ : WittCoordinateLift g} {x : Fin n → ℝ} (o : c.LocalAutomorphismCompatibility τ x)
    (b : ∀ w, real_linear_combination ℝ c x + residue_subspace_element ℝ c w ∈ derivation_residue_set 𝔨 → τ ∈ exists_uniform_specialization_bounds 𝔨) : τ ∈ exists_uniform_specialization_bounds 𝔨 ↔ x ∈ finite_scale_index.exists_uniform_specialization_bounds L J₀ U := by
  refine ⟨fun h => ⟨mem_substitution_of_local_compatibility p h₀ o, ((map_aeval_eq_zero_of_ker_le U).smul_mem_iff (two_ne_zero (α := ℝ))).1 ((k _).2 ⟨c.t, ?_⟩)⟩,
    fun h => ((k x).1 h.2).elim b⟩
  rw [map_smul, ← translation_cocycle_identity, ← o.2]
  exact (period_mem_substitution_relations l1 h.1).1 h

theorem matrix_action_residue {R : Type} [Field R] [CharZero R] (M : Matrix (Fin n) (Fin n) R) :
    ∃ Φ : upper_half_plane_relation g R →ₗ[R] upper_half_plane_relation g R, ∀ x w, Φ (real_linear_combination R c x + residue_subspace_element R c w) = real_linear_combination R c (M *ᵥ x) + residue_subspace_element R c w := by
  obtain ⟨π, hπ⟩ := exists_linear_projection_onto_coordinates (R := R) c h₀
  refine ⟨LinearMap.id + real_linear_combination R c ∘ₗ (M - 1).mulVecLin ∘ₗ π, fun x w => ?_⟩
  rw [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, LinearMap.comp_apply, hπ, mulVecLin_apply,
    sub_mulVec, one_mulVec, map_sub]
  abel

theorem algebraic_adjoin_of_dimension_gap (γ : GL (Fin n) ℤ) (h : real_matrix_condition L J₀ γ) : ∃ (φ : c.transfer_derivation_bounds ≃ₗ⁅ℚ⁆ c.transfer_derivation_bounds) (ψ : upper_half_plane_relation g ℝ →ₗ[ℝ] upper_half_plane_relation g ℝ),
    (∀ A : c.transfer_derivation_bounds, ψ (toR A.1) = toR (φ A).1) ∧ ∀ x, c.mul_vec_mem_ideal (finite_scale_index.arithmeticAction_1 γ x) = ψ (c.mul_vec_mem_ideal x) := by
  choose Φ hΦ using matrix_action_residue (R := ℚ) c h₀
  obtain ⟨ψ, hψ⟩ := matrix_action_residue c h₀ (exists_congruent_lift_of_small_coordinates ℝ γ)
  have mem : ∀ M (A : c.transfer_derivation_bounds), Φ M A.1 ∈ c.transfer_derivation_bounds := fun M A => by
    obtain ⟨x, w, e⟩ := (residue_linear_combination_add c _).1 A.2
    exact (residue_linear_combination_add c _).2 ⟨M *ᵥ x, w, by rw [e, hΦ]⟩
  have exists_uniform_adjoint_residual_bound : ∀ M M', M * M' = 1 → ∀ A : c.transfer_derivation_bounds, Φ M (Φ M' A.1) = A.1 := fun M M' i A => by
    obtain ⟨x, w, e⟩ := (residue_linear_combination_add c _).1 A.2
    rw [e, hΦ, hΦ, mulVec_mulVec, i, one_mulVec]
  have li : ∀ A B : c.transfer_derivation_bounds, Φ (exists_congruent_lift_of_small_coordinates ℚ γ) (A.1 * B.1 - B.1 * A.1) =
      Φ (exists_congruent_lift_of_small_coordinates ℚ γ) A.1 * Φ (exists_congruent_lift_of_small_coordinates ℚ γ) B.1 - Φ (exists_congruent_lift_of_small_coordinates ℚ γ) B.1 * Φ (exists_congruent_lift_of_small_coordinates ℚ γ) A.1 := fun A B => by
    obtain ⟨x, w, e⟩ := (residue_linear_combination_add c _).1 A.2
    obtain ⟨y, w', e'⟩ := (residue_linear_combination_add c _).1 B.2
    have := hΦ (exists_congruent_lift_of_small_coordinates ℚ γ) (ad L ℚ x *ᵥ y) 0
    rw [map_zero, add_zero, add_zero] at this
    rw [e, e', mul_add_residue_expansion, this, hΦ, hΦ, mul_add_residue_expansion, mulVec_mulVec, mulVec_mulVec, mul_ad_eq_ad_mul h]
  refine ⟨{ toFun := fun A => ⟨_, mem (exists_congruent_lift_of_small_coordinates ℚ γ) A⟩
            map_add' := fun A B => Subtype.ext (map_add (Φ _) A.1 B.1)
            map_smul' := fun r A => Subtype.ext (map_smul (Φ _) r A.1)
            map_lie' := fun {A B} => Subtype.ext (li A B)
            invFun := fun A => ⟨_, mem (exists_congruent_lift_of_small_coordinates ℚ γ⁻¹) A⟩
            left_inv := fun A => Subtype.ext (exists_uniform_adjoint_residual_bound _ _ (lift_mul_inv_and_inv_mul γ).2 A)
            right_inv := fun A => Subtype.ext (exists_uniform_adjoint_residual_bound _ _ (lift_mul_inv_and_inv_mul γ).1 A) }, ψ, fun A => ?_, fun x => ?_⟩
  · obtain ⟨x, w, e⟩ := (residue_linear_combination_add c _).1 A.2
    change _ = toR (Φ (exists_congruent_lift_of_small_coordinates ℚ γ) A.1)
    rw [e, hΦ, to_real_add, to_real_add, coe_linear_combination, coe_linear_combination, to_real_residue_subspace, hψ, rat_cast_int_matrix_mul_vec]
  · rw [translation_cocycle_identity, translation_cocycle_identity, ← map_smul (real_linear_combination ℝ c) _ x, hψ, mulVec_smul, map_smul]
    rfl

omit h₀
theorem uniform_bounds_of_local_certificates (l1 : coefficientNorm_1) (exi_119 : period_coordinate_list) (exists_affine_fourth_power_repr : exponential_coordinate_list) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) (p : etale_solution_specialization_lift) : extension_valuation_hypothesis := fun g n m L J₀ c h₀ => by
  refine ⟨fun U hU => ?_, fun 𝔨 le ⟨τ₁, h₁⟩ => ?_, algebraic_adjoin_of_dimension_gap c h₀⟩
  · let 𝔨 : Lie g := { U.map (real_linear_combination ℚ c) ⊔ (residue_subspace_element ℚ c).range with
      lie_mem' := fun {A B} a b => by
        obtain ⟨_, ⟨x, a', rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 a
        obtain ⟨_, ⟨y, b', rfl⟩, _, ⟨w', rfl⟩, rfl⟩ := Submodule.mem_sup.1 b
        exact Submodule.mem_sup_left (S := U.map (real_linear_combination ℚ c)) ⟨_, hU x a' y b', (mul_add_residue_expansion c x y w w').symm⟩ }
    have h1 : ∀ A ∈ 𝔨, ∃ x ∈ U, ∃ w, A = real_linear_combination ℚ c x + residue_subspace_element ℚ c w := fun A a => by
      obtain ⟨_, ⟨x, a', rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 a
      exact ⟨x, a', w, rfl⟩
    have h2 : ∀ x ∈ U, ∀ w, real_linear_combination ℚ c x + residue_subspace_element ℚ c w ∈ 𝔨 := fun x a w => Submodule.mem_sup.2 ⟨_, ⟨x, a, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
    have h3 : ∀ w, residue_subspace_element ℝ c w ∈ derivation_residue_set 𝔨 := linear_combination_mem_residue_set 𝔨 c.z fun i => by
      have := h2 0 U.zero_mem (Pi.single i 1)
      rwa [map_zero, zero_add, residue_subspace_element, Fintype.linearCombination_apply_single, one_smul] at this
    refine ⟨𝔨, fun A a => (residue_linear_combination_add c A).2 (let ⟨x, _, h⟩ := h1 A a; ⟨x, h⟩), fun τ x o =>
      linear_chart_automorphism c h₀ l1 p (addition_formula_derivatives c h₀ h1 fun x a => ⟨0, h2 x a 0⟩) o fun w b => (period_mem_substitution_relations l1 o.1.1).2 ?_⟩
    rw [o.2]
    exact add_mem (Submodule.smul_mem _ _ (((derivation_residue_set 𝔨).add_mem_iff_left (h3 w)).1 b)) (h3 c.t)
  · let U := (𝔨.toSubmodule ⊔ (residue_subspace_element ℚ c).range).comap (real_linear_combination ℚ c)
    have h2 : ∀ x, x ∈ U ↔ ∃ w, real_linear_combination ℚ c x + residue_subspace_element ℚ c w ∈ 𝔨 := fun x => ⟨fun h => by
      obtain ⟨A, a, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 h
      exact ⟨-w, by rwa [← e, map_neg, add_neg_cancel_right]⟩, fun ⟨w, h⟩ =>
        Submodule.mem_sup.2 ⟨_, h, _, ⟨-w, rfl⟩, by rw [map_neg, add_neg_cancel_right]⟩⟩
    have sp : SiegelGeometry.upper_half_plane_condition_1 𝔨 := fun A a => bounded_adjoin_generator_1 c exists_affine_fourth_power_repr A (le a)
    refine ⟨U, fun x a y b => ?_, fun τ x o => linear_chart_automorphism c h₀ l1 p (addition_formula_derivatives c h₀ (fun A a => ?_) fun x => (h2 x).1) o fun w b =>
      (((polynomial_matrix_data_5 g τ₁).2.1 𝔨 ⟨h₁.1, sp, (period_mem_substitution_relations l1 h₁.1).1 h₁⟩).2.2.1 τ).2 ⟨o.1.1, sp, fun A a => ?_⟩⟩
    · obtain ⟨w, a⟩ := (h2 x).1 a
      obtain ⟨w', b⟩ := (h2 y).1 b
      exact (h2 _).2 ⟨0, by rw [map_zero, add_zero, ← mul_add_residue_expansion c x y w w']; exact 𝔨.lie_mem a b⟩
    · obtain ⟨x, w, e⟩ := (residue_linear_combination_add c A).1 (le a)
      exact ⟨x, (h2 x).2 ⟨w, e ▸ a⟩, w, e⟩
    · have a' : toR A ∈ derivation_residue_set 𝔨 := Submodule.subset_span ⟨A, a, rfl⟩
      obtain ⟨y, w', rfl⟩ := (residue_linear_combination_add c A).1 (le a)
      rw [to_real_add, coe_linear_combination, to_real_residue_subspace] at a' ⊢
      rw [o.2, adjoint_pairing_eq_twice, ← mul_add_residue_expansion c x _ w fun i => (w' i : ℝ)]
      exact Submodule.smul_mem _ _ (((exi_119 g).2.2 𝔨).2.2.1 _ b _ a')

end Sym_100.SymplecticLieSubspaces
