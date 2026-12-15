import P.MapAevalEqZeroOfKerLe_M24634

set_option autoImplicit false
noncomputable section
namespace Sym_100.FiniteSymplecticGroups
open Matrix Complex differential_continuity_condition Finset Sym_100.B Sym_100.SymplecticSubspaces Sym_100.SymplecticLieSubspaces
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation GermExpressionBound Lie power_series_order_ideal arithmeticAction_1 den is_compatible_complex_structure_1 exists_uniform_specialization_bounds exi_130 complex_of_rooted_direction_system toR exists_derivation_over_algebraic_extension SmallRangeSequence dyadic_quadratic_valuation_bound derivation_residue_set dist_le_of_approximates_linear PlaceSpecialization coefficientNorm_1 nondegenerate_matrix_conditions period_coordinate_list exponential_coordinate_list finite_type_of_open_fiber_point lie_subspace_compatible analytic_sequence_of_auxiliary_hypotheses congruent_at_prime)
open finite_scale_index (IntegralLieBracket ad scaled_mul_mem_filtration homogeneous_system_of_integral_extension prime_quotient_substitution_relations mollify_support_and_fderiv DifferentialGeneratingSystem IntegralDifferentialBasis real_matrix_condition is_arithmetic_subgroup)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : IntegralLieBracket n} {J₀ : Fin n → ℝ}

theorem finite_index_of_finite_labels {G ι : Type} [Group G] [Finite ι] (Λ : Subgroup G) (κ : G → ι) (h : ∀ a b, κ a = κ b → a⁻¹ * b ∈ Λ) :
    Λ.FiniteIndex := by
  have : Finite (G ⧸ Λ) := Finite.of_injective (fun q => κ q.out) fun p q e => by
    rw [← p.out_eq, ← q.out_eq]
    exact QuotientGroup.eq.2 (h _ _ e)
  exact Subgroup.finiteIndex_of_finite_quotient

theorem exists_common_matrix_denominator {ι : Type} [Finite ι] (q : ι → ℚ) : ∃ (D : ℕ) (k : ι → ℤ), 0 < D ∧ ∀ i, (k i : ℚ) = D * q i := by
  have := Fintype.ofFinite ι
  choose k hk using fun p => dvd_prod_of_mem (fun p => (q p).den) (mem_univ p)
  refine ⟨_, fun i => k i * (q i).num, prod_pos fun p (_ : p ∈ univ) => (q p).den_pos, fun i => ?_⟩
  rw [hk i, Int.cast_mul, ← Rat.mul_den_eq_num]
  push_cast
  ring

section
variable (R : Type) [CommRing R]
def finite_type_countable_fibre_relations : GermExpressionBound g →* upper_half_plane_relation g R := (Int.castRingHom R).mapMatrix.toMonoidHom.comp (Submonoid.subtype _)
def exists_alg_equiv_of_fixed_values (δ : GermExpressionBound g) : upper_half_plane_relation g R →ₗ[R] upper_half_plane_relation g R := .mulRight R (finite_type_countable_fibre_relations R δ⁻¹) ∘ₗ .mulLeft R (finite_type_countable_fibre_relations R δ)
variable {R}
theorem inverse_relation_mul_self (δ : GermExpressionBound g) : finite_type_countable_fibre_relations R δ⁻¹ * finite_type_countable_fibre_relations R δ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem fiber_matrix_mul_inv (δ : GermExpressionBound g) : finite_type_countable_fibre_relations R δ * finite_type_countable_fibre_relations R δ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem matrix_action_eq_conjugation (δ : GermExpressionBound g) (Y : upper_half_plane_relation g R) : exists_alg_equiv_of_fixed_values R δ Y = finite_type_countable_fibre_relations R δ * Y * finite_type_countable_fibre_relations R δ⁻¹ := rfl
theorem one_action_apply_1 (Y : upper_half_plane_relation g R) : exists_alg_equiv_of_fixed_values R 1 Y = Y := by rw [matrix_action_eq_conjugation, inv_one, map_one, one_mul, mul_one]
theorem subspace_image_inverse (a b : GermExpressionBound g) (Y : upper_half_plane_relation g R) : exists_alg_equiv_of_fixed_values R (a * b) Y = exists_alg_equiv_of_fixed_values R a (exists_alg_equiv_of_fixed_values R b Y) := by
  simp only [matrix_action_eq_conjugation, _root_.mul_inv_rev, map_mul, mul_assoc]
theorem conjugation_eq_of_commute (a : GermExpressionBound g) (Y : upper_half_plane_relation g R) : exists_alg_equiv_of_fixed_values R a⁻¹ (exists_alg_equiv_of_fixed_values R a Y) = Y ∧ exists_alg_equiv_of_fixed_values R a (exists_alg_equiv_of_fixed_values R a⁻¹ Y) = Y :=
  ⟨by rw [← subspace_image_inverse, inv_mul_cancel, one_action_apply_1], by rw [← subspace_image_inverse, mul_inv_cancel, one_action_apply_1]⟩
theorem local_matrix_data_mul_1 (δ : GermExpressionBound g) (Y Z : upper_half_plane_relation g R) : exists_alg_equiv_of_fixed_values R δ (Y * Z) = exists_alg_equiv_of_fixed_values R δ Y * exists_alg_equiv_of_fixed_values R δ Z := by
  simp only [matrix_action_eq_conjugation, mul_assoc]
  rw [← mul_assoc (finite_type_countable_fibre_relations R δ⁻¹), inverse_relation_mul_self, one_mul]
end

theorem map_relation_rat_real (δ : GermExpressionBound g) : toR (finite_type_countable_fibre_relations ℚ δ) = finite_type_countable_fibre_relations ℝ δ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem realification_subspace_action (δ : GermExpressionBound g) (A : upper_half_plane_relation g ℚ) : toR (exists_alg_equiv_of_fixed_values ℚ δ A) = exists_alg_equiv_of_fixed_values ℝ δ (toR A) := by
  have t : ∀ A B : upper_half_plane_relation g ℚ, toR (A * B) = toR A * toR B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℝ)
  rw [matrix_action_eq_conjugation, t, t, map_relation_rat_real, map_relation_rat_real, matrix_action_eq_conjugation]
theorem subspace_image_valuation_estimate (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (δ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) :
    arithmeticAction_1 δ.1 τ ∈ exi_130 g ∧ complex_of_rooted_direction_system (arithmeticAction_1 δ.1 τ) = exists_alg_equiv_of_fixed_values ℝ δ (complex_of_rooted_direction_system τ) := by
  obtain ⟨a, b, -⟩ := ((exists_square_decomposition_of_quartic g).2.2.2 _ ((exists_square_decomposition_of_quartic g).2.1 δ).1).2 τ h
  rw [(exists_square_decomposition_of_quartic g).1, b, show toR (exists_derivation_over_algebraic_extension δ.1) = finite_type_countable_fibre_relations ℝ δ from map_relation_rat_real δ, inv_eq_left_inv (inverse_relation_mul_self δ)]
  exact ⟨a, rfl⟩

theorem nz {𝔥 : Lie g} {δ : GermExpressionBound g} (h : δ ∈ vanishes_on_lifts 𝔥) : ∀ Y ∈ derivation_residue_set 𝔥, exists_alg_equiv_of_fixed_values ℝ δ Y ∈ derivation_residue_set 𝔥 := by
  refine Subgroup.closure_induction (p := fun δ _ => ∀ Y ∈ derivation_residue_set 𝔥, exists_alg_equiv_of_fixed_values ℝ δ Y ∈ derivation_residue_set 𝔥)
    (fun δ h Y y => (Submodule.span_le (p := (derivation_residue_set 𝔥).comap (exists_alg_equiv_of_fixed_values ℝ δ))).2 ?_ y) (fun Y y => by rwa [one_action_apply_1])
    (fun a b _ _ ha hb Y y => by rw [subspace_image_inverse]; exact ha _ (hb _ y)) (fun a _ ha Y y => ?_) h
  · rintro _ ⟨A, a, rfl⟩
    obtain ⟨B, b, e⟩ := h A a
    refine Submodule.subset_span ⟨B, b, (Eq.trans ?_ (congrArg (· * finite_type_countable_fibre_relations ℝ δ⁻¹) e).symm)⟩
    change _ = _ * finite_type_countable_fibre_relations ℝ δ * finite_type_countable_fibre_relations ℝ δ⁻¹
    rw [mul_assoc, fiber_matrix_mul_inv, mul_one]
  · obtain ⟨Z, e⟩ := (LinearMap.injective_iff_surjective (f := (exists_alg_equiv_of_fixed_values ℝ a).restrict ha)).1 (fun Z Z' e => Subtype.ext
      ((conjugation_eq_of_commute a Z.1).1.symm.trans ((congrArg (exists_alg_equiv_of_fixed_values ℝ a⁻¹) (congrArg Subtype.val e)).trans (conjugation_eq_of_commute a Z'.1).1))) ⟨Y, y⟩
    rw [← show exists_alg_equiv_of_fixed_values ℝ a Z.1 = Y from congrArg Subtype.val e, (conjugation_eq_of_commute a _).1]
    exact Z.2

variable (c : SeparatingFormFamily L J₀ g m)
def CanonicalAnticommutationRelations (δ : GermExpressionBound g) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x w, ∃ w', exists_alg_equiv_of_fixed_values ℝ δ (real_linear_combination ℝ c x + residue_subspace_element ℝ c w) = real_linear_combination ℝ c (M *ᵥ x) + residue_subspace_element ℝ c w'

variable {c} (h₀ : J₀ ∈ homogeneous_system_of_integral_extension L) {a b : GermExpressionBound g} {M M' : Matrix (Fin n) (Fin n) ℝ}
theorem unit_relations_iff_algebraic_independent : CanonicalAnticommutationRelations c 1 1 := fun x w => ⟨w, by rw [one_action_apply_1, one_mulVec]⟩
theorem intertwining_mul (h : CanonicalAnticommutationRelations c a M) (k : CanonicalAnticommutationRelations c b M') : CanonicalAnticommutationRelations c (a * b) (M * M') := fun x w => by
  obtain ⟨w', e⟩ := k x w
  rw [subspace_image_inverse, e, ← mulVec_mulVec]
  exact h _ _
include h₀
theorem weierstrass_unit_comparison (h : CanonicalAnticommutationRelations c a M) (k : CanonicalAnticommutationRelations c a M') : M = M' := exists_endomorphism_of_transcendence_basis fun _ x => congrArg _ <|
  let ⟨w, e⟩ := h x 0
  let ⟨w', e'⟩ := k x 0
  eq_of_coordinates c h₀ (coordinate_operators_commute c w) (coordinate_operators_commute c w') (e.symm.trans e')
theorem anticommutation_inv (z : a ∈ vanishes_on_lifts c.transfer_derivation_bounds) (h : CanonicalAnticommutationRelations c a M) (i : M' * M = 1) : CanonicalAnticommutationRelations c a⁻¹ M' := fun x w => by
  obtain ⟨y, w', e⟩ := (mem_real_span_of_rational_duals c _).1 (nz (inv_mem z) _ ((mem_real_span_of_rational_duals c _).2 ⟨x, w, rfl⟩))
  obtain ⟨w'', e'⟩ := h y w'
  rw [← e, (conjugation_eq_of_commute a _).2] at e'
  exact ⟨w', by rw [e, eq_of_coordinates c h₀ (coordinate_operators_commute c w) (coordinate_operators_commute c w'') e', mulVec_mulVec, i, one_mulVec]⟩
theorem intertwine_ad_of_anticommutation (h : CanonicalAnticommutationRelations c a M) (x : Fin n → ℝ) : M * ad L ℝ x = ad L ℝ (M *ᵥ x) * M := exists_endomorphism_of_transcendence_basis fun _ y => congrArg _ (by
  obtain ⟨w, e⟩ := h x 0
  obtain ⟨w', e'⟩ := h y 0
  obtain ⟨w'', e''⟩ := h (ad L ℝ x *ᵥ y) 0
  rw [map_zero, add_zero, ← mul_add_residue_expansion c x y 0 0, map_sub, local_matrix_data_mul_1, local_matrix_data_mul_1, e, e', mul_add_residue_expansion, mulVec_mulVec, mulVec_mulVec] at e''
  exact eq_of_coordinates c h₀ (coordinate_operators_commute c w'') (fun _ => Commute.zero_left _) (e''.symm.trans (add_zero _).symm))
theorem local_compatibility_action (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (p : etale_solution_specialization_lift) (h : CanonicalAnticommutationRelations c a M) {τ : WittCoordinateLift g} {x : Fin n → ℝ} (o : c.LocalAutomorphismCompatibility τ x) :
    c.LocalAutomorphismCompatibility (arithmeticAction_1 a.1 τ) (M *ᵥ x) := by
  obtain ⟨s, e⟩ := subspace_image_valuation_estimate exists_square_decomposition_of_quartic a o.1.1
  obtain ⟨w, e'⟩ := h ((2 : ℝ) • x) c.t
  rw [map_smul, ← translation_cocycle_identity, ← o.2, ← e] at e'
  obtain ⟨y, -, o'⟩ := p g n m L J₀ c h₀ _ ((period_mem_substitution_relations l1 s).2 ((mem_real_span_of_rational_duals c _).2 ⟨_, _, e'⟩))
  rw [o'.2, translation_cocycle_identity, ← map_smul, mulVec_smul] at e'
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) (eq_of_coordinates c h₀ (coordinate_operators_commute c _) (coordinate_operators_commute c w) e') ▸ o'
theorem residue_action_eq (z : a ∈ vanishes_on_lifts c.transfer_derivation_bounds) (w : Fin m → ℝ) : ∃ w', exists_alg_equiv_of_fixed_values ℝ a (residue_subspace_element ℝ c w) = residue_subspace_element ℝ c w' := by
  obtain ⟨y, w', e⟩ := (mem_real_span_of_rational_duals c _).1 (nz z _ ((mem_real_span_of_rational_duals c _).2 ⟨0, w, rfl⟩))
  rw [map_zero, zero_add] at e
  have : 0 = y := eq_of_coordinates c h₀ (fun u => by
    obtain ⟨u', v, f⟩ := (mem_real_span_of_rational_duals c _).1 (nz (inv_mem z) _ ((mem_real_span_of_rational_duals c _).2 ⟨u, 0, rfl⟩))
    rw [map_zero, add_zero] at f
    rw [← (conjugation_eq_of_commute a (real_linear_combination ℝ c u)).2, f]
    exact (local_matrix_data_mul_1 _ _ _).symm.trans ((congrArg _ ((coordinate_operators_commute c w u').add_right (residue_elements_commute c w v)).eq).trans (local_matrix_data_mul_1 _ _ _)))
    (coordinate_operators_commute c w') (((congrArg (· + _) (map_zero _)).trans (zero_add _)).trans e)
  exact ⟨w', by rw [e, ← this, map_zero, zero_add]⟩

variable (c) in
theorem exists_integral_anticommutation_matrix (exi_119 : period_coordinate_list) : ∃ N : ℕ, 0 < N ∧ ∀ a ∈ vanishes_on_lifts c.transfer_derivation_bounds, congruent_at_prime N a.1 1 →
    ∃ X : Matrix (Fin n) (Fin n) ℤ, CanonicalAnticommutationRelations c a (X.map (Int.cast : ℤ → ℝ)) := by
  obtain ⟨π, hπ⟩ := exists_linear_projection_onto_coordinates (R := ℚ) c h₀
  obtain ⟨D, k, padic_field_derivation, hk⟩ := exists_common_matrix_denominator fun p : Fin n × power_series_order_ideal g × power_series_order_ideal g => c.ρ p.1 p.2.1 p.2.2
  obtain ⟨E, l, inverse_matrix_relations, hl⟩ := exists_common_matrix_denominator fun p : Fin n × power_series_order_ideal g × power_series_order_ideal g => π (single p.2.1 p.2.2 1) p.1
  refine ⟨E * D, mul_pos inverse_matrix_relations padic_field_derivation, fun a z h => ?_⟩
  choose V hV using h
  let q : upper_half_plane_relation g ℤ →+* upper_half_plane_relation g ℚ := (Int.castRingHom ℚ).mapMatrix
  have h1 : ∀ (W : upper_half_plane_relation g ℤ) i, ∃ s : ℤ, (s : ℚ) = E * π (q W) i := fun W i => ⟨∑ r, ∑ t, W r t * l (i, r, t), by
    rw [matrix_eq_sum_single (q W)]
    simp only [map_sum, Finset.sum_apply, mul_sum, Int.cast_sum, Int.cast_mul, hl]
    refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
    rw [show single r t (q W r t) = (W r t : ℚ) • single r t 1 by rw [smul_single, smul_eq_mul, mul_one]; rfl, map_smul,
      Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩
  choose s hs using h1
  have h2 : ∀ j, ∃ W, exists_alg_equiv_of_fixed_values ℚ a (c.ρ j) = c.ρ j + (E : ℚ) • q W := fun j => by
    refine ⟨(of V * of (fun r t => k (j, r, t)) - of (fun r t => k (j, r, t)) * of V) * a⁻¹.1, ?_⟩
    have e1 : q (of fun r t => k (j, r, t)) = (D : ℚ) • c.ρ j := Matrix.ext fun r t => hk (j, r, t)
    have e2 : finite_type_countable_fibre_relations ℚ a = 1 + (E * D : ℚ) • q (of V) := by
      rw [← sub_eq_iff_eq_add', ← map_one q]
      refine (map_sub q a.1 1).symm.trans (Matrix.ext fun r t => (congrArg (Int.cast : ℤ → ℚ) (hV r t)).trans ?_)
      simp [q]
    have spe_100 : exists_alg_equiv_of_fixed_values ℚ a (c.ρ j) = c.ρ j + (finite_type_countable_fibre_relations ℚ a * c.ρ j - c.ρ j * finite_type_countable_fibre_relations ℚ a) * finite_type_countable_fibre_relations ℚ a⁻¹ := by
      rw [sub_mul, mul_assoc (c.ρ j), fiber_matrix_mul_inv, mul_one, add_sub_cancel, matrix_action_eq_conjugation]
    rw [spe_100, map_mul, map_sub, map_mul, map_mul, e1, show q a⁻¹.1 = finite_type_countable_fibre_relations ℚ a⁻¹ from rfl]
    generalize finite_type_countable_fibre_relations ℚ a⁻¹ = b
    rw [e2]
    simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    module
  have r : ∀ j, c.ρ j = real_linear_combination ℚ c (Pi.single j 1) + residue_subspace_element ℚ c 0 := fun j => by
    rw [map_zero, add_zero, real_linear_combination, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have h3 : ∀ j, ∃ (X : Fin n → ℤ) (w : Fin m → ℝ), exists_alg_equiv_of_fixed_values ℝ a (toR (c.ρ j)) = real_linear_combination ℝ c (fun i => X i) + residue_subspace_element ℝ c w := fun j => by
    obtain ⟨y, w, e⟩ := (residue_linear_combination_add c _).1 ((((exi_119 g).2.2 c.transfer_derivation_bounds).2.1 (exists_alg_equiv_of_fixed_values ℚ a (c.ρ j))).1 (by
      rw [realification_subspace_action]
      exact nz z _ (Submodule.subset_span ⟨_, (residue_linear_combination_add c _).2 ⟨_, _, r j⟩, rfl⟩)))
    obtain ⟨W, hW⟩ := h2 j
    have f := congrArg π (hW.symm.trans e)
    rw [hπ, map_add, map_smul, (congrArg π (r j)).trans (hπ _ _)] at f
    have : ∀ i, ∃ X : ℤ, (X : ℚ) = y i := fun i => ⟨Pi.single (M := fun _ => ℤ) j 1 i + s W i, by
      rw [← f, Int.cast_add, hs]
      simp [Pi.single_apply]⟩
    choose X hX using this
    refine ⟨X, fun i => w i, ?_⟩
    rw [← realification_subspace_action, e, to_real_add, coe_linear_combination, to_real_residue_subspace]
    simp only [← hX, Rat.cast_intCast]
  choose X w hX using h3
  refine ⟨(of X)ᵀ, fun x v => ?_⟩
  obtain ⟨v', e⟩ := residue_action_eq h₀ z v
  refine ⟨∑ j, x j • w j + v', ?_⟩
  have : (of X)ᵀ.map (Int.cast : ℤ → ℝ) *ᵥ x = ∑ j, x j • fun i => (X j i : ℝ) := funext fun i => by
    simp [mulVec, dotProduct, mul_comm]
  rw [map_add, e, this, map_add, map_sum, map_sum, ← add_assoc, ← sum_add_distrib]
  rw [show real_linear_combination ℝ c x = ∑ j, x j • toR (c.ρ j) from Fintype.linearCombination_apply _ _ _, map_sum]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  rw [map_smul, hX, map_smul, map_smul, smul_add]

theorem real_matrix_condition_of_lift (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (p : etale_solution_specialization_lift) (o : local_automorphism_compatibility_criterion) (z : a ∈ vanishes_on_lifts c.transfer_derivation_bounds) {γ : GL (Fin n) ℤ} (h : CanonicalAnticommutationRelations c a (exists_congruent_lift_of_small_coordinates ℝ γ)) :
    real_matrix_condition L J₀ γ := by
  have k : ∀ {a M}, CanonicalAnticommutationRelations c a M → ∀ x ∈ prime_quotient_substitution_relations L J₀, M *ᵥ x ∈ prime_quotient_substitution_relations L J₀ := fun h x d =>
    (o g n m L J₀ c h₀ x d).elim fun _ v => mem_substitution_of_local_compatibility p h₀ (local_compatibility_action h₀ l1 exists_square_decomposition_of_quartic p h v)
  refine ⟨fun x => Matrix.map_injective (Int.cast_injective (α := ℝ)) ?_, Set.Subset.antisymm ?_ fun x d =>
    ⟨_, k (anticommutation_inv h₀ z h (lift_mul_inv_and_inv_mul γ).2) x d, ?_⟩⟩
  · have mp : ∀ y : Fin n → ℤ, (ad L ℤ y).map (Int.castRingHom ℝ) = ad L ℝ fun i => y i := fun y => by
      ext p q
      simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, eq_intCast, Int.cast_id]
    refine (Matrix.map_mul (f := Int.castRingHom ℝ)).trans (Eq.trans ?_ (Matrix.map_mul (f := Int.castRingHom ℝ)).symm)
    rw [mp, mp]
    refine (intertwine_ad_of_anticommutation h₀ h _).trans (congrArg (ad L ℝ · * exists_congruent_lift_of_small_coordinates ℝ γ) (funext fun i => ?_))
    simp [mulVec, dotProduct]
  · rintro _ ⟨x, d, rfl⟩
    exact k h x d
  · change exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ exists_congruent_lift_of_small_coordinates ℝ γ⁻¹ *ᵥ x = x
    rw [mulVec_mulVec, (lift_mul_inv_and_inv_mul γ).1, one_mulVec]

omit h₀
theorem uniform_bound_of_auxiliary_estimates (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (exi_119 : period_coordinate_list) (p : etale_solution_specialization_lift) (o : local_automorphism_compatibility_criterion) : intermediate_field_ideal_condition_3 := fun g n m L J₀ c h₀ Γ a ⟨_, T, hT, local_orbit_comparison⟩ ha => by
  obtain ⟨N, is_compatible_lie_extension, hN⟩ := exists_integral_anticommutation_matrix c h₀ exi_119
  let Λ : Subgroup (vanishes_on_lifts c.transfer_derivation_bounds) :=
    { carrier := {δ | ∃ γ ∈ Γ, CanonicalAnticommutationRelations c δ.1 (exists_congruent_lift_of_small_coordinates ℝ γ)}
      one_mem' := ⟨1, one_mem _, by rw [matrix_lift_one]; exact unit_relations_iff_algebraic_independent⟩
      mul_mem' := fun ⟨γ, a, h⟩ ⟨γ', b, k⟩ => ⟨_, mul_mem a b, by rw [lift_mul_eq_lift_add]; exact intertwining_mul h k⟩
      inv_mem' := fun {δ} ⟨γ, a, h⟩ => ⟨_, inv_mem a, anticommutation_inv h₀ δ.2 h (lift_mul_inv_and_inv_mul γ).2⟩ }
  let red : vanishes_on_lifts c.transfer_derivation_bounds → upper_half_plane_relation g (ZMod N) := fun δ => finite_type_countable_fibre_relations (ZMod N) δ.1
  have H0 : ∀ u v, red u = red v → ∃ X : Matrix (Fin n) (Fin n) ℤ, CanonicalAnticommutationRelations c (u⁻¹ * v).1 (X.map (Int.cast : ℤ → ℝ)) :=
    fun u v e => hN _ (u⁻¹ * v).2 fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun (congrFun
      (show finite_type_countable_fibre_relations (ZMod N) 1 = finite_type_countable_fibre_relations (ZMod N) (u.1⁻¹ * v.1) by
        rw [map_mul, map_one, ← show finite_type_countable_fibre_relations (ZMod N) u.1 = finite_type_countable_fibre_relations (ZMod N) v.1 from e, inverse_relation_mul_self]) i) j)
  have H : ∀ u v, red u = red v → ∃ (γ : GL (Fin n) ℤ) (t : T), CanonicalAnticommutationRelations c (u⁻¹ * v).1 (exists_congruent_lift_of_small_coordinates ℝ γ) ∧ t.1⁻¹ * γ ∈ Γ := fun u v e => by
    obtain ⟨X, hX⟩ := H0 u v e
    obtain ⟨X', hX'⟩ := H0 v u e.symm
    have i : X * X' = 1 := Matrix.map_injective (Int.cast_injective (α := ℝ))
      ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans ((weierstrass_unit_comparison h₀ (intertwining_mul hX hX') (by
        rw [← Subgroup.coe_mul, show u⁻¹ * v * (v⁻¹ * u) = 1 by group]; exact unit_relations_iff_algebraic_independent)).trans matrix_lift_one.symm))
    let γ : GL (Fin n) ℤ := ⟨X, X', i, mul_eq_one_comm.1 i⟩
    obtain ⟨t, ht, k⟩ := local_orbit_comparison γ (real_matrix_condition_of_lift h₀ l1 exists_square_decomposition_of_quartic p o (u⁻¹ * v).2 hX)
    exact ⟨γ, ⟨t, ht⟩, hX, k⟩
  choose γ t h1 h2 using fun v => H (Function.invFun red (red v)) v (Function.invFun_eq ⟨v, rfl⟩)
  have := hT.to_subtype
  have : NeZero N := ⟨is_compatible_lie_extension.ne'⟩
  refine ⟨Λ, finite_index_of_finite_labels Λ (fun v => (red v, t v)) fun u v e => ⟨(γ u)⁻¹ * γ v, ?_, ?_⟩, fun δ ⟨γ, b, h⟩ => ⟨⟨γ, b⟩, fun τ d => ?_⟩⟩
  · have := mul_mem (inv_mem (h2 u)) (h2 v)
    rwa [show t u = t v from congrArg Prod.snd e, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
  · have := intertwining_mul (anticommutation_inv h₀ (Subtype.prop _) (h1 u) (lift_mul_inv_and_inv_mul _).2) (h1 v)
    rwa [show red u = red v from congrArg Prod.fst e, ← lift_mul_eq_lift_add, ← Subgroup.coe_inv, ← Subgroup.coe_mul,
      _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
  · obtain ⟨x, -, v⟩ := p g n m L J₀ c h₀ τ d
    have v1 := ha ⟨γ, b⟩ τ x v
    have v2 := local_compatibility_action h₀ l1 exists_square_decomposition_of_quartic p h v
    exact (l1 g).2.1 v1.1.1 v2.1.1 (v1.2.trans v2.2.symm)

end Sym_100.FiniteSymplecticGroups
