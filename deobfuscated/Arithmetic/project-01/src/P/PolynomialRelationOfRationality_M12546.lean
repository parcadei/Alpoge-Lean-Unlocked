import P.ExistsHomogeneousRatio_M09355
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.admissible_local_sections
open MvPolynomial IntermediateField E291425
open ValuedFieldExtensions_6 (exists_intermediate_field_with_indep_generators)
variable {κ : Type} [Field κ]

theorem polynomial_relation_of_rationality (Ω : Type) [Field Ω] [Algebra κ Ω] [IsAlgClosed Ω] [Algebra (DifferentialGeneratingSystem κ) Ω] [IsScalarTower κ (DifferentialGeneratingSystem κ) Ω]
    [Algebra.IsAlgebraic (DifferentialGeneratingSystem κ) Ω] [IsAlgClosed κ] [CharZero κ] (eventually_distance_bound_of_rationality : polynomial_field_relation_condition_1) (pair_property_of_singleton : coordinate_projection_polynomial_condition) {f : DifferentialLieComparison κ 2} (d2 : 2 ≤ f.d)
    {A B : GeneratedDegreeBound κ 2} {m : ℕ} (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m) (local_condition_of_not_dvd : Transcendental κ (exists_fraction_of_adjoin_eq A B))
    (al : IsAlgebraic κ⟮algebraMap (DifferentialGeneratingSystem κ) Ω (exists_fraction_of_adjoin_eq A B)⟯ (algebraMap (DifferentialGeneratingSystem κ) Ω (exists_fraction_of_adjoin_eq (f.pull A) (f.pull B)))) : cross_ratio_in_subfield f := by
  obtain ⟨x, hx⟩ : ∃ x : Fin (2 + 1) → Ω, ∀ P : GeneratedDegreeBound κ 2, aeval x P = algebraMap (DifferentialGeneratingSystem κ) Ω (algebraMap (GeneratedDegreeBound κ 2) (DifferentialGeneratingSystem κ) P) :=
    ⟨_, fun P => (AlgHom.congr_fun (aeval_unique ((IsScalarTower.toAlgHom κ (DifferentialGeneratingSystem κ) Ω).comp
      (IsScalarTower.toAlgHom κ (GeneratedDegreeBound κ 2) (DifferentialGeneratingSystem κ)))) P).symm⟩
  have ind : AlgebraicIndependent κ x := algebraicIndependent_iff_injective_aeval.2 fun a b h =>
    IsFractionRing.injective (GeneratedDegreeBound κ 2) (DifferentialGeneratingSystem κ) ((algebraMap (DifferentialGeneratingSystem κ) Ω).injective ((hx a).symm.trans (h.trans (hx b))))
  have homogeneous_relation_matrix : ∀ P : GeneratedDegreeBound κ 2, aeval x P ∈ adjoin κ (Set.range x) := fun P => algebra_adjoin_le_adjoin κ _ (by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  have combine_algebra_blocks : ∀ b : DifferentialGeneratingSystem κ, algebraMap (DifferentialGeneratingSystem κ) Ω b ∈ adjoin κ (Set.range x) := fun b => by
    obtain ⟨P, Q, -, rfl⟩ := IsFractionRing.div_surjective (A := GeneratedDegreeBound κ 2) b
    rw [map_div₀, ← hx, ← hx]; exact div_mem (homogeneous_relation_matrix P) (homogeneous_relation_matrix Q)
  have alg : ∀ a : Ω, IsAlgebraic (adjoin κ (Set.range x)) a := fun a =>
    (Algebra.IsAlgebraic.isAlgebraic (R := DifferentialGeneratingSystem κ) a).ringHom_of_comp_eq
      ((algebraMap (DifferentialGeneratingSystem κ) Ω).codRestrict (adjoin κ (Set.range x)) combine_algebra_blocks) (RingHom.id Ω) (RingHom.injective _) (RingHom.ext fun _ => rfl)
  obtain ⟨φ, -, hφ⟩ := eventually_distance_bound_of_rationality.2 κ Ω f d2 x ind alg
  have eg : ∀ A B : GeneratedDegreeBound κ 2, algebraMap (DifferentialGeneratingSystem κ) Ω (exists_fraction_of_adjoin_eq A B) = aeval x A / aeval x B := fun A B => by
    rw [hx, hx]; exact map_div₀ _ _ _
  have mu : algebraMap (DifferentialGeneratingSystem κ) Ω (exists_fraction_of_adjoin_eq A B) ∈ adjoin κ (exists_intermediate_field_with_indep_generators x) := by rw [eg]; exact homogeneous_ratio_mem_adjoin hA hB (ind.ne_zero 0)
  have h1 := (hφ 1).app
  rw [f.pow_one_1] at h1
  have hp : ∀ A : GeneratedDegreeBound κ 2, (φ ^ 1) (aeval x A) = aeval x (f.pull A) := fun A => by
    rw [comp_aeval_apply, DifferentialLieComparison.aeval_pull]; exact congrArg (aeval · A) (funext h1)
  refine pair_property_of_singleton κ Ω f d2 1 x (φ ^ 1) (algebraMap (DifferentialGeneratingSystem κ) Ω (exists_fraction_of_adjoin_eq A B)) one_pos ⟨hφ 1, isAlgebraic_algebraMap (⟨_, mu⟩ : adjoin κ (exists_intermediate_field_with_indep_generators x)),
    (transcendental_algebraMap_iff (algebraMap (DifferentialGeneratingSystem κ) Ω).injective).2 local_condition_of_not_dvd, ?_⟩ mu
  have e : (φ ^ 1) (algebraMap (DifferentialGeneratingSystem κ) Ω (exists_fraction_of_adjoin_eq A B)) = algebraMap (DifferentialGeneratingSystem κ) Ω (exists_fraction_of_adjoin_eq (f.pull A) (f.pull B)) := by
    rw [eg, eg, map_div₀, hp, hp]
  rw [e]; exact al

end AlgebraicCoordinates_1.admissible_local_sections
