module
public import P.PrimrecPow_M75877

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

variable {g M : ℕ}

def weighted_generator_rank_condition (P : WeightedGenerators g M) (σ₀ : Der_100 g 2 → Der_100 g M)
    (n₂ : (Der_100 g 2 → Der_100 g M) → ℤ) : Prop :=
  derivation_index_compatibility σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → derivation_index_compatibility σ) ∧ (rank_reindex_matrix M σ₀).1 ≠ 0 ∧
    polynomial_index_of_multiplicities M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
      (x₁ : relative_polynomial g) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_reindex_matrix M σ₀).1 →
      (x₂ : relative_polynomial g) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)

def ideal_level_condition (g M : ℕ) : Prop := 2 ≤ g ∧ 0 < M ∧ 4 ∣ M ∧ field_level_condition g M ∧ level_algebraic_relation_condition g M ∧
  relative_polynomial_condition_2 g M ∧ field_polynomial_bound g M ∧ rank_parameter_condition g M ∧
    ∀ P : WeightedGenerators g M, ∃ σ₀ n₂, weighted_generator_rank_condition P σ₀ n₂

def ideal_index_bound (g : ℕ) : ℕ := 4 * (dual_ideal_norm_bound g + 1)

theorem computable_ideal_index : Computable ideal_index_bound :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 4)
    (Primrec.nat_add.to_comp.comp computable_dual_polynomial_differentiation (Computable.const 1))).of_eq fun g =>
      (ideal_index_bound.eq_1 g).symm

theorem ideal_condition_of_level_bound {g M : ℕ} (hg : 2 ≤ g) (hM : 0 < M) (h4 : 4 ∣ M) (hle : dual_ideal_norm_bound g ≤ M) :
    ideal_level_condition g M := by
  have hL := finite_size_condition_of_four_dvd hM h4 hle
  have hF : ∀ g' ≤ g, derivation_rank_condition g' M := fun g' hg' => intermediate_polynomial_of_finite_size (hL.mono hg')
  obtain ⟨hfin, trace_bound_of_entry_bounds, hgr, -, log_height_rat_cast_le_1⟩ := hF g le_rfl
  have h_loc_1568 := ideal_bound_of_finite_bounds hL hF
  refine ⟨hg, hM, h4, hfin, trace_bound_of_entry_bounds, hgr, log_height_rat_cast_le_1, h_loc_1568, fun P => ?_⟩
  obtain ⟨σ₀, n₂, h⟩ := P.ideal_membership_of_rank_reindex dedekind_fiber.dedekind_fiber_ideal_condition h_loc_1568
    (WeightedGenerators.prime_fiber_derivation_compatibility dedekind_fiber.two_le_height_of_prime_over_mapped_ideal hg hL hF P)
  exact ⟨σ₀, n₂, h⟩

theorem exists_positive_divisor_level :
    ∀ g, 2 ≤ g → 0 < ideal_index_bound g ∧ ∀ M, 0 < M → ideal_index_bound g ∣ M → ideal_level_condition g M := by
  intro g hg
  refine ⟨by unfold ideal_index_bound; omega, fun M hM hdvd => ?_⟩
  have h4 : 4 ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hle : dual_ideal_norm_bound g ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    unfold ideal_index_bound at this
    omega
  exact ideal_condition_of_level_bound hg hM h4 hle

end w_arith.AbelianHeights_1
