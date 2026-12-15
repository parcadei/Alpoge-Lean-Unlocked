module
public import P.IsCompatibleSplitIndex_M16704

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def FiniteAdditiveEncoding.exists_eventual_affine_exponent (𝓛 : FiniteAdditiveEncoding) (w : modular_matrix_space 𝓛.T × (𝓛.integer_index ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction) → BoundedLatticePairs (𝓛.l + 1))
    (y : modular_matrix_space 𝓛.T × Fin 𝓛.ArithmeticProjectorData → BoundedLatticePairs (𝓛.l + 1)) (n : 𝓛.NormalizedWeightCoordinates) : BoundedLatticePairs (𝓛.l + 1) :=
  n.2.elim (fun q => w (n.1, .inl q)) (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))

namespace SplitIndexSystem
variable {𝓛 : FiniteAdditiveEncoding} (p : SplitIndexSystem 𝓛) (w : modular_matrix_space 𝓛.T × (𝓛.integer_index ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction) → BoundedLatticePairs (𝓛.l + 1))
  (y : modular_matrix_space 𝓛.T × Fin 𝓛.ArithmeticProjectorData → BoundedLatticePairs (𝓛.l + 1))

def modular_coordinate_family_1 (j : modular_matrix_space (𝓛.l + 1)) : modular_matrix_space 𝓛.T × (𝓛.integer_index ⊕ Fin 𝓛.ThetaAdditionLaw) → F :=
  exists_full_root_presentation (fun _ => 1) (𝓛.ψ p.addition_formula_derivatives) fun o => w (o.1, .inl o.2) j
def exists_zero_free_specialization (s : F) : 𝓛.Adj_101 := fun g k => p.modular_coordinate_family_1 w (Fin.cons s k.2) (g, .inl k.1)
def modular_matrix_entry (g : modular_matrix_space 𝓛.T) (k : 𝓛.finite_family_3 × modular_matrix_space (𝓛.l + 1)) : F :=
  k.1.elim (fun r => p.modular_coordinate_family_1 w k.2 (g, .inr r)) (Sum.elim (fun r => y (g, r) k.2) fun a => w (g, .inr a) k.2)
def exists_group_factorization (j : 𝓛.fin_200) : 𝓛.differential_family_bound → F := Sum.elim (p.separating_coordinates_smul j) fun s => (p.src j s.1).elim 0 (𝓛.exists_eventual_affine_exponent w y) s.2

variable {p w y} {c : Fin (𝓛.H + 1)} {γ : 𝓛.ConvexEquivariantParametrization}

lemma coordinate_apply_inl (hψ : p.IsCompatibleSplitIndex) (j : modular_matrix_space (𝓛.l + 1)) (o : modular_matrix_space 𝓛.T × 𝓛.integer_index) :
    p.modular_coordinate_family_1 w j (𝓛.ψ p.addition_formula_derivatives o) = w (o.1, .inl o.2) j :=
  transport_derivation_apply hψ.inj _ o

lemma tagged_role_right_evaluation (hψ : p.IsCompatibleSplitIndex) (hγ : ∀ g k, γ g (.inr k) = p.modular_matrix_entry w y g k)
    (sl : (𝓛.complex_parameter_condition_1 × 𝓛.EvenHeightInequalities) × modular_matrix_space (𝓛.l + 1) → F) {g : modular_matrix_space 𝓛.T} {i : 𝓛.complex_scalar_tuple_condition} {n : 𝓛.NormalizedWeightCoordinates}
    (hi : p.eval_tagged_role c g i = some n) (li : ¬ i.isLeft) :
    𝓛.modular_coordinate_value (p.commuting_span_involution_bound c (γ, (𝓛.orbit_approximation_equiv_prod c (p.exists_zero_free_specialization w 0)).1, (𝓛.orbit_approximation_equiv_prod c (p.exists_zero_free_specialization w 1)).1) g) sl i = 𝓛.exists_eventual_affine_exponent w y n := by
  rcases i with s | q | r | u
  · exact absurd rfl li
  · obtain ⟨o, ho, rfl⟩ := (selected_left_eq_some_iff hψ).1 hi
    funext j
    have e : ∀ s, p.modular_coordinate_family_1 w (Fin.cons s (Fin.tail j)) (g, .inl (c, q)) =
        w (o.1, .inl o.2) (Fin.cons s (Fin.tail j)) := fun s => by rw [← ho, coordinate_apply_inl hψ]
    conv_rhs => rw [← Fin.cons_self_tail j]
    rcases @eq_zero_or_one_2 Val.aeval_zero_of_universal_vanishing (j 0) with h | h <;> simp [FiniteAdditiveEncoding.modular_coordinate_value, SplitIndexSystem.commuting_span_involution_bound, FiniteAdditiveEncoding.orbit_approximation_equiv_prod, exists_zero_free_specialization, FiniteAdditiveEncoding.exists_eventual_affine_exponent, h, e]
  · obtain ⟨o, ho, -, rfl⟩ := (selected_right_eq_some_iff hψ).1 hi
    funext j
    simp [FiniteAdditiveEncoding.modular_coordinate_value, SplitIndexSystem.commuting_span_involution_bound, hγ, modular_matrix_entry, FiniteAdditiveEncoding.exists_eventual_affine_exponent, ← ho, coordinate_apply_inl hψ]
  · obtain ⟨-, rfl⟩ := selected_auxiliary_eq_some_iff.1 hi
    funext j
    rcases u with u | a <;> simp [FiniteAdditiveEncoding.modular_coordinate_value, SplitIndexSystem.commuting_span_involution_bound, hγ, modular_matrix_entry, FiniteAdditiveEncoding.exists_eventual_affine_exponent]

lemma affine_split_coordinate_identity (hp : p.AffineRelationSystem) (hψ : p.IsCompatibleSplitIndex) (hγ : ∀ g k, γ g (.inr k) = p.modular_matrix_entry w y g k)
    (sl : modular_matrix_space 𝓛.T → (𝓛.complex_parameter_condition_1 × 𝓛.EvenHeightInequalities) × modular_matrix_space (𝓛.l + 1) → F) {x : modular_matrix_space 𝓛.T → 𝓛.IterateGrowthBounds → F}
    (hx : x = p.commuting_span_involution_bound c (γ, (𝓛.orbit_approximation_equiv_prod c (p.exists_zero_free_specialization w 0)).1, (𝓛.orbit_approximation_equiv_prod c (p.exists_zero_free_specialization w 1)).1)) :
    indexed_differential_height_data (fun g (k : 𝓛.complex_scalar_tuple_condition × ((Bool ⊕ 𝓛.PrimeAdicLiftingHypotheses) ⊕ modular_matrix_space (𝓛.l + 1))) =>
      k.2.elim (fun t => x g (.inl (.inr (k.1, t)))) (𝓛.modular_coordinate_value (x g) (sl g) k.1)) =
    algebraic_independent_of_adjoin_eq_top (∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.exists_eventual_affine_exponent w y n) := by
  subst hx
  rw [indexed_differential_height_data, @field_realization_eq_coordinates Val.aeval_zero_of_universal_vanishing]
  apply indicator_congr
  refine (tagged_sum_reindex (fun i : modular_matrix_space 𝓛.T × 𝓛.complex_scalar_tuple_condition => p.eval_tagged_role c i.1 i.2) (fun i => i.2.isLeft) 𝓛.exists_bounded_projection_code
    𝓛.projection_code_injective (𝓛.exists_eventual_affine_exponent w y) ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
  · intro i; by_cases h : p.eval_tagged_role c i.1 i.2 = none <;> simp [SplitIndexSystem.commuting_span_involution_bound, SplitIndexSystem.derivation_relation_of_vanishing, h]
  · intro i n hn; simp [SplitIndexSystem.commuting_span_involution_bound, SplitIndexSystem.derivation_relation_of_vanishing, hn]
  · intro i n hn; funext k; simp [SplitIndexSystem.commuting_span_involution_bound, SplitIndexSystem.derivation_relation_of_vanishing, hn]
  · exact fun i k n hi hk e => tagged_role_unique_same_side hp hψ i k hi hk e
  · exact fun i n hi => exists_opposite_tagged_role hp hψ i hi
  · exact fun i n hi li => tagged_role_right_evaluation hψ hγ (sl i.1) hi li
  · constructor
    · intro h g s n hs; exact h (g, .inl s) n hs rfl
    · rintro h ⟨g, s | s⟩ n hn hl
      · exact h g s n hn
      · simp at hl

lemma orbit_coordinates_of_affine_relation (hp : p.AffineRelationSystem) (hψ : p.IsCompatibleSplitIndex) (hγ : ∀ g k, γ g (.inr k) = p.modular_matrix_entry w y g k)
    (Φ : (modular_matrix_space 𝓛.T → 𝓛.complex_parameter_condition_1 × 𝓛.differential_family_bound → F) → DifferentialHeightData) :
    𝓛.one_le_valuation_of_integral_ratios Φ (p.commuting_span_involution_bound c (γ, (𝓛.orbit_approximation_equiv_prod c (p.exists_zero_free_specialization w 0)).1, (𝓛.orbit_approximation_equiv_prod c (p.exists_zero_free_specialization w 1)).1)) =
      Φ fun g k => p.exists_group_factorization w y (g, c, k.1) k.2 := by
  set h_loc_6790 : modular_matrix_space 𝓛.T → (𝓛.complex_parameter_condition_1 × 𝓛.EvenHeightInequalities) × modular_matrix_space (𝓛.l + 1) → F :=
    fun g s => (p.src (g, c, s.1.1) s.1.2).elim 0 (𝓛.exists_eventual_affine_exponent w y) s.2 with h_arg_9686
  unfold FiniteAdditiveEncoding.one_le_valuation_of_integral_ratios
  calc _ = ∑ sl : modular_matrix_space 𝓛.T → (𝓛.complex_parameter_condition_1 × 𝓛.EvenHeightInequalities) × modular_matrix_space (𝓛.l + 1) → F, algebraic_independent_of_adjoin_eq_top (sl = h_loc_6790) *
        Φ (fun g q => q.2.elim (fun k => p.separating_coordinates_smul (g, c, q.1) k) fun s => sl g ((q.1, s.1), s.2)) := by
        refine Finset.sum_congr rfl fun sl _ => ?_
        rw [affine_split_coordinate_identity hp hψ hγ sl rfl, ← mul_assoc, indicator_mul_indicator]
        congr 1
        apply indicator_congr
        constructor
        · rintro ⟨h0, h1⟩
          funext g ⟨s, j⟩
          cases hs : p.src (g, c, s.1) s.2 with
          | none => simpa [h_arg_9686, hs] using h0 g s j (by simp [SplitIndexSystem.commuting_span_involution_bound, SplitIndexSystem.derivation_relation_of_vanishing, eval_tagged_role_inl, hs])
          | some n => simpa [h_arg_9686, hs] using congrFun (h1 g s n hs) j
        · rintro rfl
          refine ⟨fun g s j h => ?_, fun g s n hs => ?_⟩
          · cases hs : p.src (g, c, s.1) s.2 with
            | none => simp [h_arg_9686, hs]
            | some n => simp [SplitIndexSystem.commuting_span_involution_bound, SplitIndexSystem.derivation_relation_of_vanishing, eval_tagged_role_inl, hs] at h
          · funext j; simp [h_arg_9686, hs]
    _ = _ := by rw [sum_indicator_eq_mul]; rfl
end SplitIndexSystem

end
end Ari_102.PolynomialEliminationData
