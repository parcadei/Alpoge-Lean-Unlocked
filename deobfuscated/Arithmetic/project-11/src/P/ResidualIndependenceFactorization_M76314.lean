module

public import P.ExistsGroupFactorization_M99419
public import P.ValueDirectSumGeLogCard_M30376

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

lemma sum_section_indicator {Y B : Type} [Fintype Y] [Fintype B] (s : Y → B) (r : B → Y) (h : ∀ y, r (s y) = y) (f : Y → DifferentialHeightData) :
    ∑ b, algebraic_independent_of_adjoin_eq_top (b = s (r b)) * f (r b) = ∑ y, f y := by
  refine (Fintype.sum_of_injective s (Function.LeftInverse.injective h) _ _ (fun b hb => ?_) fun y => ?_).symm
  · rw [indicator_eq_zero_of_not fun e => hb ⟨r b, e.symm⟩, zero_mul]
  · rw [h, indicator_eq_one_of_true rfl, one_mul]

namespace SplitIndexSystem
variable {𝓛 : FiniteAdditiveEncoding} {p : SplitIndexSystem 𝓛} {w : modular_matrix_space 𝓛.T × (𝓛.integer_index ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction) → BoundedLatticePairs (𝓛.l + 1)}

lemma parametrization_independence_of_fixed_head (s : F) (γ : 𝓛.ConvexEquivariantParametrization) (sg : 𝓛.Adj_101) :
    p.orbit_height_data s γ (fun g k => w (g, .inl k.1) (Fin.cons s k.2)) sg = algebraic_independent_of_adjoin_eq_top (sg = p.exists_zero_free_specialization w s) *
      algebraic_independent_of_adjoin_eq_top (∀ g j r, γ g (.inr (.inl r, Fin.cons s j)) = p.modular_coordinate_family_1 w (Fin.cons s j) (g, .inr r)) := by
  rw [orbit_height_data, indicator_mul_indicator]
  refine indicator_congr ⟨fun h => ⟨?_, fun g j => (h g j).2⟩, fun h g j => ⟨fun q => ?_, h.2 g j⟩⟩
  · funext g k; exact (h g k.2).1 k.1
  · rw [h.1]; rfl

def tags (β : modular_matrix_space 𝓛.T → 𝓛.finite_family_3 × modular_matrix_space (𝓛.l + 1) → F) (t : modular_matrix_space 𝓛.T × Fin 𝓛.ArithmeticProjectorData) : BoundedLatticePairs (𝓛.l + 1) :=
  fun j => β t.1 (.inr (.inl t.2), j)

lemma residual_independence_factorization (κ : modular_matrix_space 𝓛.T → Fin 𝓛.k₀ → F) (β : modular_matrix_space 𝓛.T → 𝓛.finite_family_3 × modular_matrix_space (𝓛.l + 1) → F) :
    p.differential_height_data_of_convex_param (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
      (algebraic_independent_of_adjoin_eq_top (∀ g j r, β g (.inl r, Fin.cons 0 j) = p.modular_coordinate_family_1 w (Fin.cons 0 j) (g, .inr r)) *
        algebraic_independent_of_adjoin_eq_top (∀ g j r, β g (.inl r, Fin.cons 1 j) = p.modular_coordinate_family_1 w (Fin.cons 1 j) (g, .inr r))) =
    algebraic_independent_of_adjoin_eq_top (β = p.modular_matrix_entry w (tags β)) * algebraic_independent_of_adjoin_eq_top (∀ t, p.selected_weight_index (t.1, .inr (.inl (t.2, false))) = none → tags β t = 0) := by
  rw [differential_height_data_of_convex_param, indicator_mul_indicator, indicator_mul_indicator, indicator_mul_indicator]
  refine indicator_congr ⟨fun ⟨h, h0, h1⟩ => ⟨?_, fun t ht => funext fun j => (h t.1 j).1 t.2 ht⟩, fun ⟨h, hz⟩ => ?_⟩
  · funext g ⟨k, j⟩
    obtain r | r | a := k
    · rw [← Fin.cons_self_tail j]
      rcases (by decide : ∀ s : F, s = 0 ∨ s = 1) (j 0) with e | e <;> rw [e]
      exacts [h0 g _ r, h1 g _ r]
    · rfl
    · exact (h g j).2 a
  · exact ⟨fun g j => ⟨fun r hr => congrFun (hz (g, r) hr) j, fun a => congrFun (congrFun h g) (.inr (.inr a), j)⟩,
      fun g j r => congrFun (congrFun h g) (.inl r, _), fun g j r => congrFun (congrFun h g) (.inl r, _)⟩

lemma split_index_weight_product (hp : p.AffineRelationSystem) (hψ : p.IsCompatibleSplitIndex) (E : (𝓛.differential_family_bound → F) → DifferentialHeightData) {y : modular_matrix_space 𝓛.T × Fin 𝓛.ArithmeticProjectorData → BoundedLatticePairs (𝓛.l + 1)}
    {γ : 𝓛.ConvexEquivariantParametrization} (hγ : ∀ g k, γ g (.inr k) = p.modular_matrix_entry w y g k) :
    ∏ c, 𝓛.one_le_valuation_of_integral_ratios (indexed_height_data E) (p.commuting_span_involution_bound c (γ, (𝓛.orbit_approximation_equiv_prod c (p.exists_zero_free_specialization w 0)).1, (𝓛.orbit_approximation_equiv_prod c (p.exists_zero_free_specialization w 1)).1)) =
      ∏ j, E (p.exists_group_factorization w y j) := by
  simp only [orbit_coordinates_of_affine_relation hp hψ hγ, indexed_height_data, Fintype.prod_prod_type]
  exact prod_comm

lemma split_index_orbit_sum (hp : p.AffineRelationSystem) (hψ : p.IsCompatibleSplitIndex) (E : (𝓛.differential_family_bound → F) → DifferentialHeightData) (κ : modular_matrix_space 𝓛.T → Fin 𝓛.k₀ → F) :
    ∑ β : modular_matrix_space 𝓛.T → 𝓛.finite_family_3 × modular_matrix_space (𝓛.l + 1) → F, ∑ sg : Fin (𝓛.H + 2) → 𝓛.Adj_101,
      p.differential_height_data_of_convex_param (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
        p.orbit_height_data 0 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 0 k.2)) (sg 0) *
        p.orbit_height_data 1 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 1 k.2)) (sg (.last _)) *
        ∏ c : Fin (𝓛.H + 1), 𝓛.one_le_valuation_of_integral_ratios (indexed_height_data E) (p.commuting_span_involution_bound c (fun g => Sum.elim (κ g) (β g),
            (𝓛.orbit_approximation_equiv_prod c (sg c.castSucc)).1, (𝓛.orbit_approximation_equiv_prod c (sg c.succ)).1)) *
          algebraic_independent_of_adjoin_eq_top ((𝓛.orbit_approximation_equiv_prod c (sg c.castSucc)).2 = (𝓛.orbit_approximation_equiv_prod c (sg c.succ)).2) = p.val E w := by
  refine (sum_congr rfl fun β _ => ?_).trans (sum_section_indicator (p.modular_matrix_entry w) tags (fun _ => rfl) fun y =>
    algebraic_independent_of_adjoin_eq_top (∀ t, p.selected_weight_index (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (p.exists_group_factorization w y j))
  have h_loc_17868 := 𝓛.orbit_product_decomposition (p.exists_zero_free_specialization w 0) (p.exists_zero_free_specialization w 1) fun c a b =>
    𝓛.one_le_valuation_of_integral_ratios (indexed_height_data E) (p.commuting_span_involution_bound c (fun g => Sum.elim (κ g) (β g), a, b))
  have h_loc_13265 : algebraic_independent_of_adjoin_eq_top (β = p.modular_matrix_entry w (tags β)) * ∏ j, E (p.exists_group_factorization w (tags β) j) = algebraic_independent_of_adjoin_eq_top (β = p.modular_matrix_entry w (tags β)) *
      ∏ c, 𝓛.one_le_valuation_of_integral_ratios (indexed_height_data E) (p.commuting_span_involution_bound c (fun g => Sum.elim (κ g) (β g),
        (𝓛.orbit_approximation_equiv_prod c (p.exists_zero_free_specialization w 0)).1, (𝓛.orbit_approximation_equiv_prod c (p.exists_zero_free_specialization w 1)).1)) := by
    by_cases h : β = p.modular_matrix_entry w (tags β)
    · rw [split_index_weight_product hp hψ E fun g k => congrFun (congrFun h g) k]
    · rw [indicator_eq_zero_of_not h, zero_mul, zero_mul]
  rw [mul_left_comm, h_loc_13265, ← mul_assoc, mul_comm (algebraic_independent_of_adjoin_eq_top _) (algebraic_independent_of_adjoin_eq_top _), ← residual_independence_factorization κ β, ← h_loc_17868, mul_sum]
  refine sum_congr rfl fun sg _ => ?_
  simp only [parametrization_independence_of_fixed_head, Sum.elim_inr]
  ring
end SplitIndexSystem

end
end Ari_102.PolynomialEliminationData
