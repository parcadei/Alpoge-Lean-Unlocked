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
  symm
  refine Fintype.sum_of_injective s (fun a b e => by simpa [h] using congrArg r e) _ _ (fun b hb => ?_) (fun y => ?_)
  · rw [indicator_eq_zero_of_not (fun e => hb ⟨_, e.symm⟩), zero_mul]
  · rw [h, indicator_eq_one_of_true rfl, one_mul]

namespace SplitIndexSystem
variable {𝓛 : FiniteAdditiveEncoding} {p : SplitIndexSystem 𝓛} {w : modular_matrix_space 𝓛.T × (𝓛.integer_index ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction) → BoundedLatticePairs (𝓛.l + 1)}

lemma parametrization_independence_of_fixed_head (s : F) (γ : 𝓛.ConvexEquivariantParametrization) (sg : 𝓛.Adj_101) :
    p.orbit_height_data s γ (fun g k => w (g, .inl k.1) (Fin.cons s k.2)) sg = algebraic_independent_of_adjoin_eq_top (sg = p.exists_zero_free_specialization w s) *
      algebraic_independent_of_adjoin_eq_top (∀ g j r, γ g (.inr (.inl r, Fin.cons s j)) = p.modular_coordinate_family_1 w (Fin.cons s j) (g, .inr r)) := by
  rw [indicator_mul_indicator]; apply indicator_congr
  simp only [funext_iff, exists_zero_free_specialization, modular_coordinate_family_1, Prod.forall]
  exact ⟨fun h => ⟨fun g a b j => (h g j).1 a b, fun g j r => (h g j).2 r⟩,
    fun h g j => ⟨fun a b => h.1 g a b j, fun r => h.2 g j r⟩⟩

def tags (β : modular_matrix_space 𝓛.T → 𝓛.finite_family_3 × modular_matrix_space (𝓛.l + 1) → F) (t : modular_matrix_space 𝓛.T × Fin 𝓛.ArithmeticProjectorData) : BoundedLatticePairs (𝓛.l + 1) :=
  fun j => β t.1 (.inr (.inl t.2), j)

lemma residual_independence_factorization (κ : modular_matrix_space 𝓛.T → Fin 𝓛.k₀ → F) (β : modular_matrix_space 𝓛.T → 𝓛.finite_family_3 × modular_matrix_space (𝓛.l + 1) → F) :
    p.differential_height_data_of_convex_param (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
      (algebraic_independent_of_adjoin_eq_top (∀ g j r, β g (.inl r, Fin.cons 0 j) = p.modular_coordinate_family_1 w (Fin.cons 0 j) (g, .inr r)) *
        algebraic_independent_of_adjoin_eq_top (∀ g j r, β g (.inl r, Fin.cons 1 j) = p.modular_coordinate_family_1 w (Fin.cons 1 j) (g, .inr r))) =
    algebraic_independent_of_adjoin_eq_top (β = p.modular_matrix_entry w (tags β)) * algebraic_independent_of_adjoin_eq_top (∀ t, p.selected_weight_index (t.1, .inr (.inl (t.2, false))) = none → tags β t = 0) := by
  simp only [differential_height_data_of_convex_param, indicator_mul_indicator]
  apply indicator_congr
  constructor
  · rintro ⟨hb, h0, h1⟩
    refine ⟨funext fun g => funext fun ⟨k, j⟩ => ?_, fun t ht => funext fun j => (hb t.1 j).1 t.2 ht⟩
    rcases k with r | r | a
    · show β g (.inl r, j) = p.modular_coordinate_family_1 w j (g, .inr r)
      rw [← Fin.cons_self_tail j]
      rcases @eq_zero_or_one_2 Val.aeval_zero_of_universal_vanishing (j 0) with h | h <;> rw [h]
      exacts [h0 _ _ _, h1 _ _ _]
    · rfl
    · exact (hb g j).2 a
  · rintro ⟨hβ, ht⟩
    refine ⟨fun g j => ⟨fun r hr => congrFun (ht (g, r) hr) j, fun a => ?_⟩, fun g j r => ?_, fun g j r => ?_⟩ <;>
      exact (congrFun (congrFun hβ g) _).trans rfl

lemma split_index_weight_product (hp : p.AffineRelationSystem) (hψ : p.IsCompatibleSplitIndex) (E : (𝓛.differential_family_bound → F) → DifferentialHeightData) {y : modular_matrix_space 𝓛.T × Fin 𝓛.ArithmeticProjectorData → BoundedLatticePairs (𝓛.l + 1)}
    {γ : 𝓛.ConvexEquivariantParametrization} (hγ : ∀ g k, γ g (.inr k) = p.modular_matrix_entry w y g k) :
    ∏ c, 𝓛.one_le_valuation_of_integral_ratios (indexed_height_data E) (p.commuting_span_involution_bound c (γ, (𝓛.orbit_approximation_equiv_prod c (p.exists_zero_free_specialization w 0)).1, (𝓛.orbit_approximation_equiv_prod c (p.exists_zero_free_specialization w 1)).1)) =
      ∏ j, E (p.exists_group_factorization w y j) := by
  simp only [orbit_coordinates_of_affine_relation hp hψ hγ, indexed_height_data]
  rw [Fintype.prod_prod_type]; simp only [Fintype.prod_prod_type]
  exact Finset.prod_comm

lemma split_index_orbit_sum (hp : p.AffineRelationSystem) (hψ : p.IsCompatibleSplitIndex) (E : (𝓛.differential_family_bound → F) → DifferentialHeightData) (κ : modular_matrix_space 𝓛.T → Fin 𝓛.k₀ → F) :
    ∑ β : modular_matrix_space 𝓛.T → 𝓛.finite_family_3 × modular_matrix_space (𝓛.l + 1) → F, ∑ sg : Fin (𝓛.H + 2) → 𝓛.Adj_101,
      p.differential_height_data_of_convex_param (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
        p.orbit_height_data 0 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 0 k.2)) (sg 0) *
        p.orbit_height_data 1 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 1 k.2)) (sg (.last _)) *
        ∏ c : Fin (𝓛.H + 1), 𝓛.one_le_valuation_of_integral_ratios (indexed_height_data E) (p.commuting_span_involution_bound c (fun g => Sum.elim (κ g) (β g),
            (𝓛.orbit_approximation_equiv_prod c (sg c.castSucc)).1, (𝓛.orbit_approximation_equiv_prod c (sg c.succ)).1)) *
          algebraic_independent_of_adjoin_eq_top ((𝓛.orbit_approximation_equiv_prod c (sg c.castSucc)).2 = (𝓛.orbit_approximation_equiv_prod c (sg c.succ)).2) = p.val E w := by
  change _ = ∑ y, algebraic_independent_of_adjoin_eq_top (∀ t, p.selected_weight_index (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (p.exists_group_factorization w y j)
  rw [← sum_section_indicator (p.modular_matrix_entry w) tags (fun y => rfl)
    (fun y => algebraic_independent_of_adjoin_eq_top (∀ t, p.selected_weight_index (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (p.exists_group_factorization w y j))]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← mul_assoc, ← residual_independence_factorization κ β]
  trans ∑ sg : Fin (𝓛.H + 2) → 𝓛.Adj_101, (p.differential_height_data_of_convex_param (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
      (algebraic_independent_of_adjoin_eq_top (∀ g j r, β g (.inl r, Fin.cons 0 j) = p.modular_coordinate_family_1 w (Fin.cons 0 j) (g, .inr r)) *
        algebraic_independent_of_adjoin_eq_top (∀ g j r, β g (.inl r, Fin.cons 1 j) = p.modular_coordinate_family_1 w (Fin.cons 1 j) (g, .inr r)))) *
      (algebraic_independent_of_adjoin_eq_top (sg 0 = p.exists_zero_free_specialization w 0) * algebraic_independent_of_adjoin_eq_top (sg (.last _) = p.exists_zero_free_specialization w 1) *
        ∏ c : Fin (𝓛.H + 1), 𝓛.one_le_valuation_of_integral_ratios (indexed_height_data E) (p.commuting_span_involution_bound c (fun g => Sum.elim (κ g) (β g),
            (𝓛.orbit_approximation_equiv_prod c (sg c.castSucc)).1, (𝓛.orbit_approximation_equiv_prod c (sg c.succ)).1)) *
          algebraic_independent_of_adjoin_eq_top ((𝓛.orbit_approximation_equiv_prod c (sg c.castSucc)).2 = (𝓛.orbit_approximation_equiv_prod c (sg c.succ)).2))
  · refine Finset.sum_congr rfl fun sg _ => ?_
    rw [parametrization_independence_of_fixed_head, parametrization_independence_of_fixed_head]; simp only [Sum.elim_inr]; ring
  rw [← Finset.mul_sum, 𝓛.orbit_product_decomposition (p.exists_zero_free_specialization w 0) (p.exists_zero_free_specialization w 1)
    (fun c o o' => 𝓛.one_le_valuation_of_integral_ratios (indexed_height_data E) (p.commuting_span_involution_bound c (fun g => Sum.elim (κ g) (β g), o, o'))), residual_independence_factorization κ β]
  by_cases h : β = p.modular_matrix_entry w (tags β)
  · rw [split_index_weight_product hp hψ E (fun g k => congrFun (congrFun h g) k)]
  · rw [indicator_eq_zero_of_not h]; ring
end SplitIndexSystem

end
end Ari_102.PolynomialEliminationData
