module

public import P.RationalBoxApproximation_M16093
public import P.SquareCornerBounds_M07456

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteFamilies_6
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma prod_lex_lt_iff {α β : Type} [LT α] [LT β] (a a' : α) (b b' : β) :
    toLex (a, b) < toLex (a', b') ↔ a < a' ∨ a = a' ∧ b < b' := Prod.Lex.toLex_lt_toLex

lemma lex_permutation_value_eq {n β : ℕ} {f : Fin n ×ₗ Fin (β + 1) → ℕ} {σ : Equiv.Perm _} (H : RationalBoxApproximation f σ) (b i) (c : Fin n)
    (h1 : ∀ j, σ (toLex (b, i)) < toLex (c, j)) (h2 : ∀ j, f (toLex (c, j)) = f (σ (toLex (b, i)))) :
    f (σ (toLex (b, i))) = f (σ (toLex (b, .last β))) := by
  obtain rfl | l := i.le_last.eq_or_lt
  · rfl
  refine ((H _ _ ((prod_lex_lt_iff ..).2 (.inr ⟨rfl, l⟩))).resolve_left fun o => ?_).1
  have place : ∀ j, ∃ u, σ (toLex (b, u)) = toLex (c, j) ∧ u ≠ .last β := fun j => by
    obtain ⟨⟨a, u⟩, e⟩ := σ.surjective (toLex (c, j))
    change σ (toLex (a, u)) = _ at e
    have a1 := H (toLex (a, u)) (toLex (b, i))
    have a2 := H (toLex (b, .last β)) (toLex (a, u))
    rw [e, h2, prod_lex_lt_iff] at a1 a2
    have := (h1 j).not_gt
    obtain rfl : a = b := by grind
    exact ⟨u, e, fun r => o.ne (by rw [← r, e, h2])⟩
  choose π p1 p2 using place
  obtain ⟨j, e⟩ := Finite.surjective_of_injective (f := π) (fun j j' e =>
    congrArg Prod.snd ((p1 j).symm.trans (e ▸ p1 j') : (c, j) = (c, j'))) (.last β)
  exact p2 j e

variable {G B β L h : ℕ} {Kv : Type}

abbrev plane_map_condition (L h : ℕ) (Kv : Type) := Fin L × Fin h ⊕ Option Kv
abbrev PadicComplexValuation (B β : ℕ) := Fin (B + 1) ×ₗ Fin (β + 1)
abbrev has_normalized_inverse_data (G B : ℕ) := Fin (G + 1) ×ₗ Fin (B + 1)
abbrev FiniteRelationWitnesses (G B β : ℕ) := has_normalized_inverse_data G B ×ₗ Fin (β + 1)

def filtered_sign_index (r : Fin L) (v : plane_map_condition L h Kv → F) : ℕ := integral_field_realization_norm_of_coords fun b => v (.inl (r, b))

section
variable {I I' : Type} {X : I → plane_map_condition L h Kv → F} {Y : I' → plane_map_condition L h Kv → F} {src : I' → I}

lemma compatible_coordinates_iff_same_range (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p)) (h2 : ∀ p, ∃ q, X p = Y q) : CompatibleRealComplexCoordinates Y ↔ CompatibleRealComplexCoordinates X := by
  refine ⟨fun H p q => ?_, fun H p q a b => ?_⟩
  · obtain ⟨p', e⟩ := h2 p
    obtain ⟨q', e'⟩ := h2 q
    rw [e, e']
    exact H p' q'
  · have := H (src p) (src q)
    rw [← h1 p a, ← h1 q b] at this
    exact this a b

lemma filtered_sign_index_order [LT I] [LT I'] (r : Fin L) (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p))
    (h2 : ∀ p q, p < q → Y p (.inr none) = 1 → Y q (.inr none) = 1 →
      filtered_sign_index r (Y p) ≤ filtered_sign_index r (Y q) ∧ (filtered_sign_index r (Y p) = filtered_sign_index r (Y q) → src p < src q))
    (c : SplitLieQuotient (r.1 + 1 ≤ ·.1.1) X) : SplitLieQuotient (r.1 ≤ ·.1.1) Y := by
  intro p q u l1 exists_square_decomposition_of_quartic a1 a2 a3 le_one_sub_inv_mul ⟨t, j⟩ ht
  obtain ⟨evr_100, blm_100⟩ := h2 p q l1 a1 a2
  obtain ⟨def_100, par_102⟩ := h2 q u exists_square_decomposition_of_quartic a2 a3
  have e : filtered_sign_index r (Y p) = filtered_sign_index r (Y u) := congrArg integral_field_realization_norm_of_coords (funext fun b => le_one_sub_inv_mul (r, b) le_rfl)
  obtain e' | ht := ht.eq_or_lt
  · obtain rfl : r = t := Fin.ext e'
    exact congrFun (binary_encoding_injective (evr_100.antisymm (e ▸ def_100))) j
  have := c _ _ _ (blm_100 (by omega)) (par_102 (by omega))
  rw [← h1 p a1, ← h1 q a2, ← h1 u a3] at this
  exact this a1 a2 a3 (fun t o => le_one_sub_inv_mul t (Nat.le_of_succ_le o)) _ ht
end

lemma le_two_pow_add_succ : B + 1 ≤ 2 ^ h + B + 1 := by simp

def ext (x : FiniteRelationWitnesses G B β × plane_map_condition L h Kv → F) (g : Fin (G + 1)) (y : PadicComplexValuation (2 ^ h + B) β × plane_map_condition L h Kv) : F :=
  if o : (ofLex y.1).1.1 < B + 1 then x (toLex (toLex (g, ⟨_, o⟩), (ofLex y.1).2), y.2)
  else y.2.elim (fun t => valuation_nat_cast_eq_one_of_ne_zero h ((ofLex y.1).1.1 - (B + 1)) t.2) 0

lemma extension_depends_on_one_coordinate (g : Fin (G + 1)) (y : PadicComplexValuation (2 ^ h + B) β × plane_map_condition L h Kv) : depends_on_one_coordinate (ext · g y) :=
  depends_on_one_coordinate.depends_on_one_coordinate_dite (fun _ => .exists_complex_lattice_realization _) fun _ => .const _

lemma reindex_lex_apply (x : FiniteRelationWitnesses G B β × plane_map_condition L h Kv → F) (g) (b : Fin (B + 1)) (i t) :
    ext x g (toLex (Fin.castLE le_two_pow_add_succ b, i), t) = x (toLex (toLex (g, b), i), t) := dite_eq_left b.2

lemma tail_coordinate_apply (x : FiniteRelationWitnesses G B β × plane_map_condition L h Kv → F) (g b i t) (o : B < b.1) :
    ext x g (toLex (b, i), t) = t.elim (fun t => valuation_nat_cast_eq_one_of_ne_zero h (b.1 - (B + 1)) t.2) 0 := dite_eq_right (not_lt.2 o)

structure PermutedRelationCompatibility (r : Fin L) (x : FiniteRelationWitnesses G B β × plane_map_condition L h Kv → F) (σ : Fin (G + 1) → Equiv.Perm (PadicComplexValuation (2 ^ h + B) β))
    (a : has_normalized_inverse_data G (2 ^ h + B) → Fin (β + 1) → plane_map_condition L h Kv → F) (ρ : Equiv.Perm (has_normalized_inverse_data G (2 ^ h + B))) : Prop where
  hσ : ∀ g, RationalBoxApproximation (fun p => filtered_sign_index r ((ext x g).curry p)) (σ g)
  ha : ∀ g b i, a (toLex (g, b)) i = (ext x g).curry (σ g (toLex (b, i)))
  hρ : RationalBoxApproximation (fun u => filtered_sign_index r (a u (.last β))) ρ

namespace PermutedRelationCompatibility
variable {r : Fin L} {x : FiniteRelationWitnesses G B β × plane_map_condition L h Kv → F} {σ : Fin (G + 1) → Equiv.Perm (PadicComplexValuation (2 ^ h + B) β)}
  {a : has_normalized_inverse_data G (2 ^ h + B) → Fin (β + 1) → plane_map_condition L h Kv → F} {ρ : Equiv.Perm (has_normalized_inverse_data G (2 ^ h + B))}
  (P : PermutedRelationCompatibility r x σ a ρ)
include P

lemma padic_complex_valuation_partial_deriv {g b i} (o : a (toLex (g, b)) i (.inr none) = 1) :
    ∃ (c : Fin (B + 1)) (j : Fin (β + 1)), σ g (toLex (b, i)) = toLex (Fin.castLE le_two_pow_add_succ c, j) := by
  rw [P.ha] at o
  generalize σ _ _ = y at o ⊢
  exact ⟨⟨y.1, not_le.1 fun q => zero_ne_one ((tail_coordinate_apply _ _ _ _ _ q).symm.trans o)⟩, y.2, rfl⟩

lemma filtered_sign_index_eq_last {u i} (o : a u i (.inr none) = 1) : filtered_sign_index r (a u i) = filtered_sign_index r (a u (.last β)) := by
  obtain ⟨⟨g, b⟩, rfl⟩ := toLex.surjective u
  obtain ⟨c, j, e⟩ := P.padic_complex_valuation_partial_deriv o
  have lt : filtered_sign_index r (a (toLex (g, b)) i) < 2 ^ h := binary_encoding_lt_two_pow _
  rw [P.ha, P.ha]
  refine lex_permutation_value_eq (P.hσ g) b i ⟨filtered_sign_index r (a (toLex (g, b)) i) + (B + 1), by omega⟩
    (fun k => e.trans_lt ((prod_lex_lt_iff ..).2 (.inl (Nat.lt_add_left _ c.2)))) fun k => ?_
  rw [← P.ha]
  refine (congrArg integral_field_realization_norm_of_coords (funext fun t => (tail_coordinate_apply _ _ _ _ _ (by simp; omega)).trans ?_)).trans (decode_encode_of_lt_two_pow lt)
  simp only [Sum.elim_inl, Nat.add_sub_cancel]

lemma order {p q : FiniteRelationWitnesses G (2 ^ h + B) β} (l : p < q) (a1 : a (ρ p.1) p.2 (.inr none) = 1)
    (a2 : a (ρ q.1) q.2 (.inr none) = 1) : filtered_sign_index r (a (ρ p.1) p.2) < filtered_sign_index r (a (ρ q.1) q.2) ∨
      filtered_sign_index r (a (ρ p.1) p.2) = filtered_sign_index r (a (ρ q.1) q.2) ∧ toLex (ρ p.1, p.2) < toLex (ρ q.1, q.2) := by
  rw [P.filtered_sign_index_eq_last a1, P.filtered_sign_index_eq_last a2, prod_lex_lt_iff]
  rcases (prod_lex_lt_iff p.1 q.1 p.2 q.2).1 l with o | o
  · exact (P.hρ _ _ o).imp id (.imp id .inl)
  · exact .inr ⟨o.1 ▸ rfl, .inr ⟨o.1 ▸ rfl, o.2⟩⟩

lemma exists_common_source_indices : ∃ src : has_normalized_inverse_data G (2 ^ h + B) → Fin (β + 1) → FiniteRelationWitnesses G B β,
    (∀ u i, a u i (.inr none) = 1 → a u i = x.curry (src u i)) ∧
    ∀ u i v j, a u i (.inr none) = 1 → a v j (.inr none) = 1 → filtered_sign_index r (a u i) = filtered_sign_index r (a v j) →
      toLex (u, i) < toLex (v, j) → src u i < src v j := by
  choose! exists_subst_hom_preserving_constant is_term_sum k using fun g b i => P.padic_complex_valuation_partial_deriv (g := g) (b := b) (i := i)
  refine ⟨fun u i => toLex (toLex (u.1, exists_subst_hom_preserving_constant u.1 u.2 i), is_term_sum u.1 u.2 i), fun u i o => ?_, fun u i v j a1 a2 e l => ?_⟩
  · exact (P.ha ..).trans ((congrArg _ (k _ _ _ o)).trans (funext fun t => reindex_lex_apply ..))
  obtain ⟨⟨γ, u⟩, rfl⟩ := toLex.surjective u
  obtain ⟨⟨γ', v⟩, rfl⟩ := toLex.surjective v
  simp only [prod_lex_lt_iff, toLex_inj, Prod.mk.injEq] at l ⊢
  by_cases q : γ < γ'
  · exact .inl (.inl q)
  obtain rfl : γ = γ' := by tauto
  rw [P.ha, P.ha] at e
  have := ((P.hσ γ (toLex (u, i)) (toLex (v, j)) ((prod_lex_lt_iff ..).2 (by tauto))).resolve_left e.not_lt).2
  rw [k _ _ _ a1, k _ _ _ a2, prod_lex_lt_iff] at this
  exact this.imp (fun o => .inr ⟨rfl, o⟩) fun o => ⟨⟨rfl, Fin.castLE_injective _ o.1⟩, o.2⟩

lemma exists_theta_mem_mul_with_smul_identity (p : FiniteRelationWitnesses G B β) : ∃ u : FiniteRelationWitnesses G (2 ^ h + B) β, x.curry p = a (ρ u.1) u.2 := by
  obtain ⟨y, e⟩ := (σ p.1.1).surjective (toLex (Fin.castLE le_two_pow_add_succ p.1.2, p.2))
  obtain ⟨g, e'⟩ := ρ.surjective (toLex (p.1.1, y.1))
  exact ⟨(g, y.2), (e' ▸ (P.ha ..).trans ((congrArg _ e).trans (funext fun t => reindex_lex_apply ..))).symm⟩

theorem spec : (CompatibleRealComplexCoordinates (fun p : FiniteRelationWitnesses G (2 ^ h + B) β => a (ρ p.1) p.2) ↔ CompatibleRealComplexCoordinates x.curry) ∧
    (SplitLieQuotient (r.1 + 1 ≤ ·.1.1) x.curry → SplitLieQuotient (r.1 ≤ ·.1.1) fun p : FiniteRelationWitnesses G (2 ^ h + B) β => a (ρ p.1) p.2) := by
  obtain ⟨src, s1, s2⟩ := P.exists_common_source_indices
  refine ⟨compatible_coordinates_iff_same_range (fun p => s1 _ _) P.exists_theta_mem_mul_with_smul_identity, filtered_sign_index_order r (fun p => s1 _ _) fun p q l a1 a2 => ?_⟩
  have o := P.order l a1 a2
  exact ⟨o.elim (·.le) (·.1.le), fun e => s2 _ _ _ _ a1 a2 e (o.resolve_left e.not_lt).2⟩
end PermutedRelationCompatibility

end
end Ari_102.PolynomialEliminationData.FiniteFamilies_6
