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
    toLex (a, b) < toLex (a', b') ↔ a < a' ∨ a = a' ∧ b < b' := by
  exact Prod.Lex.toLex_lt_toLex

private lemma exists_conjugate_stabilizer {α : Type} (u : Lex α) : ∃ s, u = toLex s := ⟨_, (toLex_ofLex u).symm⟩

lemma lex_permutation_value_eq {n β : ℕ} {f : Fin n ×ₗ Fin (β + 1) → ℕ} {σ : Equiv.Perm _} (H : RationalBoxApproximation f σ) (b i)
    (c : Fin n) (h1 : ∀ j, σ (toLex (b, i)) < toLex (c, j))
    (h2 : ∀ j, f (toLex (c, j)) = f (σ (toLex (b, i)))) :
    f (σ (toLex (b, i))) = f (σ (toLex (b, .last β))) := by
  by_contra eva_108
  have hl := (H (toLex (b, i)) (toLex (b, .last β)) ((prod_lex_lt_iff _ _ _ _).2
    (.inr ⟨rfl, (Fin.le_last i).lt_of_ne fun e => eva_108 (e ▸ rfl)⟩))).resolve_right (eva_108 ·.1)
  have key : ∀ j, ∃ u : Fin (β + 1), u ≠ .last β ∧ σ (toLex (b, u)) = toLex (c, j) := by
    intro j
    obtain ⟨⟨p, u⟩, hp⟩ := exists_conjugate_stabilizer (σ.symm (toLex (c, j)))
    rw [Equiv.symm_apply_eq, eq_comm] at hp
    have e := hp ▸ h2 j
    rcases lt_trichotomy (toLex (p, u)) (toLex (b, i)) with l | l | l
    · rcases H _ _ l with d | d
      · omega
      · exact absurd (hp ▸ d.2) (h1 j).not_gt
    · exact absurd (hp ▸ l ▸ h1 j) (lt_irrefl _)
    rcases lt_trichotomy (toLex (p, u)) (toLex (b, .last β)) with m | m | m
    · rw [prod_lex_lt_iff] at l m
      obtain rfl : p = b := by grind
      exact ⟨u, by grind, hp⟩
    · rw [m] at e; omega
    · have := H _ _ m; omega
  choose u hu hσ using key
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective (f := u) (fun j j' e =>
    congrArg Prod.snd (toLex.injective ((hσ j).symm.trans (e ▸ hσ j')))) (.last β)
  exact hu j hj

variable {G B β L h : ℕ} {Kv : Type}

abbrev plane_map_condition (L h : ℕ) (Kv : Type) := Fin L × Fin h ⊕ Option Kv
abbrev PadicComplexValuation (B β : ℕ) := Fin (B + 1) ×ₗ Fin (β + 1)
abbrev has_normalized_inverse_data (G B : ℕ) := Fin (G + 1) ×ₗ Fin (B + 1)
abbrev FiniteRelationWitnesses (G B β : ℕ) := has_normalized_inverse_data G B ×ₗ Fin (β + 1)

def filtered_sign_index (r : Fin L) (v : plane_map_condition L h Kv → F) : ℕ := integral_field_realization_norm_of_coords fun b => v (.inl (r, b))

section
variable {I I' : Type} {X : I → plane_map_condition L h Kv → F} {Y : I' → plane_map_condition L h Kv → F} {src : I' → I}

lemma compatible_coordinates_iff_same_range (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p)) (h2 : ∀ p, ∃ q, X p = Y q) :
    CompatibleRealComplexCoordinates Y ↔ CompatibleRealComplexCoordinates X := by
  constructor
  · intro c p q hp hq ht
    obtain ⟨p', e⟩ := h2 p
    obtain ⟨q', e'⟩ := h2 q
    simp only [e, e'] at hp hq ht ⊢
    exact c p' q' hp hq ht
  · intro c p q hp hq ht
    have e := h1 p hp
    have e' := h1 q hq
    simp only [e, e'] at hp hq ht ⊢
    exact c _ _ hp hq ht

lemma filtered_sign_index_order [LT I] [LT I'] (r : Fin L) (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p))
    (h2 : ∀ p q, p < q → Y p (.inr none) = 1 → Y q (.inr none) = 1 →
      filtered_sign_index r (Y p) ≤ filtered_sign_index r (Y q) ∧ (filtered_sign_index r (Y p) = filtered_sign_index r (Y q) → src p < src q))
    (c : SplitLieQuotient (r.1 + 1 ≤ ·.1.1) X) : SplitLieQuotient (r.1 ≤ ·.1.1) Y := by
  intro p q u exists_coordinate_slice_degree_lt_three le_pow_of_exponent_le hp hq hu e ⟨t, b⟩ ht
  have h_loc_11344 : filtered_sign_index r (Y p) = filtered_sign_index r (Y u) := congrArg integral_field_realization_norm_of_coords (funext fun b => e _ le_rfl)
  obtain ⟨d1, s1⟩ := h2 p q exists_coordinate_slice_degree_lt_three hp hq
  obtain ⟨d2, s2⟩ := h2 q u le_pow_of_exponent_le hq hu
  have dpq : filtered_sign_index r (Y p) = filtered_sign_index r (Y q) := by omega
  rcases Nat.eq_or_lt_of_le ht with h | h
  · obtain rfl : t = r := Fin.ext h.symm
    exact congrFun (binary_encoding_injective dpq) b
  · have a1 := s1 dpq
    have a2 := s2 (by omega)
    simp only [h1 p hp, h1 q hq, h1 u hu] at hp hq hu e ⊢
    exact c _ _ _ a1 a2 hp hq hu (fun t ht => e t (Nat.le_of_succ_le ht)) (t, b) h
end

lemma le_two_pow_add_succ : B + 1 ≤ 2 ^ h + B + 1 :=
  Nat.succ_le_succ (Nat.le_add_left _ _)

def ext (x : FiniteRelationWitnesses G B β × plane_map_condition L h Kv → F) (g : Fin (G + 1)) (y : PadicComplexValuation (2 ^ h + B) β × plane_map_condition L h Kv) : F :=
  if o : (ofLex y.1).1.1 < B + 1 then x (toLex (toLex (g, ⟨_, o⟩), (ofLex y.1).2), y.2)
  else y.2.elim (fun t => valuation_nat_cast_eq_one_of_ne_zero h ((ofLex y.1).1.1 - (B + 1)) t.2) 0

lemma extension_depends_on_one_coordinate (g : Fin (G + 1)) (y : PadicComplexValuation (2 ^ h + B) β × plane_map_condition L h Kv) : depends_on_one_coordinate (ext · g y) := by
  unfold ext; exact depends_on_one_coordinate.depends_on_one_coordinate_dite (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun _ => depends_on_one_coordinate.const _

lemma reindex_lex_apply (x : FiniteRelationWitnesses G B β × plane_map_condition L h Kv → F) (g) (b : Fin (B + 1)) (i t) :
    ext x g (toLex (Fin.castLE le_two_pow_add_succ b, i), t) = x (toLex (toLex (g, b), i), t) := by
  simp [ext, b.isLt]

lemma tail_coordinate_apply (x : FiniteRelationWitnesses G B β × plane_map_condition L h Kv → F) (g b i t) (o : B < b.1) :
    ext x g (toLex (b, i), t) = t.elim (fun t => valuation_nat_cast_eq_one_of_ne_zero h (b.1 - (B + 1)) t.2) 0 := by
  simp [ext, show ¬ (b : ℕ) < B + 1 by omega]

private lemma ordered_sign_index_curry (r : Fin L) (x : FiniteRelationWitnesses G B β × plane_map_condition L h Kv → F) (g) (b : Fin (2 ^ h + B + 1))
    (j) (o : B < b.1) (hb : b.1 - (B + 1) < 2 ^ h) :
    filtered_sign_index r ((ext x g).curry (toLex (b, j))) = b.1 - (B + 1) := by
  unfold filtered_sign_index
  simp only [Function.curry, tail_coordinate_apply x g b j _ o, Sum.elim_inl]
  exact decode_encode_of_lt_two_pow hb

structure PermutedRelationCompatibility (r : Fin L) (x : FiniteRelationWitnesses G B β × plane_map_condition L h Kv → F)
    (σ : Fin (G + 1) → Equiv.Perm (PadicComplexValuation (2 ^ h + B) β))
    (a : has_normalized_inverse_data G (2 ^ h + B) → Fin (β + 1) → plane_map_condition L h Kv → F) (ρ : Equiv.Perm (has_normalized_inverse_data G (2 ^ h + B))) :
    Prop where
  hσ : ∀ g, RationalBoxApproximation (fun p => filtered_sign_index r ((ext x g).curry p)) (σ g)
  ha : ∀ g b i, a (toLex (g, b)) i = (ext x g).curry (σ g (toLex (b, i)))
  hρ : RationalBoxApproximation (fun u => filtered_sign_index r (a u (.last β))) ρ

namespace PermutedRelationCompatibility
variable {r : Fin L} {x : FiniteRelationWitnesses G B β × plane_map_condition L h Kv → F}
  {σ : Fin (G + 1) → Equiv.Perm (PadicComplexValuation (2 ^ h + B) β)}
  {a : has_normalized_inverse_data G (2 ^ h + B) → Fin (β + 1) → plane_map_condition L h Kv → F} {ρ : Equiv.Perm (has_normalized_inverse_data G (2 ^ h + B))}
  (P : PermutedRelationCompatibility r x σ a ρ)
include P

lemma padic_complex_valuation_partial_deriv {g b i} (o : a (toLex (g, b)) i (.inr none) = 1) :
    ∃ (c : Fin (B + 1)) (j : Fin (β + 1)), σ g (toLex (b, i)) = toLex (Fin.castLE le_two_pow_add_succ c, j) := by
  rw [P.ha] at o
  obtain ⟨⟨b', j⟩, hs⟩ : ∃ q, σ g (toLex (b, i)) = toLex q := ⟨_, (toLex_ofLex _).symm⟩
  by_cases hb : b'.1 < B + 1
  · exact ⟨⟨b'.1, hb⟩, j, hs⟩
  · simp [Function.curry, hs, tail_coordinate_apply x g b' j _ (show B < b'.1 by omega)] at o

lemma filtered_sign_index_eq_last {u i} (o : a u i (.inr none) = 1) : filtered_sign_index r (a u i) = filtered_sign_index r (a u (.last β)) := by
  obtain ⟨⟨g, b⟩, rfl⟩ := exists_conjugate_stabilizer u
  obtain ⟨c, j, hc⟩ := P.padic_complex_valuation_partial_deriv o
  have hd : filtered_sign_index r (a (toLex (g, b)) i) < 2 ^ h := binary_encoding_lt_two_pow _
  rw [P.ha, P.ha]
  rw [P.ha] at hd
  refine lex_permutation_value_eq (P.hσ g) b i ⟨B + 1 + filtered_sign_index r ((ext x g).curry (σ g (toLex (b, i)))), by omega⟩
    (fun j' => ?_) fun j' => ?_
  · have := c.2
    refine lt_of_eq_of_lt hc ((prod_lex_lt_iff _ _ _ _).2 (.inl ?_))
    simp only [Fin.lt_iff_val_lt_val, Fin.coe_castLE]
    omega
  · refine (ordered_sign_index_curry r x g _ j' (Nat.lt_add_right _ (Nat.lt_succ_self B))
      (by simpa using hd)).trans ?_
    simp

lemma order {p q : FiniteRelationWitnesses G (2 ^ h + B) β} (l : p < q) (a1 : a (ρ p.1) p.2 (.inr none) = 1)
    (a2 : a (ρ q.1) q.2 (.inr none) = 1) : filtered_sign_index r (a (ρ p.1) p.2) < filtered_sign_index r (a (ρ q.1) q.2) ∨
      filtered_sign_index r (a (ρ p.1) p.2) = filtered_sign_index r (a (ρ q.1) q.2) ∧
        toLex (ρ p.1, p.2) < toLex (ρ q.1, q.2) := by
  obtain ⟨⟨u, i⟩, rfl⟩ := exists_conjugate_stabilizer p
  obtain ⟨⟨v, j⟩, rfl⟩ := exists_conjugate_stabilizer q
  rw [P.filtered_sign_index_eq_last a1, P.filtered_sign_index_eq_last a2]
  rcases (prod_lex_lt_iff u v i j).1 l with l | ⟨rfl, m⟩
  · rcases P.hρ u v l with h | ⟨h, h'⟩
    · exact .inl h
    · exact .inr ⟨h, (prod_lex_lt_iff _ _ _ _).2 (.inl h')⟩
  · exact .inr ⟨rfl, (prod_lex_lt_iff _ _ _ _).2 (.inr ⟨rfl, m⟩)⟩

lemma exists_common_source_indices : ∃ src : has_normalized_inverse_data G (2 ^ h + B) → Fin (β + 1) → FiniteRelationWitnesses G B β,
    (∀ u i, a u i (.inr none) = 1 → a u i = x.curry (src u i)) ∧
    ∀ u i v j, a u i (.inr none) = 1 → a v j (.inr none) = 1 → filtered_sign_index r (a u i) = filtered_sign_index r (a v j) →
      toLex (u, i) < toLex (v, j) → src u i < src v j := by
  choose! c k hcj using fun g b i (o : a (toLex (g, b)) i (.inr none) = 1) => P.padic_complex_valuation_partial_deriv o
  refine ⟨fun u i => toLex (toLex ((ofLex u).1, c (ofLex u).1 (ofLex u).2 i),
      k (ofLex u).1 (ofLex u).2 i),
    fun u i o => ?_, fun u i v j ou exists_invariant_of_bounded_degree hd l => ?_⟩
  · obtain ⟨⟨g, b⟩, rfl⟩ := exists_conjugate_stabilizer u
    funext t
    simp only [P.ha, Function.curry, hcj g b i o, reindex_lex_apply]
    rfl
  obtain ⟨⟨g, b⟩, rfl⟩ := exists_conjugate_stabilizer u
  obtain ⟨⟨g', b'⟩, rfl⟩ := exists_conjugate_stabilizer v
  show toLex (toLex (g, c g b i), k g b i) < toLex (toLex (g', c g' b' j), k g' b' j)
  simp only [prod_lex_lt_iff, toLex_inj, Prod.mk.injEq] at l ⊢
  rcases l with (m | ⟨rfl, m⟩) | ⟨⟨rfl, m0⟩, m⟩
  · exact .inl (.inl m)
  all_goals
    have hs := P.hσ g (toLex (b, i)) (toLex (b', j))
      ((prod_lex_lt_iff _ _ _ _).2 (by first | exact .inl m | exact .inr ⟨m0, m⟩))
    rw [P.ha, P.ha, hcj _ _ _ ou, hcj _ _ _ exists_invariant_of_bounded_degree] at hd
    rw [hcj _ _ _ ou, hcj _ _ _ exists_invariant_of_bounded_degree] at hs
    beta_reduce at hs
    rcases hs with hs | ⟨-, hs⟩
    · omega
    rcases (prod_lex_lt_iff _ _ _ _).1 hs with hs | ⟨hs, hs'⟩
    · exact .inl (.inr ⟨rfl, hs⟩)
    · exact .inr ⟨⟨rfl, Fin.ext (by simpa using congrArg Fin.val hs)⟩, hs'⟩

lemma exists_theta_mem_mul_with_smul_identity (p : FiniteRelationWitnesses G B β) : ∃ u : FiniteRelationWitnesses G (2 ^ h + B) β, x.curry p = a (ρ u.1) u.2 := by
  obtain ⟨⟨q, i⟩, rfl⟩ := exists_conjugate_stabilizer p
  obtain ⟨⟨g, b⟩, rfl⟩ := exists_conjugate_stabilizer q
  obtain ⟨⟨b', i'⟩, e⟩ := exists_conjugate_stabilizer ((σ g).symm (toLex (Fin.castLE le_two_pow_add_succ b, i)))
  rw [Equiv.symm_apply_eq, eq_comm] at e
  refine ⟨toLex (ρ.symm (toLex (g, b')), i'), funext fun t => ?_⟩
  show _ = a (ρ (ρ.symm (toLex (g, b')))) i' t
  simp only [Equiv.apply_symm_apply, P.ha, Function.curry, e, reindex_lex_apply]

theorem spec : (CompatibleRealComplexCoordinates (fun p : FiniteRelationWitnesses G (2 ^ h + B) β => a (ρ p.1) p.2) ↔ CompatibleRealComplexCoordinates x.curry) ∧
    (SplitLieQuotient (r.1 + 1 ≤ ·.1.1) x.curry →
      SplitLieQuotient (r.1 ≤ ·.1.1) fun p : FiniteRelationWitnesses G (2 ^ h + B) β => a (ρ p.1) p.2) := by
  obtain ⟨src, h1, h2⟩ := P.exists_common_source_indices
  refine ⟨compatible_coordinates_iff_same_range (fun p o => h1 _ _ o) P.exists_theta_mem_mul_with_smul_identity,
    filtered_sign_index_order r (fun p o => h1 _ _ o) fun p q l def_101 ist_100 => ?_⟩
  rcases P.order l def_101 ist_100 with d | ⟨d, d'⟩
  · exact ⟨d.le, fun e => absurd e d.ne⟩
  · exact ⟨d.le, fun _ => h2 _ _ _ _ def_101 ist_100 d d'⟩
end PermutedRelationCompatibility

end
end Ari_102.PolynomialEliminationData.FiniteFamilies_6
