import P.ModelLiftingPrinciples_M72197
import P.IteratedDerivationFinCons_M29480

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
open w_arith.PolynomialLinearAlgebra_1.Order Equiv OrderedPresentation

variable {d : ℕ} {V : Type} [DecidableEq V]

section Cut
variable [Fintype V] {a b : Fin (d + 2)}

private def vertex_index_list (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.DirectionalValuationData (d + 2))) (w : V) (t : Order.DirectionalValuationData (d + 2)) :
    List (Fin (d + 2)) :=
  exists_extension_matrix_data (exists_real_invertible_intertwiner E w (ψ t))

private def expand_edge_indices (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.DirectionalValuationData (d + 2))) :
    List (V × Order.DirectionalValuationData (d + 2) × Fin (d + 2)) → List (Fin (d + 2))
  | [] => []
  | (w, t, x) :: s => expand_edge_indices E ψ s ++ vertex_index_list E ψ w t ++ [x]

private def branch_path_compatible (ε : Fin (d + 2) → Sym2 V) (v : V) : V → List (V × Order.DirectionalValuationData (d + 2) × Fin (d + 2)) → Prop
  | w, [] => w = v
  | w, (w₀, t₀, x) :: s => w = flat_condition_transpose (ε x) (paired_branch_step ε w₀ t₀) ∧ branch_path_compatible ε v w₀ s

private def ValuedChartConditions (a b : Fin (d + 2)) (ε : Fin (d + 2) → Sym2 V) (v : V) (g : Order.DirectionalValuationData (d + 2))
    (s : List (V × Order.DirectionalValuationData (d + 2) × Fin (d + 2))) (w : V) (t : Order.DirectionalValuationData (d + 2)) : Prop :=
  t ∈ fg_adjoin_and_is_transcendence_basis {a, b} ∧ (∀ e ∈ s, e.2.1 ∈ fg_adjoin_and_is_transcendence_basis {a, b} ∧ e.2.2 ≠ a ∧ e.2.2 ≠ b) ∧ branch_path_compatible ε v w s ∧
    paired_branch_step ε v g = paired_branch_step ε w t

private def directional_valuation_list_condition (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.DirectionalValuationData (d + 2))) (v : V) (g : Order.DirectionalValuationData (d + 2))
    (s : List (V × Order.DirectionalValuationData (d + 2) × Fin (d + 2))) (w : V) (t : Order.DirectionalValuationData (d + 2)) : Prop :=
  exists_real_invertible_intertwiner E v (ψ g) = exists_eventual_affine_exponent (expand_edge_indices E ψ s ++ vertex_index_list E ψ w t) ∧ CompatibleValuationFamily (expand_edge_indices E ψ s ++ vertex_index_list E ψ w t)

private def transpose_list_sum_1 (a b : Fin (d + 2)) (ε : Fin (d + 2) → Sym2 V) (u : V → ℤ) : V → List (Fin (d + 2)) → ℤ
  | _, [] => 0
  | v, i :: l => (if i = a ∨ i = b then u (flat_condition_transpose (ε i) v) - u v else 0) + transpose_list_sum_1 a b ε u (flat_condition_transpose (ε i) v) l

private def edge_automorphism_condition (a b : Fin (d + 2)) (ε E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.DirectionalValuationData (d + 2))) : Prop :=
  (∀ w g, paired_branch_step E w (ψ g) = paired_branch_step ε w g) ∧ (∀ t ∈ fg_adjoin_and_is_transcendence_basis {a, b}, ψ t ∈ fg_adjoin_and_is_transcendence_basis {a, b}) ∧
    (∀ x, x ≠ a → x ≠ b → ψ (gen x) = gen x ∧ E x = ε x) ∧
    ∀ w, ∀ t ∈ fg_adjoin_and_is_transcendence_basis {a, b}, (exists_real_invertible_intertwiner E w (ψ t) = 1 ↔ exists_real_invertible_intertwiner ε w t = 1)

private def index_admissible (a b : Fin (d + 2)) (o : Option (Fin (d + 2))) : Prop := ∀ x, o = some x → x ≠ a ∧ x ≠ b

private def optional_index_relation (a b : Fin (d + 2)) (o o' : Option (Fin (d + 2))) : Prop :=
  (o = o' ∧ index_admissible a b o) ∨ ∃ p q, o = some p ∧ o' = some q ∧ (p = a ∨ p = b) ∧ (q = a ∨ q = b)

omit [Fintype V] in
private lemma transpose_relation_refl (ε : Fin (d + 2) → Sym2 V) : edge_automorphism_condition a b ε ε 1 :=
  ⟨fun _ _ => rfl, fun _ ht => ht, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => Iff.rfl⟩

omit [Fintype V] in
private lemma expand_edge_indices_get_last (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.DirectionalValuationData (d + 2)))
    (s : List (V × Order.DirectionalValuationData (d + 2) × Fin (d + 2))) : (expand_edge_indices E ψ s).getLast? = s.head?.map fun e => e.2.2 := by
  cases s with
  | nil => rfl
  | cons e s =>
    obtain ⟨w, t, x⟩ := e
    simp [expand_edge_indices]

omit [Fintype V] in
private lemma expand_edges_nil_iff (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.DirectionalValuationData (d + 2)))
    (s : List (V × Order.DirectionalValuationData (d + 2) × Fin (d + 2))) : expand_edge_indices E ψ s = [] ↔ s = [] := by
  cases s with
  | nil => simp [expand_edge_indices]
  | cons e s =>
    obtain ⟨w, t, x⟩ := e
    simp [expand_edge_indices]

omit [Fintype V] in
private lemma vertex_index_list_exponent (hN : BoundedIntegralPolynomialData) (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.DirectionalValuationData (d + 2))) (w : V)
    (t : Order.DirectionalValuationData (d + 2)) : exists_eventual_affine_exponent (vertex_index_list E ψ w t) = exists_real_invertible_intertwiner E w (ψ t) :=
  (extension_compatible_and_restrict_eq hN _).2

private lemma vertex_mem_pair (hw : finite_norm_bound_2) {ε E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.DirectionalValuationData (d + 2))}
    (hc : edge_automorphism_condition a b ε E ψ) {w : V} {t : Order.DirectionalValuationData (d + 2)} (ht : t ∈ fg_adjoin_and_is_transcendence_basis {a, b}) :
    ∀ x ∈ vertex_index_list E ψ w t, x = a ∨ x = b := by
  intro x hx
  have := (exists_basis_containing_extension_indices hw E (v := w) (hc.2.1 t ht)).2 x hx
  simpa using this

omit [Fintype V] in
private lemma vertex_list_nil_iff (hN : BoundedIntegralPolynomialData) {ε E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.DirectionalValuationData (d + 2))}
    (hc : edge_automorphism_condition a b ε E ψ) {w : V} {t : Order.DirectionalValuationData (d + 2)} (ht : t ∈ fg_adjoin_and_is_transcendence_basis {a, b}) :
    vertex_index_list E ψ w t = [] ↔ exists_real_invertible_intertwiner ε w t = 1 := by
  rw [← hc.2.2.2 w t ht]
  constructor
  · intro h
    rw [← vertex_index_list_exponent hN E ψ w t, h]
    simp [exists_eventual_affine_exponent]
  · intro h
    simp only [vertex_index_list, h, word_of_one hN]

private lemma gen_mem_pair_adjoin {i : Fin (d + 2)} (hi : i = a ∨ i = b) : gen i ∈ fg_adjoin_and_is_transcendence_basis ({a, b} : Finset (Fin (d + 2))) :=
  Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

omit [Fintype V] in
private lemma last_expanded_edge_avoids_endpoints {E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.DirectionalValuationData (d + 2))}
    {s : List (V × Order.DirectionalValuationData (d + 2) × Fin (d + 2))}
    (hs : ∀ e ∈ s, e.2.1 ∈ fg_adjoin_and_is_transcendence_basis {a, b} ∧ e.2.2 ≠ a ∧ e.2.2 ≠ b) :
    ∀ x ∈ (expand_edge_indices E ψ s).getLast?, x ≠ a ∧ x ≠ b := by
  intro x hx
  rw [expand_edge_indices_get_last] at hx
  cases s with
  | nil => simp at hx
  | cons e s =>
    simp only [List.head?_cons, Option.map_some, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact (hs e (by simp)).2

private lemma compatible_family_prefix {P R : List (Fin (d + 2))} (h : CompatibleValuationFamily (P ++ R)) : CompatibleValuationFamily P :=
  (List.isChain_append.mp h).1

private lemma compatible_family_append {P R : List (Fin (d + 2))} (hP : CompatibleValuationFamily P)
    (h_loc_10913 : ∀ x ∈ P.getLast?, x ≠ a ∧ x ≠ b) (hR : CompatibleValuationFamily R) (h_arg_9251 : ∀ y ∈ R, y = a ∨ y = b) : CompatibleValuationFamily (P ++ R) := by
  refine List.isChain_append.mpr ⟨hP, hR, fun x hx y hy => ?_⟩
  have h1 := h_loc_10913 x hx
  have h2 := h_arg_9251 y (List.mem_of_mem_head? hy)
  rcases h2 with rfl | rfl
  · exact h1.1
  · exact h1.2

section ArithmeticHypotheses
variable (hN : BoundedIntegralPolynomialData) (hw : finite_norm_bound_2) {ε E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.DirectionalValuationData (d + 2))}
  (hc : edge_automorphism_condition a b ε E ψ) {v : V} {g : Order.DirectionalValuationData (d + 2)} {s : List (V × Order.DirectionalValuationData (d + 2) × Fin (d + 2))}
  {w : V} {t : Order.DirectionalValuationData (d + 2)} (hB : ValuedChartConditions a b ε v g s w t) (hG : directional_valuation_list_condition E ψ v g s w t) {i : Fin (d + 2)}
include hN hw hc hB hG

private lemma branch_relation_mul_pair_generator (hi : i = a ∨ i = b) : directional_valuation_list_condition E ψ v (g * gen i) s w (t * gen i) := by
  have hd : paired_branch_step E v (ψ g) = paired_branch_step E w (ψ t) := by rw [hc.1, hc.1, hB.2.2.2]
  have ht' : t * gen i ∈ fg_adjoin_and_is_transcendence_basis {a, b} := mul_mem hB.1 (gen_mem_pair_adjoin hi)
  refine ⟨?_, ?_⟩
  · rw [list_product_append, vertex_index_list_exponent hN, map_mul, map_mul, directional_derivative_mul hw, directional_derivative_mul hw, hG.1, list_product_append, vertex_index_list_exponent hN, hd,
      mul_assoc]
  · exact compatible_family_append (compatible_family_prefix hG.2) (last_expanded_edge_avoids_endpoints hB.2.1) (extension_compatible_and_restrict_eq hN _).1 (vertex_mem_pair hw hc ht')

omit hN in
private lemma branch_relation_mul_disjoint_generator (hia : i ≠ a) (hib : i ≠ b) (hy : paired_branch_step ε w t ∉ ε i) : directional_valuation_list_condition E ψ v (g * gen i) s w t := by
  have hψ := hc.2.2.1 i hia hib
  refine ⟨?_, hG.2⟩
  rw [map_mul, directional_derivative_mul hw, hψ.1, branch_restriction_gen hw, hψ.2, hc.1, hB.2.2.2, ite_eq_right_of_eq_false _ _ (eq_false hy), mul_one, hG.1]

private lemma branch_relation_push (hia : i ≠ a) (hib : i ≠ b) (hy : paired_branch_step ε w t ∈ ε i)
    (hn : ¬(exists_real_invertible_intertwiner ε w t = 1 ∧ (s.head?.map fun e => e.2.2) = some i)) :
    directional_valuation_list_condition E ψ v (g * gen i) ((w, t, i) :: s) (flat_condition_transpose (ε i) (paired_branch_step ε w t)) 1 := by
  have hψ := hc.2.2.1 i hia hib
  have h_loc_23265 : vertex_index_list E ψ (flat_condition_transpose (ε i) (paired_branch_step ε w t)) 1 = [] := by
    simp only [vertex_index_list, map_one, intertwiner_one hw, word_of_one hN]
  have hL : expand_edge_indices E ψ ((w, t, i) :: s) ++ vertex_index_list E ψ (flat_condition_transpose (ε i) (paired_branch_step ε w t)) 1 =
      (expand_edge_indices E ψ s ++ vertex_index_list E ψ w t) ++ [i] := by
    rw [h_loc_23265, List.append_nil]
    rfl
  unfold directional_valuation_list_condition
  rw [hL]
  refine ⟨?_, ?_⟩
  · rw [map_mul, directional_derivative_mul hw, hψ.1, branch_restriction_gen hw, hψ.2, hc.1, hB.2.2.2, ite_eq_left_of_eq_true _ _ (eq_true hy), hG.1, list_product_append (_ ++ _)]
    simp [exists_eventual_affine_exponent]
  · refine List.isChain_append.mpr ⟨hG.2, List.isChain_singleton _, fun x hx y hy' => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy'
    subst hy'
    by_cases hr : vertex_index_list E ψ w t = []
    · have h1 : exists_real_invertible_intertwiner ε w t = 1 := (vertex_list_nil_iff hN hc hB.1).mp hr
      rw [hr, List.append_nil, expand_edge_indices_get_last] at hx
      intro hxi
      subst hxi
      exact hn ⟨h1, hx⟩
    · rw [List.getLast?_append_of_ne_nil _ hr] at hx
      rcases vertex_mem_pair hw hc hB.1 x (List.mem_of_getLast? hx) with rfl | rfl
      · exact fun h => hia h.symm
      · exact fun h => hib h.symm

private lemma branch_relation_of_cons (hia : i ≠ a) (hib : i ≠ b) (hy : paired_branch_step ε w t ∈ ε i) (h1 : exists_real_invertible_intertwiner ε w t = 1) {w₀ : V}
    {t₀ : Order.DirectionalValuationData (d + 2)} {s₀ : List (V × Order.DirectionalValuationData (d + 2) × Fin (d + 2))} (hs : s = (w₀, t₀, i) :: s₀) :
    directional_valuation_list_condition E ψ v (g * gen i) s₀ w₀ t₀ := by
  subst hs
  have hψ := hc.2.2.1 i hia hib
  have hr : vertex_index_list E ψ w t = [] := (vertex_list_nil_iff hN hc hB.1).mpr h1
  have continuous_matrix_eq := hG.1
  have differential_eq := hG.2
  simp only [expand_edge_indices, hr, List.append_nil] at continuous_matrix_eq differential_eq
  refine ⟨?_, compatible_family_prefix differential_eq⟩
  rw [map_mul, directional_derivative_mul hw, hψ.1, branch_restriction_gen hw, hψ.2, hc.1, hB.2.2.2, ite_eq_left_of_eq_true _ _ (eq_true hy), continuous_matrix_eq, list_product_append (_ ++ _)]
  simp [exists_eventual_affine_exponent, mul_assoc, gen_mul_self]

end ArithmeticHypotheses

section h_arg_9031
variable (hw : finite_norm_bound_2) {ε : Fin (d + 2) → Sym2 V} {v : V} {g : Order.DirectionalValuationData (d + 2)}
  {s : List (V × Order.DirectionalValuationData (d + 2) × Fin (d + 2))} {w : V} {t : Order.DirectionalValuationData (d + 2)} (hB : ValuedChartConditions a b ε v g s w t)
  {i : Fin (d + 2)}
include hw hB

private lemma chart_mul_endpoint (hi : i = a ∨ i = b) : ValuedChartConditions a b ε v (g * gen i) s w (t * gen i) := by
  refine ⟨mul_mem hB.1 (gen_mem_pair_adjoin hi), hB.2.1, hB.2.2.1, ?_⟩
  rw [paired_branch_step_mul_2 hw, paired_branch_step_mul_2 hw, hB.2.2.2]

private lemma chart_mul_of_not_mem (hy : paired_branch_step ε w t ∉ ε i) : ValuedChartConditions a b ε v (g * gen i) s w t := by
  refine ⟨hB.1, hB.2.1, hB.2.2.1, ?_⟩
  rw [paired_branch_step_mul_2 hw, paired_branch_step_gen hw, hB.2.2.2, transpose_apply_of_not_mem_1 hy]

private lemma chart_push_edge (hia : i ≠ a) (hib : i ≠ b) :
    ValuedChartConditions a b ε v (g * gen i) ((w, t, i) :: s) (flat_condition_transpose (ε i) (paired_branch_step ε w t)) 1 := by
  refine ⟨one_mem _, ?_, ⟨rfl, hB.2.2.1⟩, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hB.1, hia, hib⟩
    · exact hB.2.1 e he
  · rw [paired_branch_step_mul_2 hw, paired_branch_step_gen hw, hB.2.2.2, paired_branch_step_one_1 hw]

private lemma chart_pop_edge (h1 : exists_real_invertible_intertwiner ε w t = 1) {w₀ : V} {t₀ : Order.DirectionalValuationData (d + 2)}
    {s₀ : List (V × Order.DirectionalValuationData (d + 2) × Fin (d + 2))} (hs : s = (w₀, t₀, i) :: s₀) :
    ValuedChartConditions a b ε v (g * gen i) s₀ w₀ t₀ := by
  subst hs
  obtain ⟨hw0, hch⟩ := hB.2.2.1
  have he := hB.2.1 (w₀, t₀, i) (by simp)
  refine ⟨he.1, fun e lie_bracket_eq_zero_of_ne => hB.2.1 e (List.mem_cons_of_mem _ lie_bracket_eq_zero_of_ne), hch, ?_⟩
  rw [paired_branch_step_mul_2 hw, paired_branch_step_gen hw, hB.2.2.2, paired_branch_step_eq_of_intertwiner_one hw ε h1, hw0, OrderedPresentation.edge_swap_involutive]

end h_arg_9031

private lemma sign_eq_of_same_sign {m n : ℤ} (h : (0 < m ∧ 0 < n) ∨ (m < 0 ∧ n < 0)) :
    Int.sign m = Int.sign n := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Int.sign_eq_one_of_pos h1, Int.sign_eq_one_of_pos h2]
  · rw [Int.sign_eq_neg_one_of_neg h1, Int.sign_eq_neg_one_of_neg h2]

private lemma lift_independent_of_orientation (hab : (b : ℕ) = a + 1) {o o' r : Option (Fin (d + 2))} (h : optional_index_relation a b o o')
    (hr : index_admissible a b r) : con_101 o r = con_101 o' r := by
  rcases h with ⟨rfl, -⟩ | ⟨p, q, rfl, rfl, hp, hq⟩
  · rfl
  cases r with
  | none => rfl
  | some x =>
    obtain ⟨hxa, hxb⟩ := hr x rfl
    have h_loc_8140 : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
    have h_loc_7375 : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
    show Int.sign (((x : ℕ) : ℤ) - (p : ℕ)) = Int.sign (((x : ℕ) : ℤ) - (q : ℕ))
    apply sign_eq_of_same_sign
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> omega

private lemma step_weight_eq_of_related (hab : (b : ℕ) = a + 1) {o r r' : Option (Fin (d + 2))} (ho : index_admissible a b o)
    (h : optional_index_relation a b r r') : con_101 o r = con_101 o r' := by
  rcases h with ⟨rfl, -⟩ | ⟨p, q, rfl, rfl, hp, hq⟩
  · rfl
  cases o with
  | none => rfl
  | some x =>
    obtain ⟨hxa, hxb⟩ := ho x rfl
    have h_loc_8140 : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
    have h_loc_7375 : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
    show Int.sign (((p : ℕ) : ℤ) - (x : ℕ)) = Int.sign (((q : ℕ) : ℤ) - (x : ℕ))
    apply sign_eq_of_same_sign
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> omega

private lemma path_weight_append_singleton (h_subset_119 : PolynomialIdentityWitness) (L : List (Fin (d + 2))) (i : Fin (d + 2)) :
    mul_eq_map_inv_of_inv_eq (L ++ [i]) = mul_eq_map_inv_of_inv_eq L + con_101 L.getLast? (some i) := by
  rw [(h_subset_119 (d + 2)).2.1 L [i]]
  rw [List.head?_cons, show mul_eq_map_inv_of_inv_eq [i] = 0 from rfl, add_zero]

private lemma vertex_head_related_of_pair_mem (hN : BoundedIntegralPolynomialData) (hw : finite_norm_bound_2) {ε E : Fin (d + 2) → Sym2 V}
    {ψ : MulAut (Order.DirectionalValuationData (d + 2))} (hc : edge_automorphism_condition a b ε E ψ) {w : V} {t : Order.DirectionalValuationData (d + 2)}
    (ht : t ∈ fg_adjoin_and_is_transcendence_basis {a, b}) : optional_index_relation a b (vertex_index_list ε 1 w t).head? (vertex_index_list E ψ w t).head? := by
  by_cases h : exists_real_invertible_intertwiner ε w t = 1
  · rw [(vertex_list_nil_iff hN (transpose_relation_refl ε) ht).mpr h, (vertex_list_nil_iff hN hc ht).mpr h]
    exact Or.inl ⟨rfl, fun x hx => by cases hx⟩
  · rcases hr : vertex_index_list ε 1 w t with _ | ⟨p, L⟩
    · exact absurd ((vertex_list_nil_iff hN (transpose_relation_refl ε) ht).mp hr) h
    rcases hr' : vertex_index_list E ψ w t with _ | ⟨q, L'⟩
    · exact absurd ((vertex_list_nil_iff hN hc ht).mp hr') h
    refine Or.inr ⟨p, q, rfl, rfl, vertex_mem_pair hw (transpose_relation_refl ε) ht p (by rw [hr]; simp),
      vertex_mem_pair hw hc ht q (by rw [hr']; simp)⟩

private lemma branch_path_invariant (hN : BoundedIntegralPolynomialData) (hw : finite_norm_bound_2) {ε E : Fin (d + 2) → Sym2 V}
    {ψ : MulAut (Order.DirectionalValuationData (d + 2))} (hc : edge_automorphism_condition a b ε E ψ) {v : V} {g : Order.DirectionalValuationData (d + 2)}
    {s : List (V × Order.DirectionalValuationData (d + 2) × Fin (d + 2))} {w : V} {t : Order.DirectionalValuationData (d + 2)} (hB : ValuedChartConditions a b ε v g s w t) :
    optional_index_relation a b (expand_edge_indices ε 1 s ++ vertex_index_list ε 1 w t).getLast? (expand_edge_indices E ψ s ++ vertex_index_list E ψ w t).getLast? := by
  have ht := hB.1
  by_cases h : exists_real_invertible_intertwiner ε w t = 1
  · rw [(vertex_list_nil_iff hN (transpose_relation_refl ε) ht).mpr h, (vertex_list_nil_iff hN hc ht).mpr h, List.append_nil,
      List.append_nil, expand_edge_indices_get_last, expand_edge_indices_get_last]
    refine Or.inl ⟨rfl, fun x hx => ?_⟩
    cases s with
    | nil => cases hx
    | cons e s =>
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
      subst hx
      exact (hB.2.1 e (List.mem_cons_self ..)).2
  · have h1 : vertex_index_list ε 1 w t ≠ [] := fun h' => h ((vertex_list_nil_iff hN (transpose_relation_refl ε) ht).mp h')
    have h2 : vertex_index_list E ψ w t ≠ [] := fun h' => h ((vertex_list_nil_iff hN hc ht).mp h')
    rw [List.getLast?_append_of_ne_nil _ h1, List.getLast?_append_of_ne_nil _ h2,
      List.getLast?_eq_some_getLast h1, List.getLast?_eq_some_getLast h2]
    exact Or.inr ⟨_, _, rfl, rfl, vertex_mem_pair hw (transpose_relation_refl ε) ht _ (List.getLast_mem h1),
      vertex_mem_pair hw hc ht _ (List.getLast_mem h2)⟩

private lemma branch_weight_append (hw : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) (u : V → ℤ) (l m : List (Fin (d + 2))) (v : V) :
    transpose_list_sum_1 a b ε u v (l ++ m) = transpose_list_sum_1 a b ε u v l + transpose_list_sum_1 a b ε u (paired_branch_step ε v (exists_eventual_affine_exponent l)) m := by
  induction l generalizing v with
  | nil => simp [transpose_list_sum_1, exists_eventual_affine_exponent, paired_branch_step_one_1 hw]
  | cons i l ih =>
    rw [List.cons_append]
    simp only [transpose_list_sum_1]
    rw [ih, iterated_derivation_fin_cons, paired_branch_step_mul_2 hw, paired_branch_step_gen hw]
    ring

end Cut

section Main
variable [Fintype V] {a b : Fin (d + 2)} {φ : MulAut (Order.DirectionalValuationData (d + 2))} {ε ε' : Fin (d + 2) → Sym2 V}

private lemma path_weight_difference_append (h_subset_119 : PolynomialIdentityWitness) (hab : (b : ℕ) = a + 1) {L L' : List (Fin (d + 2))} {i : Fin (d + 2)}
    (h : optional_index_relation a b L.getLast? L'.getLast?) (hia : i ≠ a) (hib : i ≠ b) :
    mul_eq_map_inv_of_inv_eq (L' ++ [i]) - mul_eq_map_inv_of_inv_eq (L ++ [i]) = mul_eq_map_inv_of_inv_eq L' - mul_eq_map_inv_of_inv_eq L := by
  rw [path_weight_append_singleton h_subset_119, path_weight_append_singleton h_subset_119,
    lift_independent_of_orientation hab h (fun x hx => by cases hx; exact ⟨hia, hib⟩)]
  ring

private lemma branch_weight_identity (hN : BoundedIntegralPolynomialData) (hw : finite_norm_bound_2) (h_subset_119 : PolynomialIdentityWitness) (hab : (b : ℕ) = a + 1)
    (hc : edge_automorphism_condition a b ε ε' φ) (u : V → ℤ)
    (hu : ∀ w, ∀ t ∈ fg_adjoin_and_is_transcendence_basis {a, b}, set_pow_induction_1 (exists_real_invertible_intertwiner ε' w (φ t)) = set_pow_induction_1 (exists_real_invertible_intertwiner ε w t) + u (paired_branch_step ε w t) - u w)
    {v : V} {g : Order.DirectionalValuationData (d + 2)} {s : List (V × Order.DirectionalValuationData (d + 2) × Fin (d + 2))} {w : V}
    {t : Order.DirectionalValuationData (d + 2)} (hB : ValuedChartConditions a b ε v g s w t) {i : Fin (d + 2)} (hi : i = a ∨ i = b) :
    mul_eq_map_inv_of_inv_eq (expand_edge_indices ε' φ s ++ vertex_index_list ε' φ w (t * gen i)) - mul_eq_map_inv_of_inv_eq (expand_edge_indices ε 1 s ++ vertex_index_list ε 1 w (t * gen i)) =
      mul_eq_map_inv_of_inv_eq (expand_edge_indices ε' φ s ++ vertex_index_list ε' φ w t) - mul_eq_map_inv_of_inv_eq (expand_edge_indices ε 1 s ++ vertex_index_list ε 1 w t) +
        (u (flat_condition_transpose (ε i) (paired_branch_step ε w t)) - u (paired_branch_step ε w t)) := by
  have hout : index_admissible a b (expand_edge_indices ε 1 s).getLast? := by
    rw [expand_edge_indices_get_last]
    intro x hx
    cases s with
    | nil => simp at hx
    | cons e s =>
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
      subst hx
      exact (hB.2.1 e (List.mem_cons_self ..)).2
  have hti : t * gen i ∈ fg_adjoin_and_is_transcendence_basis {a, b} :=
    mul_mem hB.1 (Subgroup.subset_closure ⟨i, by rcases hi with rfl | rfl <;> simp, rfl⟩)
  have hl : (expand_edge_indices ε' φ s).getLast? = (expand_edge_indices ε 1 s).getLast? := by rw [expand_edge_indices_get_last, expand_edge_indices_get_last]
  have mem_base_of_mem_dvr_localizations : ∀ t', mul_eq_map_inv_of_inv_eq (vertex_index_list ε 1 w t') = set_pow_induction_1 (exists_real_invertible_intertwiner ε w t') := fun t' => rfl
  have height_pair_one : ∀ t', mul_eq_map_inv_of_inv_eq (vertex_index_list ε' φ w t') = set_pow_induction_1 (exists_real_invertible_intertwiner ε' w (φ t')) := fun t' => rfl
  have hsplit : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.DirectionalValuationData (d + 2))) (t' : Order.DirectionalValuationData (d + 2)),
      mul_eq_map_inv_of_inv_eq (expand_edge_indices E ψ s ++ vertex_index_list E ψ w t') = mul_eq_map_inv_of_inv_eq (expand_edge_indices E ψ s) + con_101 (expand_edge_indices E ψ s).getLast? (vertex_index_list E ψ w t').head? +
        mul_eq_map_inv_of_inv_eq (vertex_index_list E ψ w t') := fun E ψ t' => (h_subset_119 (d + 2)).2.1 _ _
  rw [hsplit, hsplit, hsplit, hsplit, hl,
    ← step_weight_eq_of_related hab hout (vertex_head_related_of_pair_mem hN hw hc hti), ← step_weight_eq_of_related hab hout (vertex_head_related_of_pair_mem hN hw hc hB.1),
    mem_base_of_mem_dvr_localizations, mem_base_of_mem_dvr_localizations, height_pair_one, height_pair_one, hu w _ hti, hu w _ hB.1, paired_branch_step_mul_2 hw, paired_branch_step_gen hw]
  ring

private lemma exists_derivative_of_vanishing (hN : BoundedIntegralPolynomialData) (hw : finite_norm_bound_2) (h_subset_119 : PolynomialIdentityWitness) (hab : (b : ℕ) = a + 1)
    (hc : edge_automorphism_condition a b ε ε' φ) (u : V → ℤ)
    (hu : ∀ w, ∀ t ∈ fg_adjoin_and_is_transcendence_basis {a, b}, set_pow_induction_1 (exists_real_invertible_intertwiner ε' w (φ t)) = set_pow_induction_1 (exists_real_invertible_intertwiner ε w t) + u (paired_branch_step ε w t) - u w)
    (v : V) (l : List (Fin (d + 2))) : ∃ s w t, ValuedChartConditions a b ε v (exists_eventual_affine_exponent l) s w t ∧ directional_valuation_list_condition ε 1 v (exists_eventual_affine_exponent l) s w t ∧
      directional_valuation_list_condition ε' φ v (exists_eventual_affine_exponent l) s w t ∧
      mul_eq_map_inv_of_inv_eq (expand_edge_indices ε' φ s ++ vertex_index_list ε' φ w t) - mul_eq_map_inv_of_inv_eq (expand_edge_indices ε 1 s ++ vertex_index_list ε 1 w t) = transpose_list_sum_1 a b ε u v l := by
  induction l using List.reverseRecOn with
  | nil =>
    have hr : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.DirectionalValuationData (d + 2))), vertex_index_list E ψ v 1 = [] := by
      intro E ψ
      simp [vertex_index_list, intertwiner_one hw, word_of_one hN]
    refine ⟨[], v, 1, ⟨one_mem _, by simp, rfl, by simp [exists_eventual_affine_exponent]⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · simp [expand_edge_indices, hr, exists_eventual_affine_exponent, intertwiner_one hw]
    · simp [expand_edge_indices, hr, CompatibleValuationFamily]
    · simp [expand_edge_indices, hr, exists_eventual_affine_exponent, intertwiner_one hw]
    · simp [expand_edge_indices, hr, CompatibleValuationFamily]
    · simp [expand_edge_indices, hr, transpose_list_sum_1, mul_eq_map_inv_of_inv_eq]
  | append_singleton l i ih =>
    obtain ⟨s, w, t, hB, continuous_matrix_eq, differential_eq, hT⟩ := ih
    have h_loc_15247 : exists_eventual_affine_exponent (l ++ [i]) = exists_eventual_affine_exponent l * gen i := by rw [list_product_append]; simp [exists_eventual_affine_exponent]
    have h_loc_9617 : transpose_list_sum_1 a b ε u v (l ++ [i]) = transpose_list_sum_1 a b ε u v l +
        (if i = a ∨ i = b then u (flat_condition_transpose (ε i) (paired_branch_step ε w t)) - u (paired_branch_step ε w t) else 0) := by
      rw [branch_weight_append hw, hB.2.2.2]
      simp [transpose_list_sum_1]
    rw [h_loc_15247, h_loc_9617]
    by_cases hi : i = a ∨ i = b
    · refine ⟨s, w, t * gen i, chart_mul_endpoint hw hB hi, branch_relation_mul_pair_generator hN hw (transpose_relation_refl ε) hB continuous_matrix_eq hi,
        branch_relation_mul_pair_generator hN hw hc hB differential_eq hi, ?_⟩
      rw [branch_weight_identity hN hw h_subset_119 hab hc u hu hB hi, hT]
      simp only [hi, ↓reduceIte]
    simp only [hi, ↓reduceIte, add_zero]
    have hia : i ≠ a := fun h => hi (Or.inl h)
    have hib : i ≠ b := fun h => hi (Or.inr h)
    by_cases hy : paired_branch_step ε w t ∈ ε i
    · by_cases hp : exists_real_invertible_intertwiner ε w t = 1 ∧ (s.head?.map fun e => e.2.2) = some i
      · obtain ⟨h1, hs⟩ := hp
        cases s with
        | nil => simp at hs
        | cons e s₀ =>
          obtain ⟨w₀, t₀, x⟩ := e
          simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hs
          subst hs
          have hB' := chart_pop_edge hw hB h1 rfl
          refine ⟨s₀, w₀, t₀, hB', branch_relation_of_cons hN hw (transpose_relation_refl ε) hB continuous_matrix_eq hia hib hy h1 rfl,
            branch_relation_of_cons hN hw hc hB differential_eq hia hib hy h1 rfl, ?_⟩
          rw [← hT, expand_edge_indices, expand_edge_indices, (vertex_list_nil_iff hN (transpose_relation_refl ε) hB.1).2 h1, (vertex_list_nil_iff hN hc hB.1).2 h1,
            List.append_nil, List.append_nil, path_weight_difference_append h_subset_119 hab (branch_path_invariant hN hw hc hB') hia hib]
      · refine ⟨(w, t, i) :: s, flat_condition_transpose (ε i) (paired_branch_step ε w t), 1, chart_push_edge hw hB hia hib,
          branch_relation_push hN hw (transpose_relation_refl ε) hB continuous_matrix_eq hia hib hy hp, branch_relation_push hN hw hc hB differential_eq hia hib hy hp, ?_⟩
        have hr : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.DirectionalValuationData (d + 2))) (w' : V), vertex_index_list E ψ w' 1 = [] := by
          intro E ψ w'
          simp [vertex_index_list, intertwiner_one hw, word_of_one hN]
        rw [← hT, expand_edge_indices, expand_edge_indices, hr, hr, List.append_nil, List.append_nil,
          path_weight_difference_append h_subset_119 hab (branch_path_invariant hN hw hc hB) hia hib]
    · exact ⟨s, w, t, chart_mul_of_not_mem hw hB hy, branch_relation_mul_disjoint_generator hw (transpose_relation_refl ε) hB continuous_matrix_eq hia hib hy,
        branch_relation_mul_disjoint_generator hw hc hB differential_eq hia hib hy, hT⟩

end Main

theorem finite_branch_result : path_hypothesis := by
  intro hN h_subset_119 hS hw hSB d V _ _ ε a b φ ε' hφ hb ha ho
  obtain ⟨u, hu⟩ := hSB d V ε a b φ ε' hφ hb ha
  have hab : (b : ℕ) = a + 1 := hφ.1
  have h_loc_13220 := paired_branch_step_equivariant hN hw hφ hb ha ho
  have hle : fg_adjoin_and_is_transcendence_basis {a, b} ≤ (fg_adjoin_and_is_transcendence_basis {a, b}).comap φ.toMonoidHom := by
    rw [fg_adjoin_and_is_transcendence_basis, Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have hga : gen a ∈ fg_adjoin_and_is_transcendence_basis {a, b} := Subgroup.subset_closure ⟨a, by simp, rfl⟩
    have hgb : gen b ∈ fg_adjoin_and_is_transcendence_basis {a, b} := Subgroup.subset_closure ⟨b, by simp, rfl⟩
    rcases hx with rfl | rfl
    · simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, hφ.2.1]
      exact hgb
    · simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, hφ.2.2.1]
      exact mul_mem (mul_mem hgb hga) hgb
  have hc : edge_automorphism_condition a b ε ε' φ :=
    ⟨h_loc_13220, fun t ht => hle ht, fun x h1 h2 => ⟨hφ.2.2.2 x h1 h2, ho x h1 h2⟩, fun w t ht => (hu w t ht).2.1⟩
  have h_linIndep_17 : ∀ w, ∀ t ∈ fg_adjoin_and_is_transcendence_basis {a, b}, set_pow_induction_1 (exists_real_invertible_intertwiner ε' w (φ t)) = set_pow_induction_1 (exists_real_invertible_intertwiner ε w t) + u (paired_branch_step ε w t) - u w :=
    fun w t ht => (hu w t ht).2.2
  have hD : ∀ v l, set_pow_induction_1 (exists_real_invertible_intertwiner ε' v (φ (exists_eventual_affine_exponent l))) - set_pow_induction_1 (exists_real_invertible_intertwiner ε v (exists_eventual_affine_exponent l)) = transpose_list_sum_1 a b ε u v l := by
    intro v l
    obtain ⟨s, w, t, -, continuous_matrix_eq, differential_eq, hT⟩ := exists_derivative_of_vanishing hN hw h_subset_119 hab hc u h_linIndep_17 v l
    have h1 := continuous_matrix_eq.1
    simp only [MulAut.one_apply] at h1
    rw [differential_eq.1, h1, word_power_induction_eq hN differential_eq.2, word_power_induction_eq hN continuous_matrix_eq.2, hT]
  have bounded_field_representation_one : ∀ v g, (exists_real_invertible_intertwiner ε' v (φ g) = 1 ↔ exists_real_invertible_intertwiner ε v g = 1) := by
    intro v g
    obtain ⟨s, w, t, hB, continuous_matrix_eq, differential_eq, -⟩ := exists_derivative_of_vanishing hN hw h_subset_119 hab hc u h_linIndep_17 v (exists_extension_matrix_data g)
    rw [(extension_compatible_and_restrict_eq hN g).2] at hB continuous_matrix_eq differential_eq
    have key : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.DirectionalValuationData (d + 2))), edge_automorphism_condition a b ε E ψ →
        directional_valuation_list_condition E ψ v g s w t → (exists_real_invertible_intertwiner E v (ψ g) = 1 ↔ s = [] ∧ exists_real_invertible_intertwiner ε w t = 1) := by
      intro E ψ hc' hG
      rw [hG.1, ← expand_edges_nil_iff E ψ s, ← vertex_list_nil_iff hN hc' hB.1, ← List.append_eq_nil_iff]
      exact ⟨compatible_list_nil_of_product_one hN hG.2, fun h => by rw [h]; simp [exists_eventual_affine_exponent]⟩
    have shifted_commutator_sandwich_eq_zero := key ε 1 (transpose_relation_refl ε) continuous_matrix_eq
    simp only [MulAut.one_apply] at shifted_commutator_sandwich_eq_zero
    rw [key ε' φ hc differential_eq, shifted_commutator_sandwich_eq_zero]
  refine ⟨?_, fun v g => ⟨h_loc_13220 v g, bounded_field_representation_one v g, fun h => ?_⟩⟩
  · rw [((hS (d + 2) a b).2 φ hφ).1 Finset.univ (fun _ => Finset.mem_univ _), Finset.map_univ_equiv]
  · have e1 : exists_real_invertible_intertwiner ε v h = exists_real_invertible_intertwiner ε v g * exists_real_invertible_intertwiner ε (paired_branch_step ε v g) (g⁻¹ * h) := by
      rw [← directional_derivative_mul hw, mul_inv_cancel_left]
    have e2 : exists_real_invertible_intertwiner ε' v (φ h) = exists_real_invertible_intertwiner ε' v (φ g) * exists_real_invertible_intertwiner ε' (paired_branch_step ε v g) (φ (g⁻¹ * h)) := by
      rw [← h_loc_13220 v g, ← directional_derivative_mul hw, ← map_mul, mul_inv_cancel_left]
    have m1 : (exists_real_invertible_intertwiner ε v g)⁻¹ * exists_real_invertible_intertwiner ε v h = exists_real_invertible_intertwiner ε (paired_branch_step ε v g) (g⁻¹ * h) := by
      rw [e1, inv_mul_cancel_left]
    have dot_product_singleton_words : (exists_real_invertible_intertwiner ε' v (φ g))⁻¹ * exists_real_invertible_intertwiner ε' v (φ h) = exists_real_invertible_intertwiner ε' (paired_branch_step ε v g) (φ (g⁻¹ * h)) := by
      rw [e2, inv_mul_cancel_left]
    unfold exists_involution_transversal
    rw [m1, dot_product_singleton_words]
    have Dg := hD v (exists_extension_matrix_data g)
    have bidegree_component_1 := hD (paired_branch_step ε v g) (exists_extension_matrix_data (g⁻¹ * h))
    have evaluation_hom_condition := hD v (exists_extension_matrix_data g ++ exists_extension_matrix_data (g⁻¹ * h))
    rw [(extension_compatible_and_restrict_eq hN g).2] at Dg
    rw [(extension_compatible_and_restrict_eq hN (g⁻¹ * h)).2] at bidegree_component_1
    rw [branch_weight_append hw, list_product_append, (extension_compatible_and_restrict_eq hN g).2, (extension_compatible_and_restrict_eq hN (g⁻¹ * h)).2, mul_inv_cancel_left] at evaluation_hom_condition
    linarith

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
