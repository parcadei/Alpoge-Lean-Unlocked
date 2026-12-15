import P.ModelLiftingPrinciples_M72197

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
open w_arith.PolynomialLinearAlgebra_1.Order Equiv MulOpposite

variable {d : ℕ} {V : Type} [DecidableEq V]

private theorem gen_mul_self (i : Fin d) : gen i * gen i = (1 : DirectionalValuationData d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem generator_inv (i : Fin d) : (gen i)⁻¹ = (gen i : DirectionalValuationData d) :=
  inv_eq_of_mul_eq_one_right (gen_mul_self i)

private theorem iterated_derivation_fin_cons (i : Fin d) (l : List (Fin d)) : exists_eventual_affine_exponent (i :: l) = gen i * exists_eventual_affine_exponent l := by
  simp [exists_eventual_affine_exponent]

private theorem list_product_append (l m : List (Fin d)) : exists_eventual_affine_exponent (l ++ m) = exists_eventual_affine_exponent l * exists_eventual_affine_exponent m := by
  simp [exists_eventual_affine_exponent]

private theorem word_reverse_eq_inv (l : List (Fin d)) : exists_eventual_affine_exponent l.reverse = (exists_eventual_affine_exponent l)⁻¹ := by
  induction l with
  | nil => simp [exists_eventual_affine_exponent]
  | cons i l ih =>
    rw [List.reverse_cons, list_product_append, ih, iterated_derivation_fin_cons i l, mul_inv_rev, generator_inv]
    simp [exists_eventual_affine_exponent]

private theorem edge_transposition_mul_self (e : Sym2 V) : flat_condition_transpose e * flat_condition_transpose e = 1 := by
  refine Sym2.ind (fun p q => ?_) e
  simp only [flat_condition_transpose, Sym2.lift_mk]
  exact swap_mul_self p q

private theorem transpose_eq_self_of_not_mem {e : Sym2 V} {v : V} (h : v ∉ e) : flat_condition_transpose e v = v := by
  revert h
  refine Sym2.ind (fun p q h => ?_) e
  rw [Sym2.mem_iff, not_or] at h
  simp only [flat_condition_transpose, Sym2.lift_mk]
  exact swap_apply_of_ne_of_ne h.1 h.2

private theorem edge_swap_mem_iff (e : Sym2 V) (v : V) : flat_condition_transpose e v ∈ e ↔ v ∈ e := by
  refine Sym2.ind (fun p q => ?_) e
  simp only [flat_condition_transpose, Sym2.lift_mk, Sym2.mem_iff]
  by_cases hp : v = p
  · subst hp
    simp [swap_apply_left]
  · by_cases hq : v = q
    · subst hq
      simp [swap_apply_right]
    · simp [swap_apply_of_ne_of_ne hp hq, hp, hq]

private def edge_direction_data (ε : Fin d → Sym2 V) (i : Fin d) (v : V) : DirectionalValuationData d := if v ∈ ε i then gen i else 1

private def con_101 (ε : Fin d → Sym2 V) (i : Fin d) (x : V × DirectionalValuationData d) : V × DirectionalValuationData d :=
  (flat_condition_transpose (ε i) x.1, x.2 * edge_direction_data ε i x.1)

private theorem edge_action_involutive (ε : Fin d → Sym2 V) (i : Fin d) : Function.Involutive (con_101 ε i) := by
  rintro ⟨v, w⟩
  have h1 : flat_condition_transpose (ε i) (flat_condition_transpose (ε i) v) = v := by
    rw [← Perm.mul_apply, edge_transposition_mul_self, Perm.one_apply]
  have h2 : edge_direction_data ε i (flat_condition_transpose (ε i) v) = edge_direction_data ε i v := by
    simp only [edge_direction_data, edge_swap_mem_iff]
  have h3 : edge_direction_data ε i v * edge_direction_data ε i v = 1 := by
    unfold edge_direction_data
    split_ifs <;> simp [gen_mul_self]
  show (flat_condition_transpose (ε i) (flat_condition_transpose (ε i) v), w * edge_direction_data ε i v * edge_direction_data ε i (flat_condition_transpose (ε i) v)) = (v, w)
  rw [h1, h2, mul_assoc, h3, mul_one]

private def edge_direction_perm (ε : Fin d → Sym2 V) (i : Fin d) : Perm (V × DirectionalValuationData d) :=
  Function.Involutive.toPerm (con_101 ε i) (edge_action_involutive ε i)

private theorem edge_involution_mul_self (ε : Fin d → Sym2 V) (i : Fin d) : edge_direction_perm ε i * edge_direction_perm ε i = 1 := by
  ext1 x
  rw [Perm.mul_apply, Perm.one_apply]
  exact edge_action_involutive ε i x

private def edge_permutation_hom (ε : Fin d → Sym2 V) : DirectionalValuationData d →* (Perm V)ᵐᵒᵖ :=
  PresentedGroup.toGroup (f := fun i => op (flat_condition_transpose (ε i))) (by
    rintro _ ⟨i, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    rw [← op_mul, edge_transposition_mul_self, op_one])

private def modular_pair_action (ε : Fin d → Sym2 V) : DirectionalValuationData d →* (Perm (V × DirectionalValuationData d))ᵐᵒᵖ :=
  PresentedGroup.toGroup (f := fun i => op (edge_direction_perm ε i)) (by
    rintro _ ⟨i, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    rw [← op_mul, edge_involution_mul_self, op_one])

private theorem edge_action_generator (ε : Fin d → Sym2 V) (i : Fin d) : edge_permutation_hom ε (gen i) = op (flat_condition_transpose (ε i)) :=
  PresentedGroup.toGroup.of _

private theorem lifted_edge_action_generator (ε : Fin d → Sym2 V) (i : Fin d) : modular_pair_action ε (gen i) = op (edge_direction_perm ε i) :=
  PresentedGroup.toGroup.of _

private theorem word_action_eq_walk_endpoint (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    (edge_permutation_hom ε (exists_eventual_affine_exponent l)).unop v = (translation_bound_of_steps ε v l).1 := by
  induction l generalizing v with
  | nil => simp [exists_eventual_affine_exponent, translation_bound_of_steps]
  | cons i l ih =>
    rw [iterated_derivation_fin_cons, map_mul, unop_mul, Perm.mul_apply, edge_action_generator, unop_op, ih]
    by_cases wed_100 : v ∈ ε i
    · simp [translation_bound_of_steps, wed_100]
    · simp [translation_bound_of_steps, wed_100, transpose_eq_self_of_not_mem wed_100]

private theorem word_action_eq_walk (ε : Fin d → Sym2 V) (v : V) (w : DirectionalValuationData d) (l : List (Fin d)) :
    (modular_pair_action ε (exists_eventual_affine_exponent l)).unop (v, w) = ((translation_bound_of_steps ε v l).1, w * exists_eventual_affine_exponent (translation_bound_of_steps ε v l).2) := by
  induction l generalizing v w with
  | nil => simp [exists_eventual_affine_exponent, translation_bound_of_steps]
  | cons i l ih =>
    rw [iterated_derivation_fin_cons, map_mul, unop_mul, Perm.mul_apply, lifted_edge_action_generator, unop_op]
    show (modular_pair_action ε (exists_eventual_affine_exponent l)).unop (flat_condition_transpose (ε i) v, w * edge_direction_data ε i v) = _
    rw [ih]
    by_cases wed_100 : v ∈ ε i
    · simp [translation_bound_of_steps, wed_100, edge_direction_data, iterated_derivation_fin_cons, mul_assoc]
    · simp [translation_bound_of_steps, wed_100, edge_direction_data, transpose_eq_self_of_not_mem wed_100]

private theorem remaining_edges_sublist (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    List.Sublist (translation_bound_of_steps ε v l).2 l := by
  induction l generalizing v with
  | nil => simp [translation_bound_of_steps]
  | cons i l ih =>
    by_cases wed_100 : v ∈ ε i
    · simp only [translation_bound_of_steps, wed_100, ↓reduceIte]
      exact List.Sublist.cons_cons i (ih _)
    · simp only [translation_bound_of_steps, wed_100, ↓reduceIte]
      exact List.Sublist.cons i (ih v)

private theorem walk_reduced_word_eq (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    translation_bound_of_steps ε v (translation_bound_of_steps ε v l).2 = translation_bound_of_steps ε v l := by
  induction l generalizing v with
  | nil => simp [translation_bound_of_steps]
  | cons i l ih =>
    by_cases wed_100 : v ∈ ε i
    · simp only [translation_bound_of_steps, wed_100, ↓reduceIte, ih]
    · simp only [translation_bound_of_steps, wed_100, ↓reduceIte, ih]

private theorem exists_compatible_valuation_family_2 (l : List (Fin d)) :
    ∃ l', CompatibleValuationFamily l' ∧ exists_eventual_affine_exponent l' = exists_eventual_affine_exponent l ∧ l'.length ≤ l.length ∧ ∀ i ∈ l', i ∈ l := by
  induction l with
  | nil => exact ⟨[], List.isChain_nil, rfl, le_rfl, fun _ h => h⟩
  | cons i l ih =>
    obtain ⟨l', hr, hw, hlen, hmem⟩ := ih
    rcases l' with _ | ⟨j, r⟩
    · refine ⟨[i], List.isChain_singleton i, ?_, by simp, by simp⟩
      rw [iterated_derivation_fin_cons, iterated_derivation_fin_cons, ← hw]
    · by_cases hij : i = j
      · subst hij
        refine ⟨r, hr.tail, ?_, ?_, ?_⟩
        · rw [iterated_derivation_fin_cons, ← hw, iterated_derivation_fin_cons, ← mul_assoc, gen_mul_self, one_mul]
        · simp only [List.length_cons] at hlen ⊢
          omega
        · intro x hx
          exact List.mem_cons_of_mem _ (hmem x (List.mem_cons_of_mem _ hx))
      · refine ⟨i :: j :: r, List.isChain_cons_cons.2 ⟨hij, hr⟩, ?_, ?_, ?_⟩
        · rw [iterated_derivation_fin_cons, hw, iterated_derivation_fin_cons]
        · simp only [List.length_cons] at hlen ⊢
          omega
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hmem x hx)

private theorem generator_product_mem {S : Finset (Fin d)} {l : List (Fin d)} (h : ∀ i ∈ l, i ∈ S) :
    exists_eventual_affine_exponent l ∈ fg_adjoin_and_is_transcendence_basis S := by
  induction l with
  | nil => simp [exists_eventual_affine_exponent, (fg_adjoin_and_is_transcendence_basis S).one_mem]
  | cons i l ih =>
    rw [iterated_derivation_fin_cons]
    exact mul_mem (Subgroup.subset_closure ⟨i, h i (by simp), rfl⟩)
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem exists_word_on_generators {S : Finset (Fin d)} {g : DirectionalValuationData d} (hg : g ∈ fg_adjoin_and_is_transcendence_basis S) :
    ∃ l : List (Fin d), (∀ i ∈ l, i ∈ S) ∧ exists_eventual_affine_exponent l = g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨[i], by simpa using hi, by simp [exists_eventual_affine_exponent]⟩
  | one => exact ⟨[], by simp, by simp [exists_eventual_affine_exponent]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨m, hm, rfl⟩ := hy
    exact ⟨l ++ m, fun i hi => (List.mem_append.1 hi).elim (hl i) (hm i), list_product_append l m⟩
  | inv x _ hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    exact ⟨l.reverse, fun i hi => hl i (List.mem_reverse.1 hi), word_reverse_eq_inv l⟩

private theorem extension_compatible_and_restrict_eq (hn : BoundedIntegralPolynomialData) (g : DirectionalValuationData d) : CompatibleValuationFamily (exists_extension_matrix_data g) ∧ exists_eventual_affine_exponent (exists_extension_matrix_data g) = g :=
  Classical.epsilon_spec (p := fun l => CompatibleValuationFamily l ∧ exists_eventual_affine_exponent l = g) (hn d g).exists

private theorem extension_matrix_retraction (hn : BoundedIntegralPolynomialData) {l : List (Fin d)} (hl : CompatibleValuationFamily l) : exists_extension_matrix_data (exists_eventual_affine_exponent l) = l :=
  (hn d (exists_eventual_affine_exponent l)).unique (extension_compatible_and_restrict_eq hn (exists_eventual_affine_exponent l)) ⟨hl, rfl⟩

private theorem branch_step_eq_edge_action (hn : BoundedIntegralPolynomialData) (ε : Fin d → Sym2 V) (v : V) (g : DirectionalValuationData d) :
    paired_branch_step ε v g = (edge_permutation_hom ε g).unop v := by
  have h := word_action_eq_walk_endpoint ε v (exists_extension_matrix_data g)
  rw [(extension_compatible_and_restrict_eq hn g).2] at h
  exact h.symm

private theorem branch_intertwiner_relation (hn : BoundedIntegralPolynomialData) (ε : Fin d → Sym2 V) (v : V) (w g : DirectionalValuationData d) :
    (modular_pair_action ε g).unop (v, w) = (paired_branch_step ε v g, w * exists_real_invertible_intertwiner ε v g) := by
  have h := word_action_eq_walk ε v w (exists_extension_matrix_data g)
  rw [(extension_compatible_and_restrict_eq hn g).2] at h
  exact h

theorem finite_family_criterion_3 : finite_bound_condition_1 := by
  intro hn
  unfold finite_norm_bound_2 box_parametrization_principle
  intro d V _ _ ε v
  have h_loc_15247 : ∀ l, paired_branch_step ε v (exists_eventual_affine_exponent l) = (translation_bound_of_steps ε v l).1 ∧ exists_real_invertible_intertwiner ε v (exists_eventual_affine_exponent l) = exists_eventual_affine_exponent (translation_bound_of_steps ε v l).2 := by
    intro l
    have h := (branch_intertwiner_relation hn ε v 1 (exists_eventual_affine_exponent l)).symm.trans (word_action_eq_walk ε v 1 l)
    simp only [Prod.mk.injEq, one_mul] at h
    exact h
  have bounded_field_representation_one := branch_intertwiner_relation hn ε v 1 1
  simp only [map_one, unop_one, Perm.one_apply, one_mul, Prod.mk.injEq] at bounded_field_representation_one
  have h_diff_20 : ∀ g, exists_real_invertible_intertwiner ε v (exists_real_invertible_intertwiner ε v g) = exists_real_invertible_intertwiner ε v g := by
    intro g
    show exists_real_invertible_intertwiner ε v (exists_eventual_affine_exponent (translation_bound_of_steps ε v (exists_extension_matrix_data g)).2) = exists_eventual_affine_exponent (translation_bound_of_steps ε v (exists_extension_matrix_data g)).2
    rw [(h_loc_15247 _).2, walk_reduced_word_eq]
  refine ⟨h_loc_15247, bounded_field_representation_one.1.symm, bounded_field_representation_one.2.symm, fun i => ?_, fun g => ⟨fun h => ?_, ?_, h_diff_20 g, ?_, ?_, fun S hg => ?_⟩⟩
  · have hi : exists_eventual_affine_exponent [i] = gen i := by simp [exists_eventual_affine_exponent]
    obtain ⟨h1, h2⟩ := h_loc_15247 [i]
    rw [hi] at h1 h2
    rw [h1, h2]
    by_cases wed_100 : v ∈ ε i
    · simp [translation_bound_of_steps, wed_100, exists_eventual_affine_exponent]
    · simp [translation_bound_of_steps, wed_100, exists_eventual_affine_exponent, transpose_eq_self_of_not_mem wed_100]
  · have h3 := branch_intertwiner_relation hn ε v 1 (g * h)
    rw [map_mul, unop_mul, Perm.mul_apply, branch_intertwiner_relation hn, branch_intertwiner_relation hn] at h3
    simp only [one_mul, Prod.mk.injEq] at h3
    exact ⟨h3.1.symm, h3.2.symm⟩
  · show paired_branch_step ε v (exists_eventual_affine_exponent (translation_bound_of_steps ε v (exists_extension_matrix_data g)).2) = (translation_bound_of_steps ε v (exists_extension_matrix_data g)).1
    rw [(h_loc_15247 _).1, walk_reduced_word_eq]
  · have hsub := remaining_edges_sublist ε v (exists_extension_matrix_data (exists_real_invertible_intertwiner ε v g))
    have hw : exists_eventual_affine_exponent (translation_bound_of_steps ε v (exists_extension_matrix_data (exists_real_invertible_intertwiner ε v g))).2 = exists_real_invertible_intertwiner ε v g := h_diff_20 g
    obtain ⟨l', hl', h_arg_11716, hlen, -⟩ := exists_compatible_valuation_family_2 (translation_bound_of_steps ε v (exists_extension_matrix_data (exists_real_invertible_intertwiner ε v g))).2
    have exists_bounded_lattice_generators_1 : exists_extension_matrix_data (exists_real_invertible_intertwiner ε v g) = l' := by rw [← hw, ← h_arg_11716, extension_matrix_retraction hn hl']
    exact hsub.eq_of_length_le ((congrArg List.length exists_bounded_lattice_generators_1).trans_le hlen)
  · rw [branch_step_eq_edge_action hn, map_pow, unop_pow, ← Fintype.card_perm, pow_card_eq_one, Perm.one_apply]
  · obtain ⟨l, h_mem_1551, rfl⟩ := exists_word_on_generators hg
    obtain ⟨l', hl', h_arg_11716, -, hmem⟩ := exists_compatible_valuation_family_2 l
    have exists_bounded_lattice_generators_1 : exists_extension_matrix_data (exists_eventual_affine_exponent l) = l' := by rw [← h_arg_11716, extension_matrix_retraction hn hl']
    have hS : ∀ i ∈ exists_extension_matrix_data (exists_eventual_affine_exponent l), i ∈ S := by
      rw [exists_bounded_lattice_generators_1]
      exact fun i hi => h_mem_1551 i (hmem i hi)
    exact ⟨generator_product_mem (l := (translation_bound_of_steps ε v (exists_extension_matrix_data (exists_eventual_affine_exponent l))).2) fun i hi => hS i ((remaining_edges_sublist ε v _).subset hi), hS⟩

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
