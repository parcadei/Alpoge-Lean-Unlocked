import P.FirstIterateEqJointValue_M11758

noncomputable section

namespace w_arith.SearchHeights_1

open MvPolynomial V.SchemeSetting_1 Encodable

namespace mv_polynomial_specialization_1

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem uniform_padic_predicate_reindex_1 {R : β → (ℕ → ℂ) → Prop} {f : α → β} {v : α × ℕ → ℕ} (hR : uniform_padic_predicate R)
    (hf : Computable f) (wed_100 : Computable v) : uniform_padic_predicate fun a x => R (f a) fun i => x (v (a, i)) := by
  obtain ⟨E, hE, h_loc_3017⟩ := hR
  refine ⟨fun a => (E (f a)).map (exists_polynomial_lift_with_support (polynomial_growth_transform fun i => v (a, i))),
    computable_map_polynomial_lift (ρ := fun p : α × ℕ => polynomial_growth_transform (fun i => v (p.1, i)) p.2) (computable_coordinate_reindex wed_100)
      (hE.comp hf), fun a x => ?_⟩
  dsimp only
  rw [h_loc_3017]
  refine exists_congr fun y => ?_
  show IsSaturated_1 _ _ ↔ IsSaturated_1 _ _
  rw [saturated_map_iff, coordinate_assignment_comp_reindex]

theorem uniform_padic_predicate_of_computable {P : α → Prop} (hP : ComputablePred P) : uniform_padic_predicate fun a (_ : ℕ → ℂ) => P a := by
  obtain ⟨inst, hP⟩ := hP
  refine ⟨fun a => bif decide (P a) then [] else [tendsto_of_flat_valuation_transfer], Computable.cond hP (Computable.const _)
    (Computable.const _), fun a x => ?_⟩
  by_cases h : P a
  · simp only [h, decide_true, Bool.cond_true, true_iff]
    exact ⟨0, saturated_nil _⟩
  · simp only [h, decide_false, Bool.cond_false, false_iff]
    rintro ⟨y, hy⟩
    have h1 := hy tendsto_of_flat_valuation_transfer (List.mem_singleton_self _)
    rw [val_100] at h1
    exact one_ne_zero h1

theorem sequence_relation_of_polynomial_equation {p : α → MvPolynomial ℕ ℤ} (hp : is_admissible_polynomial_family p) : sequence_relation_property fun a x => aeval x (p a) = 0 := by
  obtain ⟨c, hc, h_le_1258⟩ := hp
  have key : ∀ a (x y : ℕ → ℂ), (exists_polynomial_lift_with_support (fun j => 2 * j) (c a)).val (exists_iterate_close_to_constant x y) = aeval x (p a) := by
    intro a x y
    rw [lift_val_eq_comp, ← h_le_1258, aeval_constant_tuple]
    congr 1
    funext j
    exact interleave_even_1 x y j
  have hr : Computable fun a => exists_polynomial_lift_with_support (fun j => 2 * j) (c a) :=
    computable_polynomial_lift (ρ := fun p : α × ℕ => 2 * p.2) (by fun_prop) hc
  refine ⟨⟨fun a => [exists_polynomial_lift_with_support (fun j => 2 * j) (c a)], ind_102.val_166.bound_of_adjoint_spectral_condition (Computable.const []) hr, fun a x => ?_⟩,
    ⟨fun a => [pre 1 (exists_polynomial_lift_with_support (fun j => 2 * j) (c a)) ++ [(true, [])]],
      ind_102.val_166.bound_of_adjoint_spectral_condition (Computable.const []) (ind_102.val_166.boundary_relation_append (computable_pre_fixed hr) (Computable.const _)), fun a x => ?_⟩⟩
  · show _ ↔ ∃ y, IsSaturated_1 _ _
    simp only [saturated_singleton_iff_1, key, exists_const]
  · show _ ↔ ∃ y, IsSaturated_1 _ _
    simp only [saturated_singleton_iff_1, val_184, val_pre, key, search_value_neg_one, first_iterate_eq_joint_value]
    constructor
    · intro h
      exact ⟨fun _ => (aeval x (p a))⁻¹, by simp [h]⟩
    · rintro ⟨y, hy⟩ h
      rw [h, mul_zero, zero_add] at hy
      exact absurd hy (by norm_num)

theorem uniform_padic_predicate_map {R : α → (ℕ → ℂ) → Prop} (hR : uniform_padic_predicate R) :
    ∀ a x (σ : ℂ →+* ℂ), R a x → R a (σ ∘ x) := by
  obtain ⟨E, -, h_loc_3017⟩ := hR
  intro a x σ h
  obtain ⟨y, hy⟩ := (h_loc_3017 a x).1 h
  refine (h_loc_3017 a _).2 ⟨σ ∘ y, fun c hc => ?_⟩
  rw [interleave_comp_ring_hom, ← map_mem_valuation_subring_of_integral, hy c hc, map_zero]

theorem uniform_padic_predicate_exists {R : α → (ℕ → ℂ) → (ℕ → ℂ) → Prop}
    (hR : uniform_padic_predicate fun a z => R a (fun i => z (2 * i)) fun i => z (2 * i + 1)) :
    uniform_padic_predicate fun a x => ∃ y, R a x y := by
  obtain ⟨E, hE, h_loc_3017⟩ := hR
  refine ⟨fun a => (E a).map (exists_polynomial_lift_with_support polynomial_growth_function), computable_map_polynomial_lift (ρ := fun p : α × ℕ => polynomial_growth_function p.2) computable_polynomial_encoding hE,
    fun a x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨w, hw⟩ := (h_loc_3017 a (exists_iterate_close_to_constant x y)).1 (by simpa only [interleave_even_1, interleave_odd] using hy)
    refine ⟨exists_iterate_close_to_constant y w, ?_⟩
    show IsSaturated_1 _ _
    rw [saturated_map_iff, eval_comp_assoc]
    exact hw
  · rintro ⟨u, hu⟩
    refine ⟨fun i => u (2 * i), ?_⟩
    have hu' : IsSaturated_1 (E a) (exists_iterate_close_to_constant (exists_iterate_close_to_constant x fun i => u (2 * i)) fun i => u (2 * i + 1)) := by
      rw [← eval_comp_assoc, interleave_even_odd_1]
      exact (saturated_map_iff _ _ _).1 hu
    simpa only [interleave_even_1, interleave_odd] using (h_loc_3017 a _).2 ⟨_, hu'⟩

theorem uniform_padic_list_forall {R : α × β → (ℕ → ℂ) → Prop} {l : α → List β} (hR : uniform_padic_predicate R) (hl : Computable l) :
    uniform_padic_predicate fun a x => ∀ b ∈ l a, R (a, b) x := by
  classical
  obtain ⟨E, hE, h_loc_3017⟩ := hR
  refine ⟨fun a => (l a).flatMap fun b => (E (a, b)).map (exists_polynomial_lift_with_support (pair_odd_indices_fix_even (encode b))),
    ind_102.val_166.com_100 hl (h := fun a b => (E (a, b)).map (exists_polynomial_lift_with_support (pair_odd_indices_fix_even (encode b))))
      (computable_map_polynomial_lift (ρ := fun p : (α × β) × ℕ => pair_odd_indices_fix_even (encode p.1.2) p.2)
        (computable_pair_index (k := fun p : α × β => encode p.2) (Computable.encode.comp Computable.snd)) hE),
    fun a x => ?_⟩
  simp only [h_loc_3017]
  show (∀ b ∈ l a, ∃ y, IsSaturated_1 (E (a, b)) (exists_iterate_close_to_constant x y)) ↔ ∃ y, IsSaturated_1 _ (exists_iterate_close_to_constant x y)
  simp only [saturated_flat_map_iff, saturated_map_iff, coordinate_assignment_comp_pair]
  constructor
  · intro h
    choose! Y hY using h
    refine ⟨fun n => (decode (α := β) n.unpair.1).elim 0 fun b => Y b n.unpair.2, fun b hb => ?_⟩
    simpa [Nat.unpair_pair, encodek] using hY b hb
  · rintro ⟨y, hy⟩ b hb
    exact ⟨_, hy b hb⟩

theorem computable_index_map : Computable polynomial_degree_bound_8 :=
  (by fun_prop : Computable fun e : ℕ => 2 * (1 + Nat.pair e 0) + 1)

theorem computable_pre {γ : Type} [Primcodable γ] {t : γ → ℕ} {c : γ → Sea_100} (ht : Computable t)
    (hc : Computable c) : Computable fun a => pre (t a) (c a) := by
  unfold pre
  exact ind_102.val_166.map hc (h := fun a m => (m.1, t a :: m.2))
    ((Computable.fst.comp Computable.snd).pair
      (ind_102.val_166.bound_of_adjoint_spectral_condition (Computable.snd.comp Computable.snd) (ht.comp Computable.fst)))

theorem computable_encoded_parameter {E : α × β → List Sea_100} (hE : Computable E) :
    Computable fun p : α × β => extend_search_list (E p) (encode p.2) := by
  have h1 : Computable fun q : (α × β) × Sea_100 => exists_polynomial_lift_with_support (fun j => exponent_transform (encode q.1.2) j) q.2 :=
    computable_polynomial_lift (ρ := fun q : ((α × β) × Sea_100) × ℕ => exponent_transform (encode q.1.1.2) q.2)
      (computable_shifted_pair_index (k := fun q : (α × β) × Sea_100 => encode q.1.2)
        (Computable.encode.comp (Computable.snd.comp Computable.fst))) Computable.snd
  have h2 : Computable fun q : (α × β) × Sea_100 =>
      pre (polynomial_degree_bound_8 (encode q.1.2)) (exists_polynomial_lift_with_support (exponent_transform (encode q.1.2)) q.2) :=
    computable_pre (computable_index_map.comp (Computable.encode.comp (Computable.snd.comp Computable.fst))) h1
  unfold extend_search_list
  exact ind_102.val_166.map hE (h := fun p c => pre (polynomial_degree_bound_8 (encode p.2)) (exists_polynomial_lift_with_support (exponent_transform (encode p.2)) c)) h2

theorem computable_encoded_list {l : α → List β} (hl : Computable l) :
    Computable fun a => search_of_indices ((l a).map encode) := by
  unfold search_of_indices
  exact ind_102.val_166.boundary_relation_append (ind_102.val_166.map (ind_102.val_166.map hl (h := fun _ b => encode b) (Computable.encode.comp Computable.snd))
      (h := fun _ e => (false, [1, polynomial_degree_bound_8 e]))
      ((Computable.const false).pair (ind_102.val_166.bound_of_adjoint_spectral_condition (ind_102.val_166.bound_of_adjoint_spectral_condition (Computable.const [])
        (computable_index_map.comp Computable.snd)) (Computable.const 1)))) (Computable.const _)

theorem uniform_padic_list_exists {R : α × β → (ℕ → ℂ) → Prop} {l : α → List β} (hR : uniform_padic_predicate R) (hl : Computable l) :
    uniform_padic_predicate fun a x => ∃ b ∈ l a, R (a, b) x := by
  classical
  obtain ⟨E, hE, h_loc_3017⟩ := hR
  refine ⟨fun a => search_of_indices ((l a).map encode) :: (l a).flatMap fun b => extend_search_list (E (a, b)) (encode b),
    ind_102.val_166.bound_of_adjoint_spectral_condition (ind_102.val_166.com_100 hl (h := fun a b => extend_search_list (E (a, b)) (encode b)) (computable_encoded_parameter hE))
      (computable_encoded_list hl), fun a x => ?_⟩
  simp only [h_loc_3017]
  show (∃ b ∈ l a, ∃ y, IsSaturated_1 (E (a, b)) (exists_iterate_close_to_constant x y)) ↔ ∃ y, IsSaturated_1 _ (exists_iterate_close_to_constant x y)
  simp only [saturated_cons_iff, selector_sum_equation_value, saturated_flat_map_iff, saturated_iff_weighted_equations, first_iterate_eq_joint_value, coordinate_assignment_at_selector, coordinate_assignment_comp_shifted_pair]
  simp only [List.map_map, Function.comp_def]
  constructor
  · rintro ⟨b, hb, frame_residual, hy0⟩
    let Y : ℕ → ℂ := fun i => if i = 0 then (((l a).filter fun b' => decide (b' = b)).length : ℂ)⁻¹ else
      if (i - 1).unpair.1 = encode b then (if (i - 1).unpair.2 = 0 then 1 else frame_residual ((i - 1).unpair.2 - 1)) else 0
    have hY : ∀ e j, Y (1 + Nat.pair e j) = if e = encode b then (if j = 0 then 1 else frame_residual (j - 1)) else 0 := by
      intro e j
      simp [Y, Nat.unpair_pair]
    have hlen : (((l a).filter fun b' => decide (b' = b)).length : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (List.length_pos_of_mem (List.mem_filter.2 ⟨hb, by simp⟩)).ne'
    refine ⟨Y, ?_, fun b' hb' c hc => ?_⟩
    · simp only [hY, encode_inj, ↓reduceIte]
      rw [sum_indicator_eq_filter_length]
      simp [Y, hlen]
    · by_cases h : b' = b
      · subst h
        have hy : (fun j => Y (1 + Nat.pair (encode b') (j + 1))) = frame_residual := by
          funext j
          simp [hY]
        rw [hy, hy0 c hc, mul_zero]
      · simp [hY, h]
  · rintro ⟨y, h1, h2⟩
    have hS : ((l a).map fun b => y (1 + Nat.pair (encode b) 0)).sum ≠ 0 := by
      intro h
      rw [h, mul_zero, zero_sub] at h1
      exact neg_ne_zero.2 one_ne_zero h1
    obtain ⟨b, hb, eva_108⟩ : ∃ b ∈ l a, y (1 + Nat.pair (encode b) 0) ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_and, ne_eq, not_not] at hc
      exact hS (List.sum_eq_zero (by simpa using hc))
    exact ⟨b, hb, fun j => y (1 + Nat.pair (encode b) (j + 1)), fun c hc => (mul_eq_zero.1 (h2 b hb c hc)).resolve_left eva_108⟩

theorem uniform_padic_bool_cases {R S : α → (ℕ → ℂ) → Prop} (hR : uniform_padic_predicate R) (hS : uniform_padic_predicate S) :
    uniform_padic_predicate fun (p : α × Bool) x => bif p.2 then R p.1 x else S p.1 x := by
  obtain ⟨E, hE, h_loc_3017⟩ := hR
  obtain ⟨F, hF, h_mem_2241⟩ := hS
  refine ⟨fun p => bif p.2 then E p.1 else F p.1,
    Computable.cond Computable.snd (hE.comp Computable.fst) (hF.comp Computable.fst), fun p x => ?_⟩
  obtain ⟨a, _ | _⟩ := p <;> simp [h_loc_3017, h_mem_2241]

theorem sequence_relation_and {R S : α → (ℕ → ℂ) → Prop} (hR : uniform_padic_predicate R) (hS : uniform_padic_predicate S) :
    uniform_padic_predicate fun a x => R a x ∧ S a x :=
  computable_relation_congr (uniform_padic_list_forall (l := fun _ => [true, false]) (uniform_padic_bool_cases hR hS) (Computable.const _)) fun a x => by simp [and_comm]

theorem sequence_relation_or {R S : α → (ℕ → ℂ) → Prop} (hR : uniform_padic_predicate R) (hS : uniform_padic_predicate S) :
    uniform_padic_predicate fun a x => R a x ∨ S a x :=
  computable_relation_congr (uniform_padic_list_exists (l := fun _ => [true, false]) (uniform_padic_bool_cases hR hS) (Computable.const _)) fun a x => by simp [or_comm]

end mv_polynomial_specialization_1

theorem mv_polynomial_specialization_holds : mv_polynomial_specialization_1 := fun _ _ =>
  { comp := fun hR hf wed_100 => mv_polynomial_specialization_1.uniform_padic_predicate_reindex_1 hR hf wed_100
    pure := fun hP => mv_polynomial_specialization_1.uniform_padic_predicate_of_computable hP
    zero := fun hp => mv_polynomial_specialization_1.sequence_relation_of_polynomial_equation hp
    and := fun hR hS => mv_polynomial_specialization_1.sequence_relation_and hR hS
    or := fun hR hS => mv_polynomial_specialization_1.sequence_relation_or hR hS
    all := fun hR hl => mv_polynomial_specialization_1.uniform_padic_list_forall hR hl
    any := fun hR hl => mv_polynomial_specialization_1.uniform_padic_list_exists hR hl
    ex := fun hR => mv_polynomial_specialization_1.uniform_padic_predicate_exists hR
    map := fun hR => mv_polynomial_specialization_1.uniform_padic_predicate_map hR }

end w_arith.SearchHeights_1
