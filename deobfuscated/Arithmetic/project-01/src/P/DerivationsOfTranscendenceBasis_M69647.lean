module
public import P.DerivationRankConditions_M67838
public import P.PolynomialSizeBoundsMono_M20204

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open w_arith.V.weighted_order_bound
open Fintype (card)

namespace is_prime_absolute_value

section Bracket
variable {K : Type} [Field K] [CharZero K]

theorem eval_sum_base_change_derivations {ι : Type} (s : Finset ι) (f : ι → Derivation ℚ K K) (x : K) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

theorem lie_smul_left (f : K) (a b : Derivation ℚ K K) : ⁅f • a, b⁆ = f • ⁅a, b⁆ - b f • a := by
  ext x
  simp [Derivation.commutator_apply]
  ring

theorem lie_smul_right (f : K) (a b : Derivation ℚ K K) : ⁅a, f • b⁆ = f • ⁅a, b⁆ + a f • b := by
  ext x
  simp [Derivation.commutator_apply]

theorem derivation_condition_span {ι : Type} (g : ι → Derivation ℚ K K)
    (h : ∀ a b, ⁅g a, g b⁆ ∈ Submodule.span K (Set.range g)) :
    derivation_subspace_condition (Submodule.span K (Set.range g)) := by
  set W := Submodule.span K (Set.range g)
  have gen : ∀ a, ∀ y ∈ W, ⁅g a, y⁆ ∈ W := by
    intro a y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨b, rfl⟩ := hy; exact h a b
    | zero => simp
    | add y z _ _ hy hz => rw [lie_add]; exact W.add_mem hy hz
    | smul c y hy ih => rw [lie_smul_right]; exact W.add_mem (W.smul_mem _ ih) (W.smul_mem _ hy)
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact gen a y hy
  | zero => simp
  | add x z _ _ hx hz => rw [add_lie]; exact W.add_mem hx hz
  | smul c x hx ih => rw [lie_smul_left]; exact W.sub_mem (W.smul_mem _ ih) (W.smul_mem _ hx)

end Bracket

theorem exists_sparse_representatives_mod_submodule {s s' : ℕ} (e : Fin s ↪ Fin s') : ∃ c : Fin (s' - s) → Fin s', Function.Injective c ∧
    (∀ m, c m ∉ Set.range e) ∧ ∀ l ∉ Set.range e, ∃ m, c m = l := by
  classical
  let S : Finset (Fin s') := (Finset.univ.map e)ᶜ
  have hS : S.card = s' - s := by simp [S, Finset.card_compl]
  let σ := S.equivFinOfCardEq hS
  refine ⟨fun m => (σ.symm m).1, fun m m' hm => σ.symm.injective (Subtype.ext hm), fun m => ?_, fun l hl => ?_⟩
  · have := (σ.symm m).2
    simp only [S, Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and, not_exists] at this
    rintro ⟨k, hk⟩
    exact this k hk
  · refine ⟨σ ⟨l, ?_⟩, by simp⟩
    simp only [S, Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    exact fun k hk => hl ⟨k, hk⟩

variable (partial_derivative_relations : absolute_value_integral_condition)
include partial_derivative_relations

theorem germ_derivation_ext_1 (𝒢 : Germ ℚ) {d d' : Derivation ℚ 𝒢.K 𝒢.K} (h : ∀ i, d (𝒢.T i) = d' (𝒢.T i)) : d = d' := by
  rw [(partial_derivative_relations ℚ 𝒢 0 0 0).2.2.1 d, (partial_derivative_relations ℚ 𝒢 0 0 0).2.2.1 d']
  simp only [h]

theorem germ_derivations_span (𝒢 : Germ ℚ) : ⊤ ≤ Submodule.span 𝒢.K (Set.range 𝒢.D) := fun d _ => by
  rw [(partial_derivative_relations ℚ 𝒢 0 0 0).2.2.1 d]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

def derivations_of_transcendence_basis (𝒢 : Germ ℚ) : Module.Basis (Fin 𝒢.s) 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) :=
  Module.Basis.mk ((partial_derivative_relations ℚ 𝒢 0 2 0).2.1 le_rfl).1.1 (germ_derivations_span partial_derivative_relations 𝒢)

theorem finrank_germ_derivations (𝒢 : Germ ℚ) : Module.finrank 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) = 𝒢.s := by
  rw [Module.finrank_eq_card_basis (derivations_of_transcendence_basis partial_derivative_relations 𝒢), Fintype.card_fin]

omit partial_derivative_relations in
def lift {𝒢 𝒢' : Germ ℚ} (ε : 𝒢.GermEmbedding 𝒢') (d : Derivation ℚ 𝒢.K 𝒢.K) : Derivation ℚ 𝒢'.K 𝒢'.K :=
  ∑ k, ε.j (d (𝒢.T k)) • 𝒢'.D (ε.e k)

variable {𝒢 𝒢' : Germ ℚ} (ε : 𝒢.GermEmbedding 𝒢')

omit partial_derivative_relations in
theorem map_linear_polynomial (d : Derivation ℚ 𝒢.K 𝒢.K) (k : Fin 𝒢.s) : lift ε d (𝒢'.T (ε.e k)) = ε.j (d (𝒢.T k)) := by
  simp [lift, 𝒢'.dual, ε.e.injective.eq_iff]

omit partial_derivative_relations in
theorem lift_apply_of_not_mem_range (d : Derivation ℚ 𝒢.K 𝒢.K) {l : Fin 𝒢'.s} (hl : l ∉ Set.range ε.e) :
    lift ε d (𝒢'.T l) = 0 := by
  rw [lift, eval_sum_base_change_derivations]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp [𝒢'.dual, show ε.e k ≠ l from fun h => hl ⟨k, h⟩]

omit partial_derivative_relations in
theorem equivariant_domain_map_lift (el : integral_absolute_value_condition_4) {X L : ℕ} (hX : 1 ≤ X) {d : Derivation ℚ 𝒢.K 𝒢.K}
    (h : ∀ k, 𝒢.EquivariantDomainMap X L (d (𝒢.T k))) (l : Fin 𝒢'.s) : 𝒢'.EquivariantDomainMap X L (lift ε d (𝒢'.T l)) := by
  by_cases hl : l ∈ Set.range ε.e
  · obtain ⟨k, rfl⟩ := hl
    rw [map_linear_polynomial]
    exact el.1 ℚ ℚ 𝒢 𝒢' ε X L _ (h k)
  · rw [lift_apply_of_not_mem_range ε d hl]
    exact PolynomialSubstitution_25.equivariant_map_of_integral_condition hX

theorem lift_derivation_apply (d : Derivation ℚ 𝒢.K 𝒢.K) (x : 𝒢.K) : lift ε d (ε.j x) = ε.j (d x) := by
  conv_rhs => rw [(partial_derivative_relations ℚ 𝒢 0 0 0).2.2.1 d]
  simp [lift, (ε.deriv x).1, map_sum]

theorem lift_unique_2 (d : Derivation ℚ 𝒢.K 𝒢.K) (d' : Derivation ℚ 𝒢'.K 𝒢'.K)
    (h₁ : ∀ k, d' (𝒢'.T (ε.e k)) = ε.j (d (𝒢.T k))) (h₂ : ∀ l ∉ Set.range ε.e, d' (𝒢'.T l) = 0) : d' = lift ε d := by
  refine germ_derivation_ext_1 partial_derivative_relations 𝒢' fun l => ?_
  by_cases hl : l ∈ Set.range ε.e
  · obtain ⟨k, rfl⟩ := hl
    rw [h₁, map_linear_polynomial]
  · rw [h₂ l hl, lift_apply_of_not_mem_range ε d hl]

theorem lift_sum_smul {α : Type} [Fintype α] (p : α → 𝒢.K) (w : α → Derivation ℚ 𝒢.K 𝒢.K) :
    lift ε (∑ a, p a • w a) = ∑ a, ε.j (p a) • lift ε (w a) := by
  refine (lift_unique_2 partial_derivative_relations ε _ _ (fun k => ?_) fun l hl => ?_).symm
  · simp [map_linear_polynomial, map_sum]
  · simp [lift_apply_of_not_mem_range ε _ hl]

theorem lie_lift_lift (d₁ d₂ : Derivation ℚ 𝒢.K 𝒢.K) : ⁅lift ε d₁, lift ε d₂⁆ = lift ε ⁅d₁, d₂⁆ := by
  refine lift_unique_2 partial_derivative_relations ε _ _ (fun k => ?_) fun l hl => ?_
  · rw [Derivation.commutator_apply, Derivation.commutator_apply, map_linear_polynomial, map_linear_polynomial, lift_derivation_apply partial_derivative_relations,
      lift_derivation_apply partial_derivative_relations, map_sub]
  · rw [Derivation.commutator_apply, lift_apply_of_not_mem_range ε _ hl, lift_apply_of_not_mem_range ε _ hl, map_zero, map_zero,
      sub_zero]

omit partial_derivative_relations in
theorem derivation_coordinate_derivative_eq_zero (d : Derivation ℚ 𝒢'.K 𝒢'.K) (k l : Fin 𝒢'.s) : d (𝒢'.D k (𝒢'.T l)) = 0 := by
  rw [𝒢'.dual]
  split_ifs
  · exact d.map_one_eq_zero
  · exact map_zero d

theorem lie_lift_eq_zero (d : Derivation ℚ 𝒢.K 𝒢.K) {m : Fin 𝒢'.s} (hm : m ∉ Set.range ε.e) :
    ⁅lift ε d, 𝒢'.D m⁆ = 0 := by
  refine germ_derivation_ext_1 partial_derivative_relations 𝒢' fun l => ?_
  rw [Derivation.commutator_apply, derivation_coordinate_derivative_eq_zero, Derivation.zero_apply]
  by_cases hl : l ∈ Set.range ε.e
  · obtain ⟨k, rfl⟩ := hl
    rw [map_linear_polynomial, (ε.deriv _).2 m hm, sub_zero]
  · rw [lift_apply_of_not_mem_range ε d hl, map_zero, sub_zero]

theorem lie_coordinate_eq_zero (k m : Fin 𝒢'.s) : ⁅𝒢'.D k, 𝒢'.D m⁆ = 0 :=
  germ_derivation_ext_1 partial_derivative_relations 𝒢' fun l => by
    rw [Derivation.commutator_apply, derivation_coordinate_derivative_eq_zero, derivation_coordinate_derivative_eq_zero, sub_zero, Derivation.zero_apply]

theorem coordinate_eq_lift (i : Fin 𝒢.s) : 𝒢'.D (ε.e i) = lift ε (𝒢.D i) := by
  refine lift_unique_2 partial_derivative_relations ε _ _ (fun k => ?_) fun l hl => ?_
  · rw [𝒢'.dual, 𝒢.dual]
    by_cases h : i = k
    · subst h
      simp
    · simp [h, ε.e.injective.ne h]
  · simp [𝒢'.dual, show ε.e i ≠ l from fun h => hl ⟨i, h⟩]

end is_prime_absolute_value

open is_prime_absolute_value in
theorem finite_submodule_property_2 : is_prime_absolute_value := by
  intro partial_derivative_relations el 𝒢 𝒢' ε X L κ β _ _ v u hX hb
  obtain ⟨c, matrix_point_compatibility_descend, h_arg_12262, h_arg_11080⟩ := exists_sparse_representatives_mod_submodule ε.e
  have hle : 𝒢.s ≤ 𝒢'.s := by simpa using Fintype.card_le_of_embedding ε.e
  let v' : κ ⊕ Fin (𝒢'.s - 𝒢.s) → Derivation ℚ 𝒢'.K 𝒢'.K := Sum.elim (fun i => lift ε (v i)) fun m => 𝒢'.D (c m)
  let u' : β → Derivation ℚ 𝒢'.K 𝒢'.K := fun b => lift ε (u b)
  refine ⟨𝒢'.s - 𝒢.s, v', u', ⟨⟨?_, ?_⟩, ?_⟩, fun x => ⟨fun i => lift_derivation_apply partial_derivative_relations ε _ x,
    fun m => (ε.deriv x).2 _ (h_arg_12262 m), fun i => lift_derivation_apply partial_derivative_relations ε _ x⟩, fun hinv => ?_⟩
  · have : FiniteDimensional 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) := Module.Finite.of_basis (derivations_of_transcendence_basis partial_derivative_relations 𝒢)
    have htop : Submodule.span 𝒢.K (Set.range (Sum.elim v u)) = ⊤ :=
      hb.1.1.span_eq_top_of_card_eq_finrank' (by rw [finrank_germ_derivations partial_derivative_relations, Fintype.card_sum, hb.2])
    refine linearIndependent_of_top_le_span_of_card_eq_finrank
      ((germ_derivations_span partial_derivative_relations 𝒢').trans (Submodule.span_le.2 ?_)) ?_
    · rintro _ ⟨l, rfl⟩
      by_cases hl : l ∈ Set.range ε.e
      · obtain ⟨i, rfl⟩ := hl
        have hi : 𝒢.D i ∈ Submodule.span 𝒢.K (Set.range (Sum.elim v u)) := htop ▸ Submodule.mem_top
        obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hi
        rw [coordinate_eq_lift partial_derivative_relations ε, ← hp, lift_sum_smul partial_derivative_relations ε]
        refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        rcases a with i' | b'
        · exact ⟨.inl (.inl i'), rfl⟩
        · exact ⟨.inr b', rfl⟩
      · obtain ⟨m, rfl⟩ := h_arg_11080 l hl
        exact Submodule.subset_span ⟨.inl (.inr m), rfl⟩
    · rw [finrank_germ_derivations partial_derivative_relations]
      simp only [Fintype.card_sum, Fintype.card_fin]
      have := hb.2
      omega
  · rintro ((i | m) | b) l
    · exact equivariant_domain_map_lift ε el (by omega) (fun k => hb.1.2 (.inl i) k) l
    · exact ((partial_derivative_relations ℚ 𝒢' 0 X L).2.1 hX).1.2 (c m) l
    · exact equivariant_domain_map_lift ε el (by omega) (fun k => hb.1.2 (.inr b) k) l
  · simp only [Fintype.card_sum, Fintype.card_fin]
    have := hb.2
    omega
  · refine derivation_condition_span v' fun a b => ?_
    rcases a with i | m <;> rcases b with i' | m'
    · obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
        (hinv _ (Submodule.subset_span ⟨i, rfl⟩) _ (Submodule.subset_span ⟨i', rfl⟩))
      change ⁅lift ε (v i), lift ε (v i')⁆ ∈ _
      rw [lie_lift_lift partial_derivative_relations ε, ← hp, lift_sum_smul partial_derivative_relations ε]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl a, rfl⟩)
    · change ⁅lift ε (v i), 𝒢'.D (c m')⁆ ∈ _
      rw [lie_lift_eq_zero partial_derivative_relations ε _ (h_arg_12262 m')]
      exact zero_mem _
    · change ⁅𝒢'.D (c m), lift ε (v i')⁆ ∈ _
      rw [← lie_skew, lie_lift_eq_zero partial_derivative_relations ε _ (h_arg_12262 m), neg_zero]
      exact zero_mem _
    · change ⁅𝒢'.D (c m), 𝒢'.D (c m')⁆ ∈ _
      rw [lie_coordinate_eq_zero partial_derivative_relations]
      exact zero_mem _

end w_arith.V.number_field_polynomial_2
