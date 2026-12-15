module

public import P.BlockMatrixModel_M85937

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteConfigurations_2
variable {ρ κ Ω Ω' : Type} {E : Finset ℝ}

def level_seven_fiber_relations (E : Finset ℝ) : Finset (real_matrix_index E) := {.inl false, .inl true}

def exists_valuation_adapted_coordinates (E : Finset ℝ) : Finset (real_matrix_index E) := univ.erase (.inl true)

theorem inl_false_mem_level_seven_relations : .inl false ∈ level_seven_fiber_relations E := by simp [level_seven_fiber_relations]

theorem left_false_membership : .inl false ∈ exists_valuation_adapted_coordinates E := by simp [exists_valuation_adapted_coordinates]

theorem fiber_relation_iff_none {q : Option (κ × E)} : optional_matrix_index q ∈ level_seven_fiber_relations E ↔ q = none := by
  cases q <;> simp [level_seven_fiber_relations, optional_matrix_index]

theorem coordinate_mem_iff_some {q : Option (κ × E)} : optional_matrix_index q ∈ exists_valuation_adapted_coordinates E ↔ q ≠ none := by
  cases q <;> simp [exists_valuation_adapted_coordinates, optional_matrix_index]

namespace BlockMatrixModel
variable (C : BlockMatrixModel ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω']
  {R : indexed_event_family κ E Ω} {R' : indexed_event_family κ E Ω'} {m : ℕ} (τ : Fin m → Ω → Ω')
  (hτ : ∀ c q a b, R' q (τ c a) (τ c b) ↔ R q a b) (ht : ∀ a b, R none a b → a = b)
  (ht' : ∀ a b, R' none a b → a = b)

include hτ ht' in
open Classical in
theorem relation_row_log_lower_bound {lo : ℕ} (h0 : 0 < lo) (hlo : ∀ x, lo ≤ #{c | ∃ ω, τ c ω = x}) (β : κ → ℝ) :
    (C.relation_witness_row R' fun i => β i + C.φ.g (level_seven_fiber_relations E) * Real.log lo) ≤
      C.relation_witness_row R fun i => β i + C.φ.g univ * Real.log m := by
  obtain ⟨c₀, -⟩ := card_pos.1 (h0.trans_le (hlo (Classical.arbitrary Ω')))
  have : Nonempty (Fin m) := ⟨c₀⟩
  have : Nonempty (Fin lo) := ⟨⟨0, h0⟩⟩
  have num x : Fin lo ↪ {c // ∃ ω, τ c ω = x} :=
    (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using hlo x)).some
  choose f hf using fun x k => (num x k).2
  let e (a : Ω' × Fin lo) : Ω × Fin m := (f a.1 a.2, num a.1 a.2)
  have key q a b (h : product_event_family R univ (Fin m) q (e a) (e b)) : product_event_family R' (level_seven_fiber_relations E) (Fin lo) q a b := by
    obtain ⟨x, k⟩ := a
    obtain ⟨y, l⟩ := b
    obtain ⟨hR, hc'⟩ := product_relation_iff_1.1 h
    have hc : ((num x k : _) : Fin m) = num y l := hc' (mem_univ _)
    have h1 := (hτ (num x k) q (f x k) (f y l)).2 hR
    rw [hf, hc, hf] at h1
    refine ⟨h1, fun hq => ?_⟩
    obtain rfl := fiber_relation_iff_none.1 hq
    obtain rfl := ht' _ _ h1
    exact (num x).injective (Subtype.ext hc)
  have inj : Function.Injective e := fun a b h => by
    obtain ⟨h1, h2⟩ := key none a b (by rw [h])
    exact Prod.ext (ht' _ _ h1) (h2 (fiber_relation_iff_none.2 rfl))
  have h := C.relation_witness_row_le e inj key β
  rwa [C.witness_bound_add_log_card _ inl_false_mem_level_seven_relations, C.witness_bound_add_log_card _ (mem_univ _), Fintype.card_fin, Fintype.card_fin] at h

include hτ ht ht' in
open Classical in
theorem relation_row_log_estimate [Nonempty (Fin m)] {hi : ℕ} (hhi : ∀ x, #{c | ∃ ω, τ c ω = x} ≤ hi) (β : κ → ℝ) :
    (C.relation_witness_row R fun i => β i + C.φ.g (level_seven_fiber_relations E) * Real.log m) ≤
      C.relation_witness_row R' fun i => β i + C.φ.g (exists_valuation_adapted_coordinates E) * Real.log m + C.φ.g (level_seven_fiber_relations E) * Real.log hi := by
  obtain ⟨c₀⟩ := ‹Nonempty (Fin m)›
  obtain ⟨h_loc_16306⟩ := ‹Nonempty Ω›
  have : Nonempty (Fin hi) :=
    ⟨⟨0, (card_pos.2 ⟨c₀, mem_filter.2 ⟨mem_univ _, h_loc_16306, rfl⟩⟩).trans_le (hhi _)⟩⟩
  have num x : {c // ∃ ω, τ c ω = x} ↪ Fin hi :=
    (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using hhi x)).some
  have hnum x y (s : {c // ∃ ω, τ c ω = x}) (t : {c // ∃ ω, τ c ω = y}) (hxy : x = y)
      (h : num x s = num y t) : s.1 = t.1 := by
    subst hxy
    rw [(num x).injective h]
  let e (a : Ω × Fin m) : (Ω' × Fin hi) × Fin m := ((τ a.2 a.1, num _ ⟨a.2, a.1, rfl⟩), a.2)
  have key q a b (h : product_event_family (product_event_family R' (level_seven_fiber_relations E) (Fin hi)) (exists_valuation_adapted_coordinates E) (Fin m) q (e a) (e b)) :
      product_event_family R (level_seven_fiber_relations E) (Fin m) q a b := by
    obtain ⟨ω, c⟩ := a
    obtain ⟨ω', c'⟩ := b
    obtain ⟨h12, h3⟩ := product_relation_iff_1.1 h
    obtain ⟨h1, h2⟩ := product_relation_iff_1.1 h12
    obtain rfl : c = c' := by
      by_cases hq : q = none
      · subst hq
        exact hnum _ _ ⟨c, ω, rfl⟩ ⟨c', ω', rfl⟩ (ht' _ _ h1) (h2 (fiber_relation_iff_none.2 rfl))
      · exact h3 (coordinate_mem_iff_some.2 hq)
    exact ⟨(hτ c q ω ω').1 h1, fun _ => rfl⟩
  have inj : Function.Injective e := fun a b h => by
    obtain ⟨h1, h2⟩ := key none a b (by rw [h])
    exact Prod.ext (ht _ _ h1) (h2 (fiber_relation_iff_none.2 rfl))
  have h := C.relation_witness_row_le e inj key β
  rwa [C.witness_bound_add_log_card _ inl_false_mem_level_seven_relations, C.witness_bound_add_log_card _ left_false_membership, C.witness_bound_add_log_card _ inl_false_mem_level_seven_relations, Fintype.card_fin,
    Fintype.card_fin] at h

end BlockMatrixModel
end Ari_102.FiniteConfigurations.FiniteConfigurations_2
