module
public import P.ExistsNonzeroIntegerSpecialization_M96274

@[expose] public section

namespace Corollaries_1.FinitePredicates

variable {P : Type} (Φ : P → P) (β : P)

def point_condition (y : P) : Prop := ∀ x x', Φ x = y → Φ x' = y → x = x'

def index_admissible_1 (i : ℕ) (p : P) : Prop :=
  Φ^[i] p = β ∧ (∀ s < i, Φ^[s] p ≠ β) ∧ ∀ k, Φ^[k] β ≠ p

variable {Φ β}

private theorem index_admissible_succ {i : ℕ} {x : P} (h : index_admissible_1 Φ β i (Φ x)) :
    index_admissible_1 Φ β (i + 1) x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rwa [Function.iterate_succ_apply], fun s hs => ?_, fun k hk => h3 (k + 1) ?_⟩
  · cases s with
    | zero =>
      intro hx
      exact h3 1 (by simp [← hx])
    | succ s =>
      rw [Function.iterate_succ_apply]
      exact h2 s (by omega)
  · rw [Function.iterate_succ_apply', hk]

private theorem index_admissible_1.rounded_index_bound_of_not_mem {i j : ℕ} {p : P} (hi : index_admissible_1 Φ β i p)
    (hj : index_admissible_1 Φ β j p) : i = j := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hj.2.1 i h hi.1
  · exact hi.2.1 j h hj.1

private theorem exists_admissible_index (hsurj : Function.Surjective Φ)
    (h_le_2863 : ∀ y₁ y₂ y₃, point_condition Φ y₁ → point_condition Φ y₂ → point_condition Φ y₃ → y₁ ≠ y₂ →
      y₁ ≠ y₃ → y₂ ≠ y₃ → False)
    (h_le_8549 : ∃ γ, Φ^[2] γ = β ∧ γ ≠ β) : ∃ i p, index_admissible_1 Φ β i p := by
  classical
  by_contra H
  push Not at H
  have hlo_120 : ∀ n z, Φ^[n] z = β → ∃ k, Φ^[k] β = z := by
    intro n z hz
    by_contra hk
    push Not at hk
    have hex : ∃ n, Φ^[n] z = β := ⟨n, hz⟩
    exact H (Nat.find hex) z ⟨Nat.find_spec hex, fun s hs => Nat.find_min hex hs, hk⟩
  obtain ⟨w, hw⟩ := hsurj β
  obtain ⟨k, hk⟩ := hlo_120 1 w (by simpa using hw)
  have hper : Function.IsPeriodicPt Φ (k + 1) β := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply', hk, hw]
  have hinj : ∀ a b, Φ^[a + 1] β = Φ^[b + 1] β → Φ^[a] β = Φ^[b] β := by
    intro a b h
    have e : ∀ c, Φ^[k] (Φ^[c + 1] β) = Φ^[c] β := by
      intro c
      rw [← Function.iterate_add_apply, show k + (c + 1) = c + (k + 1) by omega,
        Function.iterate_add_apply, hper.eq]
    rw [← e a, ← e b, h]
  have bounded_field_representation_one : ∀ a, point_condition Φ (Φ^[a] β) := by
    intro a
    have reachable_vertex_lift : ∀ y, Φ y = Φ^[a] β → ∃ c, Φ^[c] β = y := by
      intro y hy
      refine hlo_120 ((k + 1) * (a + 1) - a + 1) y ?_
      rw [Function.iterate_succ_apply, hy, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (show a ≤ (k + 1) * (a + 1) by nlinarith)]
      exact (hper.mul_const (a + 1)).eq
    intro x x' hx hx'
    obtain ⟨c, rfl⟩ := reachable_vertex_lift x hx
    obtain ⟨c', rfl⟩ := reachable_vertex_lift x' hx'
    apply hinj
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hx, hx']
  have h2 : Φ^[2] β = β := by
    by_contra h2
    have hei_103 : Φ^[0] β ≠ Φ^[1] β := fun h => h2 (by
      rw [show 2 = 1 + 1 from rfl, Function.iterate_succ_apply', ← h]; simpa using h.symm)
    refine h_le_2863 _ _ _ (bounded_field_representation_one 0) (bounded_field_representation_one 1) (bounded_field_representation_one 2) hei_103 (fun h => h2 h.symm) fun h => hei_103 ?_
    exact hinj 0 1 h
  obtain ⟨γ, hγ, eva_108⟩ := h_le_8549
  have h1 : Φ γ = Φ β := bounded_field_representation_one 0 _ _ (by simpa using hγ) (by simpa using h2)
  exact eva_108 (bounded_field_representation_one 1 _ _ h1 rfl)

private theorem eventually_admissible_points_nonexceptional
    (h_le_2863 : ∀ y₁ y₂ y₃, point_condition Φ y₁ → point_condition Φ y₂ → point_condition Φ y₃ → y₁ ≠ y₂ →
      y₁ ≠ y₃ → y₂ ≠ y₃ → False) :
    ∃ N, ∀ i ≥ N, ∀ p, index_admissible_1 Φ β i p → ¬ point_condition Φ p := by
  by_contra H
  push Not at H
  obtain ⟨i₁, -, p₁, hp₁, hu₁⟩ := H 0
  obtain ⟨i₂, hi₂, p₂, hp₂, hu₂⟩ := H (i₁ + 1)
  obtain ⟨i₃, hi₃, p₃, hp₃, hu₃⟩ := H (i₂ + 1)
  refine h_le_2863 p₁ p₂ p₃ hu₁ hu₂ hu₃ ?_ ?_ ?_ <;> rintro rfl
  · have := hp₁.rounded_index_bound_of_not_mem hp₂; omega
  · have := hp₁.rounded_index_bound_of_not_mem hp₃; omega
  · have := hp₂.rounded_index_bound_of_not_mem hp₃; omega

private theorem exists_admissible_successor_set_double_card {i : ℕ} (hi : ∀ p, index_admissible_1 Φ β i p → ¬ point_condition Φ p)
    (S : Finset P) (hS : ∀ p ∈ S, index_admissible_1 Φ β i p) :
    ∃ S' : Finset P, (∀ p ∈ S', index_admissible_1 Φ β (i + 1) p) ∧ 2 * S.card ≤ S'.card := by
  classical
  have : ∀ y ∈ S, ∃ a b, Φ a = y ∧ Φ b = y ∧ a ≠ b := by
    intro y hy
    have := hi y (hS y hy)
    simp only [point_condition, not_forall] at this
    obtain ⟨a, b, ha, hb, hab⟩ := this
    exact ⟨a, b, ha, hb, hab⟩
  choose! a b hab using this
  have is_unit_of_matrix_base_change : ∀ y ∈ S, ∀ x ∈ ({a y, b y} : Finset P), Φ x = y := by
    intro y hy x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [(hab y hy).1, (hab y hy).2.1]
  refine ⟨S.biUnion fun y => {a y, b y}, ?_, ?_⟩
  · intro p hp
    obtain ⟨y, hy, hp⟩ := Finset.mem_biUnion.1 hp
    exact index_admissible_succ (by rw [is_unit_of_matrix_base_change y hy p hp]; exact hS y hy)
  · rw [Finset.card_biUnion, Finset.sum_congr rfl fun y hy => Finset.card_pair (hab y hy).2.2,
      Finset.sum_const, smul_eq_mul, mul_comm]
    intro y hy y' hy' eva_108
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    exact eva_108 ((is_unit_of_matrix_base_change y hy x hx).symm.trans (is_unit_of_matrix_base_change y' hy' x hx'))

theorem exists_finite_set_of_preimages (hsurj : Function.Surjective Φ)
    (h_le_2863 : ∀ y₁ y₂ y₃, point_condition Φ y₁ → point_condition Φ y₂ → point_condition Φ y₃ → y₁ ≠ y₂ →
      y₁ ≠ y₃ → y₂ ≠ y₃ → False)
    (h_le_8549 : ∃ γ, Φ^[2] γ = β ∧ γ ≠ β) (D : ℕ) :
    ∃ i, ∃ S : Finset P, (∀ p ∈ S, index_admissible_1 Φ β i p) ∧ D ≤ S.card := by
  obtain ⟨i₀, z, hz⟩ := exists_admissible_index hsurj h_le_2863 h_le_8549
  obtain ⟨N, hN⟩ := eventually_admissible_points_nonexceptional (β := β) h_le_2863
  have eva_108 : ∀ j, ∃ p, index_admissible_1 Φ β (i₀ + j) p := by
    intro j
    induction j with
    | zero => exact ⟨z, hz⟩
    | succ j ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨x, rfl⟩ := hsurj p
      exact ⟨x, index_admissible_succ hp⟩
  obtain ⟨p, hp⟩ := eva_108 N
  have h_le_7551 : ∀ k, ∃ S : Finset P, (∀ q ∈ S, index_admissible_1 Φ β (i₀ + N + k) q) ∧
      2 ^ k ≤ S.card := by
    intro k
    induction k with
    | zero => exact ⟨{p}, by simpa using hp, by simp⟩
    | succ k ih =>
      obtain ⟨S, hS, hc⟩ := ih
      obtain ⟨S', hS', hc'⟩ := exists_admissible_successor_set_double_card (hN _ (by omega)) S hS
      exact ⟨S', hS', by rw [pow_succ]; omega⟩
  obtain ⟨S, hS, hc⟩ := h_le_7551 D
  exact ⟨_, S, hS, Nat.lt_two_pow_self.le.trans hc⟩

end Corollaries_1.FinitePredicates
