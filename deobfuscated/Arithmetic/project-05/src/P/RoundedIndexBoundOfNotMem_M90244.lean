module
public import P.BoundedProjectiveMap_M62262

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open FinitePredicates

variable {P : Type} {Φ : P → P} {β : P}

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

private theorem rounded_index_bound_of_not_mem {i j : ℕ} {p : P} (hi : index_admissible_1 Φ β i p)
    (hj : index_admissible_1 Φ β j p) : i = j := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hj.2.1 i h hi.1
  · exact hi.2.1 j h hj.1

private theorem exists_admissible_index_of_iterate {x : P} {n : ℕ} (hn : Φ^[n] x = β)
    (hx : ∀ k, Φ^[k] β ≠ x) : ∃ i ≤ n, index_admissible_1 Φ β i x := by
  classical
  have hex : ∃ n, Φ^[n] x = β := ⟨n, hn⟩
  exact ⟨Nat.find hex, Nat.find_min' hex hn, Nat.find_spec hex, fun s hs => Nat.find_min hex hs,
    hx⟩

private theorem exists_preimage_outside_orbit {k a : ℕ} (hper : Φ^[k + 1] β = β)
    (h : ¬ point_condition Φ (Φ^[a] β)) : ∃ x, Φ x = Φ^[a] β ∧ ∀ c, Φ^[c] β ≠ x := by
  have back : ∀ c, Φ^[k] (Φ^[c + 1] β) = Φ^[c] β := by
    intro c
    rw [← Function.iterate_add_apply, show k + (c + 1) = c + (k + 1) by omega,
      Function.iterate_add_apply, hper]
  simp only [point_condition, not_forall] at h
  obtain ⟨x, x', hx, hx', eva_108⟩ := h
  by_contra H
  push Not at H
  obtain ⟨b, rfl⟩ := H x hx
  obtain ⟨c, rfl⟩ := H x' hx'
  rw [← Function.iterate_succ_apply' Φ b] at hx
  rw [← Function.iterate_succ_apply' Φ c] at hx'
  exact eva_108 (by rw [← back b, ← back c, hx, hx'])

private theorem exists_admissible_index_le_succ {k a j : ℕ} (hper : Φ^[k + 1] β = β)
    (hj : Φ^[j] (Φ^[a] β) = β) (h : ¬ point_condition Φ (Φ^[a] β)) :
    ∃ i ≤ j + 1, ∃ p, index_admissible_1 Φ β i p := by
  obtain ⟨x, hx, hoff⟩ := exists_preimage_outside_orbit hper h
  obtain ⟨i, hi, hp⟩ := exists_admissible_index_of_iterate
    (by rw [Function.iterate_succ_apply, hx, hj] : Φ^[j + 1] x = β) hoff
  exact ⟨i, hi, x, hp⟩

private theorem exists_admissible_index_le_three (hsurj : Function.Surjective Φ)
    (h_le_2863 : ∀ y₁ y₂ y₃, point_condition Φ y₁ → point_condition Φ y₂ → point_condition Φ y₃ → y₁ ≠ y₂ →
      y₁ ≠ y₃ → y₂ ≠ y₃ → False)
    (h_le_8549 : ∃ γ, Φ^[2] γ = β ∧ γ ≠ β) : ∃ i ≤ 3, ∃ p, index_admissible_1 Φ β i p := by
  by_cases hp : ∃ k, Φ^[k + 1] β = β
  swap
  · push Not at hp
    obtain ⟨x, hx⟩ := hsurj β
    obtain ⟨i, hi, hxi⟩ := exists_admissible_index_of_iterate (n := 1) hx
      fun c hc => hp c (by rw [Function.iterate_succ_apply', hc, hx])
    exact ⟨i, by omega, x, hxi⟩
  obtain ⟨k, hper⟩ := hp
  by_contra H
  have one : ∀ a j, j ≤ 2 → Φ^[j] (Φ^[a] β) = β → point_condition Φ (Φ^[a] β) := by
    intro a j hj hβ
    by_contra h
    obtain ⟨i, hi, p, hp⟩ := exists_admissible_index_le_succ hper hβ h
    exact H ⟨i, by omega, p, hp⟩
  by_cases h2 : Φ^[2] β = β
  · obtain ⟨γ, hγ, eva_108⟩ := h_le_8549
    have hγ' : Φ γ = Φ β := one 0 0 (by norm_num) rfl (Φ γ) (Φ β) hγ h2
    exact eva_108 (one 1 1 (by norm_num) h2 γ β hγ' rfl)
  have coordinate_height_bound_one : Φ^[1] (Φ^[k] β) = β := by
    rwa [← Function.iterate_add_apply, add_comm]
  have hz2 : Φ^[2] (Φ^[k + k] β) = β := by
    rw [← Function.iterate_add_apply, show 2 + (k + k) = (k + 1) + (k + 1) by omega,
      Function.iterate_add_apply, hper, hper]
  have hei_103 : Φ^[0] β ≠ Φ^[k] β := fun h =>
    h2 (Function.iterate_fixed (by rw [← h] at coordinate_height_bound_one; exact coordinate_height_bound_one) 2)
  have h_ne_143 : Φ^[0] β ≠ Φ^[k + k] β := fun h => h2 (by rw [← h] at hz2; exact hz2)
  have h12 : Φ^[k] β ≠ Φ^[k + k] β := by
    intro h
    have e : Φ^[1] (Φ^[k + k] β) = Φ^[k] β := by
      rw [← Function.iterate_add_apply, show 1 + (k + k) = k + (k + 1) by omega,
        Function.iterate_add_apply, hper]
    rw [← h, coordinate_height_bound_one] at e
    exact hei_103 e
  exact h_le_2863 _ _ _ (one 0 0 (by norm_num) rfl) (one k 1 (by norm_num) coordinate_height_bound_one)
    (one (k + k) 2 le_rfl hz2) hei_103 h_ne_143 h12

private theorem exists_admissible_set_growth (hsurj : Function.Surjective Φ) {i : ℕ} (S : Finset P)
    (hS : ∀ p ∈ S, index_admissible_1 Φ β i p) :
    ∃ S' : Finset P, (∀ p ∈ S', index_admissible_1 Φ β (i + 1) p) ∧ S.card ≤ S'.card ∧
      ((∀ p ∈ S, ¬ point_condition Φ p) → 2 * S.card ≤ S'.card) := by
  classical
  have : ∀ y, ∃ a b, Φ a = y ∧ Φ b = y ∧ (¬ point_condition Φ y → a ≠ b) := by
    intro y
    by_cases h : point_condition Φ y
    · obtain ⟨a, ha⟩ := hsurj y
      exact ⟨a, a, ha, ha, fun h' => (h' h).elim⟩
    · simp only [point_condition, not_forall] at h
      obtain ⟨a, b, ha, hb, hab⟩ := h
      exact ⟨a, b, ha, hb, fun _ => hab⟩
  choose a b hab using this
  have is_unit_of_matrix_base_change : ∀ y, ∀ x ∈ ({a y, b y} : Finset P), Φ x = y := by
    intro y x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [(hab y).1, (hab y).2.1]
  refine ⟨S.biUnion fun y => {a y, b y}, ?_, ?_, fun h => ?_⟩
  · intro p hp
    obtain ⟨y, hy, hp⟩ := Finset.mem_biUnion.1 hp
    exact index_admissible_succ (by rw [is_unit_of_matrix_base_change y p hp]; exact hS y hy)
  · have hsub : S ⊆ (S.biUnion fun y => {a y, b y}).image Φ := fun y hy =>
      Finset.mem_image.2 ⟨a y, Finset.mem_biUnion.2 ⟨y, hy, by simp⟩, (hab y).1⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  · rw [Finset.card_biUnion,
      Finset.sum_congr rfl fun y hy => Finset.card_pair ((hab y).2.2 (h y hy)),
      Finset.sum_const, smul_eq_mul, mul_comm]
    intro y _ y' _ eva_108
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    exact eva_108 ((is_unit_of_matrix_base_change y x hx).symm.trans (is_unit_of_matrix_base_change y' x hx'))

theorem natural_finset_condition : dedekind_bound_exists := by
  intro P Φ β hsurj h_le_2863 h_le_8549 D
  classical
  obtain ⟨i₀, hi₀, p, hp⟩ := exists_admissible_index_le_three hsurj h_le_2863 h_le_8549
  let reduction_of_canonical_height_hypotheses : ℕ → Prop := fun j => ∃ q, index_admissible_1 Φ β (i₀ + j) q ∧ point_condition Φ q
  have h_le_7551 : ∀ k, ∃ S : Finset P, (∀ q ∈ S, index_admissible_1 Φ β (i₀ + k) q) ∧ 1 ≤ S.card ∧
      k + 1 ≤ S.card + ((Finset.range k).filter reduction_of_canonical_height_hypotheses).card := by
    intro k
    induction k with
    | zero => exact ⟨{p}, by simpa using hp, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨S, hS, h1, hc⟩ := ih
      obtain ⟨S', hS', hle, h2⟩ := exists_admissible_set_growth hsurj S hS
      refine ⟨S', hS', h1.trans hle, ?_⟩
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hb : reduction_of_canonical_height_hypotheses k
      · simp only [hb, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp)]
        omega
      · simp only [hb, ↓reduceIte]
        have := h2 fun q hq h => hb ⟨q, hS q hq, h⟩
        omega
  have h_loc_9509 : ((Finset.range (D + 1)).filter reduction_of_canonical_height_hypotheses).card ≤ 2 := by
    by_contra H
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1
      (by omega : 2 < ((Finset.range (D + 1)).filter reduction_of_canonical_height_hypotheses).card)
    obtain ⟨skew_adjoint_of_hermitian_contraction, hqa, transform_germ_index⟩ := (Finset.mem_filter.1 ha).2
    obtain ⟨rational_matrix_bound_of_similitude, hqb, ub⟩ := (Finset.mem_filter.1 hb).2
    obtain ⟨qc, hqc, unit_of_sub_mem_nonunits⟩ := (Finset.mem_filter.1 hc).2
    refine h_le_2863 skew_adjoint_of_hermitian_contraction rational_matrix_bound_of_similitude qc transform_germ_index ub unit_of_sub_mem_nonunits ?_ ?_ ?_ <;> rintro rfl
    · have := rounded_index_bound_of_not_mem hqa hqb
      omega
    · have := rounded_index_bound_of_not_mem hqa hqc
      omega
    · have := rounded_index_bound_of_not_mem hqb hqc
      omega
  obtain ⟨S, hS, -, hc⟩ := h_le_7551 (D + 1)
  exact ⟨i₀ + (D + 1), by omega, S, hS, by omega⟩

end Corollaries_1.NumberFieldPolynomials_4
