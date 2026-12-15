module
public import P.ExistsCommonClosedExtension_M36490
public import P.FgAdjoinAndIsTranscendenceBasis_M88261

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.valuation_condition_of_theta_locus
open MvPolynomial nonzero_polynomial_principle_of_degree_bound

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  {c : ProjectiveLawRepresentation law V}

theorem degree_bounded_sub {α β : V → V} {D : ℕ} (hα : degree_bounded_map c α D)
    (hβ : degree_bounded_map c β D) : degree_bounded_map c (fun v => α v - β v) ((polynomial_law_degree law + 2) * D) := by
  simpa using hα.fg_adjoin_and_is_transcendence_basis hβ

theorem degree_bounded_zero {P : V → V} {d : ℕ} (hP : degree_bounded_map c P d) :
    degree_bounded_map c (fun _ => 0) ((polynomial_law_degree law + 2) * d) := by
  simpa using degree_bounded_sub hP hP

theorem degree_bounded_nsmul {P : V → V} {d : ℕ} (hP : degree_bounded_map c P d) :
    ∀ t m : ℕ, m < 2 ^ t → degree_bounded_map c (fun v => m • P v) ((polynomial_law_degree law + 2) ^ (4 * t + 1) * d) := by
  set E := polynomial_law_degree law + 2
  have number_field_polynomial_4 : 0 < E := by omega
  intro t
  induction t with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by simpa using hm
    simpa using degree_bounded_zero hP
  | succ t ih =>
    intro m hm
    set A := E ^ (4 * t + 1) * d with hA
    have h_le_1245 : d ≤ A := Nat.le_mul_of_pos_left d (by positivity)
    have h_loc_3274 : E * d ≤ A :=
      Nat.mul_le_mul_right d (by simpa using Nat.pow_le_pow_right number_field_polynomial_4 (show 1 ≤ 4 * t + 1 by omega))
    have h_loc_3018 : A ≤ E * A := Nat.le_mul_of_pos_left A number_field_polynomial_4
    have ten_101 : E ^ (4 * (t + 1) + 1) * d = E ^ 4 * A := by
      rw [hA, show 4 * (t + 1) + 1 = 4 + (4 * t + 1) by ring, pow_add, mul_assoc]
    obtain ⟨k, hm'⟩ := Nat.even_or_odd' m
    have hk : k < 2 ^ t := by rcases hm' with rfl | rfl <;> (rw [pow_succ] at hm; omega)
    have hK := ih k hk
    have int_109 := (degree_bounded_zero hP).mono h_loc_3274
    have hneg : degree_bounded_map c (fun v => -(k • P v)) (E * A) := by simpa using degree_bounded_sub int_109 hK
    have heven : degree_bounded_map c (fun v => (2 * k) • P v) (E * (E * A)) := by
      have h := degree_bounded_sub (hK.mono h_loc_3018) hneg
      have hf : (fun v => (2 * k) • P v) = fun v => k • P v - -(k • P v) := by
        funext v; rw [sub_neg_eq_add, two_mul, add_nsmul]
      rw [hf]; exact h
    have h_loc_19667 : E * (E * A) ≤ E ^ 4 * A := by
      calc E * (E * A) = E ^ 2 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right number_field_polynomial_4 (by norm_num))
    rcases hm' with rfl | rfl
    · rw [ten_101]; exact heven.mono h_loc_19667
    · have h_loc_2261 : degree_bounded_map c (fun v => -P v) (E * A) := by
        simpa using degree_bounded_sub int_109 (hP.mono h_le_1245)
      have h := degree_bounded_sub heven (h_loc_2261.mono (Nat.le_mul_of_pos_left _ number_field_polynomial_4))
      have hf : (fun v => (2 * k + 1) • P v) = fun v => (2 * k) • P v - -P v := by
        funext v; rw [sub_neg_eq_add, add_nsmul, one_nsmul]
      rw [hf, ten_101]
      refine h.mono ?_
      calc E * (E * (E * A)) = E ^ 3 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right number_field_polynomial_4 (by norm_num))

theorem degree_bound_nsmul {m : ℕ} (hm : m ≠ 0) :
    degree_bounded_map c (fun v : V => m • v) ((polynomial_law_degree law + 2) ^ 5 * m ^ (4 * (polynomial_law_degree law + 2))) := by
  set E := polynomial_law_degree law + 2
  have h := degree_bounded_nsmul (degree_bounded_map_id c) (Nat.log 2 m + 1) m
    (Nat.lt_pow_succ_log_self (by norm_num) m)
  refine h.mono ?_
  have hE : E ^ 4 ≤ 2 ^ (4 * E) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 4
  have exh_100 : (E ^ 4) ^ Nat.log 2 m ≤ m ^ (4 * E) := by
    calc (E ^ 4) ^ Nat.log 2 m ≤ (2 ^ (4 * E)) ^ Nat.log 2 m := Nat.pow_le_pow_left hE _
      _ = (2 ^ Nat.log 2 m) ^ (4 * E) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ m ^ (4 * E) := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hm) _
  calc E ^ (4 * (Nat.log 2 m + 1) + 1) * 1 = E ^ 5 * (E ^ 4) ^ Nat.log 2 m := by
        rw [show 4 * (Nat.log 2 m + 1) + 1 = 5 + 4 * Nat.log 2 m by ring, pow_add, pow_mul, mul_one]
    _ ≤ E ^ 5 * m ^ (4 * E) := Nat.mul_le_mul_left _ exh_100

theorem finite_ncard_le_of_finset_bound {X : Type} {s : Set X} {B : ℕ}
    (h : ∀ Θ : Finset X, (Θ : Set X) ⊆ s → Θ.card ≤ B) : s.Finite ∧ s.ncard ≤ B := by
  have hfin : s.Finite := by
    by_contra hinf
    obtain ⟨t, polynomial_criterion_of_level_bounds, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (B + 1)
    have := h t polynomial_criterion_of_level_bounds
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card s hfin]
  exact h _ (by simp)

theorem torsion_cardinality_bound (c : ProjectiveLawRepresentation law V) (exists_weighted_homogeneous_monic_relation : rational_function_extension_degree_bound) (W : AddSubgroup V)
    (hW : ∀ m : ℕ, m ≠ 0 → ∀ w ∈ W, ∃ w' ∈ W, m • w' = w) :
    ∃ C : ℕ, ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite ∧
      {w : W | m • w = 0}.ncard ≤ C * m ^ (4 * (polynomial_law_degree law + 2) * (r + 1)) := by
  obtain ⟨C₁, hC₁⟩ := exists_bound_of_trdeg c exists_weighted_homogeneous_monic_relation (W : Set V)
  set E := polynomial_law_degree law + 2
  refine ⟨C₁ * (E ^ 5) ^ (r + 1), fun m hm => finite_ncard_le_of_finset_bound fun Θ hΘ => ?_⟩
  let α : V →+ V := AddMonoidHom.mk' (fun v => m • v) fun a b => smul_add m a b
  have hα : degree_bounded_map c α (E ^ 5 * m ^ (4 * E)) := degree_bound_nsmul hm
  have hD : 0 < E ^ 5 * m ^ (4 * E) := by positivity
  have h_loc_2541 : α '' (W : Set V) = W := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact W.nsmul_mem hw m
    · intro wed_100
      obtain ⟨w', hw', hmw⟩ := hW m hm v wed_100
      exact ⟨w', hw', hmw⟩
  have hdim : dim c (W : Set V) ≤ dim c (α '' (W : Set V)) := by rw [h_loc_2541]
  have hcard := hC₁ _ α hD hα hdim (Θ.map (Function.Embedding.subtype _))
    (fun t ht => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 ht
      refine ⟨w.2, ?_⟩
      have h0 : m • w = 0 := hΘ hw
      exact congrArg Subtype.val h0)
    (fun a ha t ht => by
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 ht
      exact W.add_mem ha w.2)
  rw [Finset.card_map] at hcard
  have hd : dim c (W : Set V) ≤ r + 1 := by
    classical
    exact Nat.findGreatest_le _
  refine hcard.trans ?_
  calc C₁ * (E ^ 5 * m ^ (4 * E)) ^ dim c (W : Set V) ≤ C₁ * (E ^ 5 * m ^ (4 * E)) ^ (r + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD hd)
    _ = C₁ * (E ^ 5) ^ (r + 1) * m ^ (4 * E * (r + 1)) := by rw [mul_pow, ← pow_mul]; ring

end Corollaries_1.LogCotangent_1.valuation_condition_of_theta_locus
