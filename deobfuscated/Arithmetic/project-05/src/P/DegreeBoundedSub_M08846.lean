module
public import P.FgAdjoinAndIsTranscendenceBasis_M88261

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.has_finite_place
open MvPolynomial nonzero_polynomial_principle_of_degree_bound

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ}
  {V : Type} [AddCommGroup V]
  (c : ProjectiveLawRepresentation law V)

variable {c}

private theorem degree_bounded_sub {α β : V → V} {D : ℕ} (hα : degree_bounded_map c α D)
    (hβ : degree_bounded_map c β D) :
    degree_bounded_map c (fun v => α v - β v) ((polynomial_law_degree law + 2) * D) := by
  simpa using hα.fg_adjoin_and_is_transcendence_basis hβ

private theorem degree_bounded_zero {P : V → V} {d : ℕ} (hP : degree_bounded_map c P d) :
    degree_bounded_map c (fun _ => 0) ((polynomial_law_degree law + 2) * d) := by
  simpa using degree_bounded_sub hP hP

private theorem degree_bounded_nsmul {P : V → V} {d : ℕ} (hP : degree_bounded_map c P d) :
    ∀ t m : ℕ, m < 2 ^ t →
      degree_bounded_map c (fun v => m • P v) ((polynomial_law_degree law + 2) ^ (4 * t + 1) * d) := by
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
    have hneg : degree_bounded_map c (fun v => -(k • P v)) (E * A) := by
      simpa using degree_bounded_sub int_109 hK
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

private theorem degree_bounded_map_smul {P : V → V} {d : ℕ} (hP : degree_bounded_map c P d) {s : ℕ}
    {a : ℤ} (ha : |a| < 2 ^ s) :
    degree_bounded_map c (fun v => a • P v) ((polynomial_law_degree law + 2) ^ (4 * s + 2) * d) := by
  have number_field_polynomial_4 : 0 < polynomial_law_degree law + 2 := by omega
  have ten_101 : (polynomial_law_degree law + 2) ^ (4 * s + 2) * d =
      (polynomial_law_degree law + 2) * ((polynomial_law_degree law + 2) ^ (4 * s + 1) * d) := by
    ring
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · have hm : m < 2 ^ s := by
      have h0 : (m : ℤ) < 2 ^ s := by simpa using ha
      exact_mod_cast h0
    have h := degree_bounded_nsmul hP s m hm
    simp only [natCast_zsmul]
    rw [ten_101]
    exact h.mono (Nat.le_mul_of_pos_left _ number_field_polynomial_4)
  · have hm : m < 2 ^ s := by
      have h0 : (m : ℤ) < 2 ^ s := by simpa using ha
      exact_mod_cast h0
    have h := degree_bounded_nsmul hP s m hm
    have int_109 := (degree_bounded_zero hP).mono (Nat.mul_le_mul_right d
      (show polynomial_law_degree law + 2 ≤ (polynomial_law_degree law + 2) ^ (4 * s + 1) by
        simpa using Nat.pow_le_pow_right number_field_polynomial_4 (show 1 ≤ 4 * s + 1 by omega)))
    rw [ten_101]
    simpa using degree_bounded_sub int_109 h

private theorem degree_bounded_map_sum_range {f : ℕ → V → V} {D : ℕ} :
    ∀ n, (∀ i ≤ n, degree_bounded_map c (f i) D) →
      degree_bounded_map c (fun v => ∑ i ∈ Finset.range (n + 1), f i v)
        ((polynomial_law_degree law + 2) ^ (3 * n) * D) := by
  set E := polynomial_law_degree law + 2
  have number_field_polynomial_4 : 0 < E := by omega
  intro n
  induction n with
  | zero => intro hf; simpa using hf 0 le_rfl
  | succ n ih =>
    intro hf
    have hS := ih fun i hi => hf i (by omega)
    have int_109 := degree_bounded_zero (hf 0 (by omega))
    have hneg : degree_bounded_map c (fun v => -f (n + 1) v) (E * (E * D)) := by
      simpa using
        degree_bounded_sub int_109 ((hf (n + 1) le_rfl).mono (Nat.le_mul_of_pos_left D number_field_polynomial_4))
    have hB1 : E ^ (3 * n) * D ≤ E ^ (3 * n + 2) * D :=
      Nat.mul_le_mul_right D (Nat.pow_le_pow_right number_field_polynomial_4 (by omega))
    have submodule_independence : E * (E * D) ≤ E ^ (3 * n + 2) * D := by
      calc E * (E * D) = E ^ 2 * D := by ring
        _ ≤ E ^ (3 * n + 2) * D := Nat.mul_le_mul_right D (Nat.pow_le_pow_right number_field_polynomial_4 (by omega))
    have h := degree_bounded_sub (hS.mono hB1) (hneg.mono submodule_independence)
    have hf' : (fun v => ∑ i ∈ Finset.range (n + 1 + 1), f i v) =
        fun v => ∑ i ∈ Finset.range (n + 1), f i v - -f (n + 1) v := by
      funext v; rw [Finset.sum_range_succ, sub_neg_eq_add]
    rw [hf']
    refine h.mono (le_of_eq ?_)
    rw [show 3 * (n + 1) = 3 * n + 2 + 1 by ring, pow_succ]
    ring

variable (c)

theorem degree_bounded_aeval {q : ℕ} (hq : 1 ≤ q) (π : Module.End ℤ V)
    (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) (K s : ℕ) (φ : Polynomial ℤ)
    (hK : φ.natDegree ≤ K)
    (h_loc_16179 : ∀ i, |φ.coeff i| < 2 ^ s) :
    degree_bounded_map c ⇑(Polynomial.aeval π φ)
      ((polynomial_law_degree law + 2) ^ (3 * K + 2) * q ^ K * ((polynomial_law_degree law + 2) ^ 4) ^ s) := by
  have hQ : 0 < q := hq
  have h_loc_5629 : ∀ i ≤ K, degree_bounded_map c (fun v => φ.coeff i • (π ^ i) v)
      ((polynomial_law_degree law + 2) ^ (4 * s + 2) * q ^ K) := fun i hi =>
    degree_bounded_map_smul ((power_action_on_coordinates c π hπ i).mono (Nat.pow_le_pow_right hQ hi))
      (h_loc_16179 i)
  have hsum := degree_bounded_map_sum_range (f := fun i v => φ.coeff i • (π ^ i) v) K h_loc_5629
  have h_loc_24996 : ⇑(Polynomial.aeval π φ) =
      fun v => ∑ i ∈ Finset.range (K + 1), φ.coeff i • (π ^ i) v := by
    funext v
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hK)]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [h_loc_24996]
  refine hsum.mono (le_of_eq ?_)
  generalize polynomial_law_degree law + 2 = E
  rw [← pow_mul]
  ring

end Corollaries_1.LogCotangent_1.has_finite_place
