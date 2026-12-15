module
public import Mathlib

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

def compare_local_sections (e : ℕ → ℕ) (S : ℕ) : ℕ → ℕ := Function.update e S (e S + 1)

def list_gap_condition (G : ℕ) : (ℕ → ℕ) → List ℕ → Prop
  | _, [] => True
  | e, S :: L => (∀ s < S, e s + G ≤ e (s + 1)) ∧ list_gap_condition G (compare_local_sections e S) L

theorem list_growth_append (G : ℕ) (L₁ L₂ : List ℕ) (e : ℕ → ℕ) (h₁ : list_gap_condition G e L₁)
    (h₂ : list_gap_condition G (L₁.foldl compare_local_sections e) L₂) : list_gap_condition G e (L₁ ++ L₂) := by
  induction L₁ generalizing e with
  | nil => simpa using h₂
  | cons S L ih => exact ⟨h₁.1, ih (compare_local_sections e S) h₁.2 (by simpa using h₂)⟩

theorem fold_replicate_eq_update (S k : ℕ) (e : ℕ → ℕ) :
    (List.replicate k S).foldl compare_local_sections e = Function.update e S (e S + k) := by
  induction k generalizing e with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    funext s
    simp only [compare_local_sections, Function.update_apply]
    split_ifs <;> omega

theorem list_growth_replicate (G S k : ℕ) (e : ℕ → ℕ)
    (h : ∀ c, e S ≤ c → ∀ s < S, Function.update e S c s + G ≤ Function.update e S c (s + 1)) :
    list_gap_condition G e (List.replicate k S) := by
  induction k generalizing e with
  | zero => trivial
  | succ k ih =>
    refine ⟨fun s hs => by simpa using h (e S) le_rfl s hs, ih _ fun c hc s hs => ?_⟩
    have hc' : e S ≤ c := by simp [compare_local_sections] at hc; omega
    have := h c hc' s hs
    simpa [compare_local_sections, Function.update_idem] using this

theorem exists_list_of_bounded_steps {m G : ℕ} {e e' : ℕ → ℕ} (hle : ∀ s ≤ m, e s ≤ e' s) (h0 : e' 0 = e 0)
    (hout : ∀ s, m < s → e' s = e s) (weight_difference_bound : ∀ s < m, e s + G + 1 ≤ e (s + 1)) :
    ∃ L : List ℕ, (∀ S ∈ L, 1 ≤ S ∧ S ≤ m) ∧ list_gap_condition G e L ∧ L.foldl compare_local_sections e = e' ∧
      L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s) := by
  induction m generalizing e with
  | zero =>
    have hee : e' = e := by
      funext s
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · exact h0
      · exact hout s hs
    exact ⟨[], by simp, trivial, by simp [hee], by simp⟩
  | succ m ih =>
    set k := e' (m + 1) - e (m + 1) with hk
    have h_le_515 : e (m + 1) + k = e' (m + 1) := by have := hle (m + 1) le_rfl; omega
    set e₁ := Function.update e (m + 1) (e (m + 1) + k) with he₁
    have eva_108 : ∀ s, s ≠ m + 1 → e₁ s = e s := fun s hs => by simp [he₁, Function.update_apply, hs]
    obtain ⟨L₂, hS₂, hV₂, hF₂, h_le_1830⟩ := ih (e := e₁)
      (fun s hs => by rw [eva_108 s (by omega)]; exact hle s (by omega))
      (by rw [eva_108 0 (by omega)]; exact h0)
      (fun s hs => by
        by_cases h : s = m + 1
        · subst h; simp [he₁, h_le_515]
        · rw [eva_108 s h]; exact hout s (by omega))
      (fun s hs => by rw [eva_108 s (by omega), eva_108 (s + 1) (by omega)]; exact weight_difference_bound s (by omega))
    refine ⟨List.replicate k (m + 1) ++ L₂, ?_, ?_, ?_, ?_⟩
    · intro S hS
      rcases List.mem_append.mp hS with h | h
      · rw [(List.mem_replicate.mp h).2]; omega
      · have := hS₂ S h; omega
    · refine list_growth_append G _ _ e (list_growth_replicate G (m + 1) k e fun c hc s hs => ?_) ?_
      · simp only [Function.update_apply]
        by_cases h1 : s + 1 = m + 1
        · have hs' : s ≠ m + 1 := by omega
          rw [if_neg hs', if_pos h1]
          have eval2_smul_of_is_homogeneous : s = m := by omega
          subst eval2_smul_of_is_homogeneous
          have := weight_difference_bound s (by omega)
          omega
        · have hs' : s ≠ m + 1 := by omega
          rw [if_neg hs', if_neg h1]
          have := weight_difference_bound s (by omega)
          omega
      · rw [fold_replicate_eq_update]; exact hV₂
    · rw [List.foldl_append, fold_replicate_eq_update]; exact hF₂
    · rw [List.sum_append, List.sum_replicate, smul_eq_mul, Finset.sum_range_succ]
      have h_loc_19963 : ∑ s ∈ Finset.range (m + 1), (e' s - e₁ s) = ∑ s ∈ Finset.range (m + 1), (e' s - e s) :=
        Finset.sum_congr rfl fun s hs => by rw [eva_108 s (by simp at hs; omega)]
      rw [h_loc_19963] at h_le_1830
      have h_loc_22842 : m * ∑ s ∈ Finset.range (m + 1), (e' s - e s) ≤
          (m + 1) * ∑ s ∈ Finset.range (m + 1), (e' s - e s) := Nat.mul_le_mul_right _ (by omega)
      calc k * (m + 1) + L₂.sum ≤ k * (m + 1) + (m + 1) * ∑ s ∈ Finset.range (m + 1), (e' s - e s) := by
            omega
        _ = (m + 1) * (∑ s ∈ Finset.range (m + 1), (e' s - e s) + (e' (m + 1) - e (m + 1))) := by
            rw [hk]; ring

end ExtendedRiemannHypothesis_1.matrix_sequence_bound_1
