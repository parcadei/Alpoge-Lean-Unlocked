module

public import Mathlib

@[expose] public section

namespace Ari_102.FiniteSupportGroup

variable {V : Type*} [AddCommGroup V]

def is_admissible_submonoid (S : AddSubmonoid (V × ℝ)) : Prop := ∀ t : ℝ, ((0 : V), t) ∈ S → t ≤ 0

theorem is_admissible_submonoid.exists_infinite_stable_vanishing_ideal {S : AddSubmonoid (V × ℝ)} (hS : is_admissible_submonoid S) :
    ∃ M, S ≤ M ∧ Maximal is_admissible_submonoid M := by
  refine zorn_le_nonempty₀ {M : AddSubmonoid (V × ℝ) | is_admissible_submonoid M} ?_ S hS
  intro c hc hch N hN
  refine ⟨sSup c, fun t ht => ?_, fun _ hP => le_sSup hP⟩
  obtain ⟨P, hP, htP⟩ := (AddSubmonoid.mem_sSup_of_directedOn ⟨N, hN⟩ hch.directedOn).1 ht
  exact hc hP t htP

theorem exists_positive_vertical_of_not_mem {M : AddSubmonoid (V × ℝ)} (hM : Maximal is_admissible_submonoid M) {x : V × ℝ}
    (hx : x ∉ M) :
    ∃ s ∈ M, ∃ k : ℕ, 0 < k ∧ ∃ ε : ℝ, 0 < ε ∧ s + k • x = (0, ε) := by
  have hng : ¬ is_admissible_submonoid (M ⊔ AddSubmonoid.closure {x}) := fun h =>
    hx (hM.2 h le_sup_left (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure rfl)))
  simp only [is_admissible_submonoid, not_forall, not_le] at hng
  obtain ⟨t, ht, hpos⟩ := hng
  obtain ⟨s, hs, y, hy, hsum⟩ := AddSubmonoid.mem_sup.1 ht
  obtain ⟨k, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 hy
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [zero_smul, add_zero] at hsum
    exact absurd (hM.1 t (hsum ▸ hs)) (not_le.2 hpos)
  · exact ⟨s, hs, k, hk, t, hpos, hsum⟩

theorem mem_or_neg_mem_maximal {M : AddSubmonoid (V × ℝ)} (hM : Maximal is_admissible_submonoid M) (x : V × ℝ) :
    x ∈ M ∨ -x ∈ M := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨s, hs, k, hk, ε, hε, h1⟩ := exists_positive_vertical_of_not_mem hM hc.1
  obtain ⟨s', hs', k', hk', ε', hε', h2⟩ := exists_positive_vertical_of_not_mem hM hc.2
  have hmem : k' • s + k • s' ∈ M := add_mem (nsmul_mem hs _) (nsmul_mem hs' _)
  have heq : k' • s + k • s' = ((0 : V), (k' * ε + k * ε' : ℝ)) := by
    have : k' • (s + k • x) + k • (s' + k' • -x) = k' • s + k • s' := by
      simp only [smul_add, smul_neg]
      rw [smul_comm k' k x]
      abel
    rw [← this, h1, h2]
    ext <;> simp
  have hle := hM.1 _ (heq ▸ hmem)
  have val_151 : (0 : ℝ) < k := by exact_mod_cast hk
  have valuation_condition_of_analytic_hypotheses : (0 : ℝ) < k' := by exact_mod_cast hk'
  nlinarith [mul_pos valuation_condition_of_analytic_hypotheses hε, mul_pos val_151 hε']

theorem is_admissible_submonoid.opposite_heights_add_nonpos {M : AddSubmonoid (V × ℝ)} (hM : is_admissible_submonoid M) {v : V} {t t' : ℝ}
    (h : (v, t) ∈ M) (h' : (-v, t') ∈ M) : t + t' ≤ 0 :=
  hM _ (by simpa using add_mem h h')

noncomputable def top (M : AddSubmonoid (V × ℝ)) (v : V) : ℝ := sSup {t | (v, t) ∈ M}

section Top

variable {M : AddSubmonoid (V × ℝ)} (hM : is_admissible_submonoid M) (szp_100 : ∀ v, ∃ t, (v, t) ∈ M)
include hM szp_100

theorem le_top_of_mem {v : V} {t : ℝ} (h : (v, t) ∈ M) : t ≤ top M v := by
  obtain ⟨t', ht'⟩ := szp_100 (-v)
  exact le_csSup ⟨-t', fun s (hs : (v, s) ∈ M) => by linarith [hM.opposite_heights_add_nonpos hs ht']⟩ h

omit hM in
theorem top_add_le_of_forall {v w : V} {r : ℝ} (h : ∀ t t', (v, t) ∈ M → (w, t') ∈ M → t + t' ≤ r) :
    top M v + top M w ≤ r := by
  obtain ⟨a, ha⟩ := szp_100 v
  obtain ⟨b, hb⟩ := szp_100 w
  have h1 : ∀ t', (w, t') ∈ M → top M v ≤ r - t' := fun t' ht' =>
    csSup_le ⟨a, ha⟩ fun t (ht : (v, t) ∈ M) => by linarith [h t t' ht ht']
  have h2 : top M w ≤ r - top M v :=
    csSup_le ⟨b, hb⟩ fun t' (ht' : (w, t') ∈ M) => by linarith [h1 t' ht']
  linarith

theorem top_superadditive (v w : V) : top M v + top M w ≤ top M (v + w) :=
  top_add_le_of_forall szp_100 fun _ _ ht ht' => le_top_of_mem hM szp_100 (add_mem ht ht')

end Top

theorem top_neg_eq_neg_top {M : AddSubmonoid (V × ℝ)} (hM : Maximal is_admissible_submonoid M)
    (szp_100 : ∀ v, ∃ t, (v, t) ∈ M) (v : V) :
    top M (-v) = -top M v := by
  have hle : top M v + top M (-v) ≤ 0 :=
    top_add_le_of_forall szp_100 fun _ _ ht ht' => hM.1.opposite_heights_add_nonpos ht ht'
  refine le_antisymm (by linarith) (le_of_not_gt fun hlt => ?_)
  obtain ⟨t, h1, h2⟩ := exists_between (show top M v < -top M (-v) by linarith)
  rcases mem_or_neg_mem_maximal hM (v, t) with h | h
  · linarith [le_top_of_mem hM.1 szp_100 h]
  · linarith [le_top_of_mem hM.1 szp_100 (show (-v, -t) ∈ M from h)]

theorem is_admissible_submonoid.prime_family_matrix_estimate_1 {S : AddSubmonoid (V × ℝ)} (hS : is_admissible_submonoid S)
    (szp_100 : ∀ v, ∃ t, (v, t) ∈ S) :
    ∃ f : V →+ ℝ, ∀ v t, (v, t) ∈ S → t ≤ f v := by
  obtain ⟨M, hSM, hM⟩ := hS.exists_infinite_stable_vanishing_ideal
  have h_mem_2285 : ∀ v, ∃ t, (v, t) ∈ M := fun v => (szp_100 v).imp fun _ h => hSM h
  have log_height_add_le_of_finrank_le : ∀ v w, top M (v + w) = top M v + top M w := by
    intro v w
    have h1 := top_superadditive hM.1 h_mem_2285 v w
    have h2 := top_superadditive hM.1 h_mem_2285 (-v) (-w)
    rw [← neg_add, top_neg_eq_neg_top hM h_mem_2285, top_neg_eq_neg_top hM h_mem_2285, top_neg_eq_neg_top hM h_mem_2285] at h2
    linarith
  exact ⟨AddMonoidHom.mk' (top M) log_height_add_le_of_finrank_le, fun v t h => le_top_of_mem hM.1 h_mem_2285 (hSM h)⟩

end Ari_102.FiniteSupportGroup
