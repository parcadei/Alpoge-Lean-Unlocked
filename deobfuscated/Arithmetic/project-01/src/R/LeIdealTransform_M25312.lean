import Mathlib
import R.IterateIdealSucc_M70167

namespace SchemeGeometry_7

variable (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]

def tangent_derivations (P : Ideal S) : Submodule S (Derivation k S S) where
  carrier := {D : Derivation k S S | ∀ x ∈ P, D x ∈ P}
  add_mem' := by
    intro D D' hD hD' x hx
    have h := P.add_mem (hD x hx) (hD' x hx)
    simpa using h
  zero_mem' := by
    intro x _
    simp
  smul_mem' := by
    intro a D hD x hx
    have h := Ideal.mul_mem_left P a (hD x hx)
    simpa [smul_eq_mul] using h

theorem mem_log_derivations_iff (P : Ideal S) (D : Derivation k S S) :
    D ∈ tangent_derivations k P ↔ ∀ x ∈ P, D x ∈ P := Iff.rfl

theorem smul_mem_log_derivations (P : Ideal S) {p : S} (hp : p ∈ P)
    (D : Derivation k S S) : p • D ∈ tangent_derivations k P := by
  rw [mem_log_derivations_iff]
  intro x _
  have h := Ideal.mul_mem_right (D x) P hp
  simpa [smul_eq_mul] using h

theorem derivation_preserves_principal_ideal_iff (x : S) (D : Derivation k S S) :
    D ∈ tangent_derivations k (Ideal.span ({x} : Set S)) ↔
      D x ∈ Ideal.span ({x} : Set S) := by
  rw [mem_log_derivations_iff]
  constructor
  · intro hD
    exact hD x (Ideal.subset_span (Set.mem_singleton x))
  · intro hD y hy
    refine derivation_mem_of_span_1 D le_rfl ?_ hy
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact hD

theorem derivations_top :
    tangent_derivations k (⊤ : Ideal S) = (⊤ : Submodule S (Derivation k S S)) := by
  refine eq_top_iff.mpr ?_
  intro D _
  rw [mem_log_derivations_iff]
  intro x _
  exact Submodule.mem_top

def ideal_transform (P J : Ideal S) : Ideal S :=
  J ⊔ Ideal.span {x : S | ∃ D ∈ tangent_derivations k P, ∃ y ∈ J, D y = x}

private theorem log_transform_eq_span (P J : Ideal S) :
    ideal_transform k P J =
      J ⊔ Ideal.span {x : S | ∃ D ∈ tangent_derivations k P, ∃ y ∈ J, D y = x} := rfl

theorem le_ideal_transform (P J : Ideal S) : J ≤ ideal_transform k P J := by
  rw [log_transform_eq_span]
  exact le_sup_left

theorem derivation_mem_ideal_transform (P J : Ideal S) (D : Derivation k S S)
    (hD : D ∈ tangent_derivations k P) {x : S} (hx : x ∈ J) :
    D x ∈ ideal_transform k P J := by
  rw [log_transform_eq_span]
  exact Submodule.mem_sup_right (Ideal.subset_span ⟨D, hD, x, hx, rfl⟩)

theorem ideal_transform_le_iff (P J K : Ideal S) :
    ideal_transform k P J ≤ K ↔
      J ≤ K ∧ ∀ D ∈ tangent_derivations k P, ∀ x ∈ J, D x ∈ K := by
  rw [log_transform_eq_span, sup_le_iff, Ideal.span_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun D hD x hx => h2 ⟨D, hD, x, hx, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro x ⟨D, hD, y, hy, rfl⟩
    exact h2 D hD y hy

theorem ideal_transform_monotone (P : Ideal S) : Monotone (ideal_transform k P : Ideal S → Ideal S) := by
  intro I J h
  rw [ideal_transform_le_iff]
  refine ⟨h.trans (le_ideal_transform k P J), fun D hD x hx => ?_⟩
  exact derivation_mem_ideal_transform k P J D hD (h hx)

theorem ideal_transform_mono (P : Ideal S) {I J : Ideal S} (h : I ≤ J) :
    ideal_transform k P I ≤ ideal_transform k P J :=
  ideal_transform_monotone k P h

theorem log_transform_le_relative_transform (P J : Ideal S) :
    ideal_transform k P J ≤ relative_ideal_transform_1 k J := by
  rw [ideal_transform_le_iff]
  refine ⟨ideal_le_enlargement k J, fun D _ x hx => ?_⟩
  exact derivation_mem_differential_ideal_1 k J D hx

theorem ideal_transform_top_1 (J : Ideal S) :
    ideal_transform k (⊤ : Ideal S) J = relative_ideal_transform_1 k J := by
  refine le_antisymm (log_transform_le_relative_transform k ⊤ J) ?_
  rw [derivative_ideal_le_iff]
  refine ⟨le_ideal_transform k ⊤ J, fun D x hx => ?_⟩
  refine derivation_mem_ideal_transform k ⊤ J D ?_ hx
  rw [mem_log_derivations_iff]
  intro y _
  exact Submodule.mem_top

theorem ideal_transform_top (P : Ideal S) : ideal_transform k P (⊤ : Ideal S) = ⊤ :=
  eq_top_iff.mpr (le_ideal_transform k P ⊤)

theorem ideal_transform_bot (P : Ideal S) : ideal_transform k P (⊥ : Ideal S) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [ideal_transform_le_iff]
  refine ⟨le_rfl, fun D _ x hx => ?_⟩
  rw [Ideal.mem_bot] at hx
  subst hx
  simp

theorem ideal_transform_sup (P I J : Ideal S) :
    ideal_transform k P (I ⊔ J) = ideal_transform k P I ⊔ ideal_transform k P J := by
  refine le_antisymm ?_ ?_
  · rw [ideal_transform_le_iff]
    refine ⟨sup_le (le_sup_of_le_left (le_ideal_transform k P I))
      (le_sup_of_le_right (le_ideal_transform k P J)), ?_⟩
    intro D hD x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    have h1 : D a ∈ ideal_transform k P I := derivation_mem_ideal_transform k P I D hD ha
    have h2 : D b ∈ ideal_transform k P J := derivation_mem_ideal_transform k P J D hD hb
    have h3 := Submodule.add_mem_sup h1 h2
    simpa using h3
  · exact sup_le (ideal_transform_monotone k P le_sup_left) (ideal_transform_monotone k P le_sup_right)

theorem ideal_transform_sup_le {ι : Sort*} (P : Ideal S) (J : ι → Ideal S) :
    ideal_transform k P (⨆ i, J i) ≤ ⨆ i, ideal_transform k P (J i) := by
  rw [ideal_transform_le_iff]
  refine ⟨iSup_mono fun i => le_ideal_transform k P (J i), ?_⟩
  intro D hD x hx
  refine Submodule.iSup_induction
    (motive := fun z : S => D z ∈ ⨆ i, ideal_transform k P (J i)) J hx ?_ ?_ ?_
  · intro i y hy
    exact le_iSup (fun i => ideal_transform k P (J i)) i
      (derivation_mem_ideal_transform k P (J i) D hD hy)
  · simpa only [map_zero] using Submodule.zero_mem (⨆ i, ideal_transform k P (J i))
  · intro a b ha hb
    simpa only [map_add] using Submodule.add_mem (⨆ i, ideal_transform k P (J i)) ha hb

theorem mul_relative_transform_le (P J : Ideal S) :
    P * relative_ideal_transform_1 k J ≤ ideal_transform k P J := by
  refine Ideal.mul_le.mpr ?_
  intro p hp d hd
  have h_loc_20176 : relative_ideal_transform_1 k J
      = J ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ y ∈ J, D y = x} := rfl
  rw [h_loc_20176] at hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hd
  clear hd h_loc_20176
  rw [mul_add]
  refine Ideal.add_mem _ (le_ideal_transform k P J (Ideal.mul_mem_left J p ha)) ?_
  clear ha
  induction hb using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨D, y, hy, rfl⟩ := hx
      have h2 := derivation_mem_ideal_transform k P J (p • D)
        (smul_mem_log_derivations k P hp D) hy
      simpa [smul_eq_mul] using h2
  | zero => simp
  | add x y _ _ ihx ihy =>
      rw [mul_add]
      exact Ideal.add_mem _ ihx ihy
  | smul c x _ ihx =>
      rw [smul_eq_mul, ← mul_assoc, mul_comm p c, mul_assoc]
      exact Ideal.mul_mem_left _ c ihx

def iterate_ideal_transform (P : Ideal S) : ℕ → Ideal S → Ideal S
  | 0, J => J
  | r + 1, J => ideal_transform k P (iterate_ideal_transform P r J)

theorem iterate_transform_zero (P J : Ideal S) : iterate_ideal_transform k P 0 J = J := rfl

theorem iterate_ideal_transform_succ (P : Ideal S) (r : ℕ) (J : Ideal S) :
    iterate_ideal_transform k P (r + 1) J = ideal_transform k P (iterate_ideal_transform k P r J) := rfl

theorem iterate_transform_one (P J : Ideal S) :
    iterate_ideal_transform k P 1 J = ideal_transform k P J := rfl

theorem iterate_ideal_transform_add (P : Ideal S) (r s : ℕ) (J : Ideal S) :
    iterate_ideal_transform k P (r + s) J =
      iterate_ideal_transform k P r (iterate_ideal_transform k P s J) := by
  induction r with
  | zero => rw [Nat.zero_add, iterate_transform_zero]
  | succ r ih => rw [Nat.succ_add, iterate_ideal_transform_succ, iterate_ideal_transform_succ, ih]

theorem le_iterate_ideal_transform (P : Ideal S) (r : ℕ) (J : Ideal S) :
    J ≤ iterate_ideal_transform k P r J := by
  induction r with
  | zero => exact (iterate_transform_zero k P J).ge
  | succ r ih =>
      rw [iterate_ideal_transform_succ]
      exact ih.trans (le_ideal_transform k P _)

theorem monotone_iterate_ideal_transform (P : Ideal S) (r : ℕ) :
    Monotone (iterate_ideal_transform k P r : Ideal S → Ideal S) := by
  induction r with
  | zero =>
      intro I J h
      rw [iterate_transform_zero, iterate_transform_zero]
      exact h
  | succ r ih =>
      intro I J h
      rw [iterate_ideal_transform_succ, iterate_ideal_transform_succ]
      exact ideal_transform_monotone k P (ih h)

theorem iterate_ideal_transform_mono_index (P : Ideal S) {r r' : ℕ} (h : r ≤ r') (J : Ideal S) :
    iterate_ideal_transform k P r J ≤ iterate_ideal_transform k P r' J := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm r d, iterate_ideal_transform_add]
  exact le_iterate_ideal_transform k P d _

theorem iterate_transform_le_succ (P : Ideal S) (r : ℕ) (J : Ideal S) :
    iterate_ideal_transform k P r J ≤ iterate_ideal_transform k P (r + 1) J := by
  rw [iterate_ideal_transform_succ]
  exact le_ideal_transform k P _

theorem iterate_transform_top (r : ℕ) (J : Ideal S) :
    iterate_ideal_transform k (⊤ : Ideal S) r J = iterate_ideal_operation k r J := by
  induction r with
  | zero => rw [iterate_transform_zero, iterate_ideal_zero]
  | succ r ih =>
      rw [iterate_ideal_transform_succ, iterate_ideal_succ, ih, ideal_transform_top_1]

theorem iterate_transform_le_operation (P : Ideal S) (r : ℕ) (J : Ideal S) :
    iterate_ideal_transform k P r J ≤ iterate_ideal_operation k r J := by
  induction r with
  | zero => rw [iterate_transform_zero, iterate_ideal_zero]
  | succ r ih =>
      rw [iterate_ideal_transform_succ, iterate_ideal_succ]
      exact (log_transform_le_relative_transform k P _).trans (relative_ideal_transform_monotone k ih)

theorem iterate_transform_sup_le {ι : Sort*} (P : Ideal S) (r : ℕ) (J : ι → Ideal S) :
    iterate_ideal_transform k P r (⨆ i, J i) ≤ ⨆ i, iterate_ideal_transform k P r (J i) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      rw [iterate_ideal_transform_succ]
      refine le_trans (ideal_transform_monotone k P ih) ?_
      refine le_trans (ideal_transform_sup_le k P fun i => iterate_ideal_transform k P r (J i)) ?_
      exact iSup_mono fun i => le_of_eq (iterate_ideal_transform_succ k P r (J i)).symm

end SchemeGeometry_7
