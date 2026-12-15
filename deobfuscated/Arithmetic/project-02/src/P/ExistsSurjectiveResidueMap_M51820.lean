module
public import P.PadicCoordinateEval_M43401
public import P.RingBifiltration_M69999

@[expose] public section

noncomputable section

open Ari_102

namespace w_arith.scalar_extension_condition_1

abbrev WittCoordinatePoint (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : Type := A →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)

abbrev prime_submodule (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : Type := WittCoordinatePoint p A → PrimeLocalAnalysis.padic_matrix_set_transform p

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

def WittCoordinatePoint.exists_surjective_residue_map_1 (x : WittCoordinatePoint p A) : A →+* PrimeLocalAnalysis.padic_matrix_set_transform p := WittVector.constantCoeff.comp x

variable (p) in
def constant_degree_atlas : A →+* prime_submodule p A := RingHom.pi fun x => x.exists_surjective_residue_map_1

variable (p) in
def cone_relation_term (a : A) : prime_submodule p A := fun x => (x a).coeff 1

@[simp] theorem constant_coordinate_eq_coeff_zero (a : A) (x : WittCoordinatePoint p A) : constant_degree_atlas p a x = (x a).coeff 0 := rfl

variable (p) in
def witt_evaluation_submodule (Z : Set A) (n : ℕ) : Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (prime_submodule p A) :=
  Submodule.span _ {r | ∃ s t : Multiset A, (∀ z ∈ s, z ∈ Z) ∧ (∀ z ∈ t, z ∈ Z) ∧ s.card + p * t.card ≤ n ∧
    r = (s.map (constant_degree_atlas p)).prod * (t.map (cone_relation_term p)).prod}

variable {Z Z' : Set A} {m n : ℕ}

theorem witt_evaluation_submodule_mono (int_109 : Z ⊆ Z') (h : m ≤ n) : witt_evaluation_submodule p Z m ≤ witt_evaluation_submodule p Z' n := by
  refine Submodule.span_mono ?_
  rintro _ ⟨s, t, hs, ht, hc, rfl⟩
  exact ⟨s, t, fun z hz => int_109 (hs z hz), fun z hz => int_109 (ht z hz), hc.trans h, rfl⟩

theorem one_mem_witt_evaluation_zero : (1 : prime_submodule p A) ∈ witt_evaluation_submodule p Z 0 := by
  refine Submodule.subset_span ⟨0, 0, by simp, by simp, by simp, by simp⟩

theorem mul_mem_witt_evaluation_submodule {r s : prime_submodule p A} (hr : r ∈ witt_evaluation_submodule p Z m) (hs : s ∈ witt_evaluation_submodule p Z n) :
    r * s ∈ witt_evaluation_submodule p Z (m + n) := by
  have h := Submodule.mul_mem_mul hr hs
  unfold witt_evaluation_submodule at h ⊢
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨s₁, t₁, hs₁, ht₁, hc₁, rfl⟩, _, ⟨s₂, t₂, hs₂, ht₂, hc₂, rfl⟩, rfl⟩
  refine ⟨s₁ + s₂, t₁ + t₂, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases Multiset.mem_add.1 hz with hz | hz
    exacts [hs₁ z hz, hs₂ z hz]
  · intro z hz
    rcases Multiset.mem_add.1 hz with hz | hz
    exacts [ht₁ z hz, ht₂ z hz]
  · rw [Multiset.card_add, Multiset.card_add, mul_add]
    omega
  · simp only [Multiset.map_add, Multiset.prod_add]
    ring

theorem pow_mem_witt_evaluation_submodule_1 {r : prime_submodule p A} (hr : r ∈ witt_evaluation_submodule p Z m) (n : ℕ) : r ^ n ∈ witt_evaluation_submodule p Z (n * m) := by
  induction n with
  | zero => simpa using one_mem_witt_evaluation_zero
  | succ n ih => simpa [pow_succ, add_mul] using mul_mem_witt_evaluation_submodule ih hr

theorem coeff_pow_mem_witt_evaluation {ι : Type} (s : Finset ι) {r : ι → prime_submodule p A} {m : ι → ℕ}
    (hr : ∀ i ∈ s, r i ∈ witt_evaluation_submodule p Z (m i)) : ∏ i ∈ s, r i ∈ witt_evaluation_submodule p Z (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_witt_evaluation_zero
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_witt_evaluation_submodule (hr i (Finset.mem_insert_self i s))
      (ih fun j hj => hr j (Finset.mem_insert_of_mem hj))

theorem constant_mem_witt_submodule {z : A} (hz : z ∈ Z) : constant_degree_atlas p z ∈ witt_evaluation_submodule p Z 1 := by
  refine Submodule.subset_span ⟨{z}, 0, by simpa using hz, by simp, by simp, by simp⟩

theorem cone_term_mem_witt_submodule {z : A} (hz : z ∈ Z) : cone_relation_term p z ∈ witt_evaluation_submodule p Z p := by
  refine Submodule.subset_span ⟨0, {z}, by simp, by simpa using hz, by simp, by simp⟩

variable (p Z) in
def prime_bifiltration : RingBifiltration (prime_submodule p A) where
  F a b := if a < 0 then ⊥ else (witt_evaluation_submodule p Z (a.toNat + p * b)).toAddSubgroup
  mono := by
    intro a a' b b' ha hb
    by_cases h : a < 0
    · simp [h]
    · have h' : ¬ a' < 0 := by omega
      simp only [h, h', ↓reduceIte]
      refine Submodule.toAddSubgroup_mono (witt_evaluation_submodule_mono subset_rfl ?_)
      have := Nat.mul_le_mul_left p hb
      omega
  eq_zero_of_neg := by
    intro a b t ha ht
    simpa [ha] using ht
  one_mem := by simpa using (one_mem_witt_evaluation_zero : (1 : prime_submodule p A) ∈ witt_evaluation_submodule p Z 0)
  mul_mem := by
    intro a a' b b' s t hs ht
    by_cases ha : a < 0
    · simp [ha] at hs
      simp [hs]
    by_cases ha' : a' < 0
    · simp [ha'] at ht
      simp [ht]
    have h : ¬ a + a' < 0 := by omega
    simp only [ha, ha', h, ↓reduceIte, Submodule.mem_toAddSubgroup] at hs ht ⊢
    refine witt_evaluation_submodule_mono subset_rfl ?_ (mul_mem_witt_evaluation_submodule hs ht)
    rw [mul_add]
    omega

theorem witt_filtration_mem_iff {a b : ℕ} {r : prime_submodule p A} : r ∈ (prime_bifiltration p Z).F a b ↔ r ∈ witt_evaluation_submodule p Z (a + p * b) := by
  simp only [prime_bifiltration, show ¬ (a : ℤ) < 0 by omega, ↓reduceIte, Int.toNat_natCast, Submodule.mem_toAddSubgroup]

def prime_coordinate_condition {φ : Type} (Z : φ → Set A) (β : φ → A) : Prop :=
  ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : WittCoordinatePoint p A, ∃ Φ : prime_submodule p A, Φ x₀ ≠ 0 ∧
    ∀ f, ∃ r ∈ witt_evaluation_submodule p (Z f) (k * p), Φ = constant_degree_atlas p (β f) ^ p * r

end w_arith.scalar_extension_condition_1
