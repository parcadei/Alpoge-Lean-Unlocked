module
public import P.ExistsUniformAdjointResidualBound_M84161
public import P.EventFunctionalMono_M01722

@[expose] public section

open scoped BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

variable (n k m : ℕ) (a c : ℤ)

def recursive_residue_sequence (g : Fin (n + 1) → ZMod m) : ℕ → ZMod m
  | 0 => (c : ZMod m) * g (Fin.last n)
  | d + 1 => g ⟨n - (d + 1), by omega⟩ + (a : ZMod m) * recursive_residue_sequence g d

def exi_200 (g : Fin (n + 1) → ZMod m) : Fin (n + 1) → ZMod m := fun j =>
  if (j : ℕ) ≤ k ∨ (j : ℕ) = n then g j else recursive_residue_sequence n m a c g (n - j)

def transform_extension_coordinates (e : Fin (n + 1) → ZMod m) : Fin (n + 1) → ZMod m := fun j =>
  if h : (j : ℕ) ≤ k ∨ (j : ℕ) = n then e j else
    e j - (a : ZMod m) * (if (j : ℕ) + 1 = n then (c : ZMod m) * e (Fin.last n) else
      e ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩)

variable {n k m a c}

theorem modular_reverse_index_formula (g : Fin (n + 1) → ZMod m) {j : ℕ} (hj : j < n) :
    recursive_residue_sequence n m a c g (n - j) = g ⟨j, by omega⟩ + (a : ZMod m) * recursive_residue_sequence n m a c g (n - j - 1) := by
  obtain ⟨d, hd⟩ : ∃ d, n - j = d + 1 := ⟨n - j - 1, by omega⟩
  rw [hd, recursive_residue_sequence, show d + 1 - 1 = d by omega]
  congr 2
  exact Fin.ext (by simp only; omega)

theorem residue_transform_add_1 (g h : Fin (n + 1) → ZMod m) (d : ℕ) :
    recursive_residue_sequence n m a c (g + h) d = recursive_residue_sequence n m a c g d + recursive_residue_sequence n m a c h d := by
  induction d with
  | zero => simp [recursive_residue_sequence, mul_add]
  | succ d ih => simp only [recursive_residue_sequence, Pi.add_apply, ih]; ring

theorem residue_transform_zero (d : ℕ) : recursive_residue_sequence n m a c 0 d = 0 := by
  induction d with
  | zero => simp [recursive_residue_sequence]
  | succ d ih => simp [recursive_residue_sequence, ih]

theorem modular_family_right_inverse (g : Fin (n + 1) → ZMod m) : transform_extension_coordinates n k m a c (exi_200 n k m a c g) = g := by
  funext j
  have hjl := j.isLt
  by_cases h : (j : ℕ) ≤ k ∨ (j : ℕ) = n
  · simp [transform_extension_coordinates, exi_200, h]
  · have hjn : (j : ℕ) < n := by omega
    have hlast : exi_200 n k m a c g (Fin.last n) = g (Fin.last n) := by simp [exi_200]
    simp only [transform_extension_coordinates, h, dite_false, hlast]
    simp only [exi_200, h, if_false]
    rw [modular_reverse_index_formula g hjn]
    by_cases h1 : (j : ℕ) + 1 = n
    · rw [if_pos h1, show n - (j : ℕ) - 1 = 0 by omega, recursive_residue_sequence]
      simp
    · rw [if_neg h1]
      have h2 : ¬ ((j : ℕ) + 1 ≤ k ∨ (j : ℕ) + 1 = n) := by omega
      simp only [h2, if_false, show n - ((j : ℕ) + 1) = n - (j : ℕ) - 1 by omega]
      simp

def residue_transform_hom : (Fin (n + 1) → ZMod m) →+ (Fin (n + 1) → ZMod m) where
  toFun := exi_200 n k m a c
  map_zero' := by funext j; simp [exi_200, residue_transform_zero]
  map_add' g h := by funext j; simp only [exi_200, Pi.add_apply]; split_ifs <;> simp [residue_transform_add_1]

theorem spanning_family_surjective [NeZero m] : Function.Surjective (exi_200 n k m a c) :=
  Finite.injective_iff_surjective.mp (Function.LeftInverse.injective (modular_family_right_inverse (k := k) (a := a) (c := c)))

theorem siegel_uniformization_spanning_family [NeZero m] {G : characteristic_locus → (Fin (n + 1) → ZMod m)} (hG : siegel_uniformization_1 G) :
    siegel_uniformization_1 (fun ω => exi_200 n k m a c (G ω)) :=
  siegel_uniformization_1.comp hG (prime_condition_of_surjective (residue_transform_hom (n := n) (k := k) (m := m) (a := a) (c := c)) spanning_family_surjective)

theorem residue_recurrence_of_tail (g : Fin (n + 1) → ZMod m) (ℓ H : ℕ → ℤ)
    (htop : g (Fin.last n) = (H n : ZMod m))
    (hg : ∀ i (hi : i < n), k < i → g ⟨i, by omega⟩ = (ℓ i : ZMod m))
    (hH : ∀ j, k < j → j < n → H j = ℓ j + a * (if j + 1 = n then c * H n else H (j + 1)))
    {j : ℕ} (hkj : k < j) (hjn : j < n) : recursive_residue_sequence n m a c g (n - j) = (H j : ZMod m) := by
  have key : ∀ t j, j + t + 1 = n → k < j → recursive_residue_sequence n m a c g (n - j) = (H j : ZMod m) := by
    intro t
    induction t with
    | zero =>
      intro j hj hkj
      rw [modular_reverse_index_formula g (by omega), hg j (by omega) hkj, show n - j - 1 = 0 by omega, recursive_residue_sequence, htop,
        hH j hkj (by omega), if_pos (by omega)]
      push_cast
      ring
    | succ t ih =>
      intro j hj hkj
      rw [modular_reverse_index_formula g (by omega), hg j (by omega) hkj, show n - j - 1 = n - (j + 1) by omega,
        ih (j + 1) (by omega) (by omega), hH j hkj (by omega), if_neg (by omega)]
      push_cast
      ring
  exact key (n - j - 1) j (by omega) hkj

theorem measure_finset_union_le_sum {ι : Type} (s : Finset ι) (A : ι → characteristic_locus → Prop) :
    thi_100 (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, thi_100 (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [ResidueSums.measure_eq_zero_of_forall_not_1 fun ω h => by simp at h]
    simp
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb]
    refine le_trans (ResidueSums.measure_le_add_of_cover (B := A b) (C := fun ω => ∃ i ∈ s, A i ω) fun ω hB hC h => ?_)
      (add_le_add le_rfl ih)
    obtain ⟨i, hi, hA⟩ := h
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hB hA
    · exact hC ⟨i, hi, hA⟩
end com_125
