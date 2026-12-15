module
public import P.UniformTestBounds_M33961
public import P.UniformTestBounds_M18542

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.MatrixSubmodules_1
variable {K : Type} [Field K] {M : Fin_101.{0} K}

def compatible_subobject_action (P : ℤ → M.Sub Unit) (n : ℕ) (f : M.toint_102.admissible_endomorphisms) : Prop := ∀ j, (P j).transform_submodule f ≤ P (j - n)

namespace compatible_subobject_action
variable {P : ℤ → M.Sub Unit} {m n : ℕ} {f g : M.toint_102.admissible_endomorphisms}

theorem mono (anti : Antitone P) (h : compatible_subobject_action P m f) (hmn : m ≤ n) : compatible_subobject_action P n f :=
  fun j => (h j).trans (anti (by omega))

theorem tendsto_of_flat_valuation_transfer : compatible_subobject_action P 0 1 := fun j => by rw [(P j).transform_submodule_one, Nat.cast_zero, sub_zero]

theorem exists_bounded_local_ideal_expansion : compatible_subobject_action P n 0 := fun j => (P j).transform_zero.trans_le bot_le

theorem add (hf : compatible_subobject_action P n f) (hg : compatible_subobject_action P n g) : compatible_subobject_action P n (f + g) :=
  fun j => ((P j).transform_add_le_sup f g).trans (sup_le (hf j) (hg j))

theorem smul (c : K) (hf : compatible_subobject_action P n f) : compatible_subobject_action P n (c • f) := fun j => by
  rintro _ ⟨x, hx, rfl⟩
  exact (P (j - n)).1.smul_mem c (hf j ⟨x, hx, rfl⟩)

theorem mul (hf : compatible_subobject_action P m f) (hg : compatible_subobject_action P n g) : compatible_subobject_action P (m + n) (f * g) := fun j => by
  rw [(P j).transform_submodule_mul, show j - ((m + n : ℕ) : ℤ) = j - n - m by push_cast; ring]
  exact (int_102.Sub.transform_submodule_mono f (hg j)).trans (hf (j - n))
end compatible_subobject_action

variable (G : SquareSummableGrading M) {P : ℤ → M.Sub Unit}

theorem compatible_action_finset_sum {n : ℕ} {J : Type} (s : Finset J) {f : J → ℤ → K} (h : ∀ a ∈ s, compatible_subobject_action P n (G.fif_100 (f a))) :
    compatible_subobject_action P n (G.fif_100 (∑ a ∈ s, f a)) := by
  have h0 : G.fif_100 0 = 0 := by simpa using G.family_map_smul 0 0
  exact Finset.sum_induction f (fun g => compatible_subobject_action P n (G.fif_100 g))
    (fun a b ha hb => G.family_bound_add_2 a b ▸ ha.add hb) (h0 ▸ compatible_subobject_action.exists_bounded_local_ideal_expansion) h

theorem integer_coeff_zero (a b : ℤ) : integer_indexed_coefficients K a b 0 = 1 :=
  funext fun i => by delta integer_indexed_coefficients; simp

theorem integer_coeff_succ (n : ℕ) : integer_indexed_coefficients K (-1) 0 (n + 1) = integer_indexed_coefficients K (-1) (-1) n + integer_indexed_coefficients K (-1) (-1) (n + 1) :=
  funext fun i => by
    delta integer_indexed_coefficients
    simp only [Pi.add_apply]
    rw [show -1 * i + 0 = -1 * i + -1 + 1 by ring, Ring.choose_succ_succ, Int.cast_add]

theorem integer_coefficient_convolution (n : ℕ) : integer_indexed_coefficients K 1 1 (n + 1) =
    (-1 : K) • ∑ a ∈ Finset.range (n + 1), integer_indexed_coefficients K 1 1 a * integer_indexed_coefficients K (-1) (-1) (n + 1 - a) := funext fun i => by
  have v := Ring.add_choose_eq (R := ℤ) (r := 1 * i + 1) (s := -1 * i + -1) (n + 1) (Commute.all _ _)
  rw [show 1 * i + 1 + (-1 * i + -1) = 0 by ring, Ring.choose_zero_succ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Ring.choose (1 * i + 1) a * Ring.choose (-1 * i + -1) b),
    Finset.sum_range_succ, Nat.sub_self, Ring.choose_zero_right, mul_one] at v
  delta integer_indexed_coefficients
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, smul_eq_mul]
  rw [eq_neg_of_add_eq_zero_right v.symm]
  push_cast
  ring

theorem integer_coefficients_family_condition (anti : Antitone P) (h : ∀ n, compatible_subobject_action P n (G.fif_100 (integer_indexed_coefficients K (-1) (-1) n))) (n : ℕ) :
    compatible_subobject_action P n (G.fif_100 (integer_indexed_coefficients K (-1) 0 n)) := by
  cases n with
  | zero => rw [integer_coeff_zero, G.finite_family_bound_one]; exact compatible_subobject_action.tendsto_of_flat_valuation_transfer
  | succ n => rw [integer_coeff_succ, G.family_bound_add_2]; exact ((h n).mono anti n.le_succ).add (h (n + 1))

theorem compatible_action_integer_coefficient (h : ∀ n, compatible_subobject_action P n (G.fif_100 (integer_indexed_coefficients K (-1) (-1) n))) (n : ℕ) :
    compatible_subobject_action P n (G.fif_100 (integer_indexed_coefficients K 1 1 n)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [integer_coeff_zero, G.finite_family_bound_one]; exact compatible_subobject_action.tendsto_of_flat_valuation_transfer
    | succ n =>
      rw [integer_coefficient_convolution, G.family_map_smul]
      refine compatible_subobject_action.smul _ (compatible_action_finset_sum G _ fun a ha => ?_)
      have ha := Finset.mem_range.1 ha
      have := (ih a (by omega)).mul (h (n + 1 - a))
      rwa [Nat.add_sub_cancel' (by omega : a ≤ n + 1), ← G.map_pointwise_mul] at this

end Ari_102.PrimeLocalAnalysis.MatrixSubmodules_1
