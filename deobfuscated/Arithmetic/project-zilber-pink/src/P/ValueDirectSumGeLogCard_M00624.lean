module

public import P.SiegelValueLeOfPolynomialMap_M86327
public import P.HolomorphicBoundOfPolynomialMul_M19270
import P.DyadicPowerLeRpow_M43769
import P.ExistsBoundedIndexSpanningFamily_M29854
import P.PrimeIdealExtensionStep_M44361

@[expose] public section

open Finset Filter Topology

namespace Ari_102

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

namespace MonotoneTensorFunctional
variable {P : Type} (F : MonotoneTensorFunctional P)

theorem value_direct_sum_ge_log_card {M : Type} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) (y : V → P)
    (S : Finset V) (hS : S.Nonempty) {s : ℝ} (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (is_term_eval_section (T m) y))
    (m₀ : M) :
    s + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (is_term_eval_section (fun z : ∀ v, X v × M => ∑ m, if (∀ u ∈ S, (z u).2 = m) ∧ (∀ u ∉ S, (z u).2 = m₀)
        then T m fun v => (z v).1 else 0) y) := by
  have : Nonempty M := ⟨m₀⟩
  refine (ProjectiveKobayashiChain.weight_log_card_le_value F T y hS h).trans (F.mono _ _ y
    (BasedComparisonFamily.sub' (fun v a => (a.1, if v ∈ S then a.2 else m₀)) fun z => ?_) fun h0 => ?_)
  · simp +contextual [ProjectiveKobayashiChain.dyadic_power_le_rpow]
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 (h m₀).1
    have := congrFun h0 fun v => (x v, m₀)
    rw [ProjectiveKobayashiChain.dyadic_evaluation_of_constant hS T (z := fun v => (x v, m₀)) (m := m₀) fun _ _ => rfl] at this
    exact hx this

private theorem weight_insert_difference (y : V → P) {S A : Finset V} (hS : S.Nonempty) (hSA : S ⊆ A)
    (q : V) :
    ProjectiveKobayashiChain.finset_weight F y (insert q A) - ProjectiveKobayashiChain.finset_weight F y A ≤
      ProjectiveKobayashiChain.finset_weight F y (insert q S) - ProjectiveKobayashiChain.finset_weight F y S := by
  have h1 := F.tensor_value_of_common_color (M := Bool) (finite_product_integrality (A := Bool) A) y S hS (fun _ b => b)
    (fun x hx u hu v wed_100 => by
      unfold finite_product_integrality at hx
      split_ifs at hx with H
      · exact H u (hSA hu) v (hSA wed_100)
      · exact absurd rfl hx) q
  have h2 : F.val (is_term_eval_section (finite_product_integrality (A := Bool) (insert q A)) y) ≤ F.val (is_term_eval_section (fun z : V → Bool × Bool =>
      if ∀ u ∈ S, (z u).1 = (z q).2 then finite_product_integrality (A := Bool) A (fun v => (z v).1) else 0) y) := by
    refine F.mono _ _ y (BasedComparisonFamily.sub' (fun _ b => (b, b)) fun x => ?_) (finite_assignment_bound _)
    obtain ⟨s, hs⟩ := hS
    have hA := fun u (hu : u ∈ S) => hSA hu
    simp only [finite_product_integrality]
    split_ifs <;> first | rfl | grind
  rw [F.eval_section_val] at h2
  have h3 := h2.trans h1
  rw [F.eval_section_val] at h3
  simp only [Fintype.card_bool, Nat.cast_ofNat] at h3
  unfold ProjectiveKobayashiChain.finset_weight
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  linarith

theorem weight_submodular (y : V → P) (S T : Finset V) (h : (S ∩ T).Nonempty) :
    (F.g fun v : (S ∪ T : Finset V) => y v) + (F.g fun v : (S ∩ T : Finset V) => y v) ≤
      (F.g fun v : S => y v) + F.g fun v : T => y v := by
  have key : ∀ B : Finset V, ProjectiveKobayashiChain.finset_weight F y (B ∪ S) - ProjectiveKobayashiChain.finset_weight F y S ≤
      ProjectiveKobayashiChain.finset_weight F y (B ∪ (S ∩ T)) - ProjectiveKobayashiChain.finset_weight F y (S ∩ T) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert q B _ ih =>
      rw [insert_union, insert_union]
      have := F.weight_insert_difference y (A := B ∪ S) (h.mono subset_union_right)
        (union_subset_union_right inter_subset_left) q
      linarith
  have := key T
  rw [union_eq_left.2 inter_subset_right, union_comm] at this
  unfold ProjectiveKobayashiChain.finset_weight at this
  linarith

theorem twice_weight_le_perimeter (a b c : P) : 2 * F.g ![a, b, c] ≤ F.d a b + F.d b c + F.d c a := by
  refine FinitePolynomialFamilies.le_of_all_nat_mul_le_add (c := F.d a b + F.d b c + F.d c a) fun n => ?_
  have h := ProjectiveKobayashiChain.logarithmic_perimeter_bound F ![a, b, c] (2 ^ n - 1)
  change F.g ![a, b, c] * _ ≤ (F.d a b + F.d b c + F.d c a) * _ at h
  have hk : ((2 ^ n - 1 : ℕ) : ℝ) + 1 = 2 ^ n := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  have hl : Real.log (2 * ((2 ^ n - 1 : ℕ) : ℝ) + 1) ≤ (n + 1) * Real.log 2 := by
    have e : Real.log ((2 : ℝ) ^ (n + 1)) = (n + 1) * Real.log 2 := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [← e, pow_succ]
    exact Real.log_le_log (by positivity) (by linarith)
  rw [hk, Real.log_pow] at h
  have hP := add_nonneg (add_nonneg (F.degree_nonneg_of_frame a b) (F.degree_nonneg_of_frame b c)) (F.degree_nonneg_of_frame c a)
  have := mul_le_mul_of_nonneg_left hl hP
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  linarith

end MonotoneTensorFunctional

end Ari_102
