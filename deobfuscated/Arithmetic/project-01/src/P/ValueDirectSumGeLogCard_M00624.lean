module

public import P.SiegelValueLeOfPolynomialMap_M86327
public import P.HolomorphicBoundOfPolynomialMul_M19270
import P.DyadicPowerLeRpow_M43769
import P.ExistsBoundedIndexSpanningFamily_M29854

@[expose] public section

open Finset Filter Topology

namespace Ari_102

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace MonotoneTensorFunctional
variable {P : Type} (F : MonotoneTensorFunctional P)

theorem value_direct_sum_ge_log_card {M : Type} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) (y : V → P) (S : Finset V)
    (hS : S.Nonempty) {s : ℝ} (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (is_term_eval_section (T m) y)) (m₀ : M) :
    s + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (is_term_eval_section (fun z : ∀ v, X v × M => ∑ m, if (∀ u ∈ S, (z u).2 = m) ∧ (∀ u ∉ S, (z u).2 = m₀)
        then T m fun v => (z v).1 else 0) y) := by
  have : Nonempty M := ⟨m₀⟩
  refine (ProjectiveKobayashiChain.weight_log_card_le_value F T y hS h).trans
    (F.exists_residue_specialization (BasedComparisonFamily.sub' (fun v a => (a.1, if v ∈ S then a.2 else m₀)) fun z => ?_) y)
  refine sum_congr rfl fun m _ => if_congr ?_ rfl rfl
  exact ⟨fun hz => ⟨fun u hu => (ite_eq_left hu).trans (hz u hu), fun u hu => ite_eq_right hu⟩,
    fun hz u hu => (ite_eq_left hu).symm.trans (hz.1 u hu)⟩

private theorem weight_insert_difference (y : V → P) {S A : Finset V} (hS : S.Nonempty) (hSA : S ⊆ A) (q : V) :
    ProjectiveKobayashiChain.finset_weight F y (insert q A) - ProjectiveKobayashiChain.finset_weight F y A ≤ ProjectiveKobayashiChain.finset_weight F y (insert q S) - ProjectiveKobayashiChain.finset_weight F y S := by
  have hc : ∀ z : V → Bool, finite_product_integrality A z ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, z u = z v :=
    fun z hz u hu v wed_100 => by_contra fun h => hz (ite_eq_right fun h' => h (h' u (hSA hu) v (hSA wed_100)))
  have h1 := F.tensor_value_of_common_color (finite_product_integrality (A := Bool) A) y S hS (fun _ a => a) hc q
  have h2 := le_trans (F.exists_residue_specialization (S := finite_product_integrality (A := Bool) (insert q A)) (BasedComparisonFamily.sub' (fun _ a => (a, a)) fun z => by
    simp only [finite_product_integrality, ← ite_and]
    congr 1
    refine propext ⟨fun hz => ⟨fun u hu => hz u (mem_insert_of_mem (hSA hu)) q (mem_insert_self ..),
      fun u hu v wed_100 => hz u (mem_insert_of_mem hu) v (mem_insert_of_mem wed_100)⟩, fun hz => ?_⟩
    obtain ⟨o, ho⟩ := hS
    have hq : ∀ u ∈ insert q A, z u = z q :=
      (forall_mem_insert ..).2 ⟨rfl, fun u hu => (hz.2 u hu o (hSA ho)).trans (hz.1 o ho)⟩
    exact fun u hu v wed_100 => (hq u hu).trans (hq v wed_100).symm) y) h1
  rw [F.eval_section_val, F.eval_section_val] at h2
  have exh_100 : 0 < Real.log (Fintype.card Bool) := Real.log_pos (by simp)
  refine le_of_mul_le_mul_right ?_ exh_100
  unfold ProjectiveKobayashiChain.finset_weight
  linarith

theorem weight_submodular (y : V → P) (S T : Finset V) (h : (S ∩ T).Nonempty) :
    (F.g fun v : (S ∪ T : Finset V) => y v) + (F.g fun v : (S ∩ T : Finset V) => y v) ≤
      (F.g fun v : S => y v) + F.g fun v : T => y v := by
  have key : ∀ B : Finset V, ProjectiveKobayashiChain.finset_weight F y (B ∪ S) - ProjectiveKobayashiChain.finset_weight F y S ≤
      ProjectiveKobayashiChain.finset_weight F y (B ∪ S ∩ T) - ProjectiveKobayashiChain.finset_weight F y (S ∩ T) := fun B => by
    induction B using Finset.induction_on with
    | empty => simp
    | insert q B _ ih =>
      have := F.weight_insert_difference y (h.mono (subset_union_right (s₁ := B)))
        (union_subset_union_right (inter_subset_left (s₂ := T))) q
      rw [insert_union, insert_union]
      linarith
  have hT := key T
  rw [union_comm T S, union_eq_left.2 (inter_subset_right (s₁ := S))] at hT
  unfold ProjectiveKobayashiChain.finset_weight at hT
  linarith

theorem twice_weight_le_perimeter (a b c : P) : 2 * F.g ![a, b, c] ≤ F.d a b + F.d b c + F.d c a := by
  have hper : 0 ≤ F.d a b + F.d b c + F.d c a :=
    add_nonneg (add_nonneg (F.degree_nonneg_of_frame ..) (F.degree_nonneg_of_frame ..)) (F.degree_nonneg_of_frame ..)
  refine ProjectiveKobayashiChain.le_of_forall_nat_mul_le_add (c := F.d a b + F.d b c + F.d c a) fun t => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℝ) + 1 = 2 ^ t :=
    ⟨2 ^ t - 1, by exact_mod_cast Nat.sub_add_cancel Nat.one_le_two_pow⟩
  have h : F.g ![a, b, c] * (2 * Real.log (k + 1)) ≤ (F.d a b + F.d b c + F.d c a) * Real.log (2 * k + 1) :=
    ProjectiveKobayashiChain.logarithmic_perimeter_bound F ![a, b, c] k
  have exh_100 : Real.log (2 * k + 1) ≤ (t + 1) * Real.log 2 := by
    have := Real.log_le_log (by positivity) (show (2 * k + 1 : ℝ) ≤ 2 ^ (t + 1) by rw [pow_succ, ← hk]; linarith)
    rwa [Real.log_pow, Nat.cast_succ] at this
  have h' := h.trans (mul_le_mul_of_nonneg_left exh_100 hper)
  rw [hk, Real.log_pow] at h'
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  linarith

end MonotoneTensorFunctional

end Ari_102
