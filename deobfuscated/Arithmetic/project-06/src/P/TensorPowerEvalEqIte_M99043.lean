module

public import P.NonnegOfInvariantApproximation_M05191
public import P.WronskianValuationBounds_M33991

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteProduct
open Flat (half_support_integral)
variable {V P A B : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

open Classical in
theorem tensor_power_eval_eq_ite (T : (∀ v, X v) → ℚ) (a₀ : A) (z : ∀ p : V × A, X p.1) :
    tensor_power_eval T A z = if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [tensor_power_eval, sum_eq_single fun v => z (v, a₀)]
  · exact if_congr Prod.forall rfl rfl
  · exact fun x _ hx => ite_eq_right fun hz => hx (funext fun v => (hz (v, a₀)).symm)
  · simp

def rational_functional_value (h : V × A → P) (T : (∀ v, X v) → ℚ) (x : P → ∀ v, X v) : ℚ := tensor_power_eval T A fun p => x (h p) p.1

theorem rational_functional_ne_zero [Nonempty A] (h : V × A → P) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : rational_functional_value h T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun _ => x, ?_⟩
  simpa [rational_functional_value, tensor_power_eval_eq_ite T (Classical.arbitrary A)] using hx

theorem tensor_pullback_le {Q : Type} (F : MonotoneTensorFunctional Q) [Fintype A] [DecidableEq A] [Nonempty A] [Fintype P] [DecidableEq P]
    (h : V × A → P) (T : (∀ v, X v) → ℚ) (y : P → Q) :
    F.val (is_term_eval_section (tensor_power_eval T A) (y ∘ h)) ≤ F.val (is_term_eval_section (rational_functional_value h T) y) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hσ : ∀ p v, ∃ s : A, ∀ a, h (v, a) = p → h (v, s) = p := fun p v => by
    by_cases hp : ∃ a, h (v, a) = p
    · exact ⟨hp.choose, fun _ _ => hp.choose_spec⟩
    · exact ⟨a₀, fun a ha => (hp ⟨a, ha⟩).elim⟩
  choose σ hσ using hσ
  rw [← F.push']
  refine F.exists_residue_specialization (BasedComparisonFamily.fg_adjoin_and_is_transcendence_basis (fun p x => if ∀ v a, h (v, a) = p → x (v, a) = x (v, σ p v) then 1 else 0)
    (fun p x v => x (v, σ p v)) fun z => ?_) y
  rw [Fintype.prod_boole]
  by_cases hz : ∀ p v a, h (v, a) = p → z p (v, a) = z p (v, σ p v)
  · rw [ite_eq_left hz, one_mul]
    exact congrArg (tensor_power_eval T A) (funext fun p => hz _ p.1 p.2 rfl)
  · rw [ite_eq_right hz, zero_mul, push, tensor_power_eval_eq_ite T a₀]
    refine ite_eq_right fun szp_100 => hz fun p v a ha => ?_
    have h1 := szp_100 v a
    have h2 := szp_100 v (σ p v)
    rw [ha] at h1
    rw [hσ p v a ha] at h2
    exact h1.trans h2.symm

open Pointwise in
theorem universal_witt_lift_sum {K : B → Set double_block_equiv} (hK : ∀ b, (K b).Finite) (eva_108 : ∀ b, (K b).Nonempty) (s : Finset B) :
    witt_lift_binary_variable_weight (∑ b ∈ s, K b) = ∑ b ∈ s, witt_lift_binary_variable_weight (K b) := by
  classical
  have hsum : ∀ s : Finset B, (∑ b ∈ s, K b).Finite ∧ (∑ b ∈ s, K b).Nonempty := fun s =>
    sum_induction K (fun S => S.Finite ∧ S.Nonempty) (fun _ _ h h' => ⟨h.1.add h'.1, h.2.add h'.2⟩)
      ⟨Set.finite_zero, Set.zero_nonempty⟩ fun b _ => ⟨hK b, eva_108 b⟩
  induction s using Finset.induction_on with
  | empty => exact singleton_content_eq_zero 0
  | insert b s hb ih =>
    rw [sum_insert hb, sum_insert hb, universal_witt_lift_add (hK b).isBounded (hsum s).1.isBounded (eva_108 b) (hsum s).2, ih]

abbrev node_fiber_index (node : A → B) : Type := ∀ b, {a // node a = b}

theorem nonempty_of_surjective_node {node : A → B} (hn : Function.Surjective node) : Nonempty (node_fiber_index node) :=
  ⟨fun b => ⟨(hn b).choose, (hn b).choose_spec⟩⟩

open Pointwise in
theorem half_support_sum [Fintype A] [Fintype B] [DecidableEq B] {node : A → B} (hn : Function.Surjective node)
    (pos : A → double_block_equiv) : half_support_integral (fun a : node_fiber_index node => ∑ b, pos (a b)) = ∑ b, witt_lift_binary_variable_weight (recursive_specialization node pos b) := by
  rw [half_support_integral_eq_range, ← universal_witt_lift_sum (K := recursive_specialization node pos) (fun b => (Set.toFinite _).image _)
    fun b => ⟨_, _, (hn b).choose_spec, rfl⟩]
  refine congrArg witt_lift_binary_variable_weight (Set.ext fun p => ?_)
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun b => pos (a b), fun b => ⟨a b, (a b).2, rfl⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    choose a ha hpos using hg
    exact ⟨fun b => ⟨a b, ha b⟩, sum_congr rfl fun b _ => hpos b⟩

theorem fiber_value_bound (G : Flat) [Fintype A] [Fintype P] [DecidableEq P] [DecidableEq A] [DecidableEq B]
    {M : Type} [Fintype M] [DecidableEq M] {node : A → B} (hn : Function.Surjective node) (y : P → double_block_equiv)
    (pos : A → double_block_equiv) (b : B) :
    G.val (is_term_eval_section (finite_product_integrality (A := M) (({a | node a = b} : Finset A).map .inr)) (Sum.elim y pos)) =
      witt_lift_binary_variable_weight (recursive_specialization node pos b) * Real.log (Fintype.card M) := by
  have : Nonempty (({a | node a = b} : Finset A).map (Function.Embedding.inr (α := P))) :=
    ⟨⟨_, mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, (hn b).choose_spec⟩)⟩⟩
  rw [G.eval_section_val, G.eval_eq_half_support_integral, half_support_integral_eq_range]
  congr 2
  ext p
  simp [recursive_specialization]

theorem average_value_bound (G : Flat) {ι : Type} [Fintype ι] [Nonempty ι] (T : (∀ v, X v) → ℚ) (y : ι → V → double_block_equiv)
    (o : ι → double_block_equiv) (multiindex_coefficient : V → double_block_equiv) (hm : ∀ v, ∑ i, (y i v - o i) = (Fintype.card ι : ℝ) • multiindex_coefficient v) :
    Fintype.card ι * G.val (is_term_eval_section T multiindex_coefficient) ≤ ∑ i, G.val (is_term_eval_section T (y i)) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := (G.convex_on_evaluation T).map_sum_le (t := univ) (w := fun _ => (Fintype.card ι : ℝ)⁻¹)
    (p := fun i v => y i v + -o i) (fun _ _ => by positivity) (by simp [hN.ne']) fun _ _ => trivial
  have h_loc_21451 : ∑ i, (Fintype.card ι : ℝ)⁻¹ • (fun v => y i v + -o i) = multiindex_coefficient := funext fun v => by
    simp only [Finset.sum_apply, Pi.smul_apply, ← smul_sum, ← sub_eq_add_neg, hm, smul_smul,
      inv_mul_cancel₀ hN.ne', one_smul]
  have trace_bound_of_entry_bounds : ∀ i, G.val (is_term_eval_section T fun v => y i v + -o i) = G.val (is_term_eval_section T (y i)) := fun i =>
    G.base_estimate_of_norm_transform (is_term_eval_section T (y i)) _
  simp only [h_loc_21451, trace_bound_of_entry_bounds, smul_eq_mul, ← mul_sum] at h
  rwa [le_inv_mul_iff₀ hN] at h

end Ari_102.FiniteConfigurations.FiniteProduct
