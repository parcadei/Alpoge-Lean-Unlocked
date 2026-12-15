module

public import P.EtaleSolutionProductRatio_M76094

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteModularConfigurations
open Finset FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

variable {ι κ : Type} {s s' : ℕ} {P P' p q q' : (ι → F) → Prop}

def int_102 (P : (ι → F) → Prop) (s : ℕ) (q : (ι → F) → Prop) : Prop :=
  ∃ Φ : (ι → F) → DifferentialHeightData, differential_data_joint_weight_filtration s Φ ∧ ∀ x, P x → Φ x = algebraic_independent_of_adjoin_eq_top (q x)

lemma int_102.reindex_bounded_family (h : differential_data_joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (p x)) (e : ∀ x, P x → (p x ↔ q x)) : int_102 P s q :=
  ⟨_, h, fun x hx => indicator_congr (e x hx)⟩

lemma int_102.mono (h : int_102 P s q) (hs : s ≤ s') (hP : ∀ x, P' x → P x) (e : ∀ x, P' x → (q x ↔ q' x)) : int_102 P' s' q' :=
  let ⟨Φ, h1, h2⟩ := h
  ⟨Φ, growth_le_of_power_bound h1 hs, fun x hx => (h2 x (hP x hx)).trans (indicator_congr (e x hx))⟩

lemma int_102.eve_100 (h : int_102 P s p) (h' : int_102 (fun x => P x ∧ p x) s' q) : int_102 P (s + s') fun x => p x ∧ q x := by
  obtain ⟨Φ, h1, h2⟩ := h
  obtain ⟨Ψ, shifted_commutator_sandwich_eq_zero, mul_106⟩ := h'
  refine ⟨_, h1.mul shifted_commutator_sandwich_eq_zero, fun x hx => ?_⟩
  rw [h2 x hx, indicator_and_1]
  by_cases hp : p x
  · rw [mul_106 x ⟨hx, hp⟩]
  · simp [hp]

lemma int_102.elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} (h : int_102 (fun z => P fun i => z (.inl i)) s p)
    (f : (ι → F) → B → F) (e : ∀ x b, P x → (p (Sum.elim x b) ↔ b = f x ∧ q x)) : int_102 P (card B + s) q := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, joint_weight_sum h1, fun x hx => ?_⟩
  rw [← PolynomialEliminationData.h_arg_4220.sum_indicator_unique (f x) fun b => e x b hx]
  exact sum_congr rfl fun b _ => h2 _ hx

lemma differential_height_indicator (h : differential_data_joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (P x)) {o : (ι → F) → F} (ho : depends_on_one_coordinate o) :
    differential_data_joint_weight_filtration (10 * s + 2) fun x => algebraic_independent_of_adjoin_eq_top (o x = algebraic_independent_of_adjoin_eq_top (P x)) := by
  have v : depends_on_one_coordinate fun z : ι ⊕ Unit → F => z (.inr ()) := .exists_complex_lattice_realization _
  refine joint_weight_filtration_congr (growth_le_of_power_bound (joint_weight_sum ((joint_weight_filtration.val (ho.exists_polynomial_lift_with_support Sum.inl) v v fun a b _ =>
    if a = 1 then algebraic_independent_of_adjoin_eq_top (b = 1) else if b = 1 then -1 else 1).mul (finite_configuration_condition_holds_2 _ _ _ _ v (joint_weight_filtration_reindex h Sum.inl))))
    (by simp; omega)) fun x => ?_
  rw [← (Equiv.funUnique Unit F).symm.sum_comp, show (univ : Finset F) = {0, 1} from rfl, sum_pair zero_ne_one]
  rcases eq_zero_or_one_2 (o x) with a | a <;> by_cases b : P x <;> simp [a, b]

lemma lie_word_functional_mono {g : (ι → F) → κ → F} (h : Mie_100 s g) (hs : s ≤ s') : Mie_100 s' g := growth_le_of_power_bound h hs

lemma int_102.lie_word_functional_of_graph_condition [Fintype κ] {g : (ι → F) → κ → F} (hP : differential_data_joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (P x))
    (h : int_102 (fun z : ι ⊕ κ → F => P fun i => z (.inl i)) s' fun z => (fun k => z (.inr k)) = g fun i => z (.inl i)) :
    Mie_100 (10 * (s + s' + card κ) + 3) fun x => if P x then g x else 0 := by
  obtain ⟨Φ, h1, h2⟩ := h
  have v : depends_on_one_coordinate fun z : (ι ⊕ κ) ⊕ Unit → F => z (.inr ()) := .exists_complex_lattice_realization _
  refine joint_weight_filtration_congr (growth_le_of_power_bound (joint_weight_sum ((differential_height_indicator (joint_weight_filtration_reindex hP fun i => Sum.inl (Sum.inl i)) v).mul
    (joint_weight_filtration_ite v (joint_weight_filtration_reindex h1 Sum.inl) (joint_weight_eq_indicator (fun k => depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inl (Sum.inr k))) (g := fun _ => 0)
    fun _ => .const 0)))) (by simp; omega)) fun x => ?_
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  simp only [Sum.elim_inl, Sum.elim_inr, Equiv.funUnique_symm_apply, uniqueElim_const, sum_indicator_eq_mul]
  by_cases b : P fun i => x (.inl i)
  · simp [b, h2 x b]
  · simp [b]

variable {X PrimeAdicLiftingHypotheses Kv : Type}

def transform_compatible (T : X → PrimeAdicLiftingHypotheses → F) (r : X → F) (φ : X → X) : Prop := ∀ x y, T x = T y ∧ r x ≠ r y ↔ y = φ x

namespace transform_compatible
variable {T : X → PrimeAdicLiftingHypotheses → F} {r : X → F} {φ : X → X} (h : transform_compatible T r φ)
include h
lemma exists_weight_parity_involution (x : X) : φ (φ x) = x :=
  have k := (h x _).2 rfl
  ((h _ x).1 ⟨k.1.symm, k.2.symm⟩).symm
lemma eval_ne_zero_iff_eventually (x : X) : φ x ≠ x := fun e => ((h x x).2 e.symm).2 rfl
lemma sta_101 {x y : X} (a : T x = T y) (b : r x = r y) : x = y := by
  have k := (h y _).2 rfl
  rw [← h.exists_weight_parity_involution y, (h x _).1 ⟨a.trans k.1, b ▸ k.2⟩, h.exists_weight_parity_involution]
end transform_compatible

lemma coordinate_dependence_reduction [Fintype X] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv] {w : ℕ} (hX : card X ≤ 2 ^ w) {T : (ι → F) → X → PrimeAdicLiftingHypotheses → F}
    {r : (ι → F) → X → F} {v o : (ι → F) → X → Kv → F} (hT : ∀ z k, depends_on_one_coordinate (T · z k)) (hr : ∀ z, depends_on_one_coordinate (r · z))
    (wed_100 : ∀ z k, depends_on_one_coordinate (v · z k)) (ho : ∀ z k, depends_on_one_coordinate (o · z k)) (φ : (ι → F) → X → X) :
    int_102 (fun x => transform_compatible (T x) (r x) (φ x)) (2000 * card X * (card PrimeAdicLiftingHypotheses + card Kv + 2) * (w + 2) ^ 2)
      fun x => ∀ z, o x z = v x (φ x z) := by
  refine int_102.reindex_bounded_family (growth_le_of_power_bound (coordinate_field_cons ι (X × Bool) (Option PrimeAdicLiftingHypotheses) Kv (w + 1)
    (fun x z k => k.elim (r x z.1 + cond z.2 1 0) (T x z.1)) (fun x z => cond z.2 (o x z.1) (v x z.1))
    (by simp [pow_succ]; omega) ?_ ?_) (by simp; ring_nf; omega)) fun x h => ?_
  · rintro z (_ | k)
    exacts [(hr z.1).map (· + cond z.2 1 0), hT _ _]
  · rintro ⟨z, _ | _⟩ k
    exacts [wed_100 _ _, ho _ _]
  have flip : ∀ a b : F, a + 1 = b ↔ a ≠ b := by decide
  have flip' : ∀ a b : F, a = b + 1 ↔ a ≠ b := by decide
  have tag : ∀ (a b : F) (t u : PrimeAdicLiftingHypotheses → F),
      ((fun k : Option PrimeAdicLiftingHypotheses => k.elim a t) = fun k => k.elim b u) ↔ t = u ∧ a = b := fun a b t u => by
    simp only [funext_iff, Option.forall, Option.elim, and_comm]
  simp only [tag, Prod.forall, Bool.forall_bool, cond, add_zero, add_left_inj]
  simp only [flip, flip', h _ _]
  refine ⟨fun H z => ((H z).2 _).1 rfl, fun H z => ⟨fun y => ⟨fun e => ?_, fun e => ?_⟩, fun y => ⟨fun e => ?_,
    fun e => ?_⟩⟩⟩
  · rw [h.sta_101 e.1 e.2]
  · rw [H, e, h.exists_weight_parity_involution]
  · rw [H, e]
  · rw [h.sta_101 e.1 e.2]

end
end Ari_102.PolynomialEliminationData.FiniteModularConfigurations
