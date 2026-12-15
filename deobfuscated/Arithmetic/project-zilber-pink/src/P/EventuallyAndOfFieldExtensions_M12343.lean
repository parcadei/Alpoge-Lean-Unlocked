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

lemma int_102.reindex_bounded_family (h : differential_data_joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (p x)) (e : ∀ x, P x → (p x ↔ q x)) : int_102 P s q := by
  exact ⟨_, h, fun x hx => indicator_congr (e x hx)⟩

lemma int_102.mono (h : int_102 P s q) (hs : s ≤ s') (hP : ∀ x, P' x → P x) (e : ∀ x, P' x → (q x ↔ q' x)) : int_102 P' s' q' := by
  obtain ⟨Φ, hΦ, hq⟩ := h
  exact ⟨Φ, growth_le_of_power_bound hΦ hs, fun x hx => (hq x (hP x hx)).trans (indicator_congr (e x hx))⟩

lemma int_102.eve_100 (h : int_102 P s p) (h' : int_102 (fun x => P x ∧ p x) s' q) : int_102 P (s + s') fun x => p x ∧ q x := by
  obtain ⟨Φ, hΦ, hp⟩ := h
  obtain ⟨Ψ, hΨ, hq⟩ := h'
  refine ⟨fun x => Φ x * Ψ x, hΦ.mul hΨ, fun x hx => ?_⟩
  show Φ x * Ψ x = algebraic_independent_of_adjoin_eq_top (p x ∧ q x)
  rw [hp x hx, indicator_and_1]
  by_cases h : p x
  · rw [hq x ⟨hx, h⟩]
  · simp [algebraic_independent_of_adjoin_eq_top, h]

lemma int_102.elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} (h : int_102 (fun z => P fun i => z (.inl i)) s p)
    (f : (ι → F) → B → F) (e : ∀ x b, P x → (p (Sum.elim x b) ↔ b = f x ∧ q x)) : int_102 P (card B + s) q := by
  obtain ⟨Φ, hΦ, hp⟩ := h
  refine ⟨_, joint_weight_sum hΦ, fun x hx => ?_⟩
  rw [Finset.sum_congr rfl fun b _ => hp (Sum.elim x b) hx]
  exact h_arg_4220.sum_indicator_unique (f x) fun b => e x b hx

lemma differential_height_indicator (h : differential_data_joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (P x)) {o : (ι → F) → F} (ho : depends_on_one_coordinate o) :
    differential_data_joint_weight_filtration (10 * s + 2) fun x => algebraic_independent_of_adjoin_eq_top (o x = algebraic_independent_of_adjoin_eq_top (P x)) := by
  have hb : depends_on_one_coordinate fun z : ι ⊕ Unit → F => z (.inr ()) := ⟨.inr (), id, fun _ => rfl⟩
  obtain ⟨i, ψ, hψ⟩ := ho
  have h_loc_19604 : depends_on_one_coordinate fun z : ι ⊕ Unit → F => o fun i => z (.inl i) := ⟨.inl i, ψ, fun z => hψ _⟩
  have H := joint_weight_sum (B := Unit) ((joint_weight_filtration.val h_loc_19604 hb hb fun a c _ =>
    if a = 1 then (algebraic_independent_of_adjoin_eq_top (c = 1) : DifferentialHeightData) else if c = 1 then -1 else 1).mul
      (finite_configuration_condition_holds_2 _ _ _ _ hb (joint_weight_filtration_reindex h Sum.inl)))
  refine joint_weight_filtration_congr (growth_le_of_power_bound H (by simp; omega)) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← (Equiv.funUnique Unit F).symm.sum_comp, show (Finset.univ : Finset F) = {0, 1} by decide,
    Finset.sum_pair (by decide)]
  have hei_103 : (0 : F) ≠ 1 := by decide
  rcases eq_zero_or_one_2 (o x) with h0 | h0 <;> by_cases hP : P x <;> simp [h0, hP, algebraic_independent_of_adjoin_eq_top, hei_103, hei_103.symm]

lemma lie_word_functional_mono {g : (ι → F) → κ → F} (h : Mie_100 s g) (hs : s ≤ s') : Mie_100 s' g := by
  exact growth_le_of_power_bound h hs

lemma int_102.lie_word_functional_of_graph_condition [Fintype κ] {g : (ι → F) → κ → F} (hP : differential_data_joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (P x))
    (h : int_102 (fun z : ι ⊕ κ → F => P fun i => z (.inl i)) s' fun z => (fun k => z (.inr k)) = g fun i => z (.inl i)) :
    Mie_100 (10 * (s + s' + card κ) + 3) fun x => if P x then g x else 0 := by
  obtain ⟨Ψ, hΨ, hq⟩ := h
  have hc : depends_on_one_coordinate fun z : (ι ⊕ κ) ⊕ Unit → F => z (.inr ()) := ⟨.inr (), id, fun _ => rfl⟩
  have h1 := differential_height_indicator (joint_weight_filtration_reindex hP fun i => (Sum.inl (Sum.inl i) : (ι ⊕ κ) ⊕ Unit)) hc
  have h0 : differential_data_joint_weight_filtration (card κ) fun z : (ι ⊕ κ) ⊕ Unit → F => algebraic_independent_of_adjoin_eq_top ((fun k => z (.inl (.inr k))) = fun _ => 0) :=
    joint_weight_eq_indicator (fun k => ⟨.inl (.inr k), id, fun _ => rfl⟩) fun _ => ⟨.inr (), fun _ => 0, fun _ => rfl⟩
  have H := joint_weight_sum (B := Unit) (h1.mul (joint_weight_filtration_ite hc (joint_weight_filtration_reindex hΨ Sum.inl) h0))
  unfold Mie_100
  refine joint_weight_filtration_congr (growth_le_of_power_bound H (by simp; omega)) fun z => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  simp only [Equiv.funUnique_symm_apply]
  rw [show (Finset.univ : Finset F) = {0, 1} by decide, Finset.sum_pair (by decide)]
  have hei_103 : (0 : F) ≠ 1 := by decide
  by_cases hp : P fun i => z (Sum.inl i)
  · have := hq z hp
    simp_all [algebraic_independent_of_adjoin_eq_top]
  · simp [hp, algebraic_independent_of_adjoin_eq_top, hei_103]
    rfl

variable {X PrimeAdicLiftingHypotheses Kv : Type}

def transform_compatible (T : X → PrimeAdicLiftingHypotheses → F) (r : X → F) (φ : X → X) : Prop := ∀ x y, T x = T y ∧ r x ≠ r y ↔ y = φ x

namespace transform_compatible
variable {T : X → PrimeAdicLiftingHypotheses → F} {r : X → F} {φ : X → X} (h : transform_compatible T r φ)
include h
lemma exists_weight_parity_involution (x : X) : φ (φ x) = x := by
  exact ((h (φ x) x).1 ⟨((h x _).2 rfl).1.symm, fun e => ((h x _).2 rfl).2 e.symm⟩).symm
lemma eval_ne_zero_iff_eventually (x : X) : φ x ≠ x := by
  intro e
  exact ((h x _).2 rfl).2 (by rw [e])
lemma sta_101 {x y : X} (a : T x = T y) (b : r x = r y) : x = y := by
  have hx := (h x _).2 rfl
  rw [← h.exists_weight_parity_involution x]
  exact ((h (φ x) y).1 ⟨hx.1.symm.trans a, fun e => hx.2 (b.trans e.symm)⟩).symm
end transform_compatible

lemma coordinate_dependence_reduction [Fintype X] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv] {w : ℕ} (hX : card X ≤ 2 ^ w) {T : (ι → F) → X → PrimeAdicLiftingHypotheses → F}
    {r : (ι → F) → X → F} {v o : (ι → F) → X → Kv → F} (hT : ∀ z k, depends_on_one_coordinate (T · z k)) (hr : ∀ z, depends_on_one_coordinate (r · z))
    (wed_100 : ∀ z k, depends_on_one_coordinate (v · z k)) (ho : ∀ z k, depends_on_one_coordinate (o · z k)) (φ : (ι → F) → X → X) :
    int_102 (fun x => transform_compatible (T x) (r x) (φ x)) (2000 * card X * (card PrimeAdicLiftingHypotheses + card Kv + 2) * (w + 2) ^ 2)
      fun x => ∀ z, o x z = v x (φ x z) := by
  have hct : card (X × Bool) ≤ 2 ^ (w + 1) := by
    simp only [Fintype.card_prod, Fintype.card_bool, pow_succ]; omega
  let tag : (ι → F) → X × Bool → Option PrimeAdicLiftingHypotheses → F := fun x j k =>
    k.elim (r x j.1 + bif j.2 then 1 else 0) (T x j.1)
  let val : (ι → F) → X × Bool → Kv → F := fun x j => bif j.2 then o x j.1 else v x j.1
  have h_loc_1044 : ∀ j k, depends_on_one_coordinate (tag · j k) := by
    rintro ⟨z, c⟩ (_ | k)
    · obtain ⟨i, ψ, hψ⟩ := hr z
      exact ⟨i, fun a => ψ a + bif c then 1 else 0, fun x => by simp [tag, hψ]⟩
    · exact hT z k
  have com_102 : ∀ j k, depends_on_one_coordinate (val · j k) := by
    rintro ⟨z, (_ | _)⟩ k
    · exact wed_100 z k
    · exact ho z k
  have H := coordinate_field_cons ι (X × Bool) (Option PrimeAdicLiftingHypotheses) Kv (w + 1) tag val hct h_loc_1044 com_102
  refine ⟨_, growth_le_of_power_bound H (le_of_eq (by
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_bool]; ring)), fun x hM => indicator_congr ?_⟩
  have key : ∀ z c z' c', tag x (z, c) = tag x (z', c') ↔
      T x z = T x z' ∧ r x z + (bif c then 1 else 0) = r x z' + (bif c' then 1 else 0) := by
    intro z c z' c'
    constructor
    · intro e
      exact ⟨funext fun k => congrFun e (some k), congrFun e none⟩
    · rintro ⟨e1, e2⟩
      funext k
      cases k
      exacts [e2, congrFun e1 _]
  have a1 : ∀ a b : F, a + 1 = b ↔ a ≠ b := by decide
  constructor
  · intro H z
    have hz := (hM z _).2 rfl
    simpa [val] using H (z, true) (φ x z, false) ((key ..).2 ⟨hz.1, by simpa using (a1 _ _).2 hz.2⟩)
  · rintro H ⟨z, c⟩ ⟨z', c'⟩ e
    obtain ⟨e1, e2⟩ := (key ..).1 e
    cases c <;> cases c' <;> simp only [Bool.cond_false, Bool.cond_true, add_zero] at e2
    · rw [hM.sta_101 e1 e2]
    · have : z = φ x z' := (hM z' z).1 ⟨e1.symm, (a1 _ _).1 e2.symm⟩
      simp [val, H z', ← this]
    · have : z' = φ x z := (hM z z').1 ⟨e1, (a1 _ _).1 e2⟩
      simp [val, H z, ← this]
    · rw [hM.sta_101 e1 (add_right_cancel e2)]

end
end Ari_102.PolynomialEliminationData.FiniteModularConfigurations
