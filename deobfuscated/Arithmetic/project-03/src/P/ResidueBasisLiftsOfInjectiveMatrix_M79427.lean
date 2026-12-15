module

public import P.ExistsPolynomialLiftWithSupport_M32581
public import P.NumberFieldCoordinateConditions_M57404

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

def bounded_representation_on {ι κ : Type} (PairedRepresentationBounds : (ι → F) → Prop) (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  ∃ Φ : (ι ⊕ κ → F) → DifferentialHeightData, differential_data_joint_weight_filtration s Φ ∧ ∀ x, PairedRepresentationBounds x → ∀ b, Φ (Sum.elim x b) = algebraic_independent_of_adjoin_eq_top (b = g x)

variable {ι κ μ : Type} {PairedRepresentationBounds : (ι → F) → Prop} {s s' : ℕ} {a : (ι → F) → κ → F} {g : (ι → F) → μ → F}

lemma Mie_100.on (h : Mie_100 s a) : bounded_representation_on PairedRepresentationBounds s a := ⟨_, h, fun _ _ _ => rfl⟩

lemma bounded_representation_on.le {a' : (ι → F) → κ → F} (h : bounded_representation_on PairedRepresentationBounds s a) (hs : s ≤ s') (e : ∀ x, PairedRepresentationBounds x → a' x = a x) :
    bounded_representation_on PairedRepresentationBounds s' a' := by
  obtain ⟨Φ, h1, h2⟩ := h
  exact ⟨Φ, growth_le_of_power_bound h1 hs, fun x hx b => by rw [h2 x hx, e x hx]⟩

lemma bounded_representation_on.ext (h : bounded_representation_on PairedRepresentationBounds s a) {Ψ : (κ ⊕ μ → F) → DifferentialHeightData} (h' : differential_data_joint_weight_filtration s' Ψ)
    (e : ∀ x, PairedRepresentationBounds x → ∀ b, Ψ (Sum.elim (a x) b) = algebraic_independent_of_adjoin_eq_top (b = g x)) :
    bounded_representation_on PairedRepresentationBounds (s + s') fun x => Sum.elim (a x) (g x) := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, (joint_weight_filtration_reindex h1 (Sum.map id .inl)).mul (joint_weight_filtration_reindex h' .inr), fun x hx b => ?_⟩
  have e1 : (fun i => Sum.elim x b (Sum.map id Sum.inl i)) = Sum.elim x fun k => b (.inl k) := by
    funext i; cases i <;> rfl
  have e2 : (fun i => Sum.elim x b (Sum.inr i)) = Sum.elim (fun k => b (.inl k)) fun k => b (.inr k) := by
    funext i; cases i <;> rfl
  rw [e1, e2, h2 x hx]
  by_cases q : (fun k => b (.inl k)) = a x
  · rw [q, e x hx, indicator_eq_one_of_true rfl, one_mul]
    exact indicator_congr (by simp [funext_iff, ← q])
  · rw [indicator_eq_zero_of_not q, zero_mul, indicator_eq_zero_of_not fun o => q (by rw [o]; rfl)]

lemma bounded_representation_on.paired_representation_sum (h : bounded_representation_on PairedRepresentationBounds s a) {f : (κ → F) → μ → F} (h' : Mie_100 s' f) (e : ∀ x, PairedRepresentationBounds x → g x = f (a x)) :
    bounded_representation_on PairedRepresentationBounds (s + s') fun x => Sum.elim (a x) (g x) :=
  h.ext h' fun x hx b => by rw [e x hx]; rfl

lemma bounded_representation_on.proj [Fintype κ] [Fintype μ] (h : bounded_representation_on PairedRepresentationBounds s a) (r : μ → κ) :
    bounded_representation_on PairedRepresentationBounds (card κ + (s + card μ)) fun x k => a x (r k) := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, joint_weight_sum ((joint_weight_filtration_reindex h1 (Sum.map .inl id)).mul (joint_weight_eq_indicator (f := fun x k => x (.inl (.inr k)))
    (g := fun x k => x (.inr (r k))) (fun _ => .exists_complex_lattice_realization _) fun _ => .exists_complex_lattice_realization _)), fun x hx b => ?_⟩
  have e1 : ∀ u : κ → F, (fun i => Sum.elim (Sum.elim x b) u (Sum.map Sum.inl id i)) = Sum.elim x u := fun u => by
    funext i; cases i <;> rfl
  simp only [e1, h2 x hx, sum_indicator_eq_mul, Sum.elim_inl, Sum.elim_inr]

lemma bounded_representation_on.bounded_height_family_estimate {Q D K V Z : Type} [Fintype Q] [Fintype D] [Fintype K] [Fintype V] {N q σ : ℕ} (h : bounded_representation_on PairedRepresentationBounds s a)
    (triple_iterate_le_of_ack_bound : (κ → F) → Q → K → F) (mul_ad_eq_zero_of_weights : (κ → F) → D → K → F) (exists_orbit_parameters : (κ → F) → D → V → F)
    (lq : ∀ j k, depends_on_one_coordinate (triple_iterate_le_of_ack_bound · j k)) (ld : ∀ j k, depends_on_one_coordinate (mul_ad_eq_zero_of_weights · j k)) (lv : ∀ j k, depends_on_one_coordinate (exists_orbit_parameters · j k))
    {key : Z → K → F} (hlo_102 : key.Injective) (val : (ι → F) → Z → V → F) (pairing_condition_of_abs_det_le : (ι → F) → Q → Z)
    (conjugate_matrix_action_bound : (ι → F) → D → Z) (e1 : ∀ x, PairedRepresentationBounds x → ∀ j, triple_iterate_le_of_ack_bound (a x) j = key (pairing_condition_of_abs_det_le x j))
    (e2 : ∀ x, PairedRepresentationBounds x → ∀ j, mul_ad_eq_zero_of_weights (a x) j = key (conjugate_matrix_action_bound x j) ∧ exists_orbit_parameters (a x) j = val x (conjugate_matrix_action_bound x j))
    (spe_100 : ∀ x, PairedRepresentationBounds x → ∀ j, ∃ d, conjugate_matrix_action_bound x d = pairing_condition_of_abs_det_le x j) (h1 : card Q + card D ≤ N) (h2 : N ≤ 2 ^ σ)
    (h3 : card K + card V + 1 ≤ q) (h4 : σ + 1 ≤ q) (h5 : 1000 ≤ q) :
    bounded_representation_on PairedRepresentationBounds (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Q × V => val x (pairing_condition_of_abs_det_le x p.1) p.2 := by
  refine h.ext (growth_le_of_power_bound (coordinate_field_cons (κ ⊕ Q × V) (Q ⊕ D) K V σ
    (fun y => Sum.elim (triple_iterate_le_of_ack_bound fun i => y (.inl i)) (mul_ad_eq_zero_of_weights fun i => y (.inl i)))
    (fun y => Sum.elim (fun j k => y (.inr (j, k))) (exists_orbit_parameters fun i => y (.inl i))) (by simpa using h1.trans h2)
    (by rintro (j | j) k; exacts [(lq j k).exists_polynomial_lift_with_support _, (ld j k).exists_polynomial_lift_with_support _])
    (by rintro (j | j) k; exacts [.exists_complex_lattice_realization _, (lv j k).exists_polynomial_lift_with_support _])) ?_) fun x hx b => indicator_congr ?_
  · calc _ ≤ q * N * q * q ^ 2 := by rw [Fintype.card_sum]; gcongr
      _ = _ := by ring
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall, e1 x hx, (e2 x hx _).1, (e2 x hx _).2, hlo_102.eq_iff]
  constructor
  · intro H
    funext ⟨j, k⟩
    obtain ⟨d, hd⟩ := spe_100 x hx j
    simpa [hd] using congrFun ((H.1 j).2 d hd.symm) k
  · rintro rfl
    exact ⟨fun j => ⟨fun j' o => by simp [o], fun d o => by simp [o]⟩,
      fun d => ⟨fun j o => by simp [o], fun d' o => by simp [o]⟩⟩

lemma bounded_representation_on.residue_basis_lifts_of_injective_matrix [Fintype μ] (h : bounded_representation_on PairedRepresentationBounds s g) (hG : Mie_100 s' fun x (_ : Unit) => algebraic_independent_of_adjoin_eq_top (PairedRepresentationBounds x)) :
    Mie_100 (1 + (s' + (10 * s + 10 * card μ))) fun x k => algebraic_independent_of_adjoin_eq_top (PairedRepresentationBounds x) * g x k := by
  obtain ⟨Φ, h1, h2⟩ := h
  have z : differential_data_joint_weight_filtration (card μ) fun y : (ι ⊕ μ) ⊕ Unit → F => algebraic_independent_of_adjoin_eq_top ((fun k => y (.inl (.inr k))) = 0) :=
    joint_weight_eq_indicator (fun _ => .exists_complex_lattice_realization _) fun _ => .const _
  refine joint_weight_filtration_congr (growth_le_of_power_bound (Mie_100.use (hG.exists_polynomial_lift_with_support (R := ι ⊕ μ) .inl)
    (joint_weight_filtration_ite (.exists_complex_lattice_realization (.inr ())) (joint_weight_filtration_reindex h1 .inl) z)) (by simp)) fun y => ?_
  have e : (fun i => y i) = Sum.elim (fun i => y (.inl i)) fun k => y (.inr k) := by funext i; cases i <;> rfl
  simp only [Sum.elim_inl, Sum.elim_inr, indicator_eq_one_iff_2]
  by_cases q : PairedRepresentationBounds fun i => y (.inl i)
  · rw [ite_eq_left q, e, h2 _ q]; simp [q]
  · rw [ite_eq_right q]; simp [q, Pi.zero_def]

lemma Mie_100.weight_indicator_complexity_bound {J : Type} [Fintype J] {w : ℕ} (n : ℕ) {act : (ι → F) → J → F} (ha : ∀ j, depends_on_one_coordinate (act · j))
    (blo_104 : card J < 2 ^ w) : Mie_100 (20 * (card J + 1) * (w + 1)) fun x (_ : Unit) => algebraic_independent_of_adjoin_eq_top (wt (act x) ≤ n) := by
  have v : ∀ t, depends_on_one_coordinate fun x : (ι ⊕ Unit) ⊕ Fin (card J + 1) × Fin w → F => x (.inr t) := fun t => depends_on_one_coordinate.exists_complex_lattice_realization _
  have hc : ∀ (p : J → Prop) t, integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero w (matrix_reduction_of_auxiliary_bounds p t)) = matrix_reduction_of_auxiliary_bounds p t := fun p t => decode_encode_of_lt_two_pow ((card_le_univ _).trans_lt blo_104)
  have hn : integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero w (min n (card J))) = min n (card J) := decode_encode_of_lt_two_pow ((min_le_right ..).trans_lt blo_104)
  have hw : ∀ x, wt (act x) ≤ n ↔ matrix_reduction_of_auxiliary_bounds (act x · = 1) (card J) ≤ min n (card J) := fun x => by
    rw [reduction_eq_filter_card, le_min_iff, and_iff_left (card_le_univ _), wt]; congr!
  refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and (joint_weight_of_coordinate_dependence (fun j => (ha j).exists_polynomial_lift_with_support fun i => .inl (.inl i)) fun t k => v (t, k))
    (PolynomialEliminationData.h_arg_4220.carry_predicate_weight_bound w (fun k => v (.last _, k)) (fun k => depends_on_one_coordinate.const (valuation_nat_cast_eq_one_of_ne_zero w (min n (card J)) k))
      (depends_on_one_coordinate.const 1) (depends_on_one_coordinate.exists_complex_lattice_realization (.inl (.inr ()))))) (fun x p => valuation_nat_cast_eq_one_of_ne_zero w (matrix_reduction_of_auxiliary_bounds (act (fun i => x (.inl i)) · = 1) p.1) p.2)
    fun x b => ?_) (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, and_true, hn, ← le_iff_lt_or_eq, hw, funext_iff (α := Unit),
    Unique.forall_iff, eq_indicator_iff_1]
  refine ⟨fun h => ⟨funext fun p => congrFun (binary_encoding_injective ((h.1 p.1).trans (hc _ _).symm)) p.2,
    by rw [h.2, h.1]; rfl⟩, ?_⟩
  rintro ⟨rfl, h⟩
  exact ⟨fun t => hc _ t, by rw [h]; exact iff_of_eq (congrArg (· ≤ _) (hc _ _).symm)⟩

lemma Mie_100.lie_word_functional_of_index_bounds [Fintype ι] {R : Type} [Fintype R] (e : R ↪ ι) {scaled_pair_sum : R → Option (ℕ × Bool)} {i₀ k w : ℕ} (σ : ℕ)
    (hl : ∀ r j, scaled_pair_sum r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hw : card ι + 2 * k < 2 ^ w) :
    Mie_100 (50 * (card ι + 2 * k + 1) * (w + 1)) fun x (_ : Unit) =>
      algebraic_independent_of_adjoin_eq_top ((∀ p, (¬ ∃ r, e r = p) → x p = 0) ∧ dedekind_bound_1.Num_100 σ scaled_pair_sum fun r => x (e r)) := by
  have hR := Fintype.card_le_of_embedding e
  let ControlledFiberMap := fun j : Fin k × Bool => {r // scaled_pair_sum r = some (i₀ + j.1, j.2)}
  have hF : ∑ j, card (ControlledFiberMap j) ≤ card R := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
    rintro ⟨⟨j, b⟩, r, h⟩ ⟨⟨j', b'⟩, r', h'⟩ (rfl : r = r')
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans h'))
    obtain rfl : j = j' := Fin.ext (Nat.add_left_cancel h1)
    rfl
  have h1 : Mie_100 (∑ j, 20 * (card (ControlledFiberMap j) + 1) * (w + 1)) fun (x : ι → F) (j : Fin k × Bool) =>
      algebraic_independent_of_adjoin_eq_top (wt (fun r : ControlledFiberMap j => x (e r)) ≤ σ) :=
    joint_weight_filtration_congr (joint_weight_filtration.valuation_bound_finset_prod fun j => joint_weight_filtration_reindex (Mie_100.weight_indicator_complexity_bound (w := w) σ (act := fun x (r : ControlledFiberMap j) => x (e r)) (fun _ => .exists_complex_lattice_realization _)
      (by have := Fintype.card_subtype_le fun r => scaled_pair_sum r = some (i₀ + j.1, j.2); simp only [ControlledFiberMap]; omega))
      (Sum.map id fun _ => j)) fun x => by simp [prod_indicator_eq_indicator_forall, funext_iff]
  have h2 := Mie_100.weight_indicator_complexity_bound (ι := ι ⊕ Fin k × Bool) (w := w) 0 (J := ι ⊕ Fin k × Bool)
    (act := fun y => Sum.elim (fun p => if ∃ r, e r = p then 0 else y (.inl p)) fun j => y (.inr j) + 1)
    (by rintro (p | j); exacts [(depends_on_one_coordinate.exists_complex_lattice_realization _).map fun a => if ∃ r, e r = p then 0 else a, (depends_on_one_coordinate.exists_complex_lattice_realization _).map (· + 1)])
    (by simp; omega)
  refine joint_weight_filtration_congr (growth_le_of_power_bound (Mie_100.use (h1.exists_polynomial_lift_with_support (R := ι ⊕ Unit) .inl)
    (joint_weight_filtration_reindex h2 (Sum.elim (Sum.map .inl id) fun u => .inl (.inr u)))) ?_) fun y => indicator_congr ?_
  · rw [← sum_mul, ← mul_sum, sum_add_distrib]
    have := Nat.mul_le_mul_right (w + 1) (hF.trans hR)
    simp only [sum_const, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      smul_eq_mul]
    nlinarith [Nat.zero_le (k * w), Nat.zero_le (card ι * w)]
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, id]
  refine iff_of_eq (congrArg _ (funext fun _ => indicator_congr ?_))
  obtain ⟨x, hx⟩ : ∃ x : ι → F, ∀ i, y (.inl i) = x i := ⟨_, fun _ => rfl⟩
  simp only [hx]
  have c : ∀ j : Fin k × Bool, wt (fun r : ControlledFiberMap j => x (e r)) = lie_102 scaled_pair_sum (fun r => x (e r)) (i₀ + j.1, j.2) := fun j => by
    unfold wt lie_102
    refine card_bij (fun r _ => r.1) (fun r h => by simpa [r.2] using h) (fun _ _ _ _ => Subtype.ext) fun r h => ?_
    have h := (mem_filter.1 h).2
    exact ⟨⟨r, h.1⟩, by simpa using h.2, rfl⟩
  have evr_100 : ∀ a : F, ¬ a = 1 ↔ a = 0 := by decide
  have blm_100 : ∀ p : Prop, (algebraic_independent_of_adjoin_eq_top p : F) + 1 = 0 ↔ p := fun p => by by_cases p <;> simp [*]; decide
  simp only [c]
  simp only [wt, Nat.le_zero, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, evr_100, blm_100, ite_eq_left_iff]
  refine and_congr Iff.rfl ⟨fun h j => h _, fun h j => ?_⟩
  by_cases q : i₀ ≤ j.1 ∧ j.1 < i₀ + k
  · simpa [Nat.add_sub_cancel' q.1] using h (⟨j.1 - i₀, by omega⟩, j.2)
  · rw [lie_102, filter_eq_empty_iff.2 fun r _ o => q (hl r j o.1)]; simp

end
end Ari_102.PolynomialEliminationData
