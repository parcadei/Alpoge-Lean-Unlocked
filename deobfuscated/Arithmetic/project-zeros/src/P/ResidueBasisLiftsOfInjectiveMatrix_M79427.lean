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

lemma Mie_100.on (h : Mie_100 s a) : bounded_representation_on PairedRepresentationBounds s a := by
  exact ⟨_, h, fun _ _ _ => rfl⟩

lemma bounded_representation_on.le {a' : (ι → F) → κ → F} (h : bounded_representation_on PairedRepresentationBounds s a) (hs : s ≤ s') (e : ∀ x, PairedRepresentationBounds x → a' x = a x) :
    bounded_representation_on PairedRepresentationBounds s' a' := by
  obtain ⟨Φ, hΦ, he⟩ := h
  exact ⟨Φ, growth_le_of_power_bound hΦ hs, fun x hx b => by rw [he x hx, e x hx]⟩

lemma bounded_representation_on.ext (h : bounded_representation_on PairedRepresentationBounds s a) {Ψ : (κ ⊕ μ → F) → DifferentialHeightData} (h' : differential_data_joint_weight_filtration s' Ψ)
    (e : ∀ x, PairedRepresentationBounds x → ∀ b, Ψ (Sum.elim (a x) b) = algebraic_independent_of_adjoin_eq_top (b = g x)) :
    bounded_representation_on PairedRepresentationBounds (s + s') fun x => Sum.elim (a x) (g x) := by
  obtain ⟨Φ, hΦ, he⟩ := h
  refine ⟨fun y => Φ (fun i => y (Sum.map id Sum.inl i)) * Ψ (fun j => y (.inr j)),
    joint_weight_filtration.mul (joint_weight_filtration_reindex hΦ _) (joint_weight_filtration_reindex h' _), fun x hx c => ?_⟩
  have h1 : (fun i => Sum.elim x c (Sum.map id Sum.inl i)) = Sum.elim x fun k => c (.inl k) := by
    funext i; cases i <;> rfl
  have hc : c = Sum.elim (fun k => c (.inl k)) fun m => c (.inr m) := (Sum.elim_comp_inl_inr c).symm
  simp only [h1, he x hx]
  by_cases h2 : (fun k => c (.inl k)) = a x
  · rw [indicator_eq_one_of_true h2, one_mul]
    conv_lhs => rw [show (fun j => Sum.elim x c (Sum.inr j)) = c from rfl, hc, h2, e x hx]
    conv_rhs => rw [hc, h2]
    exact indicator_congr ⟨fun h => by rw [h], fun h => funext fun m => congrFun h (.inr m)⟩
  · rw [indicator_eq_zero_of_not h2, zero_mul, indicator_eq_zero_of_not]
    rintro rfl; exact h2 rfl

lemma bounded_representation_on.paired_representation_sum (h : bounded_representation_on PairedRepresentationBounds s a) {f : (κ → F) → μ → F} (h' : Mie_100 s' f) (e : ∀ x, PairedRepresentationBounds x → g x = f (a x)) :
    bounded_representation_on PairedRepresentationBounds (s + s') fun x => Sum.elim (a x) (g x) := by
  exact h.ext h' fun x hx b => by rw [e x hx]; rfl

lemma bounded_representation_on.proj [Fintype κ] [Fintype μ] (h : bounded_representation_on PairedRepresentationBounds s a) (r : μ → κ) :
    bounded_representation_on PairedRepresentationBounds (card κ + (s + card μ)) fun x k => a x (r k) := by
  obtain ⟨Φ, hΦ, he⟩ := h
  have H := joint_weight_sum (B := κ) (joint_weight_filtration.mul (joint_weight_filtration_reindex hΦ (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr))
    (joint_weight_eq_indicator (K := μ) (f := fun z k => z (.inl (.inr k))) (g := fun z k => z (.inr (r k)))
      (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)))
  refine ⟨_, H, fun x hx c => ?_⟩
  refine (Finset.sum_congr rfl fun b _ => ?_).trans (sum_indicator_eq_mul (a x) fun b => (algebraic_independent_of_adjoin_eq_top (c = fun k => b (r k)) : DifferentialHeightData))
  have h1 : (fun i => Sum.elim (Sum.elim x c) b (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr i)) =
      Sum.elim x b := by funext i; cases i <;> rfl
  simp only [h1, he x hx b]; rfl

lemma bounded_representation_on.bounded_height_family_estimate {Q D K V Z : Type} [Fintype Q] [Fintype D] [Fintype K] [Fintype V] {N q σ : ℕ} (h : bounded_representation_on PairedRepresentationBounds s a)
    (triple_iterate_le_of_ack_bound : (κ → F) → Q → K → F) (mul_ad_eq_zero_of_weights : (κ → F) → D → K → F) (exists_orbit_parameters : (κ → F) → D → V → F)
    (lq : ∀ j k, depends_on_one_coordinate (triple_iterate_le_of_ack_bound · j k)) (ld : ∀ j k, depends_on_one_coordinate (mul_ad_eq_zero_of_weights · j k)) (lv : ∀ j k, depends_on_one_coordinate (exists_orbit_parameters · j k))
    {key : Z → K → F} (hlo_102 : key.Injective) (val : (ι → F) → Z → V → F) (pairing_condition_of_abs_det_le : (ι → F) → Q → Z)
    (conjugate_matrix_action_bound : (ι → F) → D → Z) (e1 : ∀ x, PairedRepresentationBounds x → ∀ j, triple_iterate_le_of_ack_bound (a x) j = key (pairing_condition_of_abs_det_le x j))
    (e2 : ∀ x, PairedRepresentationBounds x → ∀ j, mul_ad_eq_zero_of_weights (a x) j = key (conjugate_matrix_action_bound x j) ∧ exists_orbit_parameters (a x) j = val x (conjugate_matrix_action_bound x j))
    (spe_100 : ∀ x, PairedRepresentationBounds x → ∀ j, ∃ d, conjugate_matrix_action_bound x d = pairing_condition_of_abs_det_le x j) (h1 : card Q + card D ≤ N) (h2 : N ≤ 2 ^ σ)
    (h3 : card K + card V + 1 ≤ q) (h4 : σ + 1 ≤ q) (h5 : 1000 ≤ q) :
    bounded_representation_on PairedRepresentationBounds (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Q × V => val x (pairing_condition_of_abs_det_le x p.1) p.2 := by
  classical
  refine h.ext (Ψ := fun y => algebraic_independent_of_adjoin_eq_top (∀ j j' : Q ⊕ D,
      Sum.elim (triple_iterate_le_of_ack_bound fun i => y (.inl i)) (mul_ad_eq_zero_of_weights fun i => y (.inl i)) j =
        Sum.elim (triple_iterate_le_of_ack_bound fun i => y (.inl i)) (mul_ad_eq_zero_of_weights fun i => y (.inl i)) j' →
      Sum.elim (fun (sec_103 : Q) v => y (.inr (sec_103, v))) (exists_orbit_parameters fun i => y (.inl i)) j =
        Sum.elim (fun (sec_103 : Q) v => y (.inr (sec_103, v))) (exists_orbit_parameters fun i => y (.inl i)) j')) ?_ ?_
  · refine growth_le_of_power_bound (coordinate_field_cons _ (Q ⊕ D) K V σ _ _ (by rw [Fintype.card_sum]; omega) ?_ ?_) ?_
    · rintro (j | j) k
      · exact (lq j k).exists_polynomial_lift_with_support _
      · exact (ld j k).exists_polynomial_lift_with_support _
    · rintro (j | j) k
      · exact depends_on_one_coordinate.exists_complex_lattice_realization _
      · exact (lv j k).exists_polynomial_lift_with_support _
    · rw [Fintype.card_sum]
      calc 1000 * (card Q + card D) * (card K + card V + 1) * (σ + 1) ^ 2
          ≤ q * N * q * q ^ 2 := by gcongr
        _ = N * q ^ 4 := by ring
  · intro x hx b
    have hz : ∀ j : Q ⊕ D, Sum.elim (triple_iterate_le_of_ack_bound (a x)) (mul_ad_eq_zero_of_weights (a x)) j = key (Sum.elim (pairing_condition_of_abs_det_le x) (conjugate_matrix_action_bound x) j) := by
      rintro (j | j)
      · exact e1 x hx j
      · exact (e2 x hx j).1
    apply indicator_congr
    simp only [Sum.elim_inl, Sum.elim_inr, hz, hlo_102.eq_iff]
    constructor
    · intro H
      funext ⟨j, v⟩
      obtain ⟨d, hd⟩ := spe_100 x hx j
      have := congrFun (H (.inl j) (.inr d) (by simp [hd])) v
      simp only [Sum.elim_inl, Sum.elim_inr, (e2 x hx d).2] at this
      rw [this, hd]
    · rintro rfl (j | j) (j' | j') h_loc_15441 <;>
        simp only [Sum.elim_inl, Sum.elim_inr, (e2 x hx _).2] at h_loc_15441 ⊢ <;> rw [h_loc_15441]

lemma bounded_representation_on.residue_basis_lifts_of_injective_matrix [Fintype μ] (h : bounded_representation_on PairedRepresentationBounds s g) (hG : Mie_100 s' fun x (_ : Unit) => algebraic_independent_of_adjoin_eq_top (PairedRepresentationBounds x)) :
    Mie_100 (1 + (s' + (10 * s + 10 * card μ))) fun x k => algebraic_independent_of_adjoin_eq_top (PairedRepresentationBounds x) * g x k := by
  obtain ⟨Φ, hΦ, he⟩ := h
  have H := Mie_100.use (hG.exists_polynomial_lift_with_support (Sum.inl : ι → ι ⊕ μ))
    (joint_weight_filtration_ite (b := fun z : (ι ⊕ μ) ⊕ Unit → F => z (.inr ())) (depends_on_one_coordinate.exists_complex_lattice_realization _) (joint_weight_filtration_reindex hΦ Sum.inl)
      (joint_weight_eq_indicator (K := μ) (f := fun z k => z (.inl (.inr k))) (g := fun _ _ => 0) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)
        (fun _ => depends_on_one_coordinate.const _)))
  refine joint_weight_filtration_congr (growth_le_of_power_bound H (by simp)) fun y => ?_
  have hy : y = Sum.elim (fun i => y (.inl i)) fun k => y (.inr k) := (Sum.elim_comp_inl_inr y).symm
  by_cases hg : PairedRepresentationBounds fun i => y (.inl i)
  · simp only [Sum.elim_inr, Sum.elim_inl, indicator_eq_one_of_true hg, ↓reduceIte, one_mul]
    conv_rhs => rw [hy]
    rw [he _ hg]
  · simp only [Sum.elim_inr, Sum.elim_inl, indicator_eq_zero_of_not hg, zero_mul]
    rfl

lemma Mie_100.weight_indicator_complexity_bound {J : Type} [Fintype J] {w : ℕ} (n : ℕ) {act : (ι → F) → J → F} (ha : ∀ j, depends_on_one_coordinate (act · j))
    (blo_104 : card J < 2 ^ w) : Mie_100 (20 * (card J + 1) * (w + 1)) fun x (_ : Unit) => algebraic_independent_of_adjoin_eq_top (wt (act x) ≤ n) := by
  have hct : ∀ x t, matrix_reduction_of_auxiliary_bounds (act x · = 1) t < 2 ^ w := fun x t =>
    (Finset.card_le_univ _).trans_lt (by simpa using blo_104)
  have hwt : ∀ x, wt (act x) ≤ card J := fun x => (Finset.card_le_univ _).trans (by simp)
  have H := joint_weight_of_graph (B := Fin (card J + 1) × Fin w)
    (p := fun z : (ι ⊕ Unit) ⊕ (Fin (card J + 1) × Fin w) → F => (∀ t, integral_field_realization_norm_of_coords (fun i => z (.inr (t, i))) = matrix_reduction_of_auxiliary_bounds (act (fun i => z (.inl (.inl i))) · = 1) t) ∧
      (z (.inl (.inr ())) = 1 ↔ integral_field_realization_norm_of_coords (fun i => z (.inr (Fin.last _, i))) < integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero w (min n (card J))) ∨
        integral_field_realization_norm_of_coords (fun i => z (.inr (Fin.last _, i))) = integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero w (min n (card J))) ∧ (1 : F) = 1))
    (joint_weight_filtration_and (joint_weight_of_coordinate_dependence (fun j => (ha j).exists_polynomial_lift_with_support _) fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _)
      (h_arg_4220.carry_predicate_weight_bound w (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (fun _ => depends_on_one_coordinate.const _) (depends_on_one_coordinate.const _) (depends_on_one_coordinate.exists_complex_lattice_realization _)))
    (fun (y : ι ⊕ Unit → F) inu_100 => valuation_nat_cast_eq_one_of_ne_zero w (matrix_reduction_of_auxiliary_bounds (act (fun i => y (.inl i)) · = 1) inu_100.1) inu_100.2)
    (q := fun y : ι ⊕ Unit → F => (fun k => y (.inr k)) = fun _ => algebraic_independent_of_adjoin_eq_top (wt (act fun i => y (.inl i)) ≤ n)) ?_
  · refine growth_le_of_power_bound H ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  · intro y b
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hb : (∀ t, integral_field_realization_norm_of_coords (fun i => b (t, i)) = matrix_reduction_of_auxiliary_bounds (act (fun i => y (.inl i)) · = 1) t) ↔
        b = fun inu_100 => valuation_nat_cast_eq_one_of_ne_zero w (matrix_reduction_of_auxiliary_bounds (act (fun i => y (.inl i)) · = 1) inu_100.1) inu_100.2 := by
      constructor
      · intro H; funext ⟨t, i⟩; rw [← tuple_eq_of_code (H t)]
      · rintro rfl t; exact decode_encode_of_lt_two_pow (hct (fun i => y (.inl i)) t)
    rw [← hb]
    refine and_congr_right fun H => ?_
    have hl : integral_field_realization_norm_of_coords (fun i => b (Fin.last _, i)) = wt (act fun i => y (.inl i)) := by
      rw [H, Fin.val_last, reduction_eq_filter_card]; unfold wt; convert rfl
    have key : wt (act fun i => y (.inl i)) < min n (card J) ∨ wt (act fun i => y (.inl i)) = min n (card J) ↔
        wt (act fun i => y (.inl i)) ≤ n := by have := hwt (fun i => y (.inl i)); omega
    simp only [hl, decode_encode_of_lt_two_pow ((min_le_right _ _).trans_lt blo_104), and_true, key]
    constructor
    · intro h2; funext u; cases u
      by_cases hp : wt (act fun i => y (.inl i)) ≤ n
      · rw [indicator_eq_one_of_true hp]; exact h2.mpr hp
      · rw [indicator_eq_zero_of_not hp]
        rcases eq_zero_or_one_2 (y (.inr ())) with h0 | h0
        · exact h0
        · exact absurd (h2.mp h0) hp
    · intro h2
      rw [show y (.inr ()) = _ from congrFun h2 (), indicator_eq_one_iff_2]

lemma Mie_100.lie_word_functional_of_index_bounds [Fintype ι] {R : Type} [Fintype R] (e : R ↪ ι) {scaled_pair_sum : R → Option (ℕ × Bool)} {i₀ k w : ℕ} (σ : ℕ)
    (hl : ∀ r j, scaled_pair_sum r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hw : card ι + 2 * k < 2 ^ w) :
    Mie_100 (50 * (card ι + 2 * k + 1) * (w + 1)) fun x (_ : Unit) =>
      algebraic_independent_of_adjoin_eq_top ((∀ p, (¬ ∃ r, e r = p) → x p = 0) ∧ dedekind_bound_1.Num_100 σ scaled_pair_sum fun r => x (e r)) := by
  classical
  let ControlledFiberMap : Fin k × Bool → Type := fun analytic_bound_of_sum => {r : R // scaled_pair_sum r = some (i₀ + analytic_bound_of_sum.1, analytic_bound_of_sum.2)}
  have hR : ∑ analytic_bound_of_sum, card (ControlledFiberMap analytic_bound_of_sum) ≤ card R := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
    rintro ⟨⟨j, b⟩, r, hr⟩ ⟨⟨j', b'⟩, r', hr'⟩ (h : r = r')
    subst h
    rw [hr] at hr'
    simp only [Option.some.injEq, Prod.mk.injEq, Nat.add_left_cancel_iff] at hr'
    obtain ⟨h1, rfl⟩ := hr'
    obtain rfl : j = j' := Fin.ext h1
    rfl
  have h_le_1792 : card R ≤ card ι := Fintype.card_le_of_embedding e
  have h1 : Mie_100 (∑ analytic_bound_of_sum, 20 * (card (ControlledFiberMap analytic_bound_of_sum) + 1) * (w + 1))
      fun x (analytic_bound_of_sum : Fin k × Bool) => algebraic_independent_of_adjoin_eq_top (wt (fun r : ControlledFiberMap analytic_bound_of_sum => x (e r.1)) ≤ σ) := by
    refine joint_weight_filtration_congr (joint_weight_filtration.valuation_bound_finset_prod fun analytic_bound_of_sum => joint_weight_filtration_reindex (Mie_100.weight_indicator_complexity_bound (J := ControlledFiberMap analytic_bound_of_sum) σ (act := fun x r => x (e r.1))
      (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) ((Fintype.card_subtype_le _).trans_lt (by omega)))
        (Sum.elim Sum.inl fun _ => Sum.inr analytic_bound_of_sum)) fun y => ?_
    rw [prod_indicator_eq_indicator_forall]
    exact indicator_congr ⟨fun h analytic_bound_of_sum => funext fun _ => congrFun h analytic_bound_of_sum, fun h => funext fun analytic_bound_of_sum => congrFun (h analytic_bound_of_sum) ()⟩
  let act' : (ι ⊕ (Fin k × Bool) → F) → ι ⊕ (Fin k × Bool) → F := fun z =>
    Sum.elim (fun p => if ∃ r, e r = p then 0 else z (.inl p)) fun analytic_bound_of_sum => 1 + z (.inr analytic_bound_of_sum)
  have h2 := Mie_100.weight_indicator_complexity_bound 0 (act := act') (w := w) (by
      rintro (p | analytic_bound_of_sum)
      · exact (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inl p)).map fun v => if ∃ r, e r = p then 0 else v
      · exact (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr analytic_bound_of_sum)).map (1 + ·))
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega)
  have H := Mie_100.use (h1.exists_polynomial_lift_with_support (Sum.inl : ι → ι ⊕ Unit)) (joint_weight_filtration_reindex h2
    (Sum.elim (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr) fun _ => Sum.inl (Sum.inr ())))
  have h_loc_20465 : ∀ (κ : R → F) (analytic_bound_of_sum : Fin k × Bool),
      lie_102 scaled_pair_sum κ (i₀ + analytic_bound_of_sum.1, analytic_bound_of_sum.2) = wt (fun r : ControlledFiberMap analytic_bound_of_sum => κ r.1) := by
    intro κ analytic_bound_of_sum
    unfold lie_102 wt
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1; ext r; simp [and_comm]
  have h_le_1465 : ∀ {J : Type} [Fintype J] (a : J → F), wt a ≤ 0 ↔ ∀ j, a j ≠ 1 := by
    intro J _ a; unfold wt; simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  have hei_103 : ∀ P : Prop, ¬ (1 + (algebraic_independent_of_adjoin_eq_top P : F) = 1) ↔ P := by
    intro P; by_cases hP : P
    · rw [indicator_eq_one_of_true hP]; simp only [hP, iff_true]; decide
    · rw [indicator_eq_zero_of_not hP]; simp only [hP, iff_false, not_not]; decide
  have key : ∀ x : ι → F, wt (act' (Sum.elim x fun analytic_bound_of_sum => algebraic_independent_of_adjoin_eq_top (wt (fun r : ControlledFiberMap analytic_bound_of_sum => x (e r.1)) ≤ σ))) ≤ 0 ↔
      ((∀ p, (¬∃ r, e r = p) → x p = 0) ∧ dedekind_bound_1.Num_100 σ scaled_pair_sum fun r => x (e r)) := by
    intro x
    rw [h_le_1465, Sum.forall]
    simp only [act', Sum.elim_inl, Sum.elim_inr, hei_103]
    refine and_congr (forall_congr' fun p => ?_) ?_
    · by_cases hp : ∃ r, e r = p
      · simp [hp]
      · rcases eq_zero_or_one_2 (x p) with h | h <;> simp [hp, h]
    · unfold dedekind_bound_1.Num_100
      constructor
      · rintro H ⟨m, b⟩
        by_cases hm : i₀ ≤ m ∧ m < i₀ + k
        · obtain ⟨j, rfl⟩ : ∃ j, m = i₀ + j := ⟨m - i₀, by omega⟩
          exact (h_loc_20465 (fun r => x (e r)) (⟨j, by omega⟩, b)).trans_le (H _)
        · refine le_of_eq_of_le ?_ (Nat.zero_le σ)
          unfold lie_102; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro r - ⟨hr, -⟩; exact hm (hl r _ hr)
      · intro H analytic_bound_of_sum; exact (h_loc_20465 (fun r => x (e r)) analytic_bound_of_sum).symm.trans_le (H _)
  refine joint_weight_filtration_congr (growth_le_of_power_bound H ?_) fun y => ?_
  · have hs : ∑ analytic_bound_of_sum, 20 * (card (ControlledFiberMap analytic_bound_of_sum) + 1) * (w + 1) = 20 * (∑ analytic_bound_of_sum, card (ControlledFiberMap analytic_bound_of_sum) + 2 * k) * (w + 1) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]; ring
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hs]
    nlinarith [Nat.mul_le_mul_right (w + 1) (hR.trans h_le_1792), Nat.le_mul_of_pos_right k (Nat.succ_pos w)]
  · apply indicator_congr
    simp only [funext_iff, forall_const, Sum.elim_inr, Sum.elim_inl]
    have hz : (fun i => Sum.elim y (fun analytic_bound_of_sum => algebraic_independent_of_adjoin_eq_top ((wt fun r : ControlledFiberMap analytic_bound_of_sum => y (Sum.inl (e r.1))) ≤ σ))
        (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr i)) =
        Sum.elim (fun i => y (.inl i)) fun analytic_bound_of_sum => algebraic_independent_of_adjoin_eq_top ((wt fun r : ControlledFiberMap analytic_bound_of_sum => y (Sum.inl (e r.1))) ≤ σ) := by
      funext i; cases i <;> rfl
    rw [hz, indicator_congr (key _)]
    exact ⟨fun h => h (), fun h _ => h⟩

end
end Ari_102.PolynomialEliminationData
