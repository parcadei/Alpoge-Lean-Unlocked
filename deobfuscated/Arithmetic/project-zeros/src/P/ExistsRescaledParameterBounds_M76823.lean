module
public import P.AffineRelationSystem_M35346
public import P.DerivationResidueSet_M48178

@[expose] public section

namespace Ari_102.PolynomialEliminationData.complex_pair_condition
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

variable {T η : ℕ} {ι PrimeAdicLiftingHypotheses Kv : Type}

lemma card_iterated_function_operator : card (iterated_function_operator T η) = 2 ^ T * 2 ^ η := by
  simp
lemma card_finite_scale_index : card (finite_scale_index T η) = 2 * (2 ^ T * 2 ^ η) := by
  simp; ring

private lemma depends_on_one_coordinate_inl {ι B : Type} {f : (ι → F) → F} (h : depends_on_one_coordinate f) : depends_on_one_coordinate fun y : ι ⊕ B → F => f fun i => y (.inl i) :=
  let ⟨i, φ, e⟩ := h; ⟨.inl i, φ, fun y => e _⟩
private lemma depends_on_coordinate_inr {ι B : Type} (b : B) : depends_on_one_coordinate fun y : ι ⊕ B → F => y (.inr b) := ⟨.inr b, id, fun _ => rfl⟩
private lemma constant_depends_on_one_coordinate {ι : Type} [Nonempty ι] (a : F) : depends_on_one_coordinate fun _ : ι → F => a :=
  ⟨Classical.arbitrary ι, fun _ => a, fun _ => rfl⟩

namespace TranslatedThresholdFamily
variable (G : TranslatedThresholdFamily T η) {m : (ι → F) → iterated_function_operator T η → modular_matrix_space η}
lemma signed_term_depends_on_one_coordinate (hm : ∀ i t, depends_on_one_coordinate (m · i t)) (s i t) : depends_on_one_coordinate fun x => G.signed_matrix_term s (m x) i t :=
  (hm i t).map (· + G.weighted_sum_on_count_fibre s i.1 t)
lemma mid_depends_on_one_coordinate [Nonempty ι] (hm : ∀ i t, depends_on_one_coordinate (m · i t)) (i t) : depends_on_one_coordinate fun x => G.mid (m x) i t := by
  simp only [mid_apply]
  exact depends_on_one_coordinate.depends_on_one_coordinate_dite (fun _ => hm i (G.φ t)) fun _ => ⟨Classical.arbitrary ι, fun _ => i.1 t, fun _ => rfl⟩

def exists_rescaled_parameter_bounds (col : (iterated_function_operator T η → modular_matrix_space T) → iterated_function_operator T η → modular_matrix_space η) (s : Bool) : iterated_function_operator T η → modular_matrix_space η :=
  cond s (col (G.mid (col Prod.fst))) (col Prod.fst)

lemma exists_affine_relation_system_1 (hc : finite_family_condition_3) (PrimeAdicLiftingHypotheses : Type) [Fintype PrimeAdicLiftingHypotheses] (hT : 5 ≤ T) (hη : η ≤ T) :
    ∃ m : (iterated_function_operator T η → Bool ⊕ PrimeAdicLiftingHypotheses → F) → Bool → iterated_function_operator T η → modular_matrix_space η, (∀ c, lifting_coefficient_condition c → G.AffineRelationSystem c (m c)) ∧
    ∀ (ι : Type) (c : (ι → F) → iterated_function_operator T η → Bool ⊕ PrimeAdicLiftingHypotheses → F) (o : (ι → F) → Bool → finite_scale_index T η → Option (Bool × Fin η) → F),
      (∀ j t, depends_on_one_coordinate (c · j t)) → (∀ s p t, depends_on_one_coordinate (o · s p t)) →
      joint_weight_filtration (10 ^ 16 * (2 ^ T * 2 ^ η) * (card PrimeAdicLiftingHypotheses + T) ^ 5) fun x => algebraic_independent_of_adjoin_eq_top (o x = G.derivation_relation_of_vanishing (c x) (m (c x)) ∧ lifting_coefficient_condition (c x)) := by
  obtain ⟨col, hpc, hcol⟩ := exists_modular_matrix_encoding hc (iterated_function_operator T η) PrimeAdicLiftingHypotheses (Fin T) (σ := 2 * T) (η := η)
    (by rw [card_iterated_function_operator, two_mul, pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hη))
    (by omega)
  have h_loc_2816 : ∀ c, lifting_coefficient_condition c → G.AffineRelationSystem c (G.exists_rescaled_parameter_bounds (col c)) := by
    intro c wed_100
    have h0 : IndexedClassPresentation c Prod.fst (col c Prod.fst) :=
      (hcol c _ wed_100).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2
    refine ⟨fun s i a => ?_, fun s => ?_⟩ <;> cases s
    · exact (hcol c _ wed_100).1 i a
    · exact (hcol c _ wed_100).1 i a
    · exact h0
    · exact (hcol c _ wed_100).2 _ (G.indexed_presentation_signed_false h0)
  refine ⟨fun c => G.exists_rescaled_parameter_bounds (col c), h_loc_2816, ?_⟩
  intro ι c o nonvanishing_on_closed_ball_of_frequently integral_of_derivation_valuation_bounds
  have : Nonempty ι := let ⟨i, _⟩ := nonvanishing_on_closed_ball_of_frequently 0 (.inl true); ⟨i⟩
  let f : (ι → F) → Option Bool × iterated_function_operator T η × Fin η → F := fun x b =>
    b.1.elim (lead (c x) (G.signed_matrix_term true (G.exists_rescaled_parameter_bounds (col (c x)) true)) b.2.1 b.2.2) fun s => G.exists_rescaled_parameter_bounds (col (c x)) s b.2.1 b.2.2
  have hc' : ∀ j t, depends_on_one_coordinate fun y : ι ⊕ (Option Bool × iterated_function_operator T η × Fin η) → F => c (fun i => y (.inl i)) j t :=
    fun j t => depends_on_one_coordinate_inl (nonvanishing_on_closed_ball_of_frequently j t)
  have hm : ∀ s i t, depends_on_one_coordinate fun y : ι ⊕ (Option Bool × iterated_function_operator T η × Fin η) → F => y (.inr (some s, i, t)) :=
    fun s i t => depends_on_coordinate_inr _
  have hsrc : ∀ s j t, depends_on_one_coordinate fun y : ι ⊕ (Option Bool × iterated_function_operator T η × Fin η) → F =>
      G.rational_bound_of_scaled_adjoint_pair (fun s i t => y (.inr (some s, i, t))) s j t := by
    intro s j t; cases s
    · exact constant_depends_on_one_coordinate _
    · exact G.mid_depends_on_one_coordinate (m := fun (y : ι ⊕ (Option Bool × iterated_function_operator T η × Fin η) → F) i t => y (.inr (some false, i, t))) (hm false) j t
  have h_loc_5991 : ∀ s i t, depends_on_one_coordinate fun y : ι ⊕ (Option Bool × iterated_function_operator T η × Fin η) → F =>
      G.signed_matrix_term s (fun i t => y (.inr (some s, i, t))) i t :=
    fun s => G.signed_term_depends_on_one_coordinate (m := fun (y : ι ⊕ (Option Bool × iterated_function_operator T η × Fin η) → F) i t => y (.inr (some s, i, t))) (hm s) s
  have H1 := joint_weight_filtration_forall (ι := (ι ⊕ (Option Bool × iterated_function_operator T η × Fin η))) (J := Bool) fun s => hpc (ι ⊕ (Option Bool × iterated_function_operator T η × Fin η)) (fun y => c fun i => y (.inl i))
    (fun y => G.rational_bound_of_scaled_adjoint_pair (fun s i t => y (.inr (some s, i, t))) s) (fun y i t => y (.inr (some s, i, t)))
    hc' (hsrc s) (hm s)
  have H2 := tagged_family_size_bound (ι := (ι ⊕ (Option Bool × iterated_function_operator T η × Fin η))) (M := 3 * (2 ^ T * 2 ^ η)) (k := 2 * T + 2) (b := 10 * (card PrimeAdicLiftingHypotheses + T))
    (c := fun y => c fun i => y (.inl i)) (scaled_pair_sum := fun y => G.signed_matrix_term true fun i t => y (.inr (some true, i, t)))
    (w := fun y i t => y (.inr (none, i, t))) hc' (h_loc_5991 true) (fun i t => depends_on_coordinate_inr _)
    (by rw [card_iterated_function_operator]; exact Nat.le_mul_of_pos_left _ (by norm_num))
    (by rw [pow_add, two_mul, pow_add]; nlinarith [Nat.pow_le_pow_right (n := 2) (by norm_num) hη, Nat.one_le_two_pow (n := T)])
    (by simp only [Fintype.card_fin]; omega)
  have binary_cubic_covariant := joint_weight_filtration_forall (ι := (ι ⊕ (Option Bool × iterated_function_operator T η × Fin η))) (J := Bool) fun s => coordinate_dependence_of_action (ι := (ι ⊕ (Option Bool × iterated_function_operator T η × Fin η))) (M := 3 * (2 ^ T * 2 ^ η)) (k := 2 * T + 2)
    (b := 10 * (card PrimeAdicLiftingHypotheses + T)) (act := fun y i => c (fun i => y (.inl i)) i (.inl true))
    (ν := fun y => G.slice_intersection_dimension_bound (c fun i => y (.inl i)) (fun s i t => y (.inr (some s, i, t))) s)
    (val := fun y i => correspondence_growth_conditions (cond s (G.signed_matrix_term false (fun i t => y (.inr (some false, i, t))) i) i.2)
      fun t => y (.inr (none, i, t)))
    flatten_block_vector (out := fun y => o (fun i => y (.inl i)) s) (fun i => hc' i _)
    (fun i => depends_on_one_coordinate_combination (hsrc s i) (hc' i _) (h_loc_5991 s i))
    (fun i r => depends_on_one_coordinate_pair (fun t => by cases s; exacts [constant_depends_on_one_coordinate _, h_loc_5991 false i t]) (fun t => depends_on_coordinate_inr _) r)
    (fun p t => depends_on_one_coordinate_inl (integral_of_derivation_valuation_bounds s p t)) (le_of_eq (by rw [card_iterated_function_operator, card_finite_scale_index]; ring))
    (by rw [pow_add, two_mul, pow_add]; nlinarith [Nat.pow_le_pow_right (n := 2) (by norm_num) hη, Nat.one_le_two_pow (n := T)])
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, Fintype.card_bool]; omega)
  have H := joint_weight_of_graph (q := fun x => o x = G.derivation_relation_of_vanishing (c x) (G.exists_rescaled_parameter_bounds (col (c x))) ∧ lifting_coefficient_condition (c x)) (H1.eve_100 (H2.eve_100 binary_cubic_covariant)) f ?_
  · refine H.mono ?_ fun _ => rfl
    simp only [Fintype.card_bool, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_fun,
      ZMod.card]
    have hu : card PrimeAdicLiftingHypotheses + T + 2 * T + 1 ≤ 4 * (card PrimeAdicLiftingHypotheses + T) := by omega
    have h5 : (card PrimeAdicLiftingHypotheses + T + 2 * T + 1) ^ 5 ≤ 4 ^ 5 * (card PrimeAdicLiftingHypotheses + T) ^ 5 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hu 5
    have h3 : (card PrimeAdicLiftingHypotheses + T) ^ 3 ≤ (card PrimeAdicLiftingHypotheses + T) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : η ≤ (card PrimeAdicLiftingHypotheses + T) ^ 5 :=
      hη.trans ((by omega : T ≤ card PrimeAdicLiftingHypotheses + T).trans (Nat.le_self_pow (by norm_num) _))
    rw [mul_pow]
    have iterate_two_pow_le_ack := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h5
    have a3 := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h3
    have a1 := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h1
    generalize 2 ^ T * 2 ^ η = N at iterate_two_pow_le_ack a3 a1 ⊢
    generalize (card PrimeAdicLiftingHypotheses + T + 2 * T + 1) ^ 5 = Z at iterate_two_pow_le_ack ⊢
    generalize (card PrimeAdicLiftingHypotheses + T) ^ 5 = X at iterate_two_pow_le_ack a3 a1 ⊢
    generalize (card PrimeAdicLiftingHypotheses + T) ^ 3 = Y at a3 ⊢
    nlinarith [Nat.zero_le (N * X)]
  intro x b
  constructor
  · rintro ⟨hcs, h_diff_61, aev_102⟩
    obtain ⟨hw, wed_100⟩ := leading_coordinate_iff_repr.1 h_diff_61
    have e0 : (fun i t => b (some false, i, t)) = col (c x) Prod.fst := hcs false
    have e1 : (fun i t => b (some true, i, t)) = col (c x) (G.mid fun i t => b (some false, i, t)) := hcs true
    have ht : (fun i t => b (some true, i, t)) = G.exists_rescaled_parameter_bounds (col (c x)) true := by rw [e1, e0]; rfl
    have hmp : ∀ s i t, b (some s, i, t) = G.exists_rescaled_parameter_bounds (col (c x)) s i t := by
      intro s i t; cases s
      · exact congrFun (congrFun e0 i) t
      · exact congrFun (congrFun ht i) t
    have hw' : (fun i t => b (none, i, t)) = lead (c x) (G.signed_matrix_term true (G.exists_rescaled_parameter_bounds (col (c x)) true)) := by
      rw [← ht]; exact hw
    have hwp : ∀ i t, b (none, i, t) = lead (c x) (G.signed_matrix_term true (G.exists_rescaled_parameter_bounds (col (c x)) true)) i t :=
      fun i t => congrFun (congrFun hw' i) t
    refine ⟨funext fun ⟨o', i, t⟩ => ?_, funext fun s => ?_, wed_100⟩
    · cases o' <;> simp only [f, Option.elim, hmp, hwp]
    · have hs := aev_102 s
      simp only [Sum.elim_inl, Sum.elim_inr, hmp, hwp] at hs
      exact (output_condition_iff flatten_block_vector_injective fun i j a a' e => (h_loc_2816 _ wed_100).eq_of_slice_invariant_eq s i j a a' e).1 hs
  · rintro ⟨rfl, ho, wed_100⟩
    refine ⟨fun s => by cases s <;> rfl, leading_coordinate_iff_repr.2 ⟨rfl, wed_100⟩, fun s => ?_⟩
    refine (output_condition_iff flatten_block_vector_injective fun i j a a' e => (h_loc_2816 _ wed_100).eq_of_slice_invariant_eq s i j a a' e).2 ?_
    change o x s = _
    rw [ho]
    rfl
