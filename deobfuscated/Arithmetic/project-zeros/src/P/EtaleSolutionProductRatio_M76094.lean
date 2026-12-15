module

public import P.MatrixReductionOfAuxiliaryBounds_M56743

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι κ : Type} {s s' : ℕ}


lemma coordinate_dependence_scalar_condition {K : Type} [Fintype K] {g : (ι → F) → K → F} (hg : ∀ k, depends_on_one_coordinate (g · k))
    (Φ : (K → F) → DifferentialHeightData) (hΦ : ∀ x, is_admissible_scalar (Φ x) := by h_arg_5272) :
    joint_weight_filtration (8 * 2 ^ card K) fun x => Φ (g x) := by
  exact (admissible_scalar_image K Φ hΦ).comp hg
lemma joint_weight_eq_indicator {K : Type} [Fintype K] {f g : (ι → F) → K → F} (hf : ∀ k, depends_on_one_coordinate (f · k))
    (hg : ∀ k, depends_on_one_coordinate (g · k)) :
    joint_weight_filtration (card K) fun x => algebraic_independent_of_adjoin_eq_top (f x = g x) := by
  exact (joint_weight_filtration_forall fun k => joint_weight_filtration_ternary (hf k) (hg k) (hf k) fun a b _ => a = b).mono (by simp)
    fun x => indicator_congr funext_iff.symm
lemma binary_value_succ {n} (c : Fin (n + 1) → F) : integral_field_realization_norm_of_coords c = (c 0).val + 2 * integral_field_realization_norm_of_coords fun i => c i.succ := by
  simp only [binary_encoding_eq_sum, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    pow_succ, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
lemma tuple_eq_of_code {n k} {a : Fin n → F} (h : integral_field_realization_norm_of_coords a = k) : a = valuation_nat_cast_eq_one_of_ne_zero n k := by
  subst h; exact binary_encoding_injective (decode_encode_of_lt_two_pow (binary_encoding_lt_two_pow a)).symm

lemma residual_independence_bound [Nonempty ι] {J : Type} [Fintype J] {w} {a : (ι → F) → J → Fin w → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, depends_on_one_coordinate (a · j i)) (ho : ∀ i, depends_on_one_coordinate (o · i)) :
    joint_weight_filtration (300 * (card J + 1) * (w + 1)) fun x => algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (o x) = ∑ j, integral_field_realization_norm_of_coords (a x j)) := by
  suffices H : ∀ (S : Finset J) {ι : Type} [Nonempty ι] {a : (ι → F) → J → Fin w → F}
      {o : (ι → F) → Fin w → F}, (∀ j i, depends_on_one_coordinate (a · j i)) → (∀ i, depends_on_one_coordinate (o · i)) →
      joint_weight_filtration (300 * (#S + 1) * (w + 1)) fun x => algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (o x) = ∑ j ∈ S, integral_field_realization_norm_of_coords (a x j)) by
    simpa using H univ ha ho
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine (joint_weight_coordinate_test w (a := o) (b := o) (c := o) (ci := fun _ => 0) ho ho ho (depends_on_one_coordinate.const _)).mono
      (by simp; omega) fun x => indicator_congr ?_
    simp
  | @insert j S hj ih =>
    intro ι _ a o ha ho
    refine growth_le_of_power_bound (joint_weight_of_graph (B := Fin w) (joint_weight_filtration_and (ih (a := fun y => a fun i => y (.inl i))
      (o := fun y i => y (.inr i)) (fun j i => (ha j i).exists_polynomial_lift_with_support _) fun i => depends_on_one_coordinate.exists_complex_lattice_realization _)
      (joint_weight_coordinate_test w (a := fun y => a (fun i => y (.inl i)) j) (b := fun y i => y (.inr i))
        (c := fun y => o fun i => y (.inl i)) (ci := fun _ => 0) (fun i => (ha j i).exists_polynomial_lift_with_support _)
        (fun i => depends_on_one_coordinate.exists_complex_lattice_realization _) (fun i => (ho i).exists_polynomial_lift_with_support _) (depends_on_one_coordinate.const _)))
      (fun x => valuation_nat_cast_eq_one_of_ne_zero w (∑ j ∈ S, integral_field_realization_norm_of_coords (a x j))) fun x b => ?_) (by simp [hj]; nlinarith)
    simp only [Sum.elim_inl, Sum.elim_inr, ZMod.val_zero, add_zero, Finset.sum_insert hj]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨tuple_eq_of_code h1, by rw [← h1]; exact h2⟩
    · rintro ⟨rfl, h2⟩
      have : ∑ j ∈ S, integral_field_realization_norm_of_coords (a x j) < 2 ^ w := by have := binary_encoding_lt_two_pow (o x); omega
      rw [decode_encode_of_lt_two_pow this]; exact ⟨rfl, h2⟩

def generic_point_degree_comparison {n} (w : ℕ) (a : Fin n → F) (i : Fin w) : F := if h : i < n then a ⟨i, h⟩ else 0
lemma coordinate_norm_invariant {n w} (h : n ≤ w) (a : Fin n → F) : integral_field_realization_norm_of_coords (generic_point_degree_comparison w a) = integral_field_realization_norm_of_coords a := by
  let g : ℕ → ℕ := fun j => if h : j < n then (a ⟨j, h⟩).val * 2 ^ j else 0
  have e1 : integral_field_realization_norm_of_coords (generic_point_degree_comparison w a) = ∑ j ∈ range w, g j := by
    rw [binary_encoding_eq_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [generic_point_degree_comparison, g]; split_ifs <;> simp
  have e2 : integral_field_realization_norm_of_coords a = ∑ j ∈ range n, g j := by
    rw [binary_encoding_eq_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [g, i.2]
  rw [e1, e2]
  exact (Finset.sum_subset (range_mono h) fun j _ hj =>
    by simp only [g, dif_neg (by simpa using hj : ¬ j < n)]).symm
lemma depends_on_one_coordinate_comparison [Nonempty ι] {n w} {a : (ι → F) → Fin n → F} (h : ∀ i, depends_on_one_coordinate (a · i)) (i) :
    depends_on_one_coordinate fun x => generic_point_degree_comparison w (a x) i := by
  unfold generic_point_degree_comparison; exact depends_on_one_coordinate.depends_on_one_coordinate_dite (fun _ => h _) fun _ => depends_on_one_coordinate.const 0

lemma independence_of_coordinate_norms {G : Type} [Fintype G] {w} {v : (ι → F) → G → ℕ} (wed_100 : ∀ x g, v x g < 2 ^ w)
    {p : (ι → F) → (G → ℕ) → Prop}
    (h : joint_weight_filtration s fun x : ι ⊕ G × Fin w → F =>
      algebraic_independent_of_adjoin_eq_top (∀ g, integral_field_realization_norm_of_coords (fun i => x (.inr (g, i))) = v (fun i => x (.inl i)) g))
    (h' : joint_weight_filtration s' fun x : ι ⊕ G × Fin w → F =>
      algebraic_independent_of_adjoin_eq_top (p (fun i => x (.inl i)) fun g => integral_field_realization_norm_of_coords fun i => x (.inr (g, i)))) :
    joint_weight_filtration (card G * w + (s + s')) fun x => algebraic_independent_of_adjoin_eq_top (p x (v x)) := by
  have hv' : ∀ x g, integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero w (v x g)) = v x g := fun x g => decode_encode_of_lt_two_pow (wed_100 x g)
  refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and h h') (fun x q => valuation_nat_cast_eq_one_of_ne_zero w (v x q.1) q.2) fun x b => ?_) (by simp)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine (and_congr_left' ⟨fun hb => funext fun q => congrFun (tuple_eq_of_code (hb q.1)) q.2,
    by rintro rfl g; exact hv' x g⟩).trans (and_congr_right ?_)
  rintro rfl; simp [hv']

lemma coordinate_dependence_card_bound [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] {σ : ℕ}
    (h : card J + 2 ^ card K1 ≤ 2 ^ σ) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    {g : (ι → F) → (K1 → F) → K2 → F} (ha : ∀ j k, depends_on_one_coordinate (a · j k)) (ho : ∀ j k, depends_on_one_coordinate (o · j k))
    (hg : ∀ j k, depends_on_one_coordinate (g · j k)) :
    joint_weight_filtration (1000 * (card J + 2 ^ card K1) * (card K1 + card K2 + 1) * (σ + 1) ^ 2)
      fun x => algebraic_independent_of_adjoin_eq_top (∀ j, o x j = g x (a x j)) := by
  refine (coordinate_field_cons ι (J ⊕ (K1 → F)) K1 K2 σ (fun x => Sum.elim (a x) id)
    (fun x => Sum.elim (o x) (g x)) (by simpa using h)
    (by rintro (j | y) k; exacts [ha j k, depends_on_one_coordinate.const _])
    (by rintro (j | y) k; exacts [ho j k, hg y k])).mono (by simp)
    fun x => indicator_congr ⟨fun H j => H (.inl j) (.inr (a x j)) rfl, ?_⟩
  rintro H (j | y) (j' | y') e <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at e ⊢
  · rw [H, H, e]
  · rw [H, e]
  · rw [H, e]
  · rw [e]

lemma matrix_reduction_degree_bound {ι J : Type} [Fintype J] {w n : ℕ} {act : (ι → F) → J → F}
    (ha : ∀ j, depends_on_one_coordinate (act · j)) (blo_104 : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    joint_weight_filtration (20 * (card J + 1) * (w + 1)) fun x => algebraic_independent_of_adjoin_eq_top (matrix_reduction_of_auxiliary_bounds (act x · = 1) (card J) ≤ n) := by
  haveI : Nonempty (ι ⊕ Fin (card J + 1) × Fin (w + 1)) := ⟨.inr (0, 0)⟩
  have hct : ∀ x t, matrix_reduction_of_auxiliary_bounds (act x · = 1) t < 2 ^ (w + 1) := fun x t =>
    (card_le_univ _).trans_lt blo_104
  refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and (joint_weight_of_coordinate_dependence (act := fun y => act fun i => y (.inl i))
      (r := fun y t k => y (.inr (t, k))) (fun j => (ha j).exists_polynomial_lift_with_support _) fun t k => depends_on_one_coordinate.exists_complex_lattice_realization _)
    (h_arg_4220.carry_predicate_weight_bound (w + 1) (a := fun y k => y (.inr (Fin.last _, k)))
      (b := fun _ => valuation_nat_cast_eq_one_of_ne_zero (w + 1) n) (ci := fun _ => 1) (co := fun _ => 1) (fun k => depends_on_one_coordinate.exists_complex_lattice_realization _)
      (fun k => depends_on_one_coordinate.const _) (depends_on_one_coordinate.const _) (depends_on_one_coordinate.const _)))
    (fun x q => valuation_nat_cast_eq_one_of_ne_zero (w + 1) (matrix_reduction_of_auxiliary_bounds (act x · = 1) q.1) q.2) fun x b => ?_) ?_
  · have hv' : ∀ t, integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero (w + 1) (matrix_reduction_of_auxiliary_bounds (act x · = 1) t)) = matrix_reduction_of_auxiliary_bounds (act x · = 1) t :=
      fun t => decode_encode_of_lt_two_pow (hct x t)
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine (and_congr_left' ⟨fun hb => funext fun q => congrFun (tuple_eq_of_code (hb q.1)) q.2,
      by rintro rfl t; exact hv' t⟩).trans (and_congr_right ?_)
    rintro rfl
    simp [hv', decode_encode_of_lt_two_pow hn, ← le_iff_lt_or_eq]
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (card J * w)]

lemma joint_filtration_four_inputs {ι : Type} {a b c e : (ι → F) → F} (ha : depends_on_one_coordinate a) (hb : depends_on_one_coordinate b) (hc : depends_on_one_coordinate c) (he : depends_on_one_coordinate e)
    (p : F → F → F → F → Prop) : joint_weight_filtration 128 fun x => algebraic_independent_of_adjoin_eq_top (p (a x) (b x) (c x) (e x)) := by
  exact (coordinate_dependence_scalar_condition (K := Bool × Bool) (g := fun x k => match k with
    | (false, false) => a x | (false, true) => b x | (true, false) => c x | (true, true) => e x)
    (by rintro ⟨_ | _, _ | _⟩ <;> assumption) fun y =>
      algebraic_independent_of_adjoin_eq_top (p (y (false, false)) (y (false, true)) (y (true, false)) (y (true, true)))).mono
    (by simp) fun x => rfl
section
variable {J : Type} [Fintype J] {S : J → Prop} {v v' : J → F}
lemma functional_congr_restrict (h : ∀ j, S j → v j = v' j) : lie_word_functional_of_card_bound S v = lie_word_functional_of_card_bound S v' := by
  funext i; unfold lie_word_functional_of_card_bound; split_ifs with hi
  · exact h _ hi.choose_spec.1
  · rfl
lemma lie_functional_apply_coordinate {K : Type} (v : J → K → F) (i k) : lie_word_functional_of_card_bound S v i k = lie_word_functional_of_card_bound S (v · k) i := by
  unfold lie_word_functional_of_card_bound; split_ifs <;> rfl
lemma indicator_eq_one_iff_2 {p : Prop} : (algebraic_independent_of_adjoin_eq_top p : F) = 1 ↔ p := by
  by_cases hp : p <;> simp [algebraic_independent_of_adjoin_eq_top, hp]
end
lemma ext_derivation_quotient {α β : Type} (s : α ↪ β) (f g : α → F) :
    (∀ b, Function.extend s f 0 b = Function.extend s g 0 b) ↔ ∀ a, f a = g a := by
  simp only [← funext_iff]; exact (Function.extend_injective s.injective 0).eq_iff
lemma depends_on_one_coordinate_extend {α β ι : Type} [Nonempty ι] (s : α → β) (r : α → ι) (b) :
    depends_on_one_coordinate fun x : ι → F => Function.extend s (fun a => x (r a)) 0 b := by
  unfold Function.extend; exact depends_on_one_coordinate.depends_on_one_coordinate_dite (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun _ => depends_on_one_coordinate.const 0

lemma joint_weight_filtration_fix_left {D : Type} {Φ : (D ⊕ ι → F) → DifferentialHeightData} (h : joint_weight_filtration s Φ) (d : D → F) :
    joint_weight_filtration (s + 2) fun x => Φ (Sum.elim d x) := by
  haveI : Nonempty (ι ⊕ Unit) := ⟨.inr ()⟩
  refine (joint_weight_sum (B := Unit) ((joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (.inr ())) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr ())) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr ()))
    fun a _ _ => a = 0).mul (h.comp (g := fun y : ι ⊕ Unit → F => Sum.elim d fun i => y (.inl i))
      (by rintro (j | i); exacts [depends_on_one_coordinate.const _, depends_on_one_coordinate.exists_complex_lattice_realization _])))).mono
    (by rw [Fintype.card_unit]; omega) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  exact (Fintype.sum_equiv (Equiv.funUnique Unit F) _ (fun c => algebraic_independent_of_adjoin_eq_top (c = 0) * Φ (Sum.elim d x))
    fun _ => rfl).trans (by simp)

lemma eventually_pow_le_two_pow (κ a : ℕ) : ∃ b₀, ∀ b ≥ b₀, (κ * b + 2) ^ a ≤ 2 ^ b := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt (2 * a) one_lt_two).eventually
      (gt_mem_nhds zero_lt_one))
  refine ⟨N + κ + 2, fun b hb => ?_⟩
  have h1 : ((b : ℝ) ^ (2 * a) / 2 ^ b) < 1 := hN b (by omega)
  rw [div_lt_one (by positivity)] at h1
  have h3 : κ * b + 2 ≤ b ^ 2 := by nlinarith [Nat.mul_le_mul_right b (show κ + 2 ≤ b by omega)]
  calc (κ * b + 2) ^ a ≤ (b ^ 2) ^ a := Nat.pow_le_pow_left h3 a
    _ = b ^ (2 * a) := by rw [← pow_mul]
    _ ≤ 2 ^ b := by exact_mod_cast h1.le

lemma joint_weight_filtration_ite {Φ Ψ : (ι → F) → DifferentialHeightData} {b : (ι → F) → F} (hb : depends_on_one_coordinate b) (h : joint_weight_filtration s Φ) (h' : joint_weight_filtration s' Ψ) :
    joint_weight_filtration (10 * s + 10 * s') fun x => if b x = 1 then Φ x else Ψ x := by
  refine ((finite_configuration_condition_holds_2 _ _ _ _ hb h).mul (finite_configuration_condition_holds_2 _ _ _ _ (hb.map (· + 1)) h')).mono le_rfl fun x => ?_
  rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (b x) with e | e <;>
    simp [e, show (1 + 1 : F) ≠ 1 by decide]

lemma conditional_residual_eq (c : Prop) {_ : Decidable c} (p q : Prop) :
    (if c then algebraic_independent_of_adjoin_eq_top p else algebraic_independent_of_adjoin_eq_top q : DifferentialHeightData) = algebraic_independent_of_adjoin_eq_top ((c → p) ∧ (¬ c → q)) := by
  by_cases hc : c <;> simp [hc]
lemma admissible_linear_transform {A : ℕ} {Φ : (ι → F) → DifferentialHeightData} (h : linear_transform_condition A Φ) (hΦ : ∀ x, is_admissible_scalar (Φ x) := by h_arg_5272) :
    joint_weight_filtration (8 * 2 ^ A) Φ := by
  obtain ⟨S, hS, h_mem_2184⟩ := h
  refine growth_le_of_power_bound (s := 8 * 2 ^ Fintype.card S) (joint_weight_filtration_congr (coordinate_dependence_scalar_condition (K := S)
    (g := fun (x : ι → F) k => x k) (fun k => depends_on_one_coordinate.exists_complex_lattice_realization _)
    (fun y => Φ fun i => if h : i ∈ S then y ⟨i, h⟩ else 0) fun y => hΦ _)
      fun x => h_mem_2184 x (fun i => if h : i ∈ S then x i else 0) fun i hi => by rw [dif_pos hi]) ?_
  exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right two_pos (by simpa using hS))
lemma sum_supported_eq_sum_extend {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → DifferentialHeightData) :
    ∑ y, algebraic_independent_of_adjoin_eq_top (∀ p, (¬ ∃ a, e a = p) → y p = 0) * H y = ∑ y, H (Function.extend e y 0) := by
  refine (Fintype.sum_of_injective (fun y => Function.extend e y 0) (fun y z h => ?_) _ _
    (fun y hy => ?_) fun y => ?_).symm
  · ext a; simpa [e.injective.extend_apply] using congrFun h (e a)
  · by_contra eva_108
    refine hy ⟨fun a => y (e a), funext fun p => ?_⟩
    by_cases hp : ∃ a, e a = p
    · obtain ⟨a, rfl⟩ := hp; exact e.injective.extend_apply ..
    · exact (Function.extend_apply' _ _ _ hp).trans (of_indicator_ne_zero (left_ne_zero_of_mul eva_108) p hp).symm
  · have hz : ∀ p, (¬ ∃ a, e a = p) → Function.extend e y 0 p = 0 :=
      fun p hp => Function.extend_apply' _ _ _ hp
    rw [indicator_eq_one_of_true hz, one_mul]

def wt {J : Type} [Fintype J] (a : J → F) : ℕ := #{j | a j = 1}
def eta_100 (w : ℕ) : ℕ := (Nat.log 2 w + 1) ^ 3
lemma sum_fun_sum_type {J J' : Type} [Fintype J] [Fintype J'] (f : (J ⊕ J' → F) → DifferentialHeightData) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := by
  exact sum_pi_sum_type_mul f
lemma eq_zero_or_one_2 (a : F) : a = 0 ∨ a = 1 := by
  revert a; decide

end
end Ari_102.PolynomialEliminationData
