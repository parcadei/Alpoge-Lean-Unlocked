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

lemma coordinate_dependence_scalar_condition {K : Type} [Fintype K] {g : (ι → F) → K → F} (hg : ∀ k, depends_on_one_coordinate (g · k)) (Φ : (K → F) → DifferentialHeightData)
    (hΦ : ∀ x, is_admissible_scalar (Φ x) := by h_arg_5272) : joint_weight_filtration (8 * 2 ^ card K) fun x => Φ (g x) := (admissible_scalar_image K Φ hΦ).comp hg
lemma joint_weight_eq_indicator {K : Type} [Fintype K] {f g : (ι → F) → K → F} (hf : ∀ k, depends_on_one_coordinate (f · k)) (hg : ∀ k, depends_on_one_coordinate (g · k)) :
    joint_weight_filtration (card K) fun x => algebraic_independent_of_adjoin_eq_top (f x = g x) :=
  (joint_weight_filtration_forall fun k => joint_weight_filtration_ternary (hf k) (hg k) (hf k) fun a b _ => a = b).mono (by simp) fun x => by
    simp only [funext_iff]
lemma binary_value_succ {n} (c : Fin (n + 1) → F) : integral_field_realization_norm_of_coords c = (c 0).val + 2 * integral_field_realization_norm_of_coords fun i => c i.succ := by
  simp only [binary_encoding_eq_sum, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
  congr 1; exact sum_congr rfl fun i _ => by ring
lemma tuple_eq_of_code {n k} {a : Fin n → F} (h : integral_field_realization_norm_of_coords a = k) : a = valuation_nat_cast_eq_one_of_ne_zero n k :=
  binary_encoding_injective (by rw [decode_encode_of_lt_two_pow (h ▸ binary_encoding_lt_two_pow a), h])

lemma coordinate_relation_induction (n : ℕ) : ∀ {ι : Type} {a b c : (ι → F) → Fin n → F} {ci : (ι → F) → F},
    (∀ i, depends_on_one_coordinate (a · i)) → (∀ i, depends_on_one_coordinate (b · i)) → (∀ i, depends_on_one_coordinate (c · i)) → depends_on_one_coordinate ci →
    joint_weight_filtration (257 * n + 1) fun x => algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (c x) = integral_field_realization_norm_of_coords (a x) + integral_field_realization_norm_of_coords (b x) + (ci x).val) := by
  induction n with
  | zero => exact fun _ _ _ hi => joint_weight_filtration_congr (joint_weight_filtration_ternary hi hi hi fun o _ _ => 0 = o.val) fun x => by simp [binary_encoding_eq_sum]
  | succ n ih =>
    intro ι a b c ci ha hb hc hi
    have v : depends_on_one_coordinate fun x : ι ⊕ Unit → F => x (.inr ()) := depends_on_one_coordinate.exists_complex_lattice_realization _
    refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and (coordinate_dependence_scalar_condition (K := Fin 5) (g := fun x => ![a (fun j => x (.inl j)) 0,
      b (fun j => x (.inl j)) 0, c (fun j => x (.inl j)) 0, ci fun j => x (.inl j), x (.inr ())]) (fun k => by
        fin_cases k
        exacts [(ha 0).exists_polynomial_lift_with_support Sum.inl, (hb 0).exists_polynomial_lift_with_support Sum.inl, (hc 0).exists_polynomial_lift_with_support Sum.inl, hi.exists_polynomial_lift_with_support Sum.inl, v])
      fun w => algebraic_independent_of_adjoin_eq_top ((w 2).val + 2 * (w 4).val = (w 0).val + (w 1).val + (w 3).val))
      (ih (a := fun x i => a (fun j => x (.inl j)) i.succ) (b := fun x i => b (fun j => x (.inl j)) i.succ)
        (c := fun x i => c (fun j => x (.inl j)) i.succ) (fun i => (ha _).exists_polynomial_lift_with_support Sum.inl)
        (fun i => (hb _).exists_polynomial_lift_with_support Sum.inl) (fun i => (hc _).exists_polynomial_lift_with_support Sum.inl) v))
      (fun x _ => a x 0 * b x 0 + a x 0 * ci x + b x 0 * ci x) fun x u => ?_) (by simp; omega)
    simp only [Sum.elim_inl, Sum.elim_inr, binary_value_succ (a x), binary_value_succ (b x), binary_value_succ (c x), funext_iff,
      Unique.forall_iff]
    simp
    generalize (integral_field_realization_norm_of_coords fun i => a x i.succ) = A, (integral_field_realization_norm_of_coords fun i => b x i.succ) = B, (integral_field_realization_norm_of_coords fun i => c x i.succ) = C,
      a x 0 = p, b x 0 = q, ci x = i, u () = y, c x 0 = z
    have k : ∀ p q i y : F, y = p * q + p * i + q * i ↔ y.val = (p.val + q.val + i.val) / 2 := by decide
    have := ZMod.val_lt z
    rw [k]; omega

lemma residual_independence_bound [Nonempty ι] {J : Type} [Fintype J] {w} {a : (ι → F) → J → Fin w → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, depends_on_one_coordinate (a · j i)) (ho : ∀ i, depends_on_one_coordinate (o · i)) :
    joint_weight_filtration (300 * (card J + 1) * (w + 1)) fun x => algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (o x) = ∑ j, integral_field_realization_norm_of_coords (a x j)) := by
  have key : ∀ (S : Finset J) (ι : Type) [Nonempty ι] (a : (ι → F) → J → Fin w → F) (o : (ι → F) → Fin w → F),
      (∀ j i, depends_on_one_coordinate (a · j i)) → (∀ i, depends_on_one_coordinate (o · i)) →
      joint_weight_filtration (300 * (#S + 1) * (w + 1)) fun x => algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (o x) = ∑ j ∈ S, integral_field_realization_norm_of_coords (a x j)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact fun ι _ a o ha ho => (coordinate_relation_induction w ho ho ho (depends_on_one_coordinate.const 0)).mono (by simp; omega) fun x =>
        indicator_congr (by simp)
    | insert j S hj ih =>
      intro ι _ a o ha ho
      refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and (ih (ι ⊕ Fin w) (fun x => a fun i => x (.inl i)) (fun x i => x (.inr i))
        (fun j i => (ha j i).exists_polynomial_lift_with_support Sum.inl) fun i => depends_on_one_coordinate.exists_complex_lattice_realization _) (coordinate_relation_induction w (fun i => (ha j i).exists_polynomial_lift_with_support Sum.inl)
        (fun i => depends_on_one_coordinate.exists_complex_lattice_realization (.inr i)) (fun i => (ho i).exists_polynomial_lift_with_support Sum.inl) (depends_on_one_coordinate.const 0)))
        (fun x => valuation_nat_cast_eq_one_of_ne_zero w (∑ j ∈ S, integral_field_realization_norm_of_coords (a x j))) fun x u => ?_) (by simp [hj]; nlinarith)
      simp only [Sum.elim_inl, Sum.elim_inr, sum_insert hj, ZMod.val_zero, add_zero]
      refine ⟨fun h => ⟨tuple_eq_of_code h.1, by rw [h.2, h.1]⟩, fun h => ?_⟩
      have := binary_encoding_lt_two_pow (o x)
      have e : integral_field_realization_norm_of_coords u = _ := h.1 ▸ decode_encode_of_lt_two_pow (by omega)
      exact ⟨e, by rw [h.2, ← e]⟩
  exact key univ ι a o ha ho

def generic_point_degree_comparison {n} (w : ℕ) (a : Fin n → F) (i : Fin w) : F := if h : i < n then a ⟨i, h⟩ else 0
lemma coordinate_norm_invariant {n w} (h : n ≤ w) (a : Fin n → F) : integral_field_realization_norm_of_coords (generic_point_degree_comparison w a) = integral_field_realization_norm_of_coords a := by
  rw [binary_encoding_eq_sum, binary_encoding_eq_sum, Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range,
    ← sum_subset (range_mono h) fun i _ hi => by simp at hi; simp [generic_point_degree_comparison, hi.not_gt]]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  simp [generic_point_degree_comparison, this, this.trans_le h]
lemma depends_on_one_coordinate_comparison [Nonempty ι] {n w} {a : (ι → F) → Fin n → F} (h : ∀ i, depends_on_one_coordinate (a · i)) (i) :
    depends_on_one_coordinate fun x => generic_point_degree_comparison w (a x) i := depends_on_one_coordinate.depends_on_one_coordinate_dite (fun _ => h _) fun _ => depends_on_one_coordinate.const _

lemma independence_of_coordinate_norms {G : Type} [Fintype G] {w} {v : (ι → F) → G → ℕ} (wed_100 : ∀ x g, v x g < 2 ^ w)
    {p : (ι → F) → (G → ℕ) → Prop}
    (h : joint_weight_filtration s fun x : ι ⊕ G × Fin w → F => algebraic_independent_of_adjoin_eq_top (∀ g, integral_field_realization_norm_of_coords (fun i => x (.inr (g, i))) = v (fun i => x (.inl i)) g))
    (h' : joint_weight_filtration s' fun x : ι ⊕ G × Fin w → F => algebraic_independent_of_adjoin_eq_top (p (fun i => x (.inl i)) fun g => integral_field_realization_norm_of_coords fun i => x (.inr (g, i)))) :
    joint_weight_filtration (card G * w + (s + s')) fun x => algebraic_independent_of_adjoin_eq_top (p x (v x)) := by
  refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and h h') (fun x k => valuation_nat_cast_eq_one_of_ne_zero w (v x k.1) k.2) fun x u => ?_) (by simp)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h => ⟨funext fun k => congrFun (tuple_eq_of_code (h.1 k.1)) k.2, by simpa only [h.1] using h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  simpa only [decode_encode_of_lt_two_pow (wed_100 ..), implies_true, true_and] using h

lemma coordinate_dependence_card_bound [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] {σ : ℕ}
    (h : card J + 2 ^ card K1 ≤ 2 ^ σ) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    {g : (ι → F) → (K1 → F) → K2 → F} (ha : ∀ j k, depends_on_one_coordinate (a · j k)) (ho : ∀ j k, depends_on_one_coordinate (o · j k))
    (hg : ∀ j k, depends_on_one_coordinate (g · j k)) : joint_weight_filtration (1000 * (card J + 2 ^ card K1) * (card K1 + card K2 + 1) * (σ + 1) ^ 2)
      fun x => algebraic_independent_of_adjoin_eq_top (∀ j, o x j = g x (a x j)) := by
  refine (coordinate_field_cons ι (J ⊕ (K1 → F)) K1 K2 σ (fun x => Sum.elim (a x) id) (fun x => Sum.elim (o x) (g x))
    (by simpa) (by rintro (j | j) k; exacts [ha _ _, depends_on_one_coordinate.const _])
    (by rintro (j | j) k; exacts [ho _ _, hg _ _])).mono (by simp) fun x => indicator_congr
    ⟨fun H j => H (.inl j) (.inr _) rfl, fun H => ?_⟩
  rintro (j | j) (j' | j') e <;> simp at e ⊢ <;> simp [H, e]

lemma matrix_reduction_degree_bound {ι J : Type} [Fintype J] {w n : ℕ} {act : (ι → F) → J → F} (ha : ∀ j, depends_on_one_coordinate (act · j))
    (blo_104 : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    joint_weight_filtration (20 * (card J + 1) * (w + 1)) fun x => algebraic_independent_of_adjoin_eq_top (matrix_reduction_of_auxiliary_bounds (act x · = 1) (card J) ≤ n) := by
  have v : ∀ t, depends_on_one_coordinate fun x : ι ⊕ Fin (card J + 1) × Fin (w + 1) → F => x (.inr t) := fun t => depends_on_one_coordinate.exists_complex_lattice_realization _
  have hc : ∀ (p : J → Prop) t, integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero (w + 1) (matrix_reduction_of_auxiliary_bounds p t)) = matrix_reduction_of_auxiliary_bounds p t := fun p t =>
    decode_encode_of_lt_two_pow ((card_le_univ _).trans_lt blo_104)
  refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and (joint_weight_of_coordinate_dependence (fun j => (ha j).exists_polynomial_lift_with_support Sum.inl) fun t k => v (t, k))
    (PolynomialEliminationData.h_arg_4220.carry_predicate_weight_bound (w + 1) (fun k => v (.last _, k)) (fun k => depends_on_one_coordinate.const (valuation_nat_cast_eq_one_of_ne_zero (w + 1) n k))
      (depends_on_one_coordinate.const 1) (depends_on_one_coordinate.const 1))) (fun x p => valuation_nat_cast_eq_one_of_ne_zero (w + 1) (matrix_reduction_of_auxiliary_bounds (act x · = 1) p.1) p.2) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, and_true, true_iff, decode_encode_of_lt_two_pow hn, ← le_iff_lt_or_eq]
  refine ⟨fun h => ⟨funext fun p => congrFun (binary_encoding_injective ((h.1 p.1).trans (hc _ _).symm)) p.2,
    (h.1 (.last _)).ge.trans h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  exact ⟨fun t => hc (act x · = 1) t, (hc (act x · = 1) _).le.trans h⟩

lemma joint_filtration_four_inputs {ι : Type} {a b c e : (ι → F) → F} (ha : depends_on_one_coordinate a) (hb : depends_on_one_coordinate b) (hc : depends_on_one_coordinate c) (he : depends_on_one_coordinate e)
    (p : F → F → F → F → Prop) : joint_weight_filtration 128 fun x => algebraic_independent_of_adjoin_eq_top (p (a x) (b x) (c x) (e x)) :=
  coordinate_dependence_scalar_condition (K := Bool × Bool) (g := fun x k => cond k.1 (cond k.2 (a x) (b x)) (cond k.2 (c x) (e x)))
    (by rintro ⟨_ | _, _ | _⟩ <;> assumption) fun u => algebraic_independent_of_adjoin_eq_top (p (u (true, true)) (u (true, false)) (u (false, true))
      (u (false, false)))
section
variable {J : Type} [Fintype J] {S : J → Prop} {v v' : J → F}
lemma functional_congr_restrict (h : ∀ j, S j → v j = v' j) : lie_word_functional_of_card_bound S v = lie_word_functional_of_card_bound S v' := funext fun i => by
  unfold lie_word_functional_of_card_bound; split_ifs with q
  exacts [h _ q.choose_spec.1, rfl]
lemma lie_functional_apply_coordinate {K : Type} (v : J → K → F) (i k) : lie_word_functional_of_card_bound S v i k = lie_word_functional_of_card_bound S (v · k) i := by
  unfold lie_word_functional_of_card_bound; split_ifs <;> rfl
lemma indicator_eq_one_iff_2 {p : Prop} : (algebraic_independent_of_adjoin_eq_top p : F) = 1 ↔ p := by by_cases p <;> simp [*]
end
lemma ext_derivation_quotient {α β : Type} (s : α ↪ β) (f g : α → F) : (∀ b, Function.extend s f 0 b = Function.extend s g 0 b) ↔
    ∀ a, f a = g a := by rw [← funext_iff, (Function.extend_injective s.injective 0).eq_iff, funext_iff]
lemma depends_on_one_coordinate_extend {α β ι : Type} [Nonempty ι] (s : α → β) (r : α → ι) (b) :
    depends_on_one_coordinate fun x : ι → F => Function.extend s (fun a => x (r a)) 0 b := depends_on_one_coordinate.depends_on_one_coordinate_dite (fun _ => .exists_complex_lattice_realization _) fun _ => .const _

lemma joint_weight_filtration_fix_left {D : Type} {Φ : (D ⊕ ι → F) → DifferentialHeightData} (h : joint_weight_filtration s Φ) (d : D → F) :
    joint_weight_filtration (s + 2) fun x => Φ (Sum.elim d x) := by
  have z : depends_on_one_coordinate fun x : ι ⊕ Unit → F => x (.inr ()) := depends_on_one_coordinate.exists_complex_lattice_realization _
  refine joint_weight_filtration_congr (growth_le_of_power_bound (joint_weight_sum ((joint_weight_filtration_ternary z z z fun a _ _ => a = 0).mul (h.comp
    (g := fun x => Sum.elim d fun i => x (.inl i)) ?_))) (by simp; omega)) fun x => ?_
  · rintro (i | i); exacts [depends_on_one_coordinate.const _, depends_on_one_coordinate.exists_complex_lattice_realization _]
  · simpa [funext_iff, Unique.forall_iff] using (sum_indicator_eq_mul (0 : Unit → F) fun _ => Φ (Sum.elim d x)).symm

lemma eventually_pow_le_two_pow (κ a : ℕ) : ∃ b₀, ∀ b ≥ b₀, (κ * b + 2) ^ a ≤ 2 ^ b := by
  have := (tendsto_pow_const_div_const_pow_of_one_lt (2 * a) (r := 2) one_lt_two).eventually_lt_const one_pos
  obtain ⟨b₀, h⟩ := Filter.eventually_atTop.1 this
  refine ⟨b₀ + κ + 2, fun b hb => ?_⟩
  have := (div_lt_one (by positivity)).1 (h b (by omega))
  refine le_trans ?_ (by exact_mod_cast this.le : b ^ (2 * a) ≤ 2 ^ b)
  rw [pow_mul]; gcongr; nlinarith [(by omega : κ + 2 ≤ b)]

lemma joint_weight_filtration_ite {Φ Ψ : (ι → F) → DifferentialHeightData} {b : (ι → F) → F} (hb : depends_on_one_coordinate b) (h : joint_weight_filtration s Φ) (h' : joint_weight_filtration s' Ψ) :
    joint_weight_filtration (10 * s + 10 * s') fun x => if b x = 1 then Φ x else Ψ x :=
  joint_weight_filtration_congr ((finite_configuration_condition_holds_2 _ _ _ _ hb h).mul (finite_configuration_condition_holds_2 _ _ _ _ (hb.map fun a => algebraic_independent_of_adjoin_eq_top (a ≠ 1)) h')) fun x => by
    by_cases q : b x = 1 <;> simp [q]

lemma conditional_residual_eq (c : Prop) {_ : Decidable c} (p q : Prop) :
    (if c then algebraic_independent_of_adjoin_eq_top p else algebraic_independent_of_adjoin_eq_top q : DifferentialHeightData) = algebraic_independent_of_adjoin_eq_top ((c → p) ∧ (¬ c → q)) := by by_cases c <;> simp [*]
lemma admissible_linear_transform {A : ℕ} {Φ : (ι → F) → DifferentialHeightData} (h : linear_transform_condition A Φ) (hΦ : ∀ x, is_admissible_scalar (Φ x) := by h_arg_5272) :
    joint_weight_filtration (8 * 2 ^ A) Φ := by
  obtain ⟨s, a, b⟩ := h
  exact growth_le_of_power_bound (joint_weight_filtration_congr (coordinate_dependence_scalar_condition (K := s) (fun k => .exists_complex_lattice_realization k.1)
    (fun u => Φ fun i => if h : i ∈ s then u ⟨i, h⟩ else 0) fun _ => hΦ _)
    fun x => b _ _ fun i h => by simp [h]) (by simp; gcongr)
lemma sum_supported_eq_sum_extend {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → DifferentialHeightData) :
    ∑ y, algebraic_independent_of_adjoin_eq_top (∀ p, (¬ ∃ a, e a = p) → y p = 0) * H y = ∑ y, H (Function.extend e y 0) :=
  (Fintype.sum_of_injective _ (Function.extend_injective e.injective 0) _ _ (fun y h => by
    rw [indicator_eq_zero_of_not fun z => h ⟨y ∘ e, funext fun p => ?_⟩, zero_mul]
    by_cases q : ∃ a, e a = p
    exacts [by obtain ⟨a, rfl⟩ := q; exact e.injective.extend_apply .., (Function.extend_apply' _ _ _ q).trans (z p q).symm])
    fun y => by rw [indep_congr_1, if_pos, one_mul]; exact fun p q => Function.extend_apply' _ _ _ q).symm

def wt {J : Type} [Fintype J] (a : J → F) : ℕ := #{j | a j = 1}
def eta_100 (w : ℕ) : ℕ := (Nat.log 2 w + 1) ^ 3
lemma sum_fun_sum_type {J J' : Type} [Fintype J] [Fintype J'] (f : (J ⊕ J' → F) → DifferentialHeightData) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := sum_pi_sum_type_mul f
lemma eq_zero_or_one_2 (a : F) : a = 0 ∨ a = 1 := by revert a; decide

end
end Ari_102.PolynomialEliminationData
