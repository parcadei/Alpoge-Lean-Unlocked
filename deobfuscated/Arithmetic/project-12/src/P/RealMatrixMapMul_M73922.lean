module

public import P.TendstoOfFlatValuationTransfer_M25273
import P.FgAdjoinAndIsTranscendenceBasis_M14130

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
def finite_configuration_condition_3 : Prop := ∀ (ι : Type) (s : ℕ) (Φ : (ι → F) → DifferentialHeightData) (b : (ι → F) → F), depends_on_one_coordinate b → joint_weight_filtration s Φ →
  joint_weight_filtration (10 * s) fun x => if b x = 1 then Φ x else 1
def finite_pair_condition_1 : Prop := ∀ (ι J PrimeAdicLiftingHypotheses Kv : Type) [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv] (σ : ℕ)
  (tag : (ι → F) → J → PrimeAdicLiftingHypotheses → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, depends_on_one_coordinate (tag · j k)) → (∀ j k, depends_on_one_coordinate (val · j k)) →
  joint_weight_filtration (1000 * card J * (card PrimeAdicLiftingHypotheses + card Kv + 1) * (σ + 1) ^ 2) fun x =>
    algebraic_independent_of_adjoin_eq_top (∀ j j', tag x j = tag x j' → val x j = val x j')
def finite_configuration_condition_1 : Prop := ∀ (ι J PrimeAdicLiftingHypotheses Kv : Type) [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv] (σ T : ℕ) (ad : Fin T → ι)
  (tag : (ι → F) → J → PrimeAdicLiftingHypotheses → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, depends_on_one_coordinate (tag · j k)) → (∀ j k, depends_on_one_coordinate (val · j k)) → ∃ Θ : (modular_matrix_space T → ι → F) → DifferentialHeightData,
  has_prescribed_valuation_exponents (1000 * card J * (card PrimeAdicLiftingHypotheses + card Kv + 1) * (σ + T + 1) ^ 2) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
    Θ x = algebraic_independent_of_adjoin_eq_top (∀ g j g' j', tag (x g) j = tag (x g') j' → val (x g) j = val (x g') j')
def EquivariantLevelComparison : Prop := ∀ (ι J Kv : Type) [Fintype J] [Fintype Kv] (σ n : ℕ) (act : (ι → F) → J → F)
  (val : (ι → F) → J → Kv → F) (out : (ι → F) → Fin n → Kv → F), card J + n ≤ 2 ^ σ →
  (∀ j, depends_on_one_coordinate (act · j)) → (∀ j k, depends_on_one_coordinate (val · j k)) → (∀ j k, depends_on_one_coordinate (out · j k)) →
  joint_weight_filtration (10 ^ 5 * (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2) fun x =>
    algebraic_independent_of_adjoin_eq_top (∀ i : Fin n, out x i = lie_word_functional_of_card_bound (act x · = 1) (val x) i)
def real_matrix_finite_family_condition : Prop := ∀ (P : Type) [Fintype P] (T s σ : ℕ), s + card P + T < 2 ^ σ → 3 ≤ T →
  ∃ (D : Type) (_ : Fintype D) (Θ : (modular_matrix_space T → D ⊕ P → F) → DifferentialHeightData),
    card D ≤ 100 * (s + card P + 1) * (σ + T + 1) ∧ has_prescribed_valuation_exponents (10 ^ 6 * (s + card P + 1) * (σ + T + 1) ^ 3) Θ ∧
    ∀ Φ : (modular_matrix_space T × P → F) → DifferentialHeightData, differential_data_joint_weight_filtration (s * 2 ^ T) Φ → ∃ d : modular_matrix_space T → D → F,
      ∀ x : modular_matrix_space T → P → F, Θ (fun g => Sum.elim (d g) (x g)) = Φ fun p => x p.1 p.2
structure ValuationExponentLaws : Prop where
  mono : ∀ {T ι s s'} {Θ : (modular_matrix_space T → ι → F) → DifferentialHeightData}, has_prescribed_valuation_exponents s Θ → s ≤ s' → has_prescribed_valuation_exponents s' Θ
  loc : ∀ {T ι s} {Φ : (ι → F) → DifferentialHeightData}, joint_weight_filtration s Φ → has_prescribed_valuation_exponents s fun x : modular_matrix_space T → ι → F => ∏ g, Φ (x g)
  mul : ∀ {T ι s s'} {Θ scale_eq_1 : (modular_matrix_space T → ι → F) → DifferentialHeightData}, has_prescribed_valuation_exponents s Θ → has_prescribed_valuation_exponents s' scale_eq_1 → has_prescribed_valuation_exponents (s + s') fun x => Θ x * scale_eq_1 x
  add : ∀ {T ι s s'} {Θ scale_eq_1 : (modular_matrix_space T → ι → F) → DifferentialHeightData}, has_prescribed_valuation_exponents s Θ → has_prescribed_valuation_exponents s' scale_eq_1 →
    has_prescribed_valuation_exponents (10 * (s + s') + T + 1) fun x => Θ x + scale_eq_1 x
  sum : ∀ {T ι B s} [Fintype B] {Θ : (modular_matrix_space T → ι ⊕ B → F) → DifferentialHeightData}, has_prescribed_valuation_exponents s Θ →
    has_prescribed_valuation_exponents (card B + s) fun x => ∑ b : modular_matrix_space T → B → F, Θ fun g => Sum.elim (x g) (b g)
  comp : ∀ {T ι κ s} {Θ : (modular_matrix_space T → ι → F) → DifferentialHeightData} {f : (κ → F) → ι → F}, has_prescribed_valuation_exponents s Θ → (∀ i, depends_on_one_coordinate (f · i)) →
    has_prescribed_valuation_exponents s fun x => Θ fun g => f (x g)
  pc : ∀ {T ι s} {Θ : (modular_matrix_space T → ι → F) → DifferentialHeightData}, has_prescribed_valuation_exponents s Θ →
    joint_weight_filtration (2 ^ T * s) fun x : modular_matrix_space T × ι → F => Θ fun g i => x (g, i)

variable {ι κ : Type} {s s' T : ℕ}

lemma joint_weight_filtration_one : joint_weight_filtration s fun _ : ι → F => 1 :=
  (joint_weight_filtration.valuation_bound_finset_prod (J := Empty) (s := fun _ => 0) (Φ := fun _ _ => 0) nofun).mono (by simp) fun _ => by simp

lemma admissible_coordinate_composition (n : ℕ) : ∀ {ι : Type} (a : (ι → F) → Fin n → F) (o : (ι → F) → F) (f : (Fin n → F) → DifferentialHeightData),
    (∀ y, is_admissible_scalar (f y)) → (∀ i, depends_on_one_coordinate (a · i)) → depends_on_one_coordinate o →
    ∃ s, s + 4 ≤ 5 * 2 ^ n ∧ joint_weight_filtration s fun x => if o x = 1 then f (a x) else 1 := by
  induction n with
  | zero =>
    intro ι a o f hf _ ho
    exact ⟨1, by simp, joint_weight_filtration_congr (joint_weight_filtration.val ho ho ho (fun u _ _ => if u = 1 then f 0 else 1)
      fun _ _ _ => (hf 0).computable_ite .tendsto_of_flat_valuation_transfer) fun x => by rw [Subsingleton.elim (a x) 0]⟩
  | succ n ih =>
    intro ι a o f hf ha ho
    have v : ∀ t, depends_on_one_coordinate fun x : ι ⊕ F → F => x (.inr t) := fun t => depends_on_one_coordinate.exists_complex_lattice_realization _
    have k := fun c : F => ih (fun x i => a (fun j => x (.inl j)) i.succ) _
      (fun y => f (Fin.cons c y)) (fun _ => hf _) (fun i => (ha _).exists_polynomial_lift_with_support Sum.inl) (v c)
    obtain ⟨s0, h0, com_109⟩ := k 0
    obtain ⟨s1, h1, shifted_commutator_sandwich_eq_zero⟩ := k 1
    refine ⟨_, ?_, joint_weight_filtration_congr (joint_weight_sum ((joint_weight_filtration_forall fun c => joint_weight_filtration_ternary ((ha 0).exists_polynomial_lift_with_support Sum.inl) (ho.exists_polynomial_lift_with_support Sum.inl) (v c)
      fun p q r => r = if p = c then q else 0).mul (com_109.mul shifted_commutator_sandwich_eq_zero))) fun x => ?_⟩
    · simp; omega
    · simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff]
      rw [show f (a x) = f (Fin.cons (a x 0) fun i => a x i.succ) from congrArg f (Fin.cons_self_tail _).symm]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (a x 0) with c | c <;> simp [c]
theorem admissible_scalar_image (ι : Type) [Fintype ι] (Φ : (ι → F) → DifferentialHeightData) (hΦ : ∀ x, is_admissible_scalar (Φ x) := by h_arg_5272) :
    joint_weight_filtration (8 * 2 ^ card ι) Φ := by
  obtain ⟨s, h, k⟩ := admissible_coordinate_composition (card ι) (ι := ι ⊕ Unit) (fun x i => x (.inl ((Fintype.equivFin ι).symm i)))
    (fun x => x (.inr ())) (fun y => Φ fun i => y (Fintype.equivFin ι i)) (fun _ => hΦ _) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)
    (depends_on_one_coordinate.exists_complex_lattice_realization _)
  refine joint_weight_filtration_congr (growth_le_of_power_bound (joint_weight_sum ((joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (.inr ())) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr ())) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr ()))
    fun u _ _ => u = 1).mul k)) (by simp; omega)) fun x => ?_
  simpa [funext_iff, Unique.forall_iff] using (sum_indicator_eq_mul (1 : Unit → F) fun b => if b () = 1 then Φ x else 1).symm
private lemma joint_weight_eval (arg : ConjugateIntegralOrder → ι) (rel : padic_presentation_condition) : joint_weight_filtration 1 fun x => rel.ev fun t => x (arg t) :=
  exists_bounded_sum_product_representation.2 ⟨Empty, Unit, inferInstance, inferInstance, fun _ t => .inl (arg t), fun _ => rel, by simp, by simp,
    fun x => by simp⟩
private lemma joint_weight_filtration_conditional_sign {b : (ι → F) → F} (hb : depends_on_one_coordinate b) (arg : Fin 3 → ι) (rel : (Fin 3 → F) → SignType) :
    joint_weight_filtration 8 fun x => if b x = 1 then (rel fun t => x (arg t) : SignType) else 1 := by
  have v : ∀ t, depends_on_one_coordinate fun x : ι ⊕ F → F => x (.inr t) := fun t => depends_on_one_coordinate.exists_complex_lattice_realization _
  have w : ∀ t, depends_on_one_coordinate fun x : ι ⊕ F → F => x (.inl (arg t)) := fun t => depends_on_one_coordinate.exists_complex_lattice_realization _
  have k := fun c => joint_weight_filtration.val (v c) (w 1) (w 2) fun y p q => if y = 1 then (rel ![c, p, q] : SignType) else 1
  refine joint_weight_filtration_congr (growth_le_of_power_bound (joint_weight_sum ((joint_weight_filtration_forall fun c => joint_weight_filtration_ternary (w 0) (hb.exists_polynomial_lift_with_support Sum.inl) (v c)
    fun p q r => r = if p = c then q else 0).mul ((k 0).mul (k 1)))) (by simp)) fun x => ?_
  have e : (fun t => x (arg t)) = ![x (arg 0), x (arg 1), x (arg 2)] := by
    ext t; fin_cases t <;> rfl
  simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff, e]
  rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (x (arg 0)) with c | c <;> simp [c]
lemma joint_weight_filtration_of_relation {b : (ι → F) → F} (hb : depends_on_one_coordinate b) (arg : ConjugateIntegralOrder → ι) (rel : padic_presentation_condition) :
    joint_weight_filtration 8 fun x => if b x = 1 then rel.ev fun t => x (arg t) else 1 := by
  rcases rel with rel | ⟨t, gate, lit⟩
  · exact joint_weight_filtration_conditional_sign hb (fun t => arg (.inl t)) rel
  have v : depends_on_one_coordinate fun x : ι ⊕ Unit → F => x (.inr ()) := depends_on_one_coordinate.exists_complex_lattice_realization _
  refine joint_weight_filtration_congr (growth_le_of_power_bound (joint_weight_sum ((joint_weight_filtration_ternary (hb.exists_polynomial_lift_with_support Sum.inl) (depends_on_one_coordinate.exists_complex_lattice_realization (.inl (arg (.inl 0)))) v
    fun p q r => r = if p = 1 then gate q else 0).mul
    (joint_weight_eval (Sum.elim (fun _ => .inr ()) fun k => .inl (arg (.inr k))) (.inr (t, id, lit))))) (by simp)) fun x => ?_
  have e : ∀ (c : F) (G : F → DifferentialHeightData), ∑ u : Unit → F, algebraic_independent_of_adjoin_eq_top (u () = c) * G (u ()) = G c := fun c G => by
    simpa [funext_iff, Unique.forall_iff] using sum_indicator_eq_mul (fun _ : Unit => c) fun u => G (u ())
  refine Eq.trans ?_ (e (if b x = 1 then gate (x (arg (.inl 0))) else 0) fun u =>
    if u = 1 then mono (Val.var t) (Val.φ t fun k => lit k (x (arg (.inr k)))) else 1).symm
  by_cases h : b x = 1 <;> simp [h, padic_presentation_condition.ev]
theorem finite_configuration_condition_holds : finite_configuration_condition_3 := fun ι s Φ b hb h => by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := exists_bounded_sum_product_representation.1 h
  refine joint_weight_filtration_congr (growth_le_of_power_bound (joint_weight_sum ((joint_weight_filtration_prod fun c => joint_weight_filtration_of_relation (hb.exists_polynomial_lift_with_support Sum.inl) (arg c) (rel c)).mul
    (joint_weight_filtration_forall fun a : A => joint_weight_filtration_ternary (hb.exists_polynomial_lift_with_support Sum.inl) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr a)) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr a))
      fun c p _ => c ≠ 1 → p = 0))) (by omega)) fun x => ?_
  by_cases hx : b x = 1
  · simp [hx, h3]
  · simpa [hx, funext_iff] using (sum_indicator_eq_mul (K := DifferentialHeightData) (0 : A → F) fun _ => 1).symm

lemma sum_fun_sum_equiv {X A B : Type} [Fintype X] [Fintype A] [Fintype B] (f : (X → A ⊕ B → F) → DifferentialHeightData) :
    ∑ u, f u = ∑ a : X → A → F, ∑ b : X → B → F, f fun g => Sum.elim (a g) (b g) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun a => (fun x l => a x (.inl l), fun x l => a x (.inr l)),
    fun p x => Sum.elim (p.1 x) (p.2 x), fun a => by ext x (l | l) <;> rfl, fun _ => rfl⟩ _ _
    fun a => by congr 1; ext x (l | l) <;> rfl

variable {Θ scale_eq_1 : (modular_matrix_space T → ι → F) → DifferentialHeightData}
lemma prescribed_exponents_mono_congr (h : has_prescribed_valuation_exponents s Θ) (hs : s ≤ s') (e : ∀ x, scale_eq_1 x = Θ x) : has_prescribed_valuation_exponents s' scale_eq_1 := by
  obtain ⟨A, C, a, c, d, f, g, i, j⟩ := h
  exact ⟨A, C, a, c, d, f, g.trans hs, i.trans hs, fun x => (e x).trans (j x)⟩
lemma prescribed_exponents_of_prefix_permutation {Ψ : (modular_matrix_space T × ι → F) → DifferentialHeightData} (h : joint_weight_filtration s Ψ) :
    has_prescribed_valuation_exponents s fun x => ∏ g, Ψ fun p => x (g + p.1) p.2 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := exists_bounded_sum_product_representation.1 h
  refine ⟨A, C, _, _, fun c t => (arg c t).elim (fun p => (p.1, .inl p.2)) fun a => (0, .inr a), rel,
    h1, h2, fun x => ?_⟩
  simp only [h3, ← sum_pi_prod_eq_prod_sum]
  congr! with u _ g _ c _ t
  cases arg c t <;> simp
lemma prescribed_exponents_sum {B : Type} [Fintype B] {Θ : (modular_matrix_space T → ι ⊕ B → F) → DifferentialHeightData} (h : has_prescribed_valuation_exponents s Θ) :
    has_prescribed_valuation_exponents (card B + s) fun x => ∑ b : modular_matrix_space T → B → F, Θ fun g => Sum.elim (x g) (b g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => ((arg c t).1, Equiv.sumAssoc _ _ _ (arg c t).2), rel,
    by simpa using h1, by omega, fun x => ?_⟩
  simp only [h3, sum_fun_sum_equiv]
  congr! with b _ u _ g _ c _ t
  rcases (arg c t).2 with (_ | _) | _ <;> rfl
lemma real_matrix_map_mul (h : has_prescribed_valuation_exponents s Θ) (h' : has_prescribed_valuation_exponents s' scale_eq_1) : has_prescribed_valuation_exponents (s + s') fun x => Θ x * scale_eq_1 x := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  obtain ⟨A', C', _, _, arg', weighted_assignment_term, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := h'
  refine ⟨A ⊕ A', C ⊕ C', inferInstance, inferInstance, Sum.elim
    (fun c t => ((arg c t).1, (arg c t).2.map id .inl)) fun c t => ((arg' c t).1, (arg' c t).2.map id .inr),
    Sum.elim rel weighted_assignment_term, by simp; omega, by simp; omega, fun x => ?_⟩
  simp only [h3, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, sum_fun_sum_equiv, sum_mul_sum, Fintype.prod_sum_type, prod_mul_distrib, Sum.elim_inl,
    Sum.elim_inr]
  congr! with b _ u _ g _ c _ t g _ c _ t
  · cases (arg c t).2 <;> rfl
  · cases (arg' c t).2 <;> rfl
lemma prescribed_exponents_comp_coordinatewise {f : (κ → F) → ι → F} (h : has_prescribed_valuation_exponents s Θ) (hf : ∀ i, depends_on_one_coordinate (f · i)) :
    has_prescribed_valuation_exponents s fun x => Θ fun g => f (x g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ e using hf
  refine ⟨A, C, _, _, fun c t => ((arg c t).1, (arg c t).2.map r id),
    fun c => (rel c).fg_adjoin_and_is_transcendence_basis fun t => Sum.elim φ (fun _ => id) (arg c t).2, h1, h2, fun x => (h3 _).trans ?_⟩
  simp only [padic_presentation_condition.eval_aeval_sum_option]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  cases (arg c t).2
  exacts [e _ _, rfl]
lemma joint_weight_filtration_uncurry (h : has_prescribed_valuation_exponents s Θ) : joint_weight_filtration (2 ^ T * s) fun x : modular_matrix_space T × ι → F => Θ fun g i => x (g, i) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine exists_bounded_sum_product_representation.2 ⟨modular_matrix_space T × A, modular_matrix_space T × C, inferInstance, inferInstance, fun c t =>
    (arg c.2 t).2.map (c.1 + (arg c.2 t).1, ·) (c.1 + (arg c.2 t).1, ·), fun c => rel c.2,
    by simpa using h1, by simpa using h2, fun x => ?_⟩
  rw [h3, ← (Equiv.curry _ _ F).sum_comp]
  simp only [Fintype.prod_prod_type]
  congr! with u _ g _ c _ t
  cases (arg c t).2 <;> rfl
lemma exists_constant_fiber_selector (h : has_prescribed_valuation_exponents s Θ) (b : ι) (v : F) : ∃ scale_eq_1 : (modular_matrix_space T → ι → F) → DifferentialHeightData, has_prescribed_valuation_exponents (10 * s) scale_eq_1 ∧
    ∀ x c, (∀ g, x g b = c) → scale_eq_1 x = if c = v then Θ x else 1 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have hb : depends_on_one_coordinate fun x : modular_matrix_space T × (ι ⊕ A) → F => algebraic_independent_of_adjoin_eq_top (x (0, .inl b) = v) :=
    (depends_on_one_coordinate.exists_complex_lattice_realization _).map fun c => algebraic_independent_of_adjoin_eq_top (c = v)
  refine ⟨_, prescribed_exponents_mono_congr (prescribed_exponents_sum (prescribed_exponents_of_prefix_permutation ((joint_weight_filtration_prod fun c => joint_weight_filtration_of_relation hb (arg c) (rel c)).mul
    (joint_weight_filtration_forall fun a : A => joint_weight_filtration_ternary hb (depends_on_one_coordinate.exists_complex_lattice_realization (0, .inr a)) hb fun c p _ => c ≠ 1 → p = 0))))
    (by omega) fun _ => rfl, fun x c hc => ?_⟩
  by_cases hx : c = v
  · simp [hx, h3, hc]
  · simpa [hx, hc, funext_iff, prod_indicator_eq_indicator_forall] using (sum_indicator_eq_mul (K := DifferentialHeightData) (0 : modular_matrix_space T → A → F) fun _ => 1)
lemma exists_preimage_of_mem_field_range {b : modular_matrix_space T → F} (h : ∀ g i, b (g + Pi.single i 1) = b g) (g) : b g = b 0 := by
  have : ∀ S : Finset (Fin T), b (∑ i ∈ S, Pi.single i (g i)) = b 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [sum_insert ha, add_comm, ← ih]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g a) with c | c <;> simp [c, h]
  simpa [univ_sum_single] using this univ
lemma adjoint_vanishing_relation (h : has_prescribed_valuation_exponents s Θ) (h' : has_prescribed_valuation_exponents s' scale_eq_1) : has_prescribed_valuation_exponents (10 * (s + s') + T + 1) fun x => Θ x + scale_eq_1 x := by
  obtain ⟨A, a1, a2⟩ := exists_constant_fiber_selector (prescribed_exponents_comp_coordinatewise (f := fun (x : ι ⊕ Unit → F) i => x (.inl i)) h
    fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (.inr ()) 0
  obtain ⟨B, evr_100, blm_100⟩ := exists_constant_fiber_selector (prescribed_exponents_comp_coordinatewise (f := fun (x : ι ⊕ Unit → F) i => x (.inl i)) h'
    fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (.inr ()) 1
  refine prescribed_exponents_mono_congr (prescribed_exponents_sum (real_matrix_map_mul (prescribed_exponents_of_prefix_permutation (joint_weight_filtration_forall fun i : Fin T => joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (Pi.single i 1, .inr ()))
    (depends_on_one_coordinate.exists_complex_lattice_realization (0, .inr ())) (depends_on_one_coordinate.exists_complex_lattice_realization (0, .inr ())) fun p q _ => p = q)) (real_matrix_map_mul a1 evr_100))) (by simp; omega)
    fun x => ?_
  rw [← Fintype.sum_of_injective (fun (c : F) _ _ => c) (fun a b h => congrFun₂ h 0 ())
    (fun c => (if c = 0 then Θ x else 1) * if c = 1 then scale_eq_1 x else 1) _ (fun u hu => ?_) fun c => ?_]
  · rw [show (univ : Finset F) = {0, 1} from rfl]; simp
  · by_contra eva_108
    rw [prod_indicator_eq_indicator_forall] at eva_108
    have := of_indicator_ne_zero (left_ne_zero_of_mul eva_108)
    exact hu ⟨u 0 (), funext₂ fun g _ => (exists_preimage_of_mem_field_range (b := (u · ())) (by simpa using this) g).symm⟩
  · rw [a2 _ c fun _ => rfl, blm_100 _ c fun _ => rfl]; simp

theorem valuation_exponent_laws : ValuationExponentLaws := ⟨fun h hs => prescribed_exponents_mono_congr h hs fun _ => rfl,
  fun h => prescribed_exponents_mono_congr (prescribed_exponents_of_prefix_permutation (joint_weight_filtration_reindex h (0, ·))) le_rfl fun _ => by simp, real_matrix_map_mul, adjoint_vanishing_relation, prescribed_exponents_sum, prescribed_exponents_comp_coordinatewise, joint_weight_filtration_uncurry⟩
lemma has_prescribed_valuation_exponents.lift' {V V' : Val} (h : V.Le V') {Θ : (modular_matrix_space T → ι → F) → DifferentialHeightData} (H : @has_prescribed_valuation_exponents V _ _ s Θ) :
    @has_prescribed_valuation_exponents V' _ _ s Θ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose weighted_assignment_term r e using fun c => padic_presentation_condition.exists_common_number_field h (rel c)
  refine ⟨A, C, _, _, fun c t => arg c (r c t), weighted_assignment_term, h1, h2, fun x => (h3 x).trans ?_⟩
  exact sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ => (e c _).symm
lemma has_prescribed_valuation_exponents.lift (H : @has_prescribed_valuation_exponents Val.aeval_zero_of_universal_vanishing _ _ s Θ) : has_prescribed_valuation_exponents s Θ := has_prescribed_valuation_exponents.lift' (Val.abs_block_entry_le _) H
end
end Ari_102.PolynomialEliminationData
