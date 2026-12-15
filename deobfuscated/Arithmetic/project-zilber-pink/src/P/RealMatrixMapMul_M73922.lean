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
def finite_configuration_condition_1 : Prop := ∀ (ι J PrimeAdicLiftingHypotheses Kv : Type) [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv] (σ T : ℕ)
  (ad : Fin T → ι)
  (tag : (ι → F) → J → PrimeAdicLiftingHypotheses → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, depends_on_one_coordinate (tag · j k)) → (∀ j k, depends_on_one_coordinate (val · j k)) → ∃ Θ : (modular_matrix_space T → ι → F) → DifferentialHeightData,
  has_prescribed_valuation_exponents (1000 * card J * (card PrimeAdicLiftingHypotheses + card Kv + 1) * (σ + T + 1) ^ 2) Θ ∧
    ∀ x, (∀ g i, x g (ad i) = g i) →
    Θ x = algebraic_independent_of_adjoin_eq_top (∀ g j g' j', tag (x g) j = tag (x g') j' → val (x g) j = val (x g') j')
def EquivariantLevelComparison : Prop := ∀ (ι J Kv : Type) [Fintype J] [Fintype Kv] (σ n : ℕ) (act : (ι → F) → J → F)
  (val : (ι → F) → J → Kv → F) (out : (ι → F) → Fin n → Kv → F), card J + n ≤ 2 ^ σ →
  (∀ j, depends_on_one_coordinate (act · j)) → (∀ j k, depends_on_one_coordinate (val · j k)) → (∀ j k, depends_on_one_coordinate (out · j k)) →
  joint_weight_filtration (10 ^ 5 * (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2) fun x =>
    algebraic_independent_of_adjoin_eq_top (∀ i : Fin n, out x i = lie_word_functional_of_card_bound (act x · = 1) (val x) i)
def real_matrix_finite_family_condition : Prop := ∀ (P : Type) [Fintype P] (T s σ : ℕ), s + card P + T < 2 ^ σ → 3 ≤ T →
  ∃ (D : Type) (_ : Fintype D) (Θ : (modular_matrix_space T → D ⊕ P → F) → DifferentialHeightData),
    card D ≤ 100 * (s + card P + 1) * (σ + T + 1) ∧
    has_prescribed_valuation_exponents (10 ^ 6 * (s + card P + 1) * (σ + T + 1) ^ 3) Θ ∧
    ∀ Φ : (modular_matrix_space T × P → F) → DifferentialHeightData, differential_data_joint_weight_filtration (s * 2 ^ T) Φ → ∃ d : modular_matrix_space T → D → F,
      ∀ x : modular_matrix_space T → P → F, Θ (fun g => Sum.elim (d g) (x g)) = Φ fun p => x p.1 p.2
structure ValuationExponentLaws : Prop where
  mono : ∀ {T ι s s'} {Θ : (modular_matrix_space T → ι → F) → DifferentialHeightData}, has_prescribed_valuation_exponents s Θ → s ≤ s' → has_prescribed_valuation_exponents s' Θ
  loc : ∀ {T ι s} {Φ : (ι → F) → DifferentialHeightData}, joint_weight_filtration s Φ → has_prescribed_valuation_exponents s fun x : modular_matrix_space T → ι → F => ∏ g, Φ (x g)
  mul : ∀ {T ι s s'} {Θ scale_eq_1 : (modular_matrix_space T → ι → F) → DifferentialHeightData}, has_prescribed_valuation_exponents s Θ → has_prescribed_valuation_exponents s' scale_eq_1 →
    has_prescribed_valuation_exponents (s + s') fun x => Θ x * scale_eq_1 x
  add : ∀ {T ι s s'} {Θ scale_eq_1 : (modular_matrix_space T → ι → F) → DifferentialHeightData}, has_prescribed_valuation_exponents s Θ → has_prescribed_valuation_exponents s' scale_eq_1 →
    has_prescribed_valuation_exponents (10 * (s + s') + T + 1) fun x => Θ x + scale_eq_1 x
  sum : ∀ {T ι B s} [Fintype B] {Θ : (modular_matrix_space T → ι ⊕ B → F) → DifferentialHeightData}, has_prescribed_valuation_exponents s Θ →
    has_prescribed_valuation_exponents (card B + s) fun x => ∑ b : modular_matrix_space T → B → F, Θ fun g => Sum.elim (x g) (b g)
  comp : ∀ {T ι κ s} {Θ : (modular_matrix_space T → ι → F) → DifferentialHeightData} {f : (κ → F) → ι → F}, has_prescribed_valuation_exponents s Θ →
    (∀ i, depends_on_one_coordinate (f · i)) →
    has_prescribed_valuation_exponents s fun x => Θ fun g => f (x g)
  pc : ∀ {T ι s} {Θ : (modular_matrix_space T → ι → F) → DifferentialHeightData}, has_prescribed_valuation_exponents s Θ →
    joint_weight_filtration (2 ^ T * s) fun x : modular_matrix_space T × ι → F => Θ fun g i => x (g, i)

variable {ι κ : Type} {s s' T : ℕ}

lemma joint_weight_filtration_one : joint_weight_filtration s fun _ : ι → F => 1 :=
  (joint_weight_filtration.valuation_bound_finset_prod (J := Empty) (s := fun _ => 0) (Φ := fun _ _ => 1) nofun).mono (by simp)
    fun _ => by simp

private lemma joint_filtration_of_coordinate_dependence_1 {v o : (ι → F) → F} (wed_100 : depends_on_one_coordinate v) (ho : depends_on_one_coordinate o) {G : F → (ι → F) → DifferentialHeightData}
    {t : F → ℕ} (hG : ∀ c, joint_weight_filtration (t c) fun y : ι ⊕ F → F =>
      if y (Sum.inr c) = 1 then G c (fun j => y (Sum.inl j)) else 1) :
    joint_weight_filtration (4 + ∑ c, t c) fun x => if o x = 1 then G (v x) x else 1 := by
  have hr := joint_weight_filtration_forall fun c : F => joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr c)) (wed_100.exists_polynomial_lift_with_support Sum.inl) (ho.exists_polynomial_lift_with_support Sum.inl)
    fun u w z => u = algebraic_independent_of_adjoin_eq_top (w = c) * z
  refine (joint_weight_sum (hr.mul (joint_weight_filtration.valuation_bound_finset_prod hG))).mono (by simp <;> omega)
    fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff, sum_indicator_eq_mul]
  rw [Finset.prod_eq_single (v x) (fun c _ hc => by simp [algebraic_independent_of_adjoin_eq_top, Ne.symm hc]) (by simp)]
  eta_reduce
  simp [algebraic_independent_of_adjoin_eq_top]

lemma admissible_coordinate_composition (n : ℕ) : ∀ {ι : Type} (a : (ι → F) → Fin n → F) (o : (ι → F) → F)
    (f : (Fin n → F) → DifferentialHeightData),
    (∀ y, is_admissible_scalar (f y)) → (∀ i, depends_on_one_coordinate (a · i)) → depends_on_one_coordinate o →
    ∃ s, s + 4 ≤ 5 * 2 ^ n ∧ joint_weight_filtration s fun x => if o x = 1 then f (a x) else 1 := by
  induction n with
  | zero =>
    intro ι a o f hf ha ho
    exact ⟨1, by norm_num, (joint_weight_filtration.val ho ho ho (fun u _ _ => if u = 1 then f 0 else 1)
      fun _ _ _ => is_admissible_scalar.computable_ite (hf 0) is_admissible_scalar.tendsto_of_flat_valuation_transfer).mono le_rfl fun x => by rw [Subsingleton.elim (a x) 0]⟩
  | succ n ih =>
    intro ι a o f hf ha ho
    choose t ht hn using fun c : F => ih (ι := ι ⊕ F) (fun y => Fin.tail (a fun j => y (Sum.inl j)))
      (fun y => y (Sum.inr c)) (fun z => f (Fin.cons c z)) (fun _ => hf _)
      (fun i => (ha i.succ).exists_polynomial_lift_with_support _) (depends_on_one_coordinate.exists_complex_lattice_realization _)
    have hs := sum_le_sum fun c (_ : c ∈ univ) => ht c
    simp [sum_add_distrib] at hs
    exact ⟨_, by rw [pow_succ]; omega, (joint_filtration_of_coordinate_dependence_1 (G := fun c x => f (Fin.cons c (Fin.tail (a x))))
      (ha 0) ho hn).mono le_rfl fun x => by rw [Fin.cons_self_tail]⟩

private lemma sum_unit_indicator (G : (Unit → F) → DifferentialHeightData) (c : F) :
    ∑ b : Unit → F, algebraic_independent_of_adjoin_eq_top (b () = c) * G b = G fun _ => c := by
  rw [Fintype.sum_eq_single fun _ => c]
  · simp [algebraic_independent_of_adjoin_eq_top]
  · intro b hb
    rw [indicator_eq_zero_of_not, zero_mul]
    exact fun e => hb (funext fun _ => e)

theorem admissible_scalar_image (ι : Type) [Fintype ι] (Φ : (ι → F) → DifferentialHeightData) (hΦ : ∀ x, is_admissible_scalar (Φ x) := by h_arg_5272) :
    joint_weight_filtration (8 * 2 ^ card ι) Φ := by
  let e := Fintype.equivFin ι
  obtain ⟨s, hs, h⟩ := admissible_coordinate_composition (card ι) (ι := ι ⊕ Unit) (fun y i => y (Sum.inl (e.symm i)))
    (fun y => y (Sum.inr ())) (fun z => Φ fun j => z (e j)) (fun _ => hΦ _) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)
    (depends_on_one_coordinate.exists_complex_lattice_realization _)
  refine (joint_weight_sum ((joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr ())) (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr ())) (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr ()))
    fun u _ _ => u = 1).mul h)).mono (by simp <;> omega) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, sum_unit_indicator]
  simp

private lemma joint_weight_eval (arg : ConjugateIntegralOrder → ι) (rel : padic_presentation_condition) : joint_weight_filtration 1 fun x => rel.ev fun t => x (arg t) :=
  ⟨Empty, Unit, inferInstance, inferInstance, fun _ t => Sum.inl (arg t), fun _ => rel, by simp,
    by simp, fun x => by simp⟩

lemma joint_weight_filtration_of_relation {b : (ι → F) → F} (hb : depends_on_one_coordinate b) (arg : ConjugateIntegralOrder → ι) (rel : padic_presentation_condition) :
    joint_weight_filtration 8 fun x => if b x = 1 then rel.ev fun t => x (arg t) else 1 := by
  rcases rel with r | ⟨tb, g, l⟩
  · refine (joint_filtration_of_coordinate_dependence_1 (G := fun c x => (r ![c, x (arg (Sum.inl 1)), x (arg (Sum.inl 2))] : DifferentialHeightData))
      (depends_on_one_coordinate.exists_complex_lattice_realization (arg (Sum.inl 0))) hb fun c => joint_weight_filtration.val (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr c))
      (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inl (arg (Sum.inl 1)))) (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inl (arg (Sum.inl 2)))) fun u v w =>
        if u = 1 then (r ![c, v, w] : DifferentialHeightData) else 1).mono (by simp) fun x => ?_
    simp only [padic_presentation_condition.ev, Sum.elim_inl]
    congr
    ext t
    fin_cases t <;> rfl
  have h := joint_weight_eval (ι := ι ⊕ Unit)
    (Sum.elim (fun t => if t = 0 then Sum.inr () else Sum.inl (arg (Sum.inl t)))
    fun k => Sum.inl (arg (Sum.inr k))) (Sum.inr (tb, id, l) : padic_presentation_condition)
  refine (joint_weight_sum ((joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr ())) (hb.exists_polynomial_lift_with_support Sum.inl)
    (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inl (arg (Sum.inl 0))))
    fun u w z => u = algebraic_independent_of_adjoin_eq_top (w = 1) * g z).mul h)).mono (by simp) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, sum_unit_indicator]
  eta_reduce
  by_cases hx : b x = 1 <;> simp [padic_presentation_condition.ev, hx, algebraic_independent_of_adjoin_eq_top]

theorem finite_configuration_condition_holds : finite_configuration_condition_3 := by
  rintro ι s Φ b hb ⟨A, PeriodGrowthBounds, _, _, arg, rel, hA, hC, hΦ⟩
  refine (joint_weight_sum ((joint_weight_filtration_prod fun c => joint_weight_filtration_of_relation (hb.exists_polynomial_lift_with_support Sum.inl) (arg c) (rel c)).mul
    (joint_weight_filtration_forall fun a => joint_weight_filtration_ternary (hb.exists_polynomial_lift_with_support Sum.inl) (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr a)) (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr a))
      fun u w _ => u ≠ 1 → w = 0))).mono (by omega) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  eta_reduce
  by_cases hx : b x = 1
  · simp [hx, hΦ]
  · simp [hx, algebraic_independent_of_adjoin_eq_top, ← funext_iff]

lemma sum_fun_sum_equiv {X A B : Type} [Fintype X] [Fintype A] [Fintype B] (f : (X → A ⊕ B → F) → DifferentialHeightData) :
    ∑ u, f u = ∑ a : X → A → F, ∑ b : X → B → F, f fun g => Sum.elim (a g) (b g) := by
  exact (((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ =>
    (Equiv.sumArrowEquivProdArrow A B F).symm)).sum_comp f).symm.trans
    (Fintype.sum_prod_type' fun (a : X → A → F) (b : X → B → F) => f fun g => Sum.elim (a g) (b g))

variable {Θ scale_eq_1 : (modular_matrix_space T → ι → F) → DifferentialHeightData}
lemma prescribed_exponents_mono_congr (h : has_prescribed_valuation_exponents s Θ) (hs : s ≤ s') (e : ∀ x, scale_eq_1 x = Θ x) : has_prescribed_valuation_exponents s' scale_eq_1 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  exact ⟨A, C, _, _, arg, rel, h1.trans hs, h2.trans hs, fun x => (e x).trans (h3 x)⟩
lemma prescribed_exponents_of_prefix_permutation {Ψ : (modular_matrix_space T × ι → F) → DifferentialHeightData} (h : joint_weight_filtration s Ψ) :
    has_prescribed_valuation_exponents s fun x => ∏ g, Ψ fun p => x (g + p.1) p.2 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨A, C, _, _, fun c t =>
    (arg c t).elim (fun p => (p.1, Sum.inl p.2)) fun a => (0, Sum.inr a),
    rel, h1, h2, fun x => ?_⟩
  simp only [h3, ← sum_pi_prod_eq_prod_sum]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with p | a <;> simp [hp]
lemma prescribed_exponents_sum {B : Type} [Fintype B] {Θ : (modular_matrix_space T → ι ⊕ B → F) → DifferentialHeightData} (h : has_prescribed_valuation_exponents s Θ) :
    has_prescribed_valuation_exponents (card B + s) fun x => ∑ b : modular_matrix_space T → B → F, Θ fun g => Sum.elim (x g) (b g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => ((arg c t).1,
    ((arg c t).2.elim (Sum.elim Sum.inl fun b => Sum.inr (Sum.inl b)) fun a => Sum.inr (Sum.inr a) :
      ι ⊕ (B ⊕ A))), rel,
    by simp <;> omega, by omega, fun x => ?_⟩
  rw [sum_fun_sum_equiv]
  simp only [h3]
  refine sum_congr rfl fun b _ => sum_congr rfl fun u _ => prod_congr rfl fun g _ =>
    prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with ⟨d, (i | i) | i⟩ <;> simp [hp]
lemma real_matrix_map_mul (h : has_prescribed_valuation_exponents s Θ) (h' : has_prescribed_valuation_exponents s' scale_eq_1) : has_prescribed_valuation_exponents (s + s') fun x => Θ x * scale_eq_1 x := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  obtain ⟨A', C', _, _, arg', weighted_assignment_term, h_loc_21736, h2', h_loc_24669⟩ := h'
  refine ⟨A ⊕ A', C ⊕ C', inferInstance, inferInstance,
    Sum.elim (fun c t => ((arg c t).1, (arg c t).2.map id .inl))
    fun c t => ((arg' c t).1, (arg' c t).2.map id .inr), Sum.elim rel weighted_assignment_term,
    by simp <;> omega, by simp <;> omega, fun x => ?_⟩
  simp only [h3, h_loc_24669]
  rw [sum_fun_sum_equiv, sum_mul_sum]
  simp [← prod_mul_distrib, Fintype.prod_sum_type, Sum.elim_map, Function.comp_def]
lemma prescribed_exponents_comp_coordinatewise {f : (κ → F) → ι → F} (h : has_prescribed_valuation_exponents s Θ) (hf : ∀ i, depends_on_one_coordinate (f · i)) :
    has_prescribed_valuation_exponents s fun x => Θ fun g => f (x g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose j φ hj using hf
  refine ⟨A, C, _, _, fun c t => ((arg c t).1, (arg c t).2.map j id),
    fun c => (rel c).fg_adjoin_and_is_transcendence_basis fun t => (arg c t).2.elim φ fun _ => id, h1, h2, fun x => ?_⟩
  simp only [h3, padic_presentation_condition.eval_aeval_sum_option]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with ⟨d, i | a⟩ <;> simp [hp, hj]
lemma joint_weight_filtration_uncurry (h : has_prescribed_valuation_exponents s Θ) : joint_weight_filtration (2 ^ T * s) fun x : modular_matrix_space T × ι → F => Θ fun g i => x (g, i) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨modular_matrix_space T × A, modular_matrix_space T × C, inferInstance, inferInstance, fun p t =>
    (arg p.2 t).2.map (p.1 + (arg p.2 t).1, ·) (p.1 + (arg p.2 t).1, ·), fun p => rel p.2,
    by simp [h1], by simp [h2],
    fun x => ?_⟩
  simp only [h3]
  rw [← (Equiv.curry (modular_matrix_space T) A F).sum_comp]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun g _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with ⟨d, i | b⟩ <;> simp [hp]
lemma exists_constant_fiber_selector (h : has_prescribed_valuation_exponents s Θ) (b : ι) (v : F) : ∃ scale_eq_1 : (modular_matrix_space T → ι → F) → DifferentialHeightData, has_prescribed_valuation_exponents (10 * s) scale_eq_1 ∧
    ∀ x c, (∀ g, x g b = c) → scale_eq_1 x = if c = v then Θ x else 1 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have hf : depends_on_one_coordinate fun y : modular_matrix_space T × (ι ⊕ A) → F => (algebraic_independent_of_adjoin_eq_top (y (0, Sum.inl b) = v) : F) :=
    (depends_on_one_coordinate.exists_complex_lattice_realization ((0 : modular_matrix_space T), (Sum.inl b : ι ⊕ A))).map fun u => algebraic_independent_of_adjoin_eq_top (u = v)
  refine ⟨_, prescribed_exponents_mono_congr (prescribed_exponents_sum (prescribed_exponents_of_prefix_permutation ((joint_weight_filtration_prod fun c => joint_weight_filtration_of_relation hf (arg c) (rel c)).mul
    (joint_weight_filtration_forall fun a => joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (0, Sum.inl b)) (depends_on_one_coordinate.exists_complex_lattice_realization (0, Sum.inr a))
      (depends_on_one_coordinate.exists_complex_lattice_realization (0, Sum.inr a))
      fun u w _ => u ≠ v → w = 0)))) (by omega) fun _ => rfl, fun x c hx => ?_⟩
  simp only [add_zero, Sum.elim_inl, Sum.elim_inr, hx]
  by_cases hc : c = v
  · subst hc
    simp [algebraic_independent_of_adjoin_eq_top, h3]
  · simp only [ne_eq, hc, PolynomialEliminationData.false_indicator_eq_zero, zero_ne_one, ↓reduceIte, prod_const_one, one_mul,
      not_false_eq_true, true_implies,
      PolynomialEliminationData.prod_indicator_eq_indicator_forall]
    rw [Fintype.sum_eq_single 0 fun u hu => indicator_eq_zero_of_not fun h => hu (funext fun g => funext (h g))]
    simp
lemma exists_preimage_of_mem_field_range {b : modular_matrix_space T → F} (h : ∀ g i, b (g + Pi.single i 1) = b g) (g) : b g = b 0 := by
  have key : ∀ S : Finset (Fin T), b (∑ i ∈ S, Pi.single i (g i)) = b 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      rw [sum_insert hj, add_comm]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g j) with e | e <;> simp [e, h, ih]
  simpa [Finset.univ_sum_single] using key univ
lemma adjoint_vanishing_relation (h : has_prescribed_valuation_exponents s Θ) (h' : has_prescribed_valuation_exponents s' scale_eq_1) : has_prescribed_valuation_exponents (10 * (s + s') + T + 1) fun x => Θ x + scale_eq_1 x := by
  obtain ⟨P, hP, component_mul_projection_apply⟩ := exists_constant_fiber_selector (prescribed_exponents_comp_coordinatewise (κ := ι ⊕ Unit) (f := fun y i => y (Sum.inl i)) h
    fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (Sum.inr ()) 0
  obtain ⟨Q, hQ, complex_auxiliary_function_1⟩ := exists_constant_fiber_selector (prescribed_exponents_comp_coordinatewise (κ := ι ⊕ Unit) (f := fun y i => y (Sum.inl i)) h'
    fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (Sum.inr ()) 1
  refine prescribed_exponents_mono_congr (prescribed_exponents_sum (real_matrix_map_mul (real_matrix_map_mul hP hQ) (prescribed_exponents_of_prefix_permutation (joint_weight_filtration_forall fun i : Fin T =>
    joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (0, Sum.inr ())) (depends_on_one_coordinate.exists_complex_lattice_realization (Pi.single i 1, Sum.inr ())) (depends_on_one_coordinate.exists_complex_lattice_realization (0, Sum.inr ()))
      fun u w _ => u = w)))) (by simp <;> omega) fun x => ?_
  have h_loc_12186 := fun c => component_mul_projection_apply (fun g => Sum.elim (x g) fun _ => c) c fun _ => rfl
  have h_loc_6183 := fun c => complex_auxiliary_function_1 (fun g => Sum.elim (x g) fun _ => c) c fun _ => rfl
  rw [← Fintype.sum_of_injective (fun (c : F) (_ : modular_matrix_space T) (_ : Unit) => c)
    (fun c c' e => congrFun (congrFun e 0) ()) _ _ ?_ fun _ => rfl]
  · rw [show (univ : Finset F) = {0, 1} from rfl, sum_pair zero_ne_one]
    simp [h_loc_12186, h_loc_6183]
  · intro u hu
    simp only [Sum.elim_inr, add_zero, PolynomialEliminationData.prod_indicator_eq_indicator_forall]
    rw [indicator_eq_zero_of_not, mul_zero]
    intro szp_100
    exact hu ⟨u 0 (), funext fun g => funext fun _ =>
      (exists_preimage_of_mem_field_range (b := fun g => u g ()) (fun g i => (szp_100 g i).symm) g).symm⟩

theorem valuation_exponent_laws : ValuationExponentLaws :=
  ⟨fun h hs => prescribed_exponents_mono_congr h hs fun _ => rfl,
    fun h => prescribed_exponents_mono_congr (prescribed_exponents_of_prefix_permutation (joint_weight_filtration_reindex h fun i => ((0 : modular_matrix_space _), i))) le_rfl fun x => by simp,
    real_matrix_map_mul, adjoint_vanishing_relation, prescribed_exponents_sum, prescribed_exponents_comp_coordinatewise, joint_weight_filtration_uncurry⟩
lemma has_prescribed_valuation_exponents.lift' {V V' : Val} (h : V.Le V') {Θ : (modular_matrix_space T → ι → F) → DifferentialHeightData} (H : @has_prescribed_valuation_exponents V _ _ s Θ) :
    @has_prescribed_valuation_exponents V' _ _ s Θ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose f r hr using fun c => padic_presentation_condition.exists_common_number_field h (rel c)
  exact ⟨A, C, _, _, fun c t => arg c (r c t), f, h1, h2, fun x => (h3 x).trans
    (sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
(hr c _).symm)⟩
lemma has_prescribed_valuation_exponents.lift (H : @has_prescribed_valuation_exponents Val.aeval_zero_of_universal_vanishing _ _ s Θ) : has_prescribed_valuation_exponents s Θ := has_prescribed_valuation_exponents.lift' (Val.abs_block_entry_le _) H
end
end Ari_102.PolynomialEliminationData
