import P.ComputableInv_M89167
import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeFieldElementCondition_M46760
import P.AbsNormSpanNatCast_M27523
import P.MemRangeOfFiniteAutomorphismOrbit_M11823
import P.ExistsAlgClosedValuationExtension_M76893
import P.SubstitutionAdditionLaw_M29070
import P.ExistsBoundedReductionOfLocalBounds_M65448
import P.NsmulMemAdjointRepresentation_M72952
import P.TendstoOfFlatValuationTransfer_M33804

namespace int_106

variable {A : Type} [Primcodable A] {P Q : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop}

def cont_diff_at_complex_linear_apply {Ω : Type} (w : List Ω) (v : ℕ → Ω) (i : ℕ) : Ω := w.getD i (v (i - w.length))

theorem empty_list_action {Ω : Type} (v : ℕ → Ω) : cont_diff_at_complex_linear_apply [] v = v := by
  funext i; simp [cont_diff_at_complex_linear_apply]

theorem complex_linear_differential {Ω : Type} (x : Ω) (w : List Ω) (v : ℕ → Ω) :
    cont_diff_at_complex_linear_apply (x :: w) v = fun i => Nat.casesOn i x (cont_diff_at_complex_linear_apply w v) := by
  funext i; cases i <;> simp [cont_diff_at_complex_linear_apply]

theorem list_coordinate_eq_get {Ω : Type} {w : List Ω} (v : ℕ → Ω) {i : ℕ} (h : i < w.length) :
    cont_diff_at_complex_linear_apply w v i = w[i] := by
  simp [cont_diff_at_complex_linear_apply, h]

theorem iterated_transform_add {Ω : Type} {w : List Ω} {n : ℕ} (h : w.length = n) (v : ℕ → Ω) (i : ℕ) :
    cont_diff_at_complex_linear_apply w v (n + i) = v i := by
  subst h; simp [cont_diff_at_complex_linear_apply]

theorem uniform_padic_predicate.finite_condition_congr (h : uniform_padic_predicate P) (e : ∀ a p [Fact p.Prime] v, P a p v ↔ Q a p v) :
    uniform_padic_predicate Q := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a p _ v => (e a p v).symm.trans (h a p v)⟩

theorem uniform_padic_predicate.prime_power_window_not (h : uniform_padic_predicate P) : uniform_padic_predicate fun a p _ v => ¬ P a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun a => .not (φ a), val_166.computable_nat_pair (Computable.const 3) hφ,
    fun a p _ v => by simp only [h, FormalPointLift.IsSaturated_1]⟩

theorem uniform_padic_predicate.eve_100 (h : uniform_padic_predicate P) (h' : uniform_padic_predicate Q) :
    uniform_padic_predicate fun a p _ v => P a p v ∧ Q a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  exact ⟨fun a => .and (φ a) (ψ a), val_166.computable_nat_pair (Computable.const 4) (val_166.computable_nat_pair hφ hψ),
    fun a p _ v => by simp only [h, h', FormalPointLift.IsSaturated_1]⟩

theorem uniform_padic_predicate.comp {B : Type} [Primcodable B] (h : uniform_padic_predicate P) {g : B → A}
    (hg : Computable g) {l : B → List ℕ} (hl : Computable l) :
    uniform_padic_predicate fun b p _ v => P (g b) p fun i => v ((l b).getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => .exists_polynomial_lift_with_support (l b) (φ (g b)),
    val_166.computable_nat_pair (Computable.const 6) (val_166.computable_nat_pair (val_166.polynomial_family_assignment hl) (hφ.comp hg)),
    fun a p _ v => by simp only [h, FormalPointLift.IsSaturated_1]⟩

theorem uniform_padic_predicate.index {B : Type} [Primcodable B] (h : uniform_padic_predicate P) {g : B → A}
    (hg : Computable g) : uniform_padic_predicate fun b p _ v => P (g b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => φ (g b), hφ.comp hg, fun a p _ v => h _ p v⟩

theorem uniform_padic_predicate.const {q : A → Prop} (hq : ComputablePred q) :
    uniform_padic_predicate fun a _ _ _ => q a := by
  classical
  exact ((tensor_prime_condition.computable_ite hq tensor_prime_condition.exists_bounded_local_ideal_expansion tensor_prime_condition.tendsto_of_flat_valuation_transfer).eq tensor_prime_condition.exists_bounded_local_ideal_expansion).finite_condition_congr fun a p _ v => by
    by_cases h : q a <;> simp [h]

theorem exists_saturated_word (p : ℕ) [Fact p.Prime] (n : ℕ) (φ : FormalPointLift) (v : ℕ → PadicAlgCl p) :
    (FormalPointLift.ex^[n] φ).IsSaturated_1 p v ↔ ∃ w : List (PadicAlgCl p), w.length = n ∧ φ.IsSaturated_1 p (cont_diff_at_complex_linear_apply w v) := by
  induction n generalizing φ with
  | zero => simp [empty_list_action]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨w, hw, x, hx⟩
      exact ⟨x :: w, by simp [hw], by rwa [complex_linear_differential]⟩
    · rintro ⟨_ | ⟨x, w⟩, hw, hx⟩
      · simp at hw
      · exact ⟨w, by simpa using hw, x, by rwa [complex_linear_differential] at hx⟩

theorem uniform_padic_predicate.exists_padic_list_of_length (h : uniform_padic_predicate P) {n : A → ℕ} (hn : Computable n) :
    uniform_padic_predicate fun a p _ v => ∃ w : List (PadicAlgCl p), w.length = n a ∧ P a p (cont_diff_at_complex_linear_apply w v) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => FormalPointLift.ex^[n a] (φ a), (val_166.iterate (h := fun _ c => Nat.pair 5 c)
    (val_166.computable_nat_pair (Computable.const 5) Computable.snd) hn hφ).of_eq fun a => ?_,
    fun a p _ v => by simp only [h, exists_saturated_word]⟩
  beta_reduce
  induction n a with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, FormalPointLift.exists_bounded_projection_code]

theorem uniform_padic_predicate.uniform_padic_forall_list {B : Type} [Primcodable B]
    {R : A × B → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop} (h : uniform_padic_predicate R)
    {l : A → List B} (hl : Computable l) :
    uniform_padic_predicate fun a p _ v => ∀ b ∈ l a, R (a, b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .and (φ (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (val_166.foldr hl (h := fun a b s => Nat.pair 4 (Nat.pair (φ (a, b)).exists_bounded_projection_code s))
      (s := fun _ => (FormalPointLift.eq (.nat 0) (.nat 0)).exists_bounded_projection_code)
      (val_166.computable_nat_pair (Computable.const 4) (val_166.computable_nat_pair
        (hφ.comp (Computable.fst.pair (val_166.exists_level_three_translate Computable.snd))) (val_166.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [FormalPointLift.IsSaturated_1]
    | cons b l ih => rw [List.forall_mem_cons, ih, h]; rfl

theorem uniform_padic_predicate.exists_prime_list_encoding [Primcodable Alg_100] {e : MarkedSubalgebraFamily} (he : ComputableAlgebraicPresentation e) (h : uniform_padic_predicate P) :
    ComputablePred fun x : A × ℕ × List Alg_100 =>
      ∃ _ : Fact x.2.1.Prime, P x.1 x.2.1 fun i => e x.2.1 (x.2.2.getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine (val_166.comp_pow_eq_pow_comp he.sat (g := fun x : A × ℕ × List Alg_100 => ((x.2.1, (φ x.1).exists_bounded_projection_code), x.2.2))
    (((val_166.exists_level_three_translate Computable.snd).pair (hφ.comp Computable.fst)).pair (val_166.snd Computable.snd))).of_eq
    fun x => ⟨?_, ?_⟩
  · rintro ⟨hp, ψ, e, hs⟩
    exact ⟨hp, (h _ _ _).2 (FormalPointLift.binary_encoding_inj_on e ▸ hs)⟩
  · rintro ⟨hp, hs⟩
    exact ⟨hp, _, rfl, (h _ _ _).1 hs⟩

end int_106
