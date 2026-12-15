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
import P.EffectiveForm_M59202
import P.ExistsUniformTraceBound_M06476

namespace int_106

abbrev prime_indexed_family (A : Type) := A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop

abbrev MonotoneTensorFunctional (A : Type) := A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → PadicAlgCl p

theorem RingExpr.binary_encoding_inj_on : ∀ {a b : RingExpr}, a.exists_bounded_projection_code = b.exists_bounded_projection_code → a = b := by
  intro a
  induction a with
  | var i => intro b h; cases b <;> simp_all [RingExpr.exists_bounded_projection_code]
  | nat i => intro b h; cases b <;> simp_all [RingExpr.exists_bounded_projection_code]
  | add a a' ih ih' =>
    intro b h; cases b <;> simp [RingExpr.exists_bounded_projection_code] at h
    rw [ih h.1, ih' h.2]
  | mul a a' ih ih' =>
    intro b h; cases b <;> simp [RingExpr.exists_bounded_projection_code] at h
    rw [ih h.1, ih' h.2]
  | neg a ih =>
    intro b h; cases b <;> simp [RingExpr.exists_bounded_projection_code] at h
    rw [ih h]
  | inv a ih =>
    intro b h; cases b <;> simp [RingExpr.exists_bounded_projection_code] at h
    rw [ih h]

theorem FormalPointLift.binary_encoding_inj_on : ∀ {a b : FormalPointLift}, a.exists_bounded_projection_code = b.exists_bounded_projection_code → a = b := by
  intro a
  induction a with
  | eq a a' =>
    intro b h; cases b <;> simp [FormalPointLift.exists_bounded_projection_code] at h
    rw [RingExpr.binary_encoding_inj_on h.1, RingExpr.binary_encoding_inj_on h.2]
  | base a =>
    intro b h; cases b <;> simp [FormalPointLift.exists_bounded_projection_code] at h
    rw [RingExpr.binary_encoding_inj_on h]
  | int a =>
    intro b h; cases b <;> simp [FormalPointLift.exists_bounded_projection_code] at h
    rw [RingExpr.binary_encoding_inj_on h]
  | not a ih =>
    intro b h; cases b <;> simp [FormalPointLift.exists_bounded_projection_code] at h
    rw [ih h]
  | and a a' ih ih' =>
    intro b h; cases b <;> simp [FormalPointLift.exists_bounded_projection_code] at h
    rw [ih h.1, ih' h.2]
  | ex a ih =>
    intro b h; cases b <;> simp [FormalPointLift.exists_bounded_projection_code] at h
    rw [ih h]
  | exists_polynomial_lift_with_support l a ih =>
    intro b h; cases b <;> simp [FormalPointLift.exists_bounded_projection_code] at h
    rw [h.1, ih h.2]

variable {A B : Type} [Primcodable A] [Primcodable B]

def tensor_prime_condition (F : MonotoneTensorFunctional A) : Prop :=
  ∃ t : A → RingExpr, Computable (fun a => (t a).exists_bounded_projection_code) ∧
    ∀ (a : A) (p : ℕ) [Fact p.Prime] (v : ℕ → PadicAlgCl p), F a p v = (t a).eval v

namespace tensor_prime_condition

variable {F G : MonotoneTensorFunctional A}

theorem ideal_morphism_transport (h : tensor_prime_condition F) (e : ∀ a p [Fact p.Prime] v, F a p v = G a p v) : tensor_prime_condition G := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a p _ v => (e a p v).symm.trans (h a p v)⟩

theorem comp (h : tensor_prime_condition F) {g : B → A} (hg : Computable g) : tensor_prime_condition fun b p _ v => F (g b) p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a p _ v => h _ p v⟩

theorem exists_complex_lattice_realization {i : A → ℕ} (hi : Computable i) : tensor_prime_condition fun a _ _ v => v (i a) :=
  ⟨fun a => .var (i a), val_166.computable_nat_pair (Computable.const 0) hi, fun _ _ _ _ => rfl⟩

theorem linear_differential_operator_identity {i : A → ℕ} (hi : Computable i) : tensor_prime_condition fun a p _ _ => (i a : PadicAlgCl p) :=
  ⟨fun a => .nat (i a), val_166.computable_nat_pair (Computable.const 1) hi, fun _ _ _ _ => rfl⟩

theorem mul (h : tensor_prime_condition F) (h' : tensor_prime_condition G) : tensor_prime_condition fun a p _ v => F a p v * G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .mul (t a) (s a), val_166.computable_nat_pair (Computable.const 3) (val_166.computable_nat_pair ht hs),
    fun a p _ v => by simp only [h, h', RingExpr.eval]⟩

theorem exists_bounded_local_ideal_expansion : tensor_prime_condition fun (_ : A) p _ _ => (0 : PadicAlgCl p) :=
  (linear_differential_operator_identity (Computable.const 0)).ideal_morphism_transport fun _ _ _ _ => Nat.cast_zero

theorem tendsto_of_flat_valuation_transfer : tensor_prime_condition fun (_ : A) p _ _ => (1 : PadicAlgCl p) :=
  (linear_differential_operator_identity (Computable.const 1)).ideal_morphism_transport fun _ _ _ _ => Nat.cast_one

theorem computable_ite {q : A → Prop} [DecidablePred q] (hq : ComputablePred q) (h : tensor_prime_condition F) (h' : tensor_prime_condition G) :
    tensor_prime_condition fun a p _ v => if q a then F a p v else G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => if q a then t a else s a, (val_166.computable_ite hq ht hs).of_eq fun a => by
    beta_reduce; split_ifs <;> rfl,
    fun a p _ v => by beta_reduce; split_ifs <;> simp only [h, h']⟩

theorem is_term_list_sum {F : MonotoneTensorFunctional (A × B)} (h : tensor_prime_condition F) {l : A → List B} (hl : Computable l) :
    tensor_prime_condition fun a p _ v => ((l a).map fun b => F (a, b) p v).sum := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .add (t (a, b)) s) (.nat 0),
    (val_166.foldr hl (h := fun a b s => Nat.pair 2 (Nat.pair (t (a, b)).exists_bounded_projection_code s))
      (s := fun _ => (RingExpr.nat 0).exists_bounded_projection_code)
      (val_166.computable_nat_pair (Computable.const 2) (val_166.computable_nat_pair
        (ht.comp (Computable.fst.pair (val_166.exists_level_three_translate Computable.snd))) (val_166.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [RingExpr.eval]
    | cons b l ih => rw [List.map_cons, List.sum_cons, ih, h]; rfl

theorem is_term_list_prod {F : MonotoneTensorFunctional (A × B)} (h : tensor_prime_condition F) {l : A → List B} (hl : Computable l) :
    tensor_prime_condition fun a p _ v => ((l a).map fun b => F (a, b) p v).prod := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .mul (t (a, b)) s) (.nat 1),
    (val_166.foldr hl (h := fun a b s => Nat.pair 3 (Nat.pair (t (a, b)).exists_bounded_projection_code s))
      (s := fun _ => (RingExpr.nat 1).exists_bounded_projection_code)
      (val_166.computable_nat_pair (Computable.const 3) (val_166.computable_nat_pair
        (ht.comp (Computable.fst.pair (val_166.exists_level_three_translate Computable.snd))) (val_166.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [RingExpr.eval]
    | cons b l ih => rw [List.map_cons, List.prod_cons, ih, h]; rfl

theorem eq (h : tensor_prime_condition F) (h' : tensor_prime_condition G) : uniform_padic_predicate fun a p _ v => F a p v = G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .eq (t a) (s a), val_166.computable_nat_pair (Computable.const 0) (val_166.computable_nat_pair ht hs),
    fun a p _ v => by simp only [h, h', FormalPointLift.IsSaturated_1]⟩

end tensor_prime_condition

end int_106
