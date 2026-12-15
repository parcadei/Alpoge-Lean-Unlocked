import P.EffectiveForm_M76620

namespace ind_102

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

theorem add (h : tensor_prime_condition F) (h' : tensor_prime_condition G) : tensor_prime_condition fun a p _ v => F a p v + G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .add (t a) (s a), val_166.computable_nat_pair (Computable.const 2) (val_166.computable_nat_pair ht hs),
    fun a p _ v => by simp only [h, h', RingExpr.eval]⟩

theorem mul (h : tensor_prime_condition F) (h' : tensor_prime_condition G) : tensor_prime_condition fun a p _ v => F a p v * G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .mul (t a) (s a), val_166.computable_nat_pair (Computable.const 3) (val_166.computable_nat_pair ht hs),
    fun a p _ v => by simp only [h, h', RingExpr.eval]⟩

theorem exi_106 (h : tensor_prime_condition F) : tensor_prime_condition fun a p _ v => -F a p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .neg (t a), val_166.computable_nat_pair (Computable.const 4) ht,
    fun a p _ v => by simp only [h, RingExpr.eval]⟩

theorem exi_104 (h : tensor_prime_condition F) : tensor_prime_condition fun a p _ v => (F a p v)⁻¹ := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .inv (t a), val_166.computable_nat_pair (Computable.const 5) ht,
    fun a p _ v => by simp only [h, RingExpr.eval]⟩

theorem fg_adjoin_and_is_transcendence_basis (h : tensor_prime_condition F) (h' : tensor_prime_condition G) : tensor_prime_condition fun a p _ v => F a p v - G a p v :=
  (h.add h'.exi_106).ideal_morphism_transport fun _ _ _ _ => (sub_eq_add_neg _ _).symm

theorem hol_100 (h : tensor_prime_condition F) (h' : tensor_prime_condition G) : tensor_prime_condition fun a p _ v => F a p v / G a p v :=
  (h.mul h'.exi_104).ideal_morphism_transport fun _ _ _ _ => (div_eq_mul_inv _ _).symm

theorem exists_bounded_local_ideal_expansion : tensor_prime_condition fun (_ : A) p _ _ => (0 : PadicAlgCl p) :=
  (linear_differential_operator_identity (Computable.const 0)).ideal_morphism_transport fun _ _ _ _ => Nat.cast_zero

theorem tendsto_of_flat_valuation_transfer : tensor_prime_condition fun (_ : A) p _ _ => (1 : PadicAlgCl p) :=
  (linear_differential_operator_identity (Computable.const 1)).ideal_morphism_transport fun _ _ _ _ => Nat.cast_one

theorem period_uniformization_nat_cast (n : ℕ) [n.AtLeastTwo] : tensor_prime_condition fun (_ : A) p _ _ => (OfNat.ofNat n : PadicAlgCl p) :=
  linear_differential_operator_identity (Computable.const n)

theorem int {i : A → ℤ} (hi : Computable i) : tensor_prime_condition fun a p _ _ => (i a : PadicAlgCl p) :=
  ((linear_differential_operator_identity (val_166.induced_differential_operator hi)).fg_adjoin_and_is_transcendence_basis (linear_differential_operator_identity (val_166.induced_differential_operator (val_166.computable_neg hi)))).ideal_morphism_transport fun a p _ _ => by
    have := congrArg (Int.cast : ℤ → PadicAlgCl p) (Int.toNat_sub_toNat_neg (i a))
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this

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

theorem pow (h : tensor_prime_condition F) {n : A → ℕ} (hn : Computable n) : tensor_prime_condition fun a p _ v => F a p v ^ n a :=
  (is_term_list_prod (h.comp (Computable.fst (β := ℕ))) (val_166.exists_preimage_of_polynomial_relation hn)).ideal_morphism_transport fun _ _ _ _ => by simp

theorem compatible_transform_sum_range {F : MonotoneTensorFunctional (A × ℕ)} (h : tensor_prime_condition F) {n : A → ℕ} (hn : Computable n) :
    tensor_prime_condition fun a p _ v => ∑ i ∈ Finset.range (n a), F (a, i) p v :=
  (is_term_list_sum h (val_166.exists_preimage_of_polynomial_relation hn)).ideal_morphism_transport fun _ _ _ _ => rfl

theorem is_term_sum_1 {ι : Type} [Fintype ι] {F : ι → MonotoneTensorFunctional A} (h : ∀ i, tensor_prime_condition (F i)) :
    tensor_prime_condition fun a p _ v => ∑ i, F i a p v := by
  classical
  suffices ∀ s : Finset ι, tensor_prime_condition fun a p _ v => ∑ i ∈ s, F i a p v from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact exists_bounded_local_ideal_expansion
  | insert i s hi ih => exact ((h i).add ih).ideal_morphism_transport fun _ _ _ _ => (Finset.sum_insert hi).symm

theorem is_term_prod {ι : Type} [Fintype ι] {F : ι → MonotoneTensorFunctional A} (h : ∀ i, tensor_prime_condition (F i)) :
    tensor_prime_condition fun a p _ v => ∏ i, F i a p v := by
  classical
  suffices ∀ s : Finset ι, tensor_prime_condition fun a p _ v => ∏ i ∈ s, F i a p v from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact tendsto_of_flat_valuation_transfer
  | insert i s hi ih => exact ((h i).mul ih).ideal_morphism_transport fun _ _ _ _ => (Finset.prod_insert hi).symm

theorem eq (h : tensor_prime_condition F) (h' : tensor_prime_condition G) : uniform_padic_predicate fun a p _ v => F a p v = G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .eq (t a) (s a), val_166.computable_nat_pair (Computable.const 0) (val_166.computable_nat_pair ht hs),
    fun a p _ v => by simp only [h, h', FormalPointLift.IsSaturated_1]⟩

theorem exists_valuation_adapted_coordinates (h : tensor_prime_condition F) :
    uniform_padic_predicate fun a p _ v => ∃ x : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = F a p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .base (t a), val_166.computable_nat_pair (Computable.const 1) ht,
    fun a p _ v => by simp only [h, FormalPointLift.IsSaturated_1]⟩

theorem padic_integrality_of_tensor_prime (h : tensor_prime_condition F) :
    uniform_padic_predicate fun a p _ v => ∃ x : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = F a p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .int (t a), val_166.computable_nat_pair (Computable.const 2) ht,
    fun a p _ v => by simp only [h, FormalPointLift.IsSaturated_1]⟩

end tensor_prime_condition

end ind_102
