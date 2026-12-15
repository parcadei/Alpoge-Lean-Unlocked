import P.RePredExistsOfComputable_M60241

namespace ind_102

open Height Polynomial

section
variable {Ω : Type} [Field Ω]

def bou_100 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

end

abbrev Alg_100 := AlgebraicClosure ℚ

abbrev Equ_100 := IntermediateField ℚ Alg_100

noncomputable abbrev compatible_group_actions (k : Equ_100) := bou_100 (k : Set Alg_100)

def padic_automorphism_condition {p : ℕ} [Fact p.Prime] (e : Alg_100 →+* PadicAlgCl p) (q : ℕ) (g : RingAut Alg_100) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

inductive RingExpr
  | var (i : ℕ)
  | nat (n : ℕ)
  | add (a b : RingExpr)
  | mul (a b : RingExpr)
  | neg (a : RingExpr)
  | inv (a : RingExpr)

inductive FormalPointLift
  | eq (a b : RingExpr)
  | base (a : RingExpr)
  | int (a : RingExpr)
  | not (φ : FormalPointLift)
  | and (φ ψ : FormalPointLift)
  | ex (φ : FormalPointLift)
  | exists_polynomial_lift_with_support (l : List ℕ) (φ : FormalPointLift)

def RingExpr.exists_bounded_projection_code : RingExpr → ℕ
  | var i => Nat.pair 0 i
  | nat n => Nat.pair 1 n
  | add a b => Nat.pair 2 (Nat.pair a.exists_bounded_projection_code b.exists_bounded_projection_code)
  | mul a b => Nat.pair 3 (Nat.pair a.exists_bounded_projection_code b.exists_bounded_projection_code)
  | neg a => Nat.pair 4 a.exists_bounded_projection_code
  | inv a => Nat.pair 5 a.exists_bounded_projection_code

def FormalPointLift.exists_bounded_projection_code : FormalPointLift → ℕ
  | eq a b => Nat.pair 0 (Nat.pair a.exists_bounded_projection_code b.exists_bounded_projection_code)
  | base a => Nat.pair 1 a.exists_bounded_projection_code
  | int a => Nat.pair 2 a.exists_bounded_projection_code
  | not φ => Nat.pair 3 φ.exists_bounded_projection_code
  | and φ ψ => Nat.pair 4 (Nat.pair φ.exists_bounded_projection_code ψ.exists_bounded_projection_code)
  | ex φ => Nat.pair 5 φ.exists_bounded_projection_code
  | exists_polynomial_lift_with_support l φ => Nat.pair 6 (Nat.pair (Encodable.encode l) φ.exists_bounded_projection_code)

def RingExpr.eval {Ω : Type} [Field Ω] (v : ℕ → Ω) : RingExpr → Ω
  | var i => v i
  | nat n => n
  | add a b => a.eval v + b.eval v
  | mul a b => a.eval v * b.eval v
  | neg a => -a.eval v
  | inv a => (a.eval v)⁻¹

def FormalPointLift.IsSaturated_1 (p : ℕ) [Fact p.Prime] : FormalPointLift → (ℕ → PadicAlgCl p) → Prop
  | eq a b, v => a.eval v = b.eval v
  | base a, v => ∃ x : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | int a, v => ∃ x : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | not φ, v => ¬ φ.IsSaturated_1 p v
  | and φ ψ, v => φ.IsSaturated_1 p v ∧ ψ.IsSaturated_1 p v
  | ex φ, v => ∃ x, φ.IsSaturated_1 p fun i => Nat.casesOn i x v
  | exists_polynomial_lift_with_support l φ, v => φ.IsSaturated_1 p fun i => v (l.getD i 0)

abbrev MarkedSubalgebraFamily := ∀ (p : ℕ) [Fact p.Prime], Alg_100 →+* PadicAlgCl p

structure EffectiveForm_1 [Primcodable Alg_100] (e : MarkedSubalgebraFamily) : Prop where
  add : Computable₂ fun a b : Alg_100 => a + b
  mul : Computable₂ fun a b : Alg_100 => a * b
  conj : ComputablePred fun x : List Alg_100 × List Alg_100 => ∃ g : RingAut Alg_100, x.1.map g = x.2
  sat : ComputablePred fun x : (ℕ × ℕ) × List Alg_100 => ∃ (_ : Fact x.1.1.Prime) (φ : FormalPointLift),
    φ.exists_bounded_projection_code = x.1.2 ∧ φ.IsSaturated_1 x.1.1 fun i => e x.1.1 (x.2.getD i 0)

def bounded_embedding_set (b : ℕ) : Set Alg_100 :=
  {z | ∃ g : ℤ[X], g ≠ 0 ∧ g.natDegree ≤ b ∧ (∀ i, (g.coeff i).natAbs ≤ b) ∧ aeval z g = 0}

noncomputable abbrev gen (α : Alg_100) : Equ_100 := IntermediateField.adjoin ℚ {α}

instance (α : Alg_100) : NumberField (gen α) where
  to_finiteDimensional :=
    IntermediateField.adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic α).isIntegral

def uniform_padic_predicate {A : Type} [Primcodable A]
    (P : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop) : Prop :=
  ∃ φ : A → FormalPointLift, Computable (fun a => (φ a).exists_bounded_projection_code) ∧
    ∀ (a : A) (p : ℕ) [Fact p.Prime] (v : ℕ → PadicAlgCl p), P a p v ↔ (φ a).IsSaturated_1 p v

end ind_102

namespace ind_102.val_166

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem matrix_span_of_local_relations {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2)
    (h : ∀ a, ∃ b, r a b) : ∃ f : α → β, Computable f ∧ ∀ a, r a (f a) := by
  classical
  let P : α → ℕ → Prop := fun a n => ∃ b ∈ (Encodable.decode n : Option β).toList, r a b
  have hP : ComputablePred fun x : α × ℕ => P x.1 x.2 :=
    computable_pred_exists_mem_list (r := fun (x : α × ℕ) b => r x.1 b) (comp_pow_eq_pow_comp hr (g := fun y : (α × ℕ) × β => (y.1.1, y.2))
      (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  have ex : ∀ a, ∃ n, P a n := fun a => by
    obtain ⟨b, hb⟩ := h a
    exact ⟨Encodable.encode b, b, by simp, hb⟩
  choose f h1 h2 using fun a => Nat.find_spec (ex a)
  refine ⟨f, Computable.option_some_iff.1
    ((Computable.decode.comp (Computable.find hP ex)).of_eq fun a => ?_), h2⟩
  simpa using h1 a

class ComputableAlgebraicArithmetic [Primcodable Alg_100] : Prop where
  add : Computable₂ fun a b : Alg_100 => a + b
  mul : Computable₂ fun a b : Alg_100 => a * b

variable [Primcodable Alg_100]

theorem _root_.ind_102.EffectiveForm_1.computable_arithmetic_of_effective {e : MarkedSubalgebraFamily} (he : EffectiveForm_1 e) : ComputableAlgebraicArithmetic := ⟨he.add, he.mul⟩

variable [ComputableAlgebraicArithmetic] {f g : α → Alg_100}

@[fun_prop] theorem computable_pointwise_add_3 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  ComputableAlgebraicArithmetic.add.comp hf hg

@[fun_prop] theorem normalized_inverse_mul (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  ComputableAlgebraicArithmetic.mul.comp hf hg

@[fun_prop] theorem computable_neg_1 (hf : Computable f) : Computable fun a => -f a :=
  (normalized_inverse_mul (const (-1)) hf).of_eq fun _ => by simp

@[fun_prop] theorem computable_sub_1 (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  (computable_pointwise_add_3 hf (computable_neg_1 hg)).of_eq fun _ => by ring

@[fun_prop] theorem computable_inv (hf : Computable f) : Computable fun a => (f a)⁻¹ := by
  obtain ⟨i, h1, h2⟩ := matrix_span_of_local_relations (r := fun a b : Alg_100 => a * b = 1 ∨ a = 0 ∧ b = 0)
    (computable_pred_or (computable_pred_eq (by fun_prop) (by fun_prop))
      (eventually_mono (computable_pred_eq (by fun_prop) (by fun_prop)) (computable_pred_eq (by fun_prop) (by fun_prop))))
    fun a => ⟨a⁻¹, by by_cases h : a = 0 <;> simp [h]⟩
  refine (h1.comp hf).of_eq fun a => ?_
  rcases h2 (f a) with h | h
  · exact eq_inv_of_mul_eq_one_right h
  · rw [h.2, h.1, inv_zero]

@[fun_prop] theorem computable_div (hf : Computable f) (hg : Computable g) : Computable fun a => f a / g a :=
  (normalized_inverse_mul hf (computable_inv hg)).of_eq fun _ => (div_eq_mul_inv _ _).symm

@[fun_prop] theorem computable_pow_of_computable_exponent (hf : Computable f) {n : α → ℕ} (hn : Computable n) :
    Computable fun a => f a ^ n a :=
  (iterate (h := fun a x => f a * x) (by fun_prop) hn (const 1)).of_eq fun a => by simp

@[fun_prop] theorem computable_algebraic_nat_cast {n : α → ℕ} (hn : Computable n) : Computable fun a => (n a : Alg_100) :=
  (iterate (h := fun _ (x : Alg_100) => 1 + x) (by fun_prop) hn (const 0)).of_eq fun a => by simp

@[fun_prop] theorem algebraic_integer_cast_computable {n : α → ℤ} (hn : Computable n) : Computable fun a => (n a : Alg_100) :=
  (computable_sub_1 (computable_algebraic_nat_cast (induced_differential_operator hn)) (computable_algebraic_nat_cast (induced_differential_operator (computable_neg hn)))).of_eq fun a => by
    have := congrArg (Int.cast : ℤ → Alg_100) (Int.toNat_sub_toNat_neg (n a))
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this

@[fun_prop] theorem quot_of_size_sum {l : α → List Alg_100} (hl : Computable l) : Computable fun a => (l a).sum :=
  (foldr hl (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction l a <;> simp [*]

@[fun_prop] theorem quot_size_prod {l : α → List Alg_100} (hl : Computable l) : Computable fun a => (l a).prod :=
  (foldr hl (h := fun _ b s => b * s) (s := fun _ => 1) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction l a <;> simp [*]

open Classical in
noncomputable def bounded_height_family_estimate (bounded_complexity_polynomial_locus ws : List Alg_100) (z : Alg_100) : Alg_100 := ws.getD (bounded_complexity_polynomial_locus.idxOf z) 0

omit [ComputableAlgebraicArithmetic] in
@[fun_prop] theorem computable_height_family_estimate {bounded_complexity_polynomial_locus ws : α → List Alg_100} (hz : Computable bounded_complexity_polynomial_locus) (hw : Computable ws)
    (hf : Computable f) : Computable fun a => bounded_height_family_estimate (bounded_complexity_polynomial_locus a) (ws a) (f a) := by
  classical
  exact computable_list_get_default hw (by convert computable_idx_of hz hf) (const 0)

omit [Primcodable Alg_100] [ComputableAlgebraicArithmetic] in
theorem mapped_list_estimate_eq_image {bounded_complexity_polynomial_locus : List Alg_100} (σ : Alg_100 → Alg_100) {z : Alg_100} (h : z ∈ bounded_complexity_polynomial_locus) :
    bounded_height_family_estimate bounded_complexity_polynomial_locus (bounded_complexity_polynomial_locus.map σ) z = σ z := by
  classical
  have := List.idxOf_lt_length_iff.2 h
  unfold bounded_height_family_estimate
  rw [List.getD_eq_getElem _ _ (by simpa using this)]
  simp

omit [Primcodable Alg_100] [ComputableAlgebraicArithmetic] in
theorem exists_action_comp_embedding {p : ℕ} [Fact p.Prime] (e e' : Alg_100 →+* PadicAlgCl p) :
    ∃ σ : RingAut Alg_100, e' = e.comp (σ : Alg_100 →+* Alg_100) := by
  have : IsAlgClosure ℚ Alg_100 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ Alg_100 := IsAlgClosure.isGalois ℚ Alg_100
  let _ : Algebra Alg_100 (PadicAlgCl p) := e.toAlgebra
  have : IsScalarTower ℚ Alg_100 (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let φ : Alg_100 →ₐ[ℚ] PadicAlgCl p := e'.toRatAlgHom
  exact ⟨(φ.restrictNormal' Alg_100).toRingEquiv, RingHom.ext fun z =>
    (φ.restrictNormal_commutes Alg_100 z).symm⟩

omit [Primcodable Alg_100] [ComputableAlgebraicArithmetic] in
theorem mem_generator_stabilizer_iff {α : Alg_100} {g : RingAut Alg_100} : g ∈ compatible_group_actions (gen α) ↔ g α = α := by
  refine ⟨fun h => h α (IntermediateField.mem_adjoin_simple_self ℚ α), fun h z hz => ?_⟩
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx, h]
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

omit [Primcodable Alg_100] [ComputableAlgebraicArithmetic] in
theorem bounded_embedding_set_mono {a b : ℕ} (h : a ≤ b) : bounded_embedding_set a ⊆ bounded_embedding_set b :=
  fun _ ⟨g, h0, h1, h2, h3⟩ => ⟨g, h0, h1.trans h, fun i => (h2 i).trans h, h3⟩

omit [Primcodable Alg_100] [ComputableAlgebraicArithmetic] in
theorem aut_mem_bounded_embedding_set {b : ℕ} {z : Alg_100} (σ : RingAut Alg_100) (h : z ∈ bounded_embedding_set b) : σ z ∈ bounded_embedding_set b := by
  obtain ⟨g, h0, h1, h2, h3⟩ := h
  refine ⟨g, h0, h1, h2, ?_⟩
  have := Polynomial.hom_eval₂ g (algebraMap ℤ Alg_100) (σ : Alg_100 →+* Alg_100) z
  rw [← Polynomial.aeval_def, h3, map_zero, RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ Alg_100)]
    at this
  exact this.symm

omit [Primcodable Alg_100] [ComputableAlgebraicArithmetic] in
theorem minpoly_degree_le_of_bounded_embedding {b p : ℕ} [Fact p.Prime] (e : Alg_100 →+* PadicAlgCl p) {z : Alg_100}
    (h : z ∈ bounded_embedding_set b) : (minpoly ℚ_[p] (e z)).natDegree ≤ b := by
  obtain ⟨g, h0, h1, -, h3⟩ := h
  have h4 : g.map (algebraMap ℤ ℚ_[p]) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ_[p]).injective_int).2 h0
  have h5 : Polynomial.aeval (e z) (g.map (algebraMap ℤ ℚ_[p])) = 0 := by
    have := Polynomial.hom_eval₂ g (algebraMap ℤ Alg_100) e z
    rw [← Polynomial.aeval_def, h3, map_zero] at this
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, this]
    congr 1
    exact RingHom.ext_int _ _
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ h5) h4).trans
    (Polynomial.natDegree_map_le.trans h1)

end ind_102.val_166

namespace ind_102

def computable_saturated_formal_point_codes : Prop :=
  ComputablePred fun x : ℕ × ℕ => ∃ (_ : Fact x.1.Prime) (φ : FormalPointLift),
    φ.exists_bounded_projection_code = x.2 ∧ φ.IsSaturated_1 x.1 fun _ => 0

def algebraic_numbers_coding [Primcodable Alg_100] : Prop :=
  ComputablePred fun x : List Alg_100 × List Alg_100 => ∃ g : RingAut Alg_100, x.1.map g = x.2

def marked_family_condition [Primcodable Alg_100] (e : MarkedSubalgebraFamily) : Prop :=
  ComputablePred fun x : (ℕ × ℕ) × List Alg_100 => ∃ (_ : Fact x.1.1.Prime) (φ : FormalPointLift),
    φ.exists_bounded_projection_code = x.1.2 ∧ φ.IsSaturated_1 x.1.1 fun i => e x.1.1 (x.2.getD i 0)

def marked_family_computability [Primcodable Alg_100] (e : MarkedSubalgebraFamily) : Prop :=
  ComputablePred fun x : (ℕ × ℕ) × List Alg_100 × List Alg_100 => ∃ (_ : Fact x.1.1.Prime)
    (g : RingAut Alg_100), padic_automorphism_condition (e x.1.1) x.1.2 g ∧ x.2.1.map g = x.2.2

end ind_102

namespace ind_102

open Polynomial

def FormalPointLift.PolynomialTraceRealization {Ω : Type} [Field Ω] (P O : Set Ω) : FormalPointLift → (ℕ → Ω) → Prop
  | eq a b, v => a.eval v = b.eval v
  | base a, v => a.eval v ∈ P
  | int a, v => a.eval v ∈ O
  | not φ, v => ¬ φ.PolynomialTraceRealization P O v
  | and φ ψ, v => φ.PolynomialTraceRealization P O v ∧ ψ.PolynomialTraceRealization P O v
  | ex φ, v => ∃ x, φ.PolynomialTraceRealization P O fun i => Nat.casesOn i x v
  | exists_polynomial_lift_with_support l φ, v => φ.PolynomialTraceRealization P O fun i => v (l.getD i 0)

section
variable {K K' : Type} [Field K] [Field K']

structure PadicValuationRingConditions (p : ℕ) (O : ValuationSubring K) : Prop where
  char : CharZero K
  proper : (p : K)⁻¹ ∉ O
  residue : ∀ x ∈ O, ∃ a : ℕ, a < p ∧ ∃ y ∈ O, x = (a : K) + p * y
  group : ∀ n : ℕ, ∀ x : K, ∃ i ≤ n, ∃ y : K,
    O.valuation x = O.valuation ((p : K) ^ i * y ^ (n + 1))
  root : ∀ f : K[X], (∀ i, f.coeff i ∈ O) → O.valuation (f.coeff 0) < 1 →
    O.valuation (f.coeff 1) = 1 → ∃ b, O.valuation b < 1 ∧ f.eval b = 0

def RootedValuationFamily (O : ValuationSubring K) : Prop :=
  ∀ (g h : ℕ → K[X]) (n : ℕ → ℕ) (c : ℕ → K),
    (∀ m, ∃ x, ∀ i < m, O.valuation ((g i).eval x) < O.valuation ((h i).eval x) ∧
      ∃ y, y ^ n i = c i * x) →
    ∃ x, ∀ i, O.valuation ((g i).eval x) < O.valuation ((h i).eval x) ∧ ∃ y, y ^ n i = c i * x

structure ValuedEmbeddingAgreement (O : ValuationSubring K) (O' : ValuationSubring K') {k : Type} [Field k]
    (f : k →+* K) (f' : k →+* K') : Prop where
  int : ∀ x, f x ∈ O ↔ f' x ∈ O'
  pow : ∀ (n : ℕ) x, (∃ y, y ^ n = f x) ↔ ∃ y, y ^ n = f' x

end

variable {Ω : Type} [Field Ω]

def IntegralProjectiveFamily (p : ℕ) (P O : Set Ω) : Prop :=
  IsAlgClosed Ω ∧ ∃ (P' : Subfield Ω) (O' : ValuationSubring P'),
    P = P' ∧ O = Subtype.val '' (O' : Set P') ∧ PadicValuationRingConditions p O'

def RelationCountingBound (p : ℕ) (P O : Set Ω) : Prop :=
  IsAlgClosed Ω ∧ ∃ (P' : Subfield Ω) (O' : ValuationSubring P'),
    P = P' ∧ O = Subtype.val '' (O' : Set P') ∧ PadicValuationRingConditions p O' ∧ RootedValuationFamily O' ∧
      ∀ a : ℕ → Ω, ∃ x : Ω, Transcendental (Subfield.closure (P ∪ Set.range a)) x

end ind_102

namespace ind_102.FieldCoordinates

open val_166

macro "h_arg_6873" : tactic => `(tactic| repeat' first
  | (with_reducible show Computable _); fun_prop
  | with_reducible first
    | assumption
    | refine eventually_mono ?_ ?_ | refine computable_pred_or ?_ ?_ | refine computable_iff_1 ?_ ?_ | refine computable_pred_forall_mem_list ?_ ?_
    | refine computable_pred_exists_mem_list ?_ ?_ | refine ComputablePred.not ?_ | refine computable_pred_imp ?_ ?_ | refine eval_pair_mem_of_variables_mem ?_ ?_
    | refine pow_le_restrict_scalars ?_ ?_ | refine prod_lt_prod_iff ?_ ?_ | refine pow_dvd_of_integral_evaluations ?_ ?_ | refine computable_pred_dvd ?_ ?_
    | refine computable_pred_prime_comp ?_ | refine computable_pred_eq ?_ ?_ | refine computable_pred_forall_finite fun _ => ?_)

end ind_102.FieldCoordinates
