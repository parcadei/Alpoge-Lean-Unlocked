module
public import Q.BasedComparisonFamily_M15940
public import Q.EncardGeOfShortVector_M19235

@[expose] public section

namespace FiniteModularCombinatorics
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z]

omit [Fintype X] in
lemma BasedComparisonFamily.trans {S : (V → X) → K} {T : (V → Y) → K} {R : (V → Z) → K}
    (h : BasedComparisonFamily S T) (h' : BasedComparisonFamily T R) : BasedComparisonFamily S R := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x z => ∑ y, A v x y * B v y z, fun x => ?_⟩
  simp_rw [hA, hB, Finset.mul_sum, Fintype.prod_sum, Finset.sum_mul, Finset.prod_mul_distrib,
    mul_assoc]
  exact Finset.sum_comm

omit [Fintype X] in
lemma BasedComparisonFamily.fg_adjoin_and_is_transcendence_basis {S : (V → X) → K} {T : (V → Y) → K} (a : V → X → K) (g : V → X → Y)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : BasedComparisonFamily S T := by
  classical
  exact ⟨fun v x y => if y = g v x then a v x else 0, fun x => by
    simp [h, Finset.prod_ite_zero, ← funext_iff]⟩

omit [Fintype X] in
lemma BasedComparisonFamily.sub' {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (h : ∀ x, S x = T fun v => g v (x v)) : BasedComparisonFamily S T := by
  exact BasedComparisonFamily.fg_adjoin_and_is_transcendence_basis (fun _ _ => 1) g fun x => by simp [h]

lemma BasedComparisonFamily.exists_root_reflection_matrix (S : (V → X) → K) : BasedComparisonFamily S S := by
  exact BasedComparisonFamily.sub' (fun _ x => x) fun _ => rfl

omit [Fintype X] in
lemma BasedComparisonFamily.exists_column_choice_for_det_product {S : (V → X) → K} {T : (V → Y) → K} (o : V) (a : X → K) (g : V → X → Y)
    (h : ∀ x, S x = a (x o) * T fun v => g v (x v)) : BasedComparisonFamily S T := by
  exact BasedComparisonFamily.fg_adjoin_and_is_transcendence_basis (fun v x => if v = o then a x else 1) g fun x => by simp [h]

def exists_bounded_integer_kernel_generators (S : (V → X) → K) (T : (V → Y) → K) (z : V → X × Y) : K :=
  S (fun v => (z v).1) * T fun v => (z v).2

lemma BasedComparisonFamily.mul {X' Y' : Type} {S : (V → X') → K} {S' : (V → Y') → K} {T : (V → X) → K}
    {T' : (V → Y) → K} (h : BasedComparisonFamily S T) (h' : BasedComparisonFamily S' T') : BasedComparisonFamily (exists_bounded_integer_kernel_generators S S') (exists_bounded_integer_kernel_generators T T') := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  refine ⟨fun v p q => A v p.1 q.1 * B v p.2 q.2, fun z => ?_⟩
  rw [exists_bounded_integer_kernel_generators, hA, hB, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow V (fun _ => X) fun _ => Y).symm
    _ _ fun p => ?_
  simp [exists_bounded_integer_kernel_generators, Equiv.arrowProdEquivProdArrow, Finset.prod_mul_distrib] <;> ring

def etale_solution_iff (o : V) (G : X → (V → Y) → K) (z : V → X × Y) : K := G (z o).1 fun v => (z v).2

lemma BasedComparisonFamily.integral_comparison_linear_combination (o : V) (a : Y → X → K) (G : X → (V → Y) → K) :
    BasedComparisonFamily (fun z : V → Y => ∑ t, a (z o) t * G t z) (etale_solution_iff o G) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨t0⟩⟩
  · have : Nonempty V := ⟨o⟩
    exact ⟨0, fun z => by simp⟩
  refine ⟨fun v y p => if p = (if v = o then p.1 else t0, y) then
    (if v = o then a y p.1 else 1) else 0, fun z => ?_⟩
  refine Fintype.sum_of_injective (fun t v => (if v = o then t else t0, z v))
    (fun t1 t2 h => by simpa using congrFun h o) _ _ (fun w hw => ?_) fun t => ?_
  · by_contra eva_108
    refine hw ⟨(w o).1, funext fun v => ?_⟩
    have wed_100 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul eva_108) v (Finset.mem_univ v)
    dsimp only at wed_100 ⊢
    have hv' : w v = (if v = o then (w v).1 else t0, z v) :=
      Classical.byContradiction fun hc => wed_100 (if_neg hc)
    rw [hv']
    by_cases hvo : v = o <;> simp [hvo]
  · dsimp only [etale_solution_iff]
    rw [Fintype.prod_eq_single o]
    · simp
    intro v wed_100
    simp [wed_100]

lemma BasedComparisonFamily.based_comparison_of_sum (o : V) (a : Y → X → K) {G : X → (V → Y) → K} {S : (V → Y) → K}
    (h : ∀ z, S z = ∑ t, a (z o) t * G t z) : BasedComparisonFamily S (etale_solution_iff o G) := by
  rw [funext h]
  exact BasedComparisonFamily.integral_comparison_linear_combination o a G

open Classical in
noncomputable def algebraic_independent_of_adjoin_eq_top (p : Prop) : K := if p then 1 else 0
lemma indep_congr_1 (p : Prop) [Decidable p] : (algebraic_independent_of_adjoin_eq_top p : K) = if p then 1 else 0 := by
  by_cases hp : p <;> simp [algebraic_independent_of_adjoin_eq_top, hp]
@[simp] lemma indicator_true : (algebraic_independent_of_adjoin_eq_top True : K) = 1 := by
  simp [algebraic_independent_of_adjoin_eq_top]
@[simp] lemma false_indicator_eq_zero : (algebraic_independent_of_adjoin_eq_top False : K) = 0 := by
  simp [algebraic_independent_of_adjoin_eq_top]
lemma indicator_mul_indicator (p q : Prop) : (algebraic_independent_of_adjoin_eq_top p * algebraic_independent_of_adjoin_eq_top q : K) = algebraic_independent_of_adjoin_eq_top (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [algebraic_independent_of_adjoin_eq_top, hp, hq]
lemma prod_indicator_eq_indicator_forall (p : X → Prop) : (∏ i, algebraic_independent_of_adjoin_eq_top (p i) : K) = algebraic_independent_of_adjoin_eq_top (∀ i, p i) := by
  classical
  simp [indep_congr_1, Fintype.prod_boole]
@[simp] lemma sum_indicator_unique (a : X) (f : X → K) : ∑ i, algebraic_independent_of_adjoin_eq_top (a = i) * f i = f a := by
  classical
  simp [indep_congr_1]
@[simp] lemma sum_indicator_eq_mul (a : X) (f : X → K) : ∑ i, algebraic_independent_of_adjoin_eq_top (i = a) * f i = f a := by
  classical
  simp [indep_congr_1]

structure HomogeneousDerivationPolynomial (K V : Type) : Type 1 where
  X : Type
  [fin : Fintype X]
  f : (V → X) → K
attribute [instance] HomogeneousDerivationPolynomial.fin
abbrev first_factor_relation_of_product (f : (V → X) → K) : HomogeneousDerivationPolynomial K V := ⟨X, f⟩
instance : Mul (HomogeneousDerivationPolynomial K V) := ⟨fun S T => first_factor_relation_of_product (exists_bounded_integer_kernel_generators S.f T.f)⟩
instance : One (HomogeneousDerivationPolynomial K V) := ⟨first_factor_relation_of_product fun _ : V → Unit => 1⟩
scoped notation:50 S:51 " ≼ " T:51 => BasedComparisonFamily (HomogeneousDerivationPolynomial.f S) (HomogeneousDerivationPolynomial.f T)

private lemma mul_eval_eq_convolution (S T : HomogeneousDerivationPolynomial K V) : (S * T).f = exists_bounded_integer_kernel_generators S.f T.f := rfl
private lemma one_eval : (1 : HomogeneousDerivationPolynomial K V).f = fun _ => 1 := rfl

structure WeightedRingFiltration (ψ : HomogeneousDerivationPolynomial K V → ℝ) : Prop where
  mono : ∀ S T, S ≼ T → ψ S ≤ ψ T
  add : ∀ (X : Type) [Fintype X] (F G : (V → X) → K), ψ (first_factor_relation_of_product (F + G)) ≤ ψ (first_factor_relation_of_product F) + ψ (first_factor_relation_of_product G)
  zero : ∀ (X : Type) [Fintype X], ψ (first_factor_relation_of_product (0 : (V → X) → K)) = 0

variable {ψ φ : HomogeneousDerivationPolynomial K V → ℝ}

lemma WeightedRingFiltration.exists_residue_specialization (h : WeightedRingFiltration ψ) {S : (V → X) → K} {T : (V → Y) → K} (H : BasedComparisonFamily S T) :
    ψ (first_factor_relation_of_product S) ≤ ψ (first_factor_relation_of_product T) := by
  exact h.mono (first_factor_relation_of_product S) (first_factor_relation_of_product T) H
lemma WeightedRingFiltration.fg_adjoin_and_is_transcendence_basis (h : WeightedRingFiltration ψ) {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (H : ∀ x, S x = T fun v => g v (x v)) : ψ (first_factor_relation_of_product S) ≤ ψ (first_factor_relation_of_product T) := by
  exact h.exists_residue_specialization (BasedComparisonFamily.sub' g H)

lemma WeightedRingFiltration.pol_100 (h : WeightedRingFiltration ψ) {ι : Type*} (s : Finset ι) (F : ι → (V → X) → K) :
    ψ (first_factor_relation_of_product (∑ i ∈ s, F i)) ≤ ∑ i ∈ s, ψ (first_factor_relation_of_product (F i)) := by
  classical
  refine Finset.induction_on s (by simpa using (h.zero X).le) ?_
  intro i s hi ih
  rw [Finset.sum_insert hi, Finset.sum_insert hi]
  exact (h.add X _ _).trans (add_le_add le_rfl ih)

lemma WeightedRingFiltration.bound_of_disjoint_prime_supports (h : WeightedRingFiltration ψ) {ι : Type*} [Fintype ι] {G : (V → X) → K} (F : ι → (V → X) → K)
    (hG : ∀ x, G x = ∑ i, F i x) {b : ℝ} (hb : ∀ i, ψ (first_factor_relation_of_product (F i)) ≤ b) :
    ψ (first_factor_relation_of_product G) ≤ Fintype.card ι * b := by
  obtain rfl : G = ∑ i, F i := funext fun x => by simp [hG]
  exact (h.pol_100 _ F).trans ((Finset.sum_le_sum fun i _ => hb i).trans (by simp))

variable [Inhabited V]

lemma WeightedRingFiltration.nonneg_of_invariant_approximation (h : WeightedRingFiltration ψ) (T) : 0 ≤ ψ T := by
  have := h.mono (first_factor_relation_of_product (0 : (V → T.X) → K)) T
    (BasedComparisonFamily.exists_column_choice_for_det_product default (fun _ => 0) (fun _ x => x) fun x => by simp)
  rwa [h.zero] at this

open Classical in
lemma based_comparison_of_nonzero_value (F : (V → X) → K) (y : V → X) (T : (V → Y) → K) (t : V → Y) (ht : T t ≠ 0) :
    BasedComparisonFamily (fun x => if x = y then F y else 0) T := by
  classical
  exact BasedComparisonFamily.fg_adjoin_and_is_transcendence_basis (fun v x => if x = y v then (if v = default then F y / T t else 1) else 0)
    (fun v _ => t v) fun x => by
      by_cases hx : x = y <;> simp [hx, Finset.prod_ite_zero, ← funext_iff, div_mul_cancel₀ _ ht]

lemma WeightedRingFiltration.norm_sq_mul_pow_le_sum_of_squares (h : WeightedRingFiltration ψ) (T : HomogeneousDerivationPolynomial K V) : ψ T ≤ Fintype.card (V → T.X) * ψ 1 := by
  classical
  exact h.bound_of_disjoint_prime_supports (G := T.f) (fun y x => if x = y then T.f y else 0) (fun x => by simp) fun y =>
    h.mono _ 1 (based_comparison_of_nonzero_value T.f y (fun _ : V → Unit => 1) (fun _ => ()) one_ne_zero)

lemma counting_filtration_cone : Cone (fun T : HomogeneousDerivationPolynomial K V => (Fintype.card (V → T.X) : ℝ)) {ψ | WeightedRingFiltration ψ} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun f hf U => ⟨hf.nonneg_of_invariant_approximation U, hf.norm_sq_mul_pow_le_sum_of_squares U⟩⟩
  · have e : {ψ : HomogeneousDerivationPolynomial K V → ℝ | WeightedRingFiltration ψ} = {ψ | _} ∩ ({ψ | _} ∩ {ψ | _}) :=
      Set.ext fun ψ => ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    rw [e]
    simp only [Set.ofPred_forall]
    refine .inter ?_ (.inter ?_ ?_) <;> repeat refine isClosed_iInter fun _ => ?_
    exacts [isClosed_le (by fun_prop) (by fun_prop), isClosed_le (by fun_prop) (by fun_prop),
      isClosed_eq (by fun_prop) (by fun_prop)]
  · intro f hf g hg
    refine ⟨fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h), ?_, ?_⟩
    · intro X _ F G
      simp only [Pi.add_apply]
      linarith [hf.add X F G, hg.add X F G]
    · intro X _
      simp [hf.zero, hg.zero]
  · intro f hf a ha
    refine ⟨fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha, ?_, ?_⟩
    · intro X _ F G
      exact (mul_le_mul_of_nonneg_left (hf.add X F G) ha).trans_eq (mul_add _ _ _)
    · intro X _
      simp [hf.zero]
  · intro f hf S
    refine ⟨fun U U' h => hf.mono _ _ (BasedComparisonFamily.mul (BasedComparisonFamily.exists_root_reflection_matrix S.f) h), ?_, ?_⟩
    · intro X _ F G
      exact (hf.add _ (exists_bounded_integer_kernel_generators S.f F) (exists_bounded_integer_kernel_generators S.f G)).trans_eq'
        (congrArg (fun H => f (first_factor_relation_of_product H)) (funext fun z => (mul_add _ _ _).symm))
    · intro X _
      exact (congrArg (fun H => f (first_factor_relation_of_product H)) (funext fun z => mul_zero _)).trans (hf.zero _)
  · intro f hf S T U
    refine le_antisymm (hf.mono _ _ ?_) (hf.mono _ _ ?_) <;>
      exact BasedComparisonFamily.sub' (fun _ p => (p.2.1, p.1, p.2.2)) fun x => by simp only [mul_eval_eq_convolution, exists_bounded_integer_kernel_generators]; ring
  · intro f hf S
    exact le_antisymm (hf.mono _ _ (BasedComparisonFamily.sub' (fun _ p => p.1) fun x => by simp [mul_eval_eq_convolution, exists_bounded_integer_kernel_generators, one_eval]))
      (hf.mono _ _ (BasedComparisonFamily.sub' (fun _ a => (a, ())) fun x => by simp [mul_eval_eq_convolution, exists_bounded_integer_kernel_generators, one_eval]))

structure GermExpressionBound (φ : HomogeneousDerivationPolynomial K V → ℝ) : Prop extends WeightedRingFiltration φ where
  one : φ 1 = 1
  mul : ∀ S T, φ (S * T) = φ S * φ T

theorem WeightedRingFiltration.map_aeval_eq_zero_of_ker_le (h : WeightedRingFiltration ψ) (h1 : ψ 1 = 1) (R : Set (ℝ × HomogeneousDerivationPolynomial K V × ℝ × HomogeneousDerivationPolynomial K V))
    (hR : ∀ r ∈ R, ∀ U, r.1 * ψ (r.2.1 * U) ≤ r.2.2.1 * ψ (r.2.2.2 * U)) :
    ∃ φ, GermExpressionBound φ ∧ ∀ r ∈ R, r.1 * φ r.2.1 ≤ r.2.2.1 * φ r.2.2.2 := by
  obtain ⟨φ, ⟨hφ, h_mem_219⟩, h_loc_21736, hm⟩ := (counting_filtration_cone.mat_100 R).encard_ge_of_short_vector (f := ψ) ⟨h, hR⟩ h1
  refine ⟨φ, ⟨hφ, h_loc_21736, hm⟩, fun r hr => ?_⟩
  simpa [counting_filtration_cone.one φ hφ] using h_mem_219 r hr 1

lemma GermExpressionBound.mul' (h : GermExpressionBound φ) (S : (V → X) → K) (T : (V → Y) → K) :
    φ (first_factor_relation_of_product (exists_bounded_integer_kernel_generators S T)) = φ (first_factor_relation_of_product S) * φ (first_factor_relation_of_product T) := by
  exact h.mul (first_factor_relation_of_product S) (first_factor_relation_of_product T)

lemma GermExpressionBound.one_le_log_norm_discr_sum (h : GermExpressionBound φ) (T : (V → X) → K) (t) (ht : T t ≠ 0) : 1 ≤ φ (first_factor_relation_of_product T) := by
  rw [← h.one]
  exact h.mono 1 (first_factor_relation_of_product T) (BasedComparisonFamily.exists_column_choice_for_det_product (S := fun _ : V → Unit => (1 : K)) default (fun _ => (T t)⁻¹)
    (fun v _ => t v) fun x => by simp [ht])

lemma GermExpressionBound.log_height_le_of_local_bounds (h : GermExpressionBound φ) (o : V) (a : X → K) : φ (first_factor_relation_of_product fun z : V → X => a (z o)) ≤ 1 := by
  exact (h.mono _ 1 (BasedComparisonFamily.exists_column_choice_for_det_product (T := fun _ : V → Unit => (1 : K)) o a (fun _ _ => ())
    fun x => by simp)).trans h.one.le

def exists_uniform_valuation_bound_of_is_algebraic (n : ℕ) (T : (V → X) → K) (z : V → Fin n → X) : K := ∏ i, T fun v => z v i

lemma GermExpressionBound.pow (h : GermExpressionBound φ) (T : (V → X) → K) (n : ℕ) : φ (first_factor_relation_of_product (exists_uniform_valuation_bound_of_is_algebraic n T)) = φ (first_factor_relation_of_product T) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact le_antisymm ((h.mono _ 1 (BasedComparisonFamily.sub' (T := fun _ : V → Unit => (1 : K)) (fun _ _ => ())
      fun x => by simp [exists_uniform_valuation_bound_of_is_algebraic])).trans h.one.le) (h.one_le_log_norm_discr_sum _ (fun _ => Fin.elim0) (by simp [exists_uniform_valuation_bound_of_is_algebraic]))
  | succ n ih =>
    rw [pow_succ', ← ih, ← h.mul']
    exact le_antisymm (h.mono _ _ (BasedComparisonFamily.sub' (fun _ z => (z 0, Fin.tail z)) fun z => by
      simp [exists_uniform_valuation_bound_of_is_algebraic, exists_bounded_integer_kernel_generators, Fin.prod_univ_succ, Fin.tail]))
      (h.mono _ _ (BasedComparisonFamily.sub' (fun _ p => Fin.cons p.1 p.2) fun z => by
        simp [exists_uniform_valuation_bound_of_is_algebraic, exists_bounded_integer_kernel_generators, Fin.prod_univ_succ]))

end FiniteModularCombinatorics
