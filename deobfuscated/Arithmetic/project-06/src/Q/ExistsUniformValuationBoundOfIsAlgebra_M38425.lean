module
public import Q.BasedComparisonFamily_M15940
public import Q.EncardGeOfShortVector_M19235

@[expose] public section

namespace FiniteModularCombinatorics
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]

omit [Fintype X] in
lemma BasedComparisonFamily.trans {S : (V → X) → K} {T : (V → Y) → K} {R : (V → Z) → K}
    (h : BasedComparisonFamily S T) (h' : BasedComparisonFamily T R) : BasedComparisonFamily S R := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x z => ∑ y, A v x y * B v y z, fun x => ?_⟩
  simp only [hA, hB, Fintype.prod_sum, prod_mul_distrib, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

omit [Fintype X] in
lemma BasedComparisonFamily.fg_adjoin_and_is_transcendence_basis {S : (V → X) → K} {T : (V → Y) → K} (a : V → X → K) (g : V → X → Y)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : BasedComparisonFamily S T := by
  classical
  refine ⟨fun v x y => a v x * if y = g v x then 1 else 0, fun x => ?_⟩
  rw [h, Fintype.sum_eq_single (fun v => g v (x v))]
  · simp
  · intro y hy
    obtain ⟨v, wed_100⟩ := Function.ne_iff.1 hy
    rw [prod_eq_zero (mem_univ v) (by simp [wed_100]), zero_mul]

omit [Fintype X] in
lemma BasedComparisonFamily.sub' {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (h : ∀ x, S x = T fun v => g v (x v)) : BasedComparisonFamily S T :=
  BasedComparisonFamily.fg_adjoin_and_is_transcendence_basis (fun _ _ => 1) g (by simpa using h)

lemma BasedComparisonFamily.exists_root_reflection_matrix (S : (V → X) → K) : BasedComparisonFamily S S := BasedComparisonFamily.sub' (fun _ x => x) fun _ => rfl

omit [Fintype X] in
lemma BasedComparisonFamily.exists_column_choice_for_det_product {S : (V → X) → K} {T : (V → Y) → K} (o : V) (a : X → K) (g : V → X → Y)
    (h : ∀ x, S x = a (x o) * T fun v => g v (x v)) : BasedComparisonFamily S T :=
  BasedComparisonFamily.fg_adjoin_and_is_transcendence_basis (fun v x => if v = o then a x else 1) g (by simpa using h)

def exists_bounded_integer_kernel_generators (S : (V → X) → K) (T : (V → Y) → K) (z : V → X × Y) : K :=
  S (fun v => (z v).1) * T fun v => (z v).2

lemma BasedComparisonFamily.mul {X' Y' : Type} {S : (V → X') → K} {S' : (V → Y') → K} {T : (V → X) → K}
    {T' : (V → Y) → K} (h : BasedComparisonFamily S T) (h' : BasedComparisonFamily S' T') : BasedComparisonFamily (exists_bounded_integer_kernel_generators S S') (exists_bounded_integer_kernel_generators T T') := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x y => A v x.1 y.1 * B v x.2 y.2, fun x => ?_⟩
  rw [← (Equiv.arrowProdEquivProdArrow V (fun _ => X) (fun _ => Y)).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [exists_bounded_integer_kernel_generators, hA, hB, sum_mul_sum, prod_mul_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  ring

def etale_solution_iff (o : V) (G : X → (V → Y) → K) (z : V → X × Y) : K := G (z o).1 fun v => (z v).2

lemma BasedComparisonFamily.integral_comparison_linear_combination (o : V) (a : Y → X → K) (G : X → (V → Y) → K) :
    BasedComparisonFamily (fun z : V → Y => ∑ t, a (z o) t * G t z) (etale_solution_iff o G) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨t0⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => by
      have : IsEmpty (V → X × Y) := ⟨fun f => hX.elim (f o).1⟩
      simp⟩
  refine ⟨fun v s y => (if v = o then a s y.1 else if y.1 = t0 then 1 else 0) *
    if y.2 = s then 1 else 0, fun x => ?_⟩
  symm
  refine (Fintype.sum_of_injective (fun t v => (if v = o then t else t0, x v)) ?_ _ _ ?_ ?_).symm
  · intro t t' h; simpa using congrFun h o
  · intro y hy
    by_contra eva_108
    refine hy ⟨(y o).1, funext fun v => ?_⟩
    have := prod_ne_zero_iff.1 (left_ne_zero_of_mul eva_108) v (mem_univ v)
    by_cases wed_100 : v = o
    · subst wed_100; ext <;> simp_all
    · ext <;> simp_all
  · intro t
    rw [prod_eq_single o (fun v _ wed_100 => by simp [wed_100]) (by simp)]
    simp [etale_solution_iff]

lemma BasedComparisonFamily.based_comparison_of_sum (o : V) (a : Y → X → K) {G : X → (V → Y) → K} {S : (V → Y) → K}
    (h : ∀ z, S z = ∑ t, a (z o) t * G t z) : BasedComparisonFamily S (etale_solution_iff o G) := by
  rw [funext h]; exact BasedComparisonFamily.integral_comparison_linear_combination o a G

open Classical in
noncomputable def algebraic_independent_of_adjoin_eq_top (p : Prop) : K := if p then 1 else 0
lemma indep_congr_1 (p : Prop) [Decidable p] : (algebraic_independent_of_adjoin_eq_top p : K) = if p then 1 else 0 := by
  unfold algebraic_independent_of_adjoin_eq_top; congr
@[simp] lemma indicator_true : (algebraic_independent_of_adjoin_eq_top True : K) = 1 := by simp [algebraic_independent_of_adjoin_eq_top]
@[simp] lemma false_indicator_eq_zero : (algebraic_independent_of_adjoin_eq_top False : K) = 0 := by simp [algebraic_independent_of_adjoin_eq_top]
lemma indicator_mul_indicator (p q : Prop) : (algebraic_independent_of_adjoin_eq_top p * algebraic_independent_of_adjoin_eq_top q : K) = algebraic_independent_of_adjoin_eq_top (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [*]
lemma prod_indicator_eq_indicator_forall (p : X → Prop) : (∏ i, algebraic_independent_of_adjoin_eq_top (p i) : K) = algebraic_independent_of_adjoin_eq_top (∀ i, p i) := by
  classical
  simp only [indep_congr_1, prod_boole]; congr 1; simp
@[simp] lemma sum_indicator_unique (a : X) (f : X → K) : ∑ i, algebraic_independent_of_adjoin_eq_top (a = i) * f i = f a := by
  classical simp [indep_congr_1]
@[simp] lemma sum_indicator_eq_mul (a : X) (f : X → K) : ∑ i, algebraic_independent_of_adjoin_eq_top (i = a) * f i = f a := by
  classical simp [indep_congr_1]

structure HomogeneousDerivationPolynomial (K V : Type) : Type 1 where
  X : Type
  [fin : Fintype X]
  f : (V → X) → K
attribute [instance] HomogeneousDerivationPolynomial.fin
abbrev first_factor_relation_of_product (f : (V → X) → K) : HomogeneousDerivationPolynomial K V := ⟨X, f⟩
instance : Mul (HomogeneousDerivationPolynomial K V) := ⟨fun S T => first_factor_relation_of_product (exists_bounded_integer_kernel_generators S.f T.f)⟩
instance : One (HomogeneousDerivationPolynomial K V) := ⟨first_factor_relation_of_product fun _ : V → Unit => 1⟩
scoped notation:50 S:51 " ≼ " T:51 => BasedComparisonFamily (HomogeneousDerivationPolynomial.f S) (HomogeneousDerivationPolynomial.f T)

structure WeightedRingFiltration (ψ : HomogeneousDerivationPolynomial K V → ℝ) : Prop where
  mono : ∀ S T, S ≼ T → ψ S ≤ ψ T
  add : ∀ (X : Type) [Fintype X] (F G : (V → X) → K), ψ (first_factor_relation_of_product (F + G)) ≤ ψ (first_factor_relation_of_product F) + ψ (first_factor_relation_of_product G)
  zero : ∀ (X : Type) [Fintype X], ψ (first_factor_relation_of_product (0 : (V → X) → K)) = 0

variable {ψ φ : HomogeneousDerivationPolynomial K V → ℝ}

lemma WeightedRingFiltration.exists_residue_specialization (h : WeightedRingFiltration ψ) {S : (V → X) → K} {T : (V → Y) → K} (H : BasedComparisonFamily S T) :
    ψ (first_factor_relation_of_product S) ≤ ψ (first_factor_relation_of_product T) := h.mono _ _ H
lemma WeightedRingFiltration.fg_adjoin_and_is_transcendence_basis (h : WeightedRingFiltration ψ) {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (H : ∀ x, S x = T fun v => g v (x v)) : ψ (first_factor_relation_of_product S) ≤ ψ (first_factor_relation_of_product T) := h.exists_residue_specialization (BasedComparisonFamily.sub' g H)

lemma WeightedRingFiltration.pol_100 (h : WeightedRingFiltration ψ) {ι : Type*} (s : Finset ι) (F : ι → (V → X) → K) :
    ψ (first_factor_relation_of_product (∑ i ∈ s, F i)) ≤ ∑ i ∈ s, ψ (first_factor_relation_of_product (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi]; linarith [h.add X (F i) (∑ i ∈ s, F i)]

lemma WeightedRingFiltration.bound_of_disjoint_prime_supports (h : WeightedRingFiltration ψ) {ι : Type*} [Fintype ι] {G : (V → X) → K} (F : ι → (V → X) → K)
    (hG : ∀ x, G x = ∑ i, F i x) {b : ℝ} (hb : ∀ i, ψ (first_factor_relation_of_product (F i)) ≤ b) :
    ψ (first_factor_relation_of_product G) ≤ Fintype.card ι * b := by
  have : G = ∑ i, F i := funext fun x => by simp [hG]
  rw [this]
  refine (h.pol_100 _ _).trans ((sum_le_sum fun i _ => hb i).trans (by simp))

variable [Inhabited V]

lemma WeightedRingFiltration.nonneg_of_invariant_approximation (h : WeightedRingFiltration ψ) (T) : 0 ≤ ψ T := by
  rw [← h.zero T.X]
  exact h.mono _ _ (BasedComparisonFamily.exists_column_choice_for_det_product default (fun _ => 0) (fun _ x => x) fun x => by simp)

open Classical in
lemma based_comparison_of_nonzero_value (F : (V → X) → K) (y : V → X) (T : (V → Y) → K) (t : V → Y) (ht : T t ≠ 0) :
    BasedComparisonFamily (fun x => if x = y then F y else 0) T := by
  refine BasedComparisonFamily.fg_adjoin_and_is_transcendence_basis (fun v s => (if v = default then F y * (T t)⁻¹ else 1) * if s = y v then 1 else 0)
    (fun v _ => t v) fun x => ?_
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, if_true, prod_boole, forall_const,
    funext_iff]
  split_ifs <;> simp [ht]

lemma WeightedRingFiltration.norm_sq_mul_pow_le_sum_of_squares (h : WeightedRingFiltration ψ) (T : HomogeneousDerivationPolynomial K V) : ψ T ≤ Fintype.card (V → T.X) * ψ 1 := by
  classical
  refine h.bound_of_disjoint_prime_supports (G := T.f) (fun y x => if x = y then T.f y else 0) (fun x => by simp) fun y => ?_
  refine h.mono _ _ ?_
  convert based_comparison_of_nonzero_value T.f y (1 : HomogeneousDerivationPolynomial K V).f (fun _ => ()) one_ne_zero

lemma counting_filtration_cone : Cone (fun T : HomogeneousDerivationPolynomial K V => (Fintype.card (V → T.X) : ℝ)) {ψ | WeightedRingFiltration ψ} where
  closed := by
    have : {ψ : HomogeneousDerivationPolynomial K V → ℝ | WeightedRingFiltration ψ} = (⋂ (S) (T) (_ : S ≼ T), {ψ | ψ S ≤ ψ T}) ∩
        (⋂ (S : HomogeneousDerivationPolynomial K V) (G), {ψ | ψ (first_factor_relation_of_product (S.f + G)) ≤ ψ S + ψ (first_factor_relation_of_product G)}) ∩
        ⋂ (S : HomogeneousDerivationPolynomial K V), {ψ | ψ (first_factor_relation_of_product (0 : (V → S.X) → K)) = 0} := by
      ext ψ
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨⟨h.mono, fun S G => h.add _ S.f G⟩, fun S => h.zero _⟩,
        fun h => ⟨h.1.1, fun X _ F G => h.1.2 (first_factor_relation_of_product F) G, fun X _ => h.2 (first_factor_relation_of_product (0 : (V → X) → K))⟩⟩
    rw [this]
    refine (IsClosed.inter ?_ ?_).inter ?_
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  add f hf g hg := ⟨fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h),
    fun X _ F G => by
      have := hf.add X F G; have := hg.add X F G; simp only [Pi.add_apply]; linarith,
    fun X _ => by simp [hf.zero, hg.zero]⟩
  smul f hf a ha := ⟨fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha,
    fun X _ F G => by
      have := mul_le_mul_of_nonneg_left (hf.add X F G) ha
      simp only [Pi.smul_apply, smul_eq_mul]; linarith,
    fun X _ => by simp [hf.zero]⟩
  tr f hf S := ⟨fun A B h => hf.mono _ _ ((BasedComparisonFamily.exists_root_reflection_matrix _).mul h),
    fun X _ F G => by
      have : exists_bounded_integer_kernel_generators S.f (F + G) = exists_bounded_integer_kernel_generators S.f F + exists_bounded_integer_kernel_generators S.f G := funext fun z => by simp [exists_bounded_integer_kernel_generators, mul_add]
      show f (first_factor_relation_of_product (exists_bounded_integer_kernel_generators S.f (F + G))) ≤ _
      rw [this]; exact hf.add _ _ _,
    fun X _ => by
      have : exists_bounded_integer_kernel_generators S.f (0 : (V → X) → K) = 0 := funext fun z => by simp [exists_bounded_integer_kernel_generators]
      show f (first_factor_relation_of_product (exists_bounded_integer_kernel_generators S.f (0 : (V → X) → K))) = _
      rw [this]; exact hf.zero _⟩
  comm f hf := by
    have : ∀ S T U, f (S * (T * U)) ≤ f (T * (S * U)) := fun S T U =>
      hf.mono _ _ (BasedComparisonFamily.sub' (fun _ z => (z.2.1, z.1, z.2.2)) fun x => mul_left_comm _ _ _)
    exact fun S T U => le_antisymm (this _ _ _) (this _ _ _)
  one f hf S := le_antisymm (hf.mono _ _ (BasedComparisonFamily.sub' (fun _ z => z.1) fun x => mul_one _))
    (hf.mono _ _ (BasedComparisonFamily.sub' (fun _ z => (z, ())) fun x => (mul_one _).symm))
  norm_sq_mul_pow_le_sum_of_squares f hf U := ⟨hf.nonneg_of_invariant_approximation U, hf.norm_sq_mul_pow_le_sum_of_squares U⟩

structure GermExpressionBound (φ : HomogeneousDerivationPolynomial K V → ℝ) : Prop extends WeightedRingFiltration φ where
  one : φ 1 = 1
  mul : ∀ S T, φ (S * T) = φ S * φ T

theorem WeightedRingFiltration.map_aeval_eq_zero_of_ker_le (h : WeightedRingFiltration ψ) (h1 : ψ 1 = 1) (R : Set (ℝ × HomogeneousDerivationPolynomial K V × ℝ × HomogeneousDerivationPolynomial K V))
    (hR : ∀ r ∈ R, ∀ U, r.1 * ψ (r.2.1 * U) ≤ r.2.2.1 * ψ (r.2.2.2 * U)) :
    ∃ φ, GermExpressionBound φ ∧ ∀ r ∈ R, r.1 * φ r.2.1 ≤ r.2.2.1 * φ r.2.2.2 := by
  obtain ⟨g, hg, g1, exists_congruent_lift_of_small_coordinates⟩ := (counting_filtration_cone.mat_100 R).encard_ge_of_short_vector (f := ψ) ⟨h, hR⟩ h1
  exact ⟨g, ⟨hg.1, g1, exists_congruent_lift_of_small_coordinates⟩, fun r hr => by simpa [exists_congruent_lift_of_small_coordinates, g1] using hg.2 r hr 1⟩

lemma GermExpressionBound.mul' (h : GermExpressionBound φ) (S : (V → X) → K) (T : (V → Y) → K) :
    φ (first_factor_relation_of_product (exists_bounded_integer_kernel_generators S T)) = φ (first_factor_relation_of_product S) * φ (first_factor_relation_of_product T) := h.mul (first_factor_relation_of_product S) (first_factor_relation_of_product T)

lemma GermExpressionBound.one_le_log_norm_discr_sum (h : GermExpressionBound φ) (T : (V → X) → K) (t) (ht : T t ≠ 0) : 1 ≤ φ (first_factor_relation_of_product T) := by
  rw [← h.one]
  exact h.mono _ _ (BasedComparisonFamily.exists_column_choice_for_det_product default (fun _ => (T t)⁻¹) (fun v _ => t v) fun x =>
    (inv_mul_cancel₀ ht).symm)

lemma GermExpressionBound.log_height_le_of_local_bounds (h : GermExpressionBound φ) (o : V) (a : X → K) : φ (first_factor_relation_of_product fun z : V → X => a (z o)) ≤ 1 := by
  rw [← h.one]
  exact h.mono _ _ (BasedComparisonFamily.exists_column_choice_for_det_product o a (fun _ _ => ()) fun x => (mul_one _).symm)

def exists_uniform_valuation_bound_of_is_algebraic (n : ℕ) (T : (V → X) → K) (z : V → Fin n → X) : K := ∏ i, T fun v => z v i

lemma GermExpressionBound.pow (h : GermExpressionBound φ) (T : (V → X) → K) (n : ℕ) : φ (first_factor_relation_of_product (exists_uniform_valuation_bound_of_is_algebraic n T)) = φ (first_factor_relation_of_product T) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact le_antisymm (h.log_height_le_of_local_bounds default fun _ => 1) (h.one_le_log_norm_discr_sum _ default (by simp [exists_uniform_valuation_bound_of_is_algebraic]))
  | succ n ih =>
    rw [pow_succ', ← ih, ← h.mul']
    refine le_antisymm (h.mono _ _ (BasedComparisonFamily.sub' (fun _ z => (z 0, Fin.tail z)) fun x => ?_))
      (h.mono _ _ (BasedComparisonFamily.sub' (fun _ z => Fin.cons z.1 z.2) fun x => ?_)) <;>
    simp [exists_uniform_valuation_bound_of_is_algebraic, exists_bounded_integer_kernel_generators, Fin.prod_univ_succ, Fin.tail]

end FiniteModularCombinatorics
