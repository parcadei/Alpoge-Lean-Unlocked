module

public import P.DerivEqSumOfWeightedSum_M22871
public import P.ExistsTwoSiteBooleanFamily_M38461
import P.FgAdjoinAndIsTranscendenceBasis_M03059

@[expose] public section

open Finset Filter Topology

namespace Ari_102

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem tensor_comparison.exists_residue_specialization {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : tensor_comparison S T) : BasedComparisonFamily S T :=
  let ⟨_, hA⟩ := h; ⟨_, hA⟩

protected theorem tensor_comparison.trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : tensor_comparison S T)
    (h' : tensor_comparison T U) : tensor_comparison S U :=
  tensor_comparison_iff_bottom_comparison.2 ((tensor_comparison_iff_bottom_comparison.1 h).trans (tensor_comparison_iff_bottom_comparison.1 h'))

protected theorem tensor_comparison.fg_adjoin_and_is_transcendence_basis {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℤ) (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = (∏ v, (a v (x v) : ℚ)) * T fun v => g v (x v)) : tensor_comparison S T :=
  tensor_comparison_iff_bottom_comparison.2 (rational_integral_comparison.fg_adjoin_and_is_transcendence_basis _ (fun _ _ => intCast_mem _ _) g h)

theorem tensor_comparison.sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : tensor_comparison S T :=
  tensor_comparison_iff_bottom_comparison.2 (rational_integral_comparison.sub' g h)

theorem tensor_comparison.exists_countable_compatible_extension {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, Y v → X v)
    (he : ∀ v, Function.Injective (e v)) (h : ∀ y, S (fun v => e v (y v)) = T y)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : tensor_comparison S T :=
  tensor_comparison_iff_bottom_comparison.2 (rational_integral_comparison.exists_countable_compatible_extension e he h h0)

protected theorem tensor_comparison.exists_root_reflection_matrix (S : (∀ v, X v) → ℚ) : tensor_comparison S S := tensor_comparison.sub' (fun _ x => x) fun _ => rfl

protected theorem tensor_comparison.exists_bounded_integer_kernel_generators {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : tensor_comparison S T) (h' : tensor_comparison S' T') :
    tensor_comparison (exists_bounded_integer_kernel_generators S S') (exists_bounded_integer_kernel_generators T T') :=
  tensor_comparison_iff_bottom_comparison.2 ((tensor_comparison_iff_bottom_comparison.1 h).exists_bounded_integer_kernel_generators (tensor_comparison_iff_bottom_comparison.1 h'))

protected theorem tensor_comparison.family_comparison_of_pointwise {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} (h : ∀ i, tensor_comparison (S i) (T i)) :
    tensor_comparison (family_comparison_of_pointwise S) (family_comparison_of_pointwise T) :=
  tensor_comparison_iff_bottom_comparison.2 (rational_integral_comparison.family_comparison_of_pointwise fun i => tensor_comparison_iff_bottom_comparison.1 (h i))

protected theorem tensor_comparison.exists_uniform_valuation_bound_of_is_algebraic {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : tensor_comparison S T) (n : ℕ) : tensor_comparison (exists_uniform_valuation_bound_of_is_algebraic n S) (exists_uniform_valuation_bound_of_is_algebraic n T) :=
  tensor_comparison.family_comparison_of_pointwise (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h

protected theorem tensor_comparison.push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : tensor_comparison S T)
    (f : V → V') : tensor_comparison (push f S) (push f T) :=
  tensor_comparison_iff_bottom_comparison.2 ((tensor_comparison_iff_bottom_comparison.1 h).push f)

theorem tensor_comparison.finite_monomial_family_bound {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : tensor_comparison S T) (hT : Integral T) :
    Integral S :=
  integral_iff_forall_mem_bot.2 ((tensor_comparison_iff_bottom_comparison.1 h).pow_mul_mem_of_span_mul_le (integral_iff_forall_mem_bot.1 hT))

protected theorem tensor_comparison.pol_100 [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, tensor_comparison (S i) T) :
    tensor_comparison (∑ i, S i) (Ari_102.exists_bounded_integer_kernel_generators (finite_product_integrality (A := ι) univ) T) :=
  tensor_comparison_iff_bottom_comparison.2 (rational_integral_comparison.pol_100 fun i => tensor_comparison_iff_bottom_comparison.1 (h i))

theorem tensor_comparison.integral_comparison_linear_combination {A : Type} [Fintype A] (u : V) (a : X u → A → ℤ) (G : A → (∀ v, X v) → ℚ) :
    tensor_comparison (fun z => ∑ t, (a (z u) t : ℚ) * G t z) (etale_solution_iff u G) :=
  tensor_comparison_iff_bottom_comparison.2 (rational_integral_comparison.integral_comparison_linear_combination u (fun x t => (a x t : ℚ)) (fun _ _ => intCast_mem _ _) G)

private theorem exists_common_height_denominator {ι : Type} [Fintype ι] (f : ι → ℚ) :
    ∃ q : ℕ, 0 < q ∧ ∀ i, (q : ℚ) * f i ∈ (⊥ : Subring ℚ) := by
  refine ⟨∏ i, (f i).den, prod_pos fun i _ => (f i).den_pos, fun i => ?_⟩
  obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun i => (f i).den) (mem_univ i)
  rw [hk, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]
  exact mul_mem (intCast_mem _ _) (natCast_mem _ _)

protected theorem BasedComparisonFamily.trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : BasedComparisonFamily S T)
    (h' : BasedComparisonFamily T U) : BasedComparisonFamily S U :=
  based_comparison_iff_top.2 ((based_comparison_iff_top.1 h).trans (based_comparison_iff_top.1 h'))

protected theorem BasedComparisonFamily.fg_adjoin_and_is_transcendence_basis {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℚ) (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : BasedComparisonFamily S T :=
  based_comparison_iff_top.2 (rational_integral_comparison.fg_adjoin_and_is_transcendence_basis a (fun _ _ => Subring.mem_top _) g h)

theorem BasedComparisonFamily.sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : BasedComparisonFamily S T := (tensor_comparison.sub' g h).exists_residue_specialization

protected theorem BasedComparisonFamily.exists_root_reflection_matrix (S : (∀ v, X v) → ℚ) : BasedComparisonFamily S S := (tensor_comparison.exists_root_reflection_matrix S).exists_residue_specialization

protected theorem BasedComparisonFamily.exists_bounded_integer_kernel_generators {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : BasedComparisonFamily S T) (h' : BasedComparisonFamily S' T') : BasedComparisonFamily (exists_bounded_integer_kernel_generators S S') (exists_bounded_integer_kernel_generators T T') :=
  based_comparison_iff_top.2 ((based_comparison_iff_top.1 h).exists_bounded_integer_kernel_generators (based_comparison_iff_top.1 h'))

protected theorem BasedComparisonFamily.family_comparison_of_pointwise {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} (h : ∀ i, BasedComparisonFamily (S i) (T i)) :
    BasedComparisonFamily (family_comparison_of_pointwise S) (family_comparison_of_pointwise T) :=
  based_comparison_iff_top.2 (rational_integral_comparison.family_comparison_of_pointwise fun i => based_comparison_iff_top.1 (h i))

protected theorem BasedComparisonFamily.exists_uniform_valuation_bound_of_is_algebraic {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : BasedComparisonFamily S T) (n : ℕ) : BasedComparisonFamily (exists_uniform_valuation_bound_of_is_algebraic n S) (exists_uniform_valuation_bound_of_is_algebraic n T) :=
  BasedComparisonFamily.family_comparison_of_pointwise (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h

protected theorem BasedComparisonFamily.push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : BasedComparisonFamily S T)
    (f : V → V') : BasedComparisonFamily (push f S) (push f T) :=
  based_comparison_iff_top.2 ((based_comparison_iff_top.1 h).push f)

protected theorem BasedComparisonFamily.pol_100 [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, BasedComparisonFamily (S i) T) :
    BasedComparisonFamily (∑ i, S i) (Ari_102.exists_bounded_integer_kernel_generators (finite_product_integrality (A := ι) univ) T) :=
  based_comparison_iff_top.2 (rational_integral_comparison.pol_100 fun i => based_comparison_iff_top.1 (h i))

theorem BasedComparisonFamily.integral_comparison_linear_combination {A : Type} [Fintype A] (u : V) (a : X u → A → ℚ) (G : A → (∀ v, X v) → ℚ) :
    BasedComparisonFamily (fun z => ∑ t, a (z u) t * G t z) (etale_solution_iff u G) :=
  based_comparison_iff_top.2 (rational_integral_comparison.integral_comparison_linear_combination u a (fun _ _ => Subring.mem_top _) G)

protected theorem BasedComparisonFamily.smul [Nonempty V] (c : ℚ) (T : (∀ v, X v) → ℚ) : BasedComparisonFamily (c • T) T := by
  obtain ⟨o⟩ := ‹Nonempty V›
  exact BasedComparisonFamily.fg_adjoin_and_is_transcendence_basis (fun v _ => if v = o then c else 1) (fun _ x => x) fun x => by simp

theorem BasedComparisonFamily.local_factor_congruence {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : BasedComparisonFamily S T) (hS : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  obtain ⟨A, hA⟩ := h
  exact hS ((funext hA).trans (map_sum_bilinear_columns_zero A))

theorem BasedComparisonFamily.product_comparison_of_ne_zero [Nonempty V] (a : ∀ v, X v → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    BasedComparisonFamily (fun x : ∀ v, X v => ∏ v, a v (x v)) T := by
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hT
  have h : BasedComparisonFamily (fun x : ∀ v, X v => ∏ v, a v (x v)) ((T y₀)⁻¹ • T) :=
    BasedComparisonFamily.fg_adjoin_and_is_transcendence_basis a (fun v _ => y₀ v) fun x => by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hy₀, mul_one]
  exact h.trans (BasedComparisonFamily.smul _ T)

protected theorem BasedComparisonFamily.exists_adjoin_coeffs_of_valuation_cover [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] (T : (∀ v, X v) → ℚ) (e : A → ∀ v, X v)
    (h : ∀ x, T x ≠ 0 → x ∈ Set.range e) : BasedComparisonFamily T (finite_product_integrality (A := A) (univ : Finset V)) := by
  classical
  let one : (V → Unit) → ℚ := fun _ => 1
  let c : A → ℚ := fun a => T (e a) / #{b | e b = e a}
  let S : A → (∀ v, X v) → ℚ := fun a => c a • fun x => ∏ v, if x v = e a v then 1 else 0
  have hS : ∀ a, BasedComparisonFamily (S a) one := fun a =>
    (BasedComparisonFamily.smul _ _).trans (BasedComparisonFamily.product_comparison_of_ne_zero (fun v x => if x = e a v then 1 else 0) one_ne_zero)
  have hT : T = ∑ a, S a := funext fun x => by
    have h_loc_5629 : ∀ a, S a x = if e a = x then T x / #{b | e b = x} else 0 := fun a => by
      by_cases ha : e a = x
      · simp [S, c, ha]
      · obtain ⟨v, wed_100⟩ := Function.ne_iff.1 ha
        simp only [S, Pi.smul_apply, smul_eq_mul, ha, ite_false]
        rw [prod_eq_zero (mem_univ v) (ite_eq_right wed_100.symm), mul_zero]
    rw [Finset.sum_apply, sum_congr rfl fun a _ => h_loc_5629 a, ← sum_filter, sum_const, nsmul_eq_mul]
    by_cases hx : T x = 0
    · simp [hx]
    obtain ⟨a, ha⟩ := h x hx
    have hcard : (#{b | e b = x} : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨a, by simpa using ha⟩)
    field_simp
  rw [hT]
  exact (BasedComparisonFamily.pol_100 hS).trans (BasedComparisonFamily.sub' (fun _ z => z.1) fun z => mul_one _)

theorem BasedComparisonFamily.exists_nat_smul_tensor_comparison {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : BasedComparisonFamily S T) :
    ∃ q : ℕ, 0 < q ∧ tensor_comparison ((q : ℚ) ^ Fintype.card V • S) T := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨q, hq, int_109⟩ := exists_common_height_denominator fun i : Σ v, X v × Y v => A i.1 i.2.1 i.2.2
  refine ⟨q, hq, tensor_comparison_iff_bottom_comparison.2 ⟨fun v x y => q * A v x y, fun v x y => int_109 ⟨v, x, y⟩, funext fun x => ?_⟩⟩
  simp only [Pi.smul_apply, smul_eq_mul, hA, map_sum_bilinear_columns, prod_mul_distrib, prod_const, card_univ, mul_sum, mul_assoc]

private theorem finite_product_eq_one_of_constant {A : Type} [DecidableEq A] {S : Finset V} {z : V → A}
    (h : ∀ u ∈ S, ∀ v ∈ S, z u = z v) : finite_product_integrality S z = 1 :=
  ite_eq_left h

private theorem finite_product_eq_zero_of_not_constant {A : Type} [DecidableEq A] {S : Finset V} {z : V → A}
    (h : ¬∀ u ∈ S, ∀ v ∈ S, z u = z v) : finite_product_integrality S z = 0 :=
  ite_eq_right h

theorem siegel_product_ne_zero {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) : exists_bounded_integer_kernel_generators S T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, y v), mul_ne_zero hx hy⟩

theorem product_form_ne_zero {ι : Type} [Fintype ι] {X : ι → V → Type} {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, T i ≠ 0) :
    family_comparison_of_pointwise T ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.1 (h i)
  exact Function.ne_iff.2 ⟨fun v i => x i v, prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem siegel_pow_ne_zero {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (n : ℕ) : exists_uniform_valuation_bound_of_is_algebraic n T ≠ 0 :=
  product_form_ne_zero (X := fun _ : Fin n => X) fun _ => hT

theorem push_ne_zero {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (f : V → V') : push f T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun _ => x, hx⟩

theorem finite_assignment_bound {A : Type} [DecidableEq A] [Nonempty A] (S : Finset V) : finite_product_integrality (A := A) S ≠ 0 :=
  Function.ne_iff.2 ⟨fun _ => Classical.arbitrary A, by simp [finite_product_integrality]⟩

protected theorem Integral.exists_bounded_integer_kernel_generators {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : Integral S) (hT : Integral T) :
    Integral (exists_bounded_integer_kernel_generators S T) :=
  integral_iff_forall_mem_bot.2 fun _ => mul_mem (integral_iff_forall_mem_bot.1 hS _) (integral_iff_forall_mem_bot.1 hT _)

protected theorem Integral.family_comparison_of_pointwise {ι : Type} [Fintype ι] {X : ι → V → Type} {T : ∀ i, (∀ v, X i v) → ℚ}
    (h : ∀ i, Integral (T i)) : Integral (family_comparison_of_pointwise T) :=
  integral_iff_forall_mem_bot.2 fun _ => prod_mem fun i _ => integral_iff_forall_mem_bot.1 (h i) _

protected theorem Integral.exists_uniform_valuation_bound_of_is_algebraic {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ) : Integral (exists_uniform_valuation_bound_of_is_algebraic n T) :=
  Integral.family_comparison_of_pointwise (X := fun _ : Fin n => X) fun _ => hT

protected theorem Integral.push {T : (∀ v, X v) → ℚ} (hT : Integral T) (f : V → V') : Integral (push f T) :=
  fun _ => hT _

theorem integral_finset_construction {A : Type} [DecidableEq A] (S : Finset V) : Integral (finite_product_integrality (A := A) S) := by
  refine integral_iff_forall_mem_bot.2 fun z => ?_
  unfold finite_product_integrality
  split_ifs
  exacts [one_mem _, zero_mem _]

theorem exists_bounded_integral_multiplier (T : (∀ v, X v) → ℚ) : ∃ q : ℕ, 0 < q ∧ Integral ((q : ℚ) • T) :=
  let ⟨q, hq, int_109⟩ := exists_common_height_denominator T
  ⟨q, hq, integral_iff_forall_mem_bot.2 int_109⟩

def rational_weight_compatibility (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop := tensor_comparison S T ∧ tensor_comparison T S

theorem rational_weight_compatibility.finite_blowup_sequence_of_relation {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, X v ≃ Y v)
    (h : ∀ x, S x = T fun v => e v (x v)) : rational_weight_compatibility S T :=
  ⟨tensor_comparison.sub' (fun v => e v) h, tensor_comparison.sub' (fun v => (e v).symm) fun y => by simp only [h, Equiv.apply_symm_apply]⟩

theorem generator_swap_relation (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : rational_weight_compatibility (exists_bounded_integer_kernel_generators S T) (exists_bounded_integer_kernel_generators T S) :=
  rational_weight_compatibility.finite_blowup_sequence_of_relation (fun _ => Equiv.prodComm _ _) fun _ => mul_comm _ _

theorem kernel_generators_assoc (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (U : (∀ v, Z v) → ℚ) :
    rational_weight_compatibility (exists_bounded_integer_kernel_generators (exists_bounded_integer_kernel_generators S T) U) (exists_bounded_integer_kernel_generators S (exists_bounded_integer_kernel_generators T U)) :=
  rational_weight_compatibility.finite_blowup_sequence_of_relation (fun _ => Equiv.prodAssoc _ _ _) fun _ => mul_assoc _ _ _

theorem matrix_pow_prod_add_single (T : (∀ v, X v) → ℚ) (m n : ℕ) : rational_weight_compatibility (exists_uniform_valuation_bound_of_is_algebraic (m + n) T) (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic m T) (exists_uniform_valuation_bound_of_is_algebraic n T)) :=
  rational_weight_compatibility.finite_blowup_sequence_of_relation (fun _ => (Fin.appendEquiv m n).symm) fun _ => Fin.prod_univ_add _

theorem mul_le_pow_add (T : (∀ v, X v) → ℚ) (m n : ℕ) : rational_weight_compatibility (exists_uniform_valuation_bound_of_is_algebraic (m * n) T) (exists_uniform_valuation_bound_of_is_algebraic m (exists_uniform_valuation_bound_of_is_algebraic n T)) := by
  refine rational_weight_compatibility.finite_blowup_sequence_of_relation
    (fun _ => (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)) fun z => ?_
  rw [exists_uniform_valuation_bound_of_is_algebraic, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  rfl

theorem endomorphism_product_single (T : (∀ v, X v) → ℚ) : rational_weight_compatibility (exists_uniform_valuation_bound_of_is_algebraic 1 T) T :=
  rational_weight_compatibility.finite_blowup_sequence_of_relation (fun _ => Equiv.funUnique _ _) fun _ => Fin.prod_univ_one _

theorem configuration_weight_shift (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (n : ℕ) :
    rational_weight_compatibility (exists_uniform_valuation_bound_of_is_algebraic n (exists_bounded_integer_kernel_generators S T)) (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic n S) (exists_uniform_valuation_bound_of_is_algebraic n T)) :=
  rational_weight_compatibility.finite_blowup_sequence_of_relation (fun _ => Equiv.arrowProdEquivProdArrow _ _ _) fun _ => prod_mul_distrib

theorem tensor_comparison_of_card_le {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty B] (S : Finset V)
    (h : Fintype.card A ≤ Fintype.card B) : tensor_comparison (finite_product_integrality (A := A) S) (finite_product_integrality (A := B) S) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine tensor_comparison.sub' (fun _ => e) fun z => ?_
  by_cases hz : ∀ u ∈ S, ∀ v ∈ S, z u = z v
  · rw [finite_product_eq_one_of_constant hz, finite_product_eq_one_of_constant fun u hu v wed_100 => congrArg e (hz u hu v wed_100)]
  · rw [finite_product_eq_zero_of_not_constant hz, finite_product_eq_zero_of_not_constant fun h => hz fun u hu v wed_100 => e.injective (h u hu v wed_100)]

theorem rational_weight_compatibility_product {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (S : Finset V) :
    rational_weight_compatibility (exists_bounded_integer_kernel_generators (finite_product_integrality (A := A) S) (finite_product_integrality (A := B) S)) (finite_product_integrality (A := A × B) S) :=
  rational_weight_compatibility.finite_blowup_sequence_of_relation (fun _ => Equiv.refl _) fun z => by
    simp only [exists_bounded_integer_kernel_generators, finite_product_integrality, Equiv.refl_apply, Prod.ext_iff, forall_and, ite_zero_mul_ite_zero, mul_one]

theorem finite_product_weight_compatibility {A : Type} [Fintype A] [DecidableEq A] (S : Finset V) (n : ℕ) :
    rational_weight_compatibility (exists_uniform_valuation_bound_of_is_algebraic n (finite_product_integrality (A := A) S)) (finite_product_integrality (A := Fin n → A) S) := by
  refine rational_weight_compatibility.finite_blowup_sequence_of_relation (fun _ => Equiv.refl _) fun z => ?_
  change ∏ i, finite_product_integrality S (fun v => z v i) = finite_product_integrality S z
  by_cases hz : ∀ u ∈ S, ∀ v ∈ S, z u = z v
  · rw [finite_product_eq_one_of_constant hz]
    exact prod_eq_one fun i _ => finite_product_eq_one_of_constant fun u hu v wed_100 => congrFun (hz u hu v wed_100) i
  · rw [finite_product_eq_zero_of_not_constant hz]
    by_contra eva_108
    refine hz fun u hu v wed_100 => funext fun i => ?_
    by_contra hi
    exact eva_108 (prod_eq_zero (mem_univ i) (finite_product_eq_zero_of_not_constant fun h => hi (h u hu v wed_100)))

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]

theorem tensor_comparison.tensor_comparison_component_sum [Nonempty V] (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) : tensor_comparison (T i) (deriv_eq_sum_of_weighted_sum T) :=
  tensor_comparison.sub' (fun _ x => ⟨i, x⟩) fun x => (dependent_family_evaluation T i x).symm

theorem tensor_comparison.tensor_growth_sum {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, tensor_comparison (S i) (T i)) :
    tensor_comparison (∑ i, S i) (Ari_102.deriv_eq_sum_of_weighted_sum T) :=
  tensor_comparison_iff_bottom_comparison.2 (rational_integral_comparison.tensor_growth_sum fun i => tensor_comparison_iff_bottom_comparison.1 (h i))

theorem BasedComparisonFamily.tensor_growth_sum {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, BasedComparisonFamily (S i) (T i)) :
    BasedComparisonFamily (∑ i, S i) (Ari_102.deriv_eq_sum_of_weighted_sum T) :=
  based_comparison_iff_top.2 (rational_integral_comparison.tensor_growth_sum fun i => based_comparison_iff_top.1 (h i))

protected theorem Integral.deriv_eq_sum_of_weighted_sum {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, Integral (T i)) : Integral (deriv_eq_sum_of_weighted_sum T) := by
  refine integral_iff_forall_mem_bot.2 fun z => sum_mem fun i _ => ?_
  split_ifs
  exacts [integral_iff_forall_mem_bot.1 (h i) _, zero_mem _]

theorem exists_tensor_sum_decomposition (T : ∀ i, (∀ v, W i v) → ℚ) :
    ∃ S : ι → (∀ v, Σ i, W i v) → ℚ, deriv_eq_sum_of_weighted_sum T = ∑ i, S i ∧ ∀ i, tensor_comparison (S i) (T i) :=
  ⟨tensor_component T, weighted_deriv_eq_sum T, fun i => tensor_comparison.exists_countable_compatible_extension (fun v => Sigma.mk (β := fun i => W i v) i)
    (fun _ => sigma_mk_injective) (sigma_extension_apply T i) fun _ => sigma_index_eq_of_ne_zero⟩
end

def eval_section_eq_edge_sum {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type) [∀ e, DecidableEq (A e)]
    (z : V → ∀ e, A e) : ℚ :=
  if ∀ e, z (en e false) e = z (en e true) e then 1 else 0

theorem tensor_comparison.bounded_integer_kernel_generators_of_integrality {A : Type} [Fintype A] [DecidableEq A] (u q : V) (G : A → (∀ v, X v) → ℚ) :
    tensor_comparison (etale_solution_iff q G) (Ari_102.exists_bounded_integer_kernel_generators (etale_solution_iff u G) (finite_product_integrality (A := A) {u, q})) := by
  classical
  by_cases h : u = q
  · subst h
    exact tensor_comparison.sub' (fun _ x => (x, x.2)) fun z => by simp [exists_bounded_integer_kernel_generators, finite_product_integrality]
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun z => hA.elim (z q).2⟩
  obtain ⟨B, -, hB⟩ := exists_two_site_boolean_family (X := X) u q h a₀
  exact tensor_comparison_iff_bottom_comparison.2 ⟨_, fun _ _ _ => ite_mem_subring (one_mem _) (zero_mem _), hB G⟩

theorem tensor_comparison.push_kernel_generators [Fintype V'] [DecidableEq V'] (T : (∀ v, X v) → ℚ) (f : V → V') (v : V) (q : V')
    (B : Finset (X v)) (hB : ∀ x, T x ≠ 0 → x v ∈ B) :
    tensor_comparison (Ari_102.push (Function.update f v q) T)
      (Ari_102.exists_bounded_integer_kernel_generators (Ari_102.push f T) (finite_product_integrality (A := Fin B.card) {f v, q})) := by
  classical
  let e : Fin B.card → X v := fun t => B.equivFin.symm t
  let G : Fin B.card → (V' → ∀ w, X w) → ℚ := fun t z => T (Function.update (fun w => z (f w) w) v (e t))
  have h_mem_1440 : tensor_comparison (Ari_102.push (Function.update f v q) T) (etale_solution_iff q G) := by
    have hsum : Ari_102.push (Function.update f v q) T =
        fun z => ∑ t, ((if e t = z q v then 1 else 0 : ℤ) : ℚ) * G t z := funext fun z => by
      have hz : Ari_102.push (Function.update f v q) T z = T (Function.update (fun w => z (f w) w) v (z q v)) := by
        refine congrArg T (funext fun w => ?_)
        by_cases hw : w = v
        · subst hw
          simp
        · simp [hw]
      rw [hz]
      by_cases hm : z q v ∈ B
      · rw [Fintype.sum_eq_single (B.equivFin ⟨_, hm⟩)]
        · simp [G, e]
        · intro t ht
          have : e t ≠ z q v := fun h => ht (B.equivFin.symm_apply_eq.1 (Subtype.ext h))
          simp [this]
      · have eva_108 : ∀ t, e t ≠ z q v := fun t h => hm (h ▸ (B.equivFin.symm t).2)
        simp only [eva_108, ite_false, Int.cast_zero, zero_mul, sum_const_zero]
        by_contra hT
        exact hm (by simpa using hB _ hT)
    rw [hsum]
    exact tensor_comparison.integral_comparison_linear_combination (X := fun _ : V' => ∀ w, X w) q (fun x t => if e t = x v then 1 else 0) G
  have h_loc_3536 : tensor_comparison (etale_solution_iff (f v) G) (Ari_102.push f T) := by
    refine tensor_comparison.sub' (fun _ z => Function.update z.1 v (e z.2)) fun z => congrArg T (funext fun w => ?_)
    by_cases hw : w = v
    · subst hw
      simp
    · simp [hw]
  exact h_mem_1440.trans ((tensor_comparison.bounded_integer_kernel_generators_of_integrality (f v) q G).trans (h_loc_3536.exists_bounded_integer_kernel_generators (tensor_comparison.exists_root_reflection_matrix _)))

section
variable {P : Type}

theorem IsCompatibleSplitIndex.polynomial_weight_bounded (x : IsCompatibleSplitIndex P) : x.has_real_bound x.compatible_split_index_weight :=
  ⟨fun _ => univ, fun _ _ _ => mem_univ _, le_rfl⟩

theorem IsCompatibleSplitIndex.has_real_bound.nonneg_of_invariant_approximation {x : IsCompatibleSplitIndex P} {N : ℝ} (h : x.has_real_bound N) : 0 ≤ N :=
  let ⟨_, _, hA⟩ := h
  (sum_nonneg fun _ _ => Real.log_natCast_nonneg _).trans hA

theorem IsCompatibleSplitIndex.has_real_bound.mono {x : IsCompatibleSplitIndex P} {N N' : ℝ} (h : x.has_real_bound N) (hN : N ≤ N') : x.has_real_bound N' :=
  let ⟨A, hs, hA⟩ := h
  ⟨A, hs, hA.trans hN⟩

theorem IsCompatibleSplitIndex.has_real_bound.exists_small_entry_of_triangle_sum_le {T : (∀ v, X v) → ℚ} {y : V → P} {N : ℝ} (h : (is_term_eval_section T y).has_real_bound N) :
    ∃ A : ∀ v, Finset (X v), ∑ v, Real.log (A v).card ≤ N ∧ (∀ z, T z ≠ 0 → ∀ v, z v ∈ A v) ∧
      rational_weight_compatibility T fun z : ∀ v, A v => T fun v => z v := by
  obtain ⟨A, hA, hN⟩ := h
  refine ⟨A, hN, hA, tensor_comparison.exists_countable_compatible_extension (fun _ => Subtype.val) (fun _ => Subtype.val_injective) (fun _ => rfl) ?_,
    tensor_comparison.sub' (fun _ => Subtype.val) fun _ => rfl⟩
  exact fun x hx v => ⟨⟨x v, hA x hx v⟩, rfl⟩
end

end Ari_102
