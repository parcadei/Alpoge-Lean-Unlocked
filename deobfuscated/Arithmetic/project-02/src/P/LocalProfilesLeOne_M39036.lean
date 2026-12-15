module
public import P.ExistsValuationAdaptedCoordinates_M06728
public import P.RatFuncDerivation_M77348

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1
open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial prime_poly_ring
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (prime_poly_ring p k) A] [CharP K p]

namespace LocalReductionData
variable (M : LocalReductionData p k K A) (E : α → A) (P : PadicComplexValuation k K)

def weighted_monomial_condition_1 (b : α) : Prop := M.red (E b) ≠ 0 ∧ ∀ a, P.1 (M.red (E a)) ≤ P.1 (M.red (E b))

def plane_parametrization_condition (φ : M.Lift) : Prop :=
  ∀ b, M.weighted_monomial_condition_1 E P b → ∀ a, P.1 (φ.compare_local_measure_profiles (E a * Ring.inverse (E b))) ≤ 1

def valuation_subalgebra : Subalgebra (prime_poly_ring p k) A where
  carrier := {u | ∀ φ : M.Lift, M.plane_parametrization_condition E P φ → φ.hom u ∈ prime_polynomial_subring p P.1.integer}
  mul_mem' {u v} hu wed_100 φ hφ := by
    rw [map_mul]
    exact Subring.mul_mem _ (hu φ hφ) (wed_100 φ hφ)
  add_mem' {u v} hu wed_100 φ hφ := by
    rw [map_add]
    exact Subring.add_mem _ (hu φ hφ) (wed_100 φ hφ)
  algebraMap_mem' l φ _ := by
    rw [φ.hom_algebra_map]
    exact map_mem_prime_polynomial_subring (fun a => (Valuation.mem_integer_iff _ _).2 (valuation_algebra_map_le_one_3 P a)) l

def relative_derivation_value_attainment : Prop :=
  ∃ z ∈ M.valuation_subalgebra E P, P.1 (rat_func_derivation k M.exists_valuation_adapted_coordinates (M.red z)) = WithZero.exp (relative_derivation_at k M.exists_valuation_adapted_coordinates P)

variable {M E P}

omit [CharP K p] in
private theorem mem_prime_subring_iff_1 {φ : M.Lift} {u : A} :
    φ.hom u ∈ prime_polynomial_subring p P.1.integer ↔ P.1 (M.red u) ≤ 1 ∧ P.1 (φ.compare_local_measure_profiles u) ≤ 1 := by
  rw [mem_prime_subring_iff, φ.reduce_hom, Valuation.mem_integer_iff, Valuation.mem_integer_iff]
  rfl

private theorem prime_subring_mem_of_mul {φ : M.Lift} {u v w : A} (wed_100 : φ.hom v ∈ prime_polynomial_subring p P.1.integer)
    (hv1 : P.1 (M.red v) = 1) (hw : φ.hom w ∈ prime_polynomial_subring p P.1.integer) (h : u * v = w) :
    φ.hom u ∈ prime_polynomial_subring p P.1.integer := by
  have hr : M.red v ≠ 0 := fun h0 => by simp [h0] at hv1
  have hunit := M.is_unit_of_red_ne_zero v hr
  have hinv : φ.hom (Ring.inverse v) ∈ prime_polynomial_subring p P.1.integer := by
    refine inv_mem_prime_subring_of_eval wed_100 (by rw [← map_mul, Ring.mul_inverse_cancel v hunit, map_one]) ?_
    rw [φ.reduce_hom, Valuation.mem_integer_iff, M.reduction_ring_inverse, map_inv₀, hv1, inv_one]
  have hu : u = w * Ring.inverse v := by
    rw [← h, mul_assoc, Ring.mul_inverse_cancel v hunit, mul_one]
  rw [hu, map_mul]
  exact Subring.mul_mem _ hw hinv

omit [CharP K p] in
private theorem valuation_red_ratio_le_one {b : α} (hb : M.weighted_monomial_condition_1 E P b) (a : α) :
    P.1 (M.red (E a * Ring.inverse (E b))) ≤ 1 := by
  have h0 : 0 < P.1 (M.red (E b)) := by
    rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
    exact hb.1
  rw [map_mul, M.reduction_ring_inverse, map_mul, map_inv₀, ← div_eq_mul_inv, div_le_one₀ h0]
  exact hb.2 a

omit [CharP K p] in
private theorem ratio_mem_prime_polynomial_subring {φ : M.Lift} {b : α} (hb : M.weighted_monomial_condition_1 E P b)
    (h : ∀ a, P.1 (φ.compare_local_measure_profiles (E a * Ring.inverse (E b))) ≤ 1) (a : α) :
    φ.hom (E a * Ring.inverse (E b)) ∈ prime_polynomial_subring p P.1.integer :=
  mem_prime_subring_iff_1.2 ⟨valuation_red_ratio_le_one hb a, h a⟩

omit [CharP K p] in
theorem local_profiles_le_one {u : A} : u ∈ M.valuation_subalgebra E P ↔
    ∀ φ : M.Lift, M.plane_parametrization_condition E P φ → P.1 (M.red u) ≤ 1 ∧ P.1 (φ.compare_local_measure_profiles u) ≤ 1 :=
  forall_congr' fun _ => imp_congr_right fun _ => mem_prime_subring_iff_1

theorem plane_parametrization_of_ratio_bound {φ : M.Lift} {b : α} (hb : M.weighted_monomial_condition_1 E P b)
    (h : ∀ a, P.1 (φ.compare_local_measure_profiles (E a * Ring.inverse (E b))) ≤ 1) : M.plane_parametrization_condition E P φ := by
  intro b' hb' a
  have hunit := M.is_unit_of_red_ne_zero _ hb'.1
  have hv1 : P.1 (M.red (E b' * Ring.inverse (E b))) = 1 := by
    have h0 : P.1 (M.red (E b)) ≠ 0 := by rw [ne_eq, Valuation.zero_iff]; exact hb.1
    rw [map_mul, M.reduction_ring_inverse, map_mul, map_inv₀, le_antisymm (hb.2 b') (hb'.2 b), mul_inv_cancel₀ h0]
  have hm := prime_subring_mem_of_mul (ratio_mem_prime_polynomial_subring hb h b') hv1 (ratio_mem_prime_polynomial_subring hb h a)
    (u := E a * Ring.inverse (E b')) (by rw [mul_assoc, ← mul_assoc (Ring.inverse _),
      Ring.inverse_mul_cancel _ hunit, one_mul])
  exact (mem_prime_subring_iff_1.1 hm).2

omit [CharP K p] in
theorem generator_ratio_mem_valuation_subalgebra {b : α} (hb : M.weighted_monomial_condition_1 E P b) (a : α) :
    E a * Ring.inverse (E b) ∈ M.valuation_subalgebra E P :=
  fun _ hφ => ratio_mem_prime_polynomial_subring hb (hφ b hb) a

omit [CharP K p] in
theorem span_ratio_mem_valuation_subalgebra {b : α} (hb : M.weighted_monomial_condition_1 E P b) {s : A}
    (hs : s ∈ Submodule.span (prime_poly_ring p k) (Set.range E)) : s * Ring.inverse (E b) ∈ M.valuation_subalgebra E P := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact generator_ratio_mem_valuation_subalgebra hb a
  | zero => rw [zero_mul]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Subalgebra.add_mem _ hx hy
  | smul l x _ hx => rw [smul_mul_assoc]; exact Subalgebra.smul_mem _ hx l

omit [CharP K p] in
theorem normalized_homogeneous_eval_mem {b : α} (hb : M.weighted_monomial_condition_1 E P b) {Φ : MvPolynomial α (prime_poly_ring p k)} {n : ℕ}
    (hΦ : Φ.IsHomogeneous n) : MvPolynomial.aeval E Φ * Ring.inverse (E b) ^ n ∈ M.valuation_subalgebra E P := by
  rw [Φ.as_sum, map_sum, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun d hd => ?_
  have hn : ∑ i ∈ d.support, d i = n := by
    have := hΦ (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [MvPolynomial.aeval_monomial, mul_assoc, ← hn, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod,
    ← Finset.prod_mul_distrib]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.prod_mem _ fun i _ => ?_)
  rw [← mul_pow]
  exact Subalgebra.pow_mem _ (generator_ratio_mem_valuation_subalgebra hb i) _

theorem mem_valuation_subalgebra_of_mul_unit {u v w : A} (wed_100 : v ∈ M.valuation_subalgebra E P) (hv1 : P.1 (M.red v) = 1)
    (hw : w ∈ M.valuation_subalgebra E P) (h : u * v = w) : u ∈ M.valuation_subalgebra E P :=
  fun φ hφ => prime_subring_mem_of_mul (wed_100 φ hφ) hv1 (hw φ hφ) h

omit [CharP K p] in
private theorem finite_poles [IsAlgClosed k] [Mie_100 k K] (f : K) : {P : PadicComplexValuation k K | 1 < P.1 f}.Finite := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact (finite_valuation_ne_one hf).subset fun P hP => ne_of_gt hP

omit [CharP K p] in
theorem finite_bad_plane_valuations [IsAlgClosed k] [Mie_100 k K] [Finite α] (φ : M.Lift) :
    {P : PadicComplexValuation k K | ¬M.plane_parametrization_condition E P φ}.Finite := by
  refine (Set.finite_iUnion fun a : α => Set.finite_iUnion fun b : α =>
    finite_poles (φ.compare_local_measure_profiles (E a * Ring.inverse (E b)))).subset fun P hP => ?_
  simp only [plane_parametrization_condition, not_forall, not_le] at hP
  obtain ⟨b, _, a, h⟩ := hP
  exact Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨b, h⟩⟩

end LocalReductionData
end w_arith.scalar_extension_condition_1
