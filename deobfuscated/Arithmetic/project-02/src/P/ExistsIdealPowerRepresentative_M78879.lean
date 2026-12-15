import P.ExistsValuationSubringAtPrime_M59973
import P.OrderAlgebraMapEqZero_M26786
import P.BoundedDegreeIffValuationBound_M00832

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field.IntegralFieldExtensions_1
open Genus_1 Genus_1.OppositeUnipotentFactorization
open DifferentialExactness (laurent_subalgebra_condition)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ} {A : Subalgebra k k⸨X⸩}
  {j : K →ₐ[k] k⸨X⸩} {ι : A →ₐ[k] K}

theorem exists_ideal_power_representative [IsDedekindDomain A] (h : laurent_subalgebra_condition g A) (hι : ∀ a, j (ι a) = a)
    (hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a) {φ f : K} {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (hφ : φ * ι b = ι a) {m : ℕ}
    (hf : f ∈ bounded_degree_values k φ m) :
    ∃ z ∈ Ideal.span {a, b} ^ m, m * min a.1.order b.1.order ≤ z.1.order ∧ ι z = f * ι b ^ m := by
  have inj : Function.Injective ι := fun x y e => Subtype.ext (by rw [← hι, e, hι])
  have ne {x : A} (hx : x ≠ 0) : ι x ≠ 0 := (map_ne_zero_iff ι inj).2 hx
  have base_change_morphism : φ ≠ 0 := fun e => ne ha (by rw [← hφ, e, zero_mul])
  obtain ⟨h1, h2⟩ := (bounded_degree_iff_valuation_bound φ m f).1 hf
  have key (P : ValuationSubring K) (hP : ∀ x, algebraMap k K x ∈ P) :
      ∃ c ∈ ({a, b} : Set A), ∃ y ∈ P, f * ι b ^ m = y * ι c ^ m := by
    rcases P.mem_or_inv_mem φ with e | e
    · exact ⟨b, by simp, f, (is_integral_adjoin_iff_mem_all_valuation_subrings φ f).1 h1 P hP e, rfl⟩
    · exact ⟨a, by simp, _, (is_integral_adjoin_iff_mem_all_valuation_subrings _ _).1 h2 P hP e, by rw [← hφ, mul_pow]; field_simp⟩
  obtain ⟨z, hz, e⟩ := mem_ideal_of_mem_localizations (ι := ι) (I := Ideal.span {a, b} ^ m) (y := f * ι b ^ m) fun p hp => by
    obtain ⟨P, hP⟩ := exists_valuation_subring_at_prime hK inj p
    obtain ⟨c, hc, y, hy, e⟩ := key P fun x => (hP _).2
      ⟨1, (Ideal.ne_top_iff_one p).1 hp.ne_top, algebraMap k A x, by rw [map_one, mul_one, ι.commutes]⟩
    obtain ⟨x, hx, z, hz⟩ := (hP y).1 hy
    exact ⟨x, hx, z * c ^ m, Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (Ideal.subset_span hc) m),
      by rw [e, map_mul, map_pow, ← hz, mul_right_comm]⟩
  refine ⟨z, hz, ?_, e⟩
  obtain ⟨P, hP⟩ := exists_valuation_subring_of_order j
  obtain ⟨c, hc, y, hy, e'⟩ := key P fun x => (hP _).2 (order_algebra_map_eq_zero j x).ge
  have hm : min a.1.order b.1.order ≤ c.1.order ∧ c ≠ 0 := by
    rcases hc with rfl | rfl
    exacts [⟨min_le_left _ _, ha⟩, ⟨min_le_right _ _, hb⟩]
  have hm' := mul_le_mul_of_nonneg_left hm.1 (Nat.cast_nonneg (α := ℤ) m)
  rw [← hι z, e, e']
  obtain rfl | frame_residual := eq_or_ne y 0
  · simpa using hm'.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (h.1 _ c.2))
  · rw [order_map_mul_2 j frame_residual (pow_ne_zero m (ne hm.2)), order_map_pow, hι]
    exact le_add_of_nonneg_of_le ((hP y).1 hy) hm'

end w_arith.PolynomialLinearAlgebra_1.Field.IntegralFieldExtensions_1
