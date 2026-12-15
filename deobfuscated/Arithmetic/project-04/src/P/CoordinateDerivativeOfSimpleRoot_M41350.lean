import P.PolynomialMethodsValuationExtensionPri_M72662
import P.ExistsQuarticDuplicationMatrix_M32951
set_option autoImplicit false
noncomputable section

namespace IntegralPolynomialRelations_3.K.number_field_valuation_product_condition_1
open PolynomialMethods PolynomialMethods.estimate_le_of_index_le PolynomialMethods.AckermannBounds_1 Set
attribute [local irreducible] exists_uniform_valuation_bound_of_is_algebraic
variable {k K σ : Type} [Field k] [Field K] {g : ℕ}
theorem one_of_field_equality [CharZero K] [Uncountable K] : One fun x y : K => x = y := ⟨fun _ _ => sub_eq_zero.symm, fun 𝓓 h c n => by
  have f := (relation_card_le_card_mul_degree h).1
  have t : ∀ c ∉ polynomial_relation_of_integral 𝓓, ∀ f ∈ 𝓓, f.eval c = 0 ↔ f = 0 := fun c n f m => ⟨fun e => by_contra fun o => n ⟨f, m, o, e⟩, fun e => by simp [e]⟩
  refine ⟨(polynomial_relation_of_integral 𝓓)ᶜ, fun c' n' f m => (t c n f m).trans (t c' n' f m).symm, fun a => not_countable_univ
    (union_compl_self (polynomial_relation_of_integral 𝓓) ▸ f.countable.union a), ?_⟩
  obtain ⟨_, ⟨m, a, rfl⟩, b⟩ := exists_mem_notMem_of_ncard_lt_ncard (t := Nat.cast '' (Finset.range ((polynomial_relation_of_integral 𝓓).ncard + 1) : Set ℕ)) (by
    rw [ncard_image_of_injective _ Nat.cast_injective, ncard_coe_finset]; simp) f
  exact ⟨m, b, .inl ⟨m, by simpa [Nat.lt_succ_iff] using a, rfl⟩⟩⟩
theorem is_dependent_over_set_sub {x y : K} (h : is_dependent_over_set g x) (h' : is_dependent_over_set g y) : is_dependent_over_set (ack 4 (g + 18)) (x - y) := by
  have l := le_iterate_bounded_step 4 (g + 2)
  have := dependent_add_1 (is_dependent_over_set_mono_1 h (by omega)) (dependent_mul (exists_int_eq_coordinate (c := -1) (R := g + 2) (by simp; omega) (by omega)) (is_dependent_over_set_mono_1 h' (by omega)) (by omega)) (by omega)
  rw [← Function.iterate_add_apply, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at this
  exact is_dependent_over_set_mono_1 this (iterate_le_ackermann _ _)
open MvPolynomial
theorem zero_free_polydisc_sub {P Q : MvPolynomial σ K} (h : ZeroFreePolydisc g P) (h' : ZeroFreePolydisc g Q) : ZeroFreePolydisc (ack 4 (g + 18)) (P - Q) :=
  ⟨(totalDegree_sub P Q).trans ((max_le h.1 h'.1).trans (by have := lt_ack_right 4 (g + 18); omega)), fun m => by
    rw [coeff_sub]; exact is_dependent_over_set_sub (h.2 m) (h'.2 m)⟩
variable [Algebra k K]
theorem dependent_map {c : k} : is_dependent_over_set g (algebraMap k K c) ↔ is_dependent_over_set g c := by
  simp only [is_dependent_over_set, Polynomial.aeval_algebraMap_apply, map_eq_zero]
theorem zero_free_polydisc_of_coeff_dependent {P : MvPolynomial σ k} : ZeroFreePolydisc g (map (algebraMap k K) P) ↔ ZeroFreePolydisc g P := by
  simp only [ZeroFreePolydisc, coeff_map, dependent_map, totalDegree, support_map_of_injective _ (algebraMap k K).injective]
def co (K σ : Type) [Fintype σ] : WeightedAutomorphyFactor.ι K (σ → K) ≃ σ := Equiv.prodPUnit σ
theorem eval_frobenius_scaling [Fintype σ] (z : σ → K) (P : MvPolynomial (WeightedAutomorphyFactor.ι K (σ → K)) k) : PolynomialMethods.ev z (map (algebraMap k K) P) = aeval z (rename (co K σ) P) := by
  rw [PolynomialMethods.ev, eval_map, aeval_rename]
  rfl
variable [IsAlgClosed k] [CharZero k]
theorem coordinate_derivative_of_simple_root {c : K} (h : is_dependent_over_set g c) : c ∈ range (algebraMap k K) := by
  obtain ⟨p, o, -, -, e⟩ := h
  exact (IsAlgClosed.splits (p.map (algebraMap ℤ k))).mem_range_of_isRoot ((Polynomial.map_ne_zero_iff (algebraMap ℤ k).injective_int).2 o)
    (by rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap, Polynomial.aeval_map_algebraMap, e])
theorem bounded_generated_family_transfer {P : MvPolynomial σ K} (h : ZeroFreePolydisc g P) : P ∈ range (map (algebraMap k K)) :=
  mem_range_map_iff_coeffs_subset.2 fun _ m => let ⟨n, _, e⟩ := mem_coeffs_iff.1 m; e ▸ coordinate_derivative_of_simple_root (h.2 n)
end IntegralPolynomialRelations_3.K.number_field_valuation_product_condition_1
