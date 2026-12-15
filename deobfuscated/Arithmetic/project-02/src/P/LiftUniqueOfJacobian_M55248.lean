import P.AdmissibleSubobjectAction_M14858
import P.LieWordBoundOfInjectiveSumElim_M54676

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

namespace NonnegativeSum

variable {L : Type} [Field L] {S : FiniteFieldFamily L} (G : ProductFieldAutomorphism S)

theorem gen (k : ℕ) (i i' : S.ι) (h : (G.σ ^ k) i = i') : ∃ φ : S.K i ≃ₐ[L] S.K i',
    (∀ f, (G.Φ ^ k) f i' = φ (f i)) ∧
      ∀ P, (G.π ^ k) ⟨i, P⟩ = ⟨i', P.eventually_siegel_family_estimate ⟨φ.toRingEquiv, .refl L, φ.commutes⟩⟩ := by
  induction k generalizing i' with
  | zero =>
    obtain rfl : i = i' := h
    exact ⟨.refl, fun _ => rfl, fun P => congrArg (Sigma.mk i) (Place_1.place_ext_of_ring_eq_1 (by ext a; rfl))⟩
  | succ k ih =>
    obtain ⟨φ, h1, h2⟩ := ih _ rfl
    rw [pow_succ', Equiv.Perm.mul_apply] at h
    subst h
    refine ⟨φ.trans (G.I.φ _), fun f => ?_, fun P => ?_⟩
    · rw [pow_succ', AlgEquiv.mul_apply]
      exact (G.map _ _).trans (by rw [h1]; rfl)
    · rw [pow_succ', Equiv.Perm.mul_apply, h2, G.exists_integral_commutator_expansion]
      exact congrArg (Sigma.mk _) (Place_1.place_ext_of_ring_eq_1 (by ext a; rfl))

theorem lift_unique_of_jacobian {k : ℕ} {i : S.ι} {φ ψ : S.K i ≃ₐ[L] S.K i} (h : G.EtaleSolution k i φ) (h' : ∀ f, (G.Φ ^ k) f i = ψ (f i)) :
    ψ = φ := AlgEquiv.ext fun y => by
  simpa using (h' (Pi.single i y)).symm.trans (h.2.1 (Pi.single i y))

end NonnegativeSum

open NonnegativeSum in
theorem modular_independence_weight_estimate : modular_family_bound := by
  intro hC hS hA L _ S G e ζ lam D
  obtain ⟨hd, hcu, -, h_le_8549, h_arg_5286, -, hiso⟩ := hS L S
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := (hiso S G.I).2 fun β => by rw [← G.exists_integral_commutator_expansion, ← G.exists_integral_commutator_expansion, G.adj_100]
  have card_orthogonal_set_le : ∀ (k : ℕ) i, (G.σ ^ k) i = i → ∃ φ, G.EtaleSolution k i φ := fun k i h =>
    have ⟨φ, h1, h2⟩ := gen G k i i h
    ⟨φ, h, h1, h2⟩
  have shifted_commutator_sandwich_eq_zero : G.σ ^ e = 1 := Equiv.ext fun i => by
    obtain ⟨φ, h, -⟩ := gen G e i _ rfl
    have := h (Pi.single i 1)
    rw [D.pow, Pi.single_eq_same, map_one, AlgEquiv.one_apply] at this
    by_contra h'
    rw [Pi.single_eq_of_ne (show (G.σ ^ e) i ≠ i from h')] at this
    exact zero_ne_one this
  have scaled_product_le_scaled_sq : ∀ β, (G.π β ∈ S.filtration_data_of_injective_cast ↔ β ∈ S.filtration_data_of_injective_cast) ∧ (G.π β ∈ S.level_seven_fiber_relations ↔ β ∈ S.level_seven_fiber_relations) := fun β => by
    refine ⟨G.exists_integral_commutator_expansion β ▸ n1 β, ?_⟩
    rw [FiniteFieldFamily.level_seven_fiber_relations, mem_filter, mem_filter, G.exists_integral_commutator_expansion, n1, ← (power_growth_estimate_of_le_pow β.1).1]
    rfl
  have fst : ∀ β, (G.π β).1 = G.σ β.1 := fun β => by rw [G.exists_integral_commutator_expansion]; rfl
  have norm_lt_one_of_trace_bounds : ∀ (k : ℕ) β, (G.π ^ k) β ∈ S.filtration_data_of_injective_cast ↔ β ∈ S.filtration_data_of_injective_cast := fun k β => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, (scaled_product_le_scaled_sq _).1, ih]
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ k i φ, G.EtaleSolution k i φ → ∀ m, G.EtaleSolution (k * m) i (φ ^ m) := fun k i φ h m => by
    obtain ⟨ψ, hψ⟩ := card_orthogonal_set_le (k * m) i (by rw [pow_mul]; exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self h.1 m)
    rwa [lift_unique_of_jacobian G hψ (ψ := φ ^ m) ?_]
    clear hψ
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih => exact fun f => by rw [Nat.mul_succ, add_comm, pow_add, AlgEquiv.mul_apply, h.2.1, ih, pow_succ',
        AlgEquiv.mul_apply]
  refine ⟨shifted_commutator_sandwich_eq_zero, Equiv.ext fun ⟨i, P⟩ => ?_, fun k β => ?_, scaled_product_le_scaled_sq, fun β hβ => ?_, card_orthogonal_set_le,
    fun k i φ h => ⟨fun ψ h' => lift_unique_of_jacobian G h h'.2.1, exists_uniform_valuation_bound_of_is_algebraic k i φ h, fun hi => ?_⟩,
    fun h => AlgEquiv.ext fun f => funext fun i => (h i).2.1 f⟩
  · obtain ⟨φ, h⟩ := card_orthogonal_set_le e i (by rw [shifted_commutator_sandwich_eq_zero]; rfl)
    rw [h.2.2, ← lift_unique_of_jacobian G h (ψ := 1) fun f => by rw [D.pow]; rfl, ((hA L _ (S.X i)).1 P).1]
    rfl
  · induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      simp only [pow_succ', Equiv.Perm.mul_apply]
      rw [fst, ih.1, ih.2, G.adj_100]
      exact ⟨rfl, rfl⟩
  · have h1 := (mem_filter.1 hβ).1
    have h2 := (scaled_product_le_scaled_sq β).1.2 h1
    obtain ⟨a1, a2, -, le_one_sub_inv_mul⟩ := h_le_8549 β h1 ((h_arg_5286 D.submodule_valuation_law β h1).2 hβ).1
    obtain ⟨-, -, -, par_102⟩ := h_le_8549 _ h2 ((h_arg_5286 D.submodule_valuation_law _ h2).2 ((scaled_product_le_scaled_sq β).2.2 hβ)).1
    have iterate_two_pow_le_ack := (le_one_sub_inv_mul _ (S.adjoint_mem_iff.2 a1)).2 (.inr rfl)
    rcases (par_102 (S.adj_100 (G.π (S.nonproportional_of_distinct_unit_residues β))) (S.adjoint_mem_iff.2 ((scaled_product_le_scaled_sq _).1.2 a1))).1
      (by rw [← G.adj_100, ← G.adj_100, fst, fst, iterate_two_pow_le_ack]) with h | h
    · exact (a2 (G.π.injective (S.adjoint_relation_injective_1 h))).elim
    · exact (S.adjoint_relation_injective_1 h).symm
  · have h1 := hd i
    have h2 : S.d i = 2 * prime_matrix_condition_of_siegel_geometry L (S.K i) - 2 + (S.component_divisor i).finrank_adjoin_le_card_of_galois_labels := by
      rw [FiniteFieldFamily.d, CartierDivisor.support_partial_degree_add, hC.algebraic_extension_condition_2]
    refine ⟨D.pos, D.prim, (lift_unique_of_jacobian G (exists_uniform_valuation_bound_of_is_algebraic k i φ h e) fun f => ?_).symm, fun P => ?_, fun P => ?_, by omega, by omega,
      by omega⟩
    · rw [mul_comm, pow_mul, D.pow, one_pow]
      rfl
    · rw [hcu]
      split_ifs <;> simp
    · rw [hcu, hcu, ← h.2.2]
      simp only [norm_lt_one_of_trace_bounds]

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
