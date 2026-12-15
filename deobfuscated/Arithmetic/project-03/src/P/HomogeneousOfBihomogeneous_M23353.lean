import P.SpecializesToEndomorphismPolynomial_M76195
import P.ExistsLargerReducedSystem_M36359
import P.TowerConstantsBinaryOp_M16846
import P.DifferentiableThetaValue_M12865
import P.Core_M04962

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix w_arith.AbelianHeights_1 MvPolynomial

open ArithmeticAnalysis

section
variable {ι : Type} {w : ι → ℕ × ℕ} {G : MvPolynomial ι ℂ} {j l : ℕ} (h : G.IsWeightedHomogeneous w (j, l))
include h

theorem bihomogeneous_eval_scaling (s t : ℂ) (x : ι → ℂ) :
    eval (fun i => s ^ (w i).1 * t ^ (w i).2 * x i) G = s ^ j * t ^ l * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e := h (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum] at e
  simp only [mul_pow, ← pow_mul', Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show j = _ from e.1.symm, show l = _ from e.2.symm, mul_left_comm]
  rfl

theorem homogeneous_of_bihomogeneous (one : ∀ i, (w i).1 + (w i).2 = 1) : G.IsHomogeneous (j + l) := fun d hd => by
  have e := h hd
  rw [Finsupp.weight_apply, Finsupp.sum, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum] at e
  rw [show j = _ from e.1.symm, show l = _ from e.2.symm, ← Finset.sum_add_distrib, Finsupp.weight_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [← mul_add, one]

end

theorem exists_theta_level_reindexing (g M : ℕ) : ∃ N, 2 * matrix_dimension_bound_1 g ≤ N ∧ Even N ∧ N ≠ 0 ∧
    ∃ ρ : Der_100 g M → Der_100 g N, ∀ τ z c, the_102 N τ z (ρ c) = the_102 M τ z c := by
  have pos : 0 < 2 * matrix_dimension_bound_1 g := by
    unfold matrix_dimension_bound_1
    positivity
  generalize hk : 2 * matrix_dimension_bound_1 g = k at pos
  have lt (i : Fin M) : i * k < max M 1 * k := Nat.mul_lt_mul_of_pos_right (lt_max_of_lt_left i.2) pos
  have e (i : Fin M) : ((i * k : ℕ) : ℂ) / (max M 1 * k : ℕ) = (i : ℕ) / M := by
    rw [max_eq_left i.pos, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 pos.ne')]
  exact ⟨max M 1 * k, Nat.le_mul_of_pos_left _ (by omega), (hk ▸ even_two_mul _ : Even k).mul_left _, by positivity,
    fun c => (fun i => ⟨_, lt (c.1 i)⟩, fun i => ⟨_, lt (c.2 i)⟩), fun τ z c => by simp only [the_102, e]⟩

theorem polynomial_elimination_criterion_3 : polynomial_relation_condition_28 := by
  intro g M
  obtain ⟨N, hN, even, N₀, ρ, hρ⟩ := exists_theta_level_reindexing g M
  obtain ⟨S, _, X, -, -, size, -, -, -, s₀, _, exists_theta_mem_mul_with_smul_identity⟩ := exists_complex_fibre_family hN even
  obtain ⟨Y, dom, -, val⟩ := X.exists_larger_reduced_system (χ := Empty.elim) (e := 0) (n := 0) size (by simp)
  generalize exponent_bound_1 _ _ _ _ = B at Y dom val
  have ne {τ} (h : Adj_101 τ) (z) : ∃ b, the_102 (g := g) N τ z b ≠ 0 := by
    obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨d, d₀, hd⟩ := normalized_point_identity (M := N) h a
    exact (Function.ne_iff.1 (normalized_point_ne_zero h even N₀ a)).imp fun b o => by
      rw [hP, hd]
      exact mul_ne_zero (mul_ne_zero d₀ (ex_ne_zero_2 _)) o
  refine ⟨(Fintype.card ((FiniteRelationWitnesses (Fin g) N × FiniteRelationWitnesses (Fin g) N) × S) * (B ^ 2) ^ (g * (g + 1) / 2 + g) : ℕ), fun j l s hs hi => ?_⟩
  let r (u : FiniteRelationWitnesses (Fin g) N × FiniteRelationWitnesses (Fin g) N) := rename (R := ℂ) (Sum.elim (fun c => (.inl false, ρ c, u.2))
    fun c => ((.inl false, u.1, ρ c) : (Bool ⊕ (Option (Fin g) → FiniteRelationWitnesses (Fin g) N)) × _))
  have li : LinearIndependent ℂ fun (G : s) (x : (_ × S) × (Sym2 (Fin g) ⊕ Fin g → Fin (B ^ 2 * (j + l) + 1))) =>
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i => (x.2 i : ℕ)) (aeval (Y.specializes_to_endomorphism_polynomial x.1.2) (r x.1.1 G)) := by
    rw [Fintype.linearIndependent_iff] at hi ⊢
    refine fun c hc => hi c (funext fun p => ?_)
    have bi : (∑ G : s, c G • G.1).IsWeightedHomogeneous (derivation_bidegree g M) (j, l) :=
      (weightedHomogeneousSubmodule ℂ _ _).sum_mem fun G _ => Submodule.smul_mem _ _ (hs G G.2)
    obtain ⟨ξ, hξ, base, fibre, -⟩ := exists_theta_mem_mul_with_smul_identity (p.1.1, p.2) p.1.2
    obtain ⟨a, ha⟩ := ne p.1.2 0
    obtain ⟨b, hb⟩ := ne p.1.2 p.2
    have E₀ : prod_units_zpow X.denominator ξ ≠ 0 := Complex.exp_ne_zero _
    have zero := Y.hom_103 (P := r (a, b) _)
      (homogeneous_of_bihomogeneous bi (by rintro (_ | _) <;> rfl)).rename_isHomogeneous (fun t d hd => by
        simpa [map_sum] using congrFun hc (((a, b), t), fun i => ⟨d i, Nat.lt_succ_of_le ((d.le_degree i).trans hd)⟩))
      _ ⟨s₀, ξ, dom ▸ hξ, 1, one_ne_zero, rfl⟩
    rw [eval_rename, show _ ∘ _ = fun i => (prod_units_zpow X.denominator ξ * the_102 N p.1.1 p.2 b) ^
        (derivation_bidegree g M i).1 * (prod_units_zpow X.denominator ξ * the_102 N p.1.1 0 a) ^ (derivation_bidegree g M i).2 *
          theta_parameter_family M p.1.1 p.2 i from funext (by
        rintro (i | i) <;>
          simp [val, ComplexFibreFamily.complex_base_fiber_tuple_term, base, fibre, derivation_bidegree, theta_parameter_family, period_coordinate_value, theta_value_at_level, hρ] <;>
            ring), bihomogeneous_eval_scaling bi, mul_eq_zero_iff_left (mul_ne_zero (pow_ne_zero _ (mul_ne_zero E₀ hb))
      (pow_ne_zero _ (mul_ne_zero E₀ ha)))] at zero
    simpa [map_sum, aeval_eq_eval] using zero
  have := li.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Sym2.card,
    Fintype.card_coe, Fintype.card_fin, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (g + 1)]
    at this
  rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, mul_assoc, ← mul_pow]
  exact this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.one_le_pow _ _ Y.pos) _) _))

end NumberFieldEmbeddings_1
