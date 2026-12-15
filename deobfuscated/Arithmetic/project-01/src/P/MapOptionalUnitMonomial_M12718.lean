import P.Eval2PderivSumSmulMap_M17821
import P.ExIntMul_M55249

namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

open Finset Matrix ComplexArithmetic.K

variable {R S : Type} [CommRing R] [CommRing S] {g M : ℕ} (l u : (Fin g → ℤ) × (Fin g → ℤ))

theorem map_optional_unit_monomial (φ : R →+* S) (ζ : R) (y : FiniteRelationWitnesses (Fin g) M → R) : φ (eval2_pderiv_sum_smul_map ζ y l u) = eval2_pderiv_sum_smul_map (φ ζ) (φ ∘ y) l u := by
  simp only [eval2_pderiv_sum_smul_map, map_sum, map_mul, map_pow, Function.comp_apply]

theorem coordinate_factor_smul (ζ c : R) (y : FiniteRelationWitnesses (Fin g) M → R) : eval2_pderiv_sum_smul_map ζ (c • y) l u = c * eval2_pderiv_sum_smul_map ζ y l u := by
  simp only [eval2_pderiv_sum_smul_map, mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]

theorem theta_coordinate_factor (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) :
    eval2_pderiv_sum_smul_map (ex (1 / M ^ 2)) (theta_coefficient M Ω) l u = trdeg_of_independent_coordinate_polynomials 1 (torsion_card_le_degree_pow M u) (EvenAutomorphicFunctionConditions Ω) (torsion_card_le_degree_pow M l) := by
  have := NeZero.mk hM
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℤ) ≠ 0 := NeZero.ne _
  obtain ⟨r, hr⟩ := AdjointGeneratingTriple.dist_le_of_rare_residue_error (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show AdjointGeneratingTriple.up (0 : FiniteRelationWitnesses (Fin g) M) = 0 from rfl, zero_add, zero_add] at hq
  have e : torsion_card_le_degree_pow M l + torsion_card_le_degree_pow M u = field_range_le_of_ratios_generate r + exists_kernel_vector_or_bounded_multiplier q := by
    rw [torsion_card_le_degree_pow, torsion_card_le_degree_pow, ← smul_add, ← AdjointGeneratingTriple.weierstrass_p_add, hq, AdjointGeneratingTriple.weierstrass_p_add, AdjointGeneratingTriple.period_pair_smul_1, smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← AdjointGeneratingTriple.integral_generator_mod_prime]
  have one {a b : Fin M} {x : ℤ} (d : (M : ℤ) ∣ (a : ℕ) + M * x - (b : ℕ)) : b = a := by
    have := (Int.modEq_iff_dvd.2 d).trans (Int.modEq_add_fac_self (a := (a : ℕ)) (t := x))
    exact Fin.ext ((Int.natCast_modEq_iff.1 this).eq_of_lt_of_lt b.2 a.2)
  have quotient (a : Fin M) (x : ℤ) : ((a : ℕ) + M * x) / M = x := by
    rw [Int.add_mul_ediv_left _ _ M₂, Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 a.2), zero_add]
  have f : (univ.filter fun r' : FiniteRelationWitnesses (Fin g) M => SubmodulePreorder M (l + u) (AdjointGeneratingTriple.up r')) = {r} := by
    refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, fun i => ?_⟩, fun r' b => ?_⟩
    · simp [hq]
    · have c := (mem_filter.1 b).2
      rw [hq] at c
      exact Prod.ext (funext fun i => one (c i).1) (funext fun i => one (c i).2)
  have q₁ : (fun i => (l + u).1 i / M) = q.1 := hq ▸ funext fun i => quotient (r.1 i) (q.1 i)
  have q₂ : (fun i => (l + u).2 i / M) = q.2 := hq ▸ funext fun i => quotient (r.2 i) (q.2 i)
  have power (n : ℤ) : ex (1 / M ^ 2) ^ (n % (2 * M ^ 2)).toNat = ex (n * (1 / M ^ 2)) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), ← ex_int_mul, Int.emod_def]
    refine AdjointGeneratingTriple.ex_eq_of_sub_even (-(n / (2 * M ^ 2))) ?_
    generalize n / (2 * M ^ 2) = k
    push_cast
    field_simp
    ring
  rw [eval2_pderiv_sum_smul_map, f, sum_singleton]
  simp only [q₁, q₂, power]
  rw [trdeg_of_independent_coordinate_polynomials, e, automorphic_norm_formula h, ← AdjointGeneratingTriple.quadratic_exp_invariant_int_shift, ← AdjointGeneratingTriple.determinant_product_equations_add, ← mul_assoc, ← AdjointGeneratingTriple.determinant_product_equations_add, theta_coefficient]
  congr 2
  rw [AdjointGeneratingTriple.integral_generator_mod_prime r, torsion_card_le_degree_pow, torsion_card_le_degree_pow, AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_smul_right_2, AdjointGeneratingTriple.sym_smul_right_2, AdjointGeneratingTriple.sym_lattice_embedding, AdjointGeneratingTriple.sym_lattice_embedding,
    dotProduct_comm q.1 (AdjointGeneratingTriple.up r).2, dotProduct_comm q.2 (AdjointGeneratingTriple.up r).1]
  push_cast
  field_simp
  ring

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
