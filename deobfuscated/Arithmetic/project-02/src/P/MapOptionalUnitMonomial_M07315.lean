import P.Eval2PderivSumSmulMap_M87860
import P.EvalSmulOfHomogeneousTernary_M79863

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

open Finset Matrix

variable {R S : Type} [CommRing R] [CommRing S] {g M : ℕ} (l u : (Fin g → ℤ) × (Fin g → ℤ))

theorem map_optional_unit_monomial (φ : R →+* S) (ζ : R) (y : paired_residue_indices (Fin g) M → R) :
    φ (eval2_pderiv_sum_smul_map ζ y l u) = eval2_pderiv_sum_smul_map (φ ζ) (φ ∘ y) l u := by
  simp only [eval2_pderiv_sum_smul_map, map_sum, map_mul, map_pow, Function.comp_apply]

theorem coordinate_factor_smul (ζ c : R) (y : paired_residue_indices (Fin g) M → R) :
    eval2_pderiv_sum_smul_map ζ (c • y) l u = c * eval2_pderiv_sum_smul_map ζ y l u := by
  simp only [eval2_pderiv_sum_smul_map, mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]

theorem theta_coordinate_factor (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : is_period_matrix Ω) :
    eval2_pderiv_sum_smul_map (complex_phase (1 / M ^ 2)) (theta_coefficient M Ω) l u = stable_of_integral_pairing 1 (torsion_card_le_degree_pow M u) (theta_value_1 Ω)
      (torsion_card_le_degree_pow M l) := by
  have := NeZero.mk hM
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℤ) ≠ 0 := NeZero.ne _
  obtain ⟨r, hr⟩ := exists_laurent_congruence (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show integer_series_to_laurent (0 : paired_residue_indices (Fin g) M) = 0 from rfl, zero_add, zero_add] at hq
  have e : torsion_card_le_degree_pow M l + torsion_card_le_degree_pow M u = residue_period_coordinates r + period_lattice_vector q := by
    rw [torsion_card_le_degree_pow, torsion_card_le_degree_pow, ← smul_add, ← period_lattice_vector_add, hq, period_lattice_vector_add,
      period_lattice_vector_zsmul, smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← residue_vector_eq_inv_smul_period]
  have one {a b : Fin M} {x : ℤ} (d : (M : ℤ) ∣ (a : ℕ) + M * x - (b : ℕ)) : b = a := by
    have := (Int.modEq_iff_dvd.2 d).trans (Int.modEq_add_fac_self (a := (a : ℕ)) (t := x))
    exact Fin.ext ((Int.natCast_modEq_iff.1 this).eq_of_lt_of_lt b.2 a.2)
  have quotient (a : Fin M) (x : ℤ) : ((a : ℕ) + M * x) / M = x := by
    rw [Int.add_mul_ediv_left _ _ M₂, Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _)
      (Int.ofNat_lt.2 a.2), zero_add]
  have f : (univ.filter fun r' : paired_residue_indices (Fin g) M => SubmodulePreorder M (l + u) (integer_series_to_laurent r')) =
    {r} := by
    refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, fun i => ?_⟩, fun r' b => ?_⟩
    · simp [hq]
    · have c := (mem_filter.1 b).2
      rw [hq] at c
      exact Prod.ext (funext fun i => one (c i).1) (funext fun i => one (c i).2)
  have q₁ : (fun i => (l + u).1 i / M) = q.1 := hq ▸ funext fun i => quotient (r.1 i) (q.1 i)
  have q₂ : (fun i => (l + u).2 i / M) = q.2 := hq ▸ funext fun i => quotient (r.2 i) (q.2 i)
  have power (n : ℤ) : complex_phase (1 / M ^ 2) ^ (n % (2 * M ^ 2)).toNat = complex_phase (n * (1 / M ^ 2)) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), ← phase_int_mul,
      Int.emod_def]
    refine complex_phase_eq_of_even_shift_1 (-(n / (2 * M ^ 2))) ?_
    generalize n / (2 * M ^ 2) = k
    push_cast
    field_simp
    ring
  rw [eval2_pderiv_sum_smul_map, f, sum_singleton]
  simp only [q₁, q₂, power]
  rw [stable_of_integral_pairing, e, theta_period_translation_2 h, ← complex_phase_eq_neg_one_pow, ← complex_phase_add,
    ← mul_assoc, ← complex_phase_add, theta_coefficient]
  congr 2
  rw [residue_vector_eq_inv_smul_period r, torsion_card_le_degree_pow, torsion_card_le_degree_pow, real_pairing_smul_left_1,
    real_pairing_smul_right_2, real_pairing_smul_right_2, real_pairing_period_vectors,
    real_pairing_period_vectors,
    dotProduct_comm q.1 (integer_series_to_laurent r).2, dotProduct_comm q.2 (integer_series_to_laurent r).1]
  push_cast
  field_simp
  ring

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
