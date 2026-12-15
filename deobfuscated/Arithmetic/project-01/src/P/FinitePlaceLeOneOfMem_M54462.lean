module
public import P.WittCoordinateRelations_M53833

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual
open scoped NNReal ENNReal

variable {F : Type} [Field F] [Algebra base_field F] {g : ℕ}

private theorem finite_place_le_one_of_mem (K : WittCoordinateRelations) {s : AbsoluteValueExtensionPoint} {v : Valuation F ℝ≥0} {t : ℝ≥0} {ω : ⋀[F]^g Ω[F⁄base_field]}
    (h : top_form_bound s v ω t) (r : Neron_1.RegularOn_1 base_field {y | v y ≤ 1} ω) : t ≤ 1 := by
  obtain ⟨wed_100, T, ψ, hT, e, rfl⟩ := h
  obtain ⟨n, a, f, ha, e'⟩ := r
  have B := ((K.dual_intermediate_valuation_restriction base_field F g T).2.2 hT.basis).1
  choose χ hχ _ using fun j => B (gram_form_eq_quadratic_of_sum base_field (a j) (f j))
  have sum : ω = gram_form_eq_quadratic_of_sum base_field (∑ j, χ j) T := by
    rw [e', gram_form_eq_quadratic_of_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => hχ j
  rw [(B ω).unique e sum]
  exact v.map_sum_le fun j _ => (((K.stable_lift_of_double_jump F s v g).2 _ _ ⟨wed_100, T, χ j, hT, hχ j, rfl⟩).2 _ _ (ha j).2 rfl).trans
    (ha j).1

public theorem finite_family_valuation_ring_property : ring_scalar_condition := by
  intro K F _ _ s g φ x
  refine ⟨fun v t => finite_place_le_one_of_mem K, fun ⟨c, 𝒮, c₀, cover, reg⟩ => ?_⟩
  have alg : IsAlgebraic ℤ c⁻¹ := (IsFractionRing.isAlgebraic_iff ℤ ℚ base_field).2 ((AlgebraicClosure.isAlgebraic ℚ).1 _)
  obtain ⟨n, n₀, hn⟩ := alg.exists_integral_multiple
  refine ⟨n.natAbs, Int.natAbs_pos.2 n₀, fun s' => ?_⟩
  have le : s'.v n.natAbs ≤ s'.v c := by
    have : s'.v (n • c⁻¹) ≤ 1 := (Valuation.integer.integers s'.v).mem_of_integral hn.tower_top
    rw [zsmul_eq_mul, map_mul, map_inv₀, mul_inv_le_iff₀ (pos_iff_ne_zero.2 ((map_ne_zero s'.v).2 c₀)), one_mul] at this
    rcases Int.natAbs_eq n with e | e <;> rw [e] at this <;> simpa using this
  refine (mul_le_mul_left (ENNReal.coe_le_coe.2 le) _).trans ?_
  rw [← (K.dual_valued_subspace_axioms F F s' g φ x).1 c c₀]
  refine iSup₂_le fun v t => iSup_le fun h => ENNReal.coe_le_one_iff.2 (finite_place_le_one_of_mem K h ?_)
  obtain ⟨S, hS, sub⟩ := cover v.valuationSubring
  obtain ⟨n, a, f, ha, e⟩ := reg S hS
  exact ⟨n, a, f, fun j => ⟨sub _ (ha j).1, fun i => sub _ ((ha j).2 i)⟩, e⟩

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
