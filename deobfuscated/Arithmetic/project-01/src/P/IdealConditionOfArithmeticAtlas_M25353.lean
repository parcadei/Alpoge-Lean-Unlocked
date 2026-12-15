import P.IntegralValuationPresentation_M93984
import P.ExistsBoundedAnnihilatorOfAeval_M52858
import P.WeightedIrreducibilityBounds_M48444
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module SmoothHypersurfaces_1 ProjectiveVarieties_1.E.valuation_absolute_value_bound_2
namespace ProjectiveVarieties_1.B
open PolynomialEvaluation_6 in
theorem ideal_condition_of_arithmetic_atlas : ArithmeticAtlasHypotheses → arithmetic_divisor_condition_1 := by
  refine fun _ N d r => ⟨Fintype.card (MonomialPhaseOperator N d) * r + 1, fun K _ _ hr I => ?_⟩
  obtain ⟨m, l, b, evr_100, blm_100⟩ := exists_finite_bihomogeneous_relations (I.toAddSubgroup.comap (exi_101 (Subtype.val : MonomialPhaseOperator N d → _) (algebraMap (𝓞 K) K)))
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := smooth_exterior_expression (c := Fintype.card (MonomialPhaseOperator N d) * r + 1) b (by rw [Fintype.card_fin, ← hr]; exact l.trans le_self_add)
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  refine ⟨1, fun i => exi_101 Subtype.val (algebraMap (𝓞 K) K) (y i), one_pos, (Nat.cast_le.2 le_add_self).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ D1)),
    fun O _ => ?_⟩
  obtain ⟨ψ, h, k⟩ := exists_column_choice_for_det_product O
  have e : ∀ v : MonomialPhaseOperator N d → 𝓞 K, map O.subtype (exi_101 Subtype.val ψ v) = exi_101 Subtype.val (algebraMap (𝓞 K) K) v := fun v =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun β _ => (map_monomial _ _ _).trans (congrArg _ (h _)))
  refine ⟨fun i => exi_101 Subtype.val ψ (y i), funext fun i => e _, fun f => ⟨fun q => ?_, fun q => ?_⟩⟩
  · induction q using Submodule.span_induction with
    | mem f q =>
      obtain ⟨i, rfl⟩ := q
      refine ⟨?_, exists_ring_realization_of_stabilizer fun β => ψ (y i β)⟩
      rw [e]
      obtain z | ⟨j, z⟩ := y2 i
      · rw [z, map_zero]
        exact I.zero_mem
      · exact z ▸ evr_100 j
    | zero => exact ⟨map_zero (map O.subtype : is_polynomial_map N O →+* _) ▸ I.zero_mem, isHomogeneous_zero _ _ _⟩
    | add f g _ _ p q => exact ⟨map_add (map O.subtype) f g ▸ I.add_mem p.1 q.1, p.2.add q.2⟩
    | smul a f _ p =>
      rw [smul_eq_C_mul, map_mul]
      exact ⟨I.mul_mem_left _ p.1, p.2.C_mul a⟩
  choose s x u p using fun β : MonomialPhaseOperator N d => k (f.coeff β.1)
  choose t ht using fun β : MonomialPhaseOperator N d => Finset.dvd_prod_of_mem s (Finset.mem_univ β)
  have g : ψ (∏ β, s β) • f = exi_101 Subtype.val ψ fun β => t β * x β := by
    rw [sum_mul_pow_eq_pow_mul_sum q.2, Finset.smul_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [smul_monomial, ht β, map_mul, map_mul, ← p, smul_eq_mul, mul_comm (ψ (s β)), mul_assoc]
  obtain ⟨a, ha⟩ := blm_100 (fun β => t β * x β) (by
    rw [AddSubgroup.mem_comap, ← e, ← g, smul_eq_C_mul, map_mul]
    exact I.mul_mem_left _ q.1)
  refine (Submodule.smul_mem_iff_of_isUnit _ (r := ψ (∏ β, s β)) (by rw [map_prod]; exact IsUnit.prod_univ_iff.2 u)).1 ?_
  rw [g, ha, map_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨j, z⟩ := mixed_anticommutator_eq_scaled_delta i
  rw [map_zsmul, ← z]
  exact zsmul_mem (Submodule.subset_span (Set.mem_range_self j)) _
end ProjectiveVarieties_1.B
