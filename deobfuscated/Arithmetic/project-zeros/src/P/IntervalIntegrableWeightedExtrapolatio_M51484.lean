module

public import P.MinpolyEqOfMonicIrreducible_M26907

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem interval_integrable_weighted_extrapolation (η : ℝ) (ψ : ℕ → ℕ) (s n : ℕ) (hψ : ∀ j, ψ j ≤ n) (a b : ℝ) :
    IntervalIntegrable (fun u => distance_sq_extrapolation_bound η (fun j => (ψ j : ℝ)) s u * Real.exp (-u)) MeasureTheory.volume a b := by
  have hm : Measurable (distance_sq_extrapolation_bound η (fun j => (ψ j : ℝ)) s) := by
    unfold distance_sq_extrapolation_bound
    have hfl : Measurable (fun u : ℝ => ⌊(u - s * η) / η⌋₊) :=
      ((measurable_id.sub_const _).div_const _).nat_floor
    exact Measurable.ite measurableSet_Ici ((measurable_from_nat (f := fun j : ℕ => (ψ j : ℝ))).comp hfl) measurable_const
  have hc : IntervalIntegrable (distance_sq_extrapolation_bound η (fun j => (ψ j : ℝ)) s) MeasureTheory.volume a b := by
    refine (intervalIntegrable_const (c := (n : ℝ))).mono_fun hm.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun u => ?_
    simp only [distance_sq_extrapolation_bound]
    split_ifs
    · simp only [Real.norm_eq_abs, Nat.abs_cast]
      exact_mod_cast hψ _
    · simp
  exact hc.mul_continuousOn (Real.continuous_exp.comp continuous_neg).continuousOn

theorem AuxiliaryParameterBounds.exists_place_log_weight_eq {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B} {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ}
    (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1) : ∑ p ∈ R.valuation_support_1, GeneratedFunctionAlgebra.w.log_place_weight p = Real.log Q := by
  obtain ⟨place_specialization_with_period_witness, hQp⟩ : ∃ place_specialization_with_period_witness : Nat.Primes, (place_specialization_with_period_witness : ℕ) = Q := ⟨⟨Q, R.q_prime⟩, rfl⟩
  subst hQp
  have : Fact (place_specialization_with_period_witness : ℕ).Prime := ⟨place_specialization_with_period_witness.2⟩
  have hlo_168 : Num_100 L place_specialization_with_period_witness := R.not_dvd_discr
  have hfin : Finite (𝓞 L →+* prime_field_alg_closure place_specialization_with_period_witness) := by
    apply Nat.finite_of_card_ne_zero
    rw [card_residue_maps_eq_finrank (L := L) (place_specialization_with_period_witness : ℕ) R.not_dvd_discr]
    exact Module.finrank_pos.ne'
  let _ : Fintype (𝓞 L →+* prime_field_alg_closure place_specialization_with_period_witness) := Fintype.ofFinite _
  have hD : (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) ≠ 0 := by
    rw [← Module.finrank_eq_card_basis GeneratedFunctionAlgebra.w.b]
    exact_mod_cast Module.finrank_pos.ne'
  have hcard : R.valuation_support_1.card = Fintype.card GeneratedFunctionAlgebra.w.D := by
    rw [← Module.finrank_eq_card_basis GeneratedFunctionAlgebra.w.b, ← card_residue_maps_eq_finrank (L := L) (place_specialization_with_period_witness : ℕ) R.not_dvd_discr,
      Nat.card_eq_fintype_card, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun ι _ => (⟨⟨place_specialization_with_period_witness, ι⟩, hlo_168⟩ : PadicComplexValuation L)) ?_ ?_ ?_
    · intro ι _
      exact Finset.mem_filter.2 ⟨(R.mem_supp _).2 (Or.inr rfl), rfl⟩
    · intro ι _ ι' _ h
      exact eq_of_heq (Pair.mk.inj (Subtype.mk.inj h)).2
    · intro p hp
      obtain ⟨⟨P, ι⟩, g⟩ := p
      have hP : P = place_specialization_with_period_witness := Subtype.ext (Finset.mem_filter.1 hp).2
      subst hP
      exact ⟨ι, Finset.mem_univ _, rfl⟩
  have h_loc_5629 : ∀ p ∈ R.valuation_support_1, GeneratedFunctionAlgebra.w.log_place_weight p = Real.log (place_specialization_with_period_witness : ℕ) / Fintype.card GeneratedFunctionAlgebra.w.D := by
    intro p hp
    simp only [Ext.log_place_weight, (Finset.mem_filter.1 hp).2]
  rw [Finset.sum_congr rfl h_loc_5629, Finset.sum_const, hcard, nsmul_eq_mul]
  field_simp

theorem AuxiliaryParameterBounds.interval_log_integral_left {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B}
    {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ} (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1) :
    ∑ ν : Fin GeneratedFunctionAlgebra.N, interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (R.S (.inl ν)) = ∑ b, interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (GeneratedFunctionAlgebra.ControlledFiberMap b) := by
  have hI : ∀ ν τ, IntervalIntegrable
      (fun u => distance_sq_extrapolation_bound GeneratedFunctionAlgebra.η (fun j => (GeneratedFunctionAlgebra.ψ ν τ j : ℝ)) (GeneratedFunctionAlgebra.start ν) u * Real.exp (-u))
      MeasureTheory.volume 0 (Real.log GeneratedFunctionAlgebra.x) := fun ν τ =>
    interval_integrable_weighted_extrapolation GeneratedFunctionAlgebra.η (GeneratedFunctionAlgebra.ψ ν τ) (GeneratedFunctionAlgebra.start ν) (GeneratedFunctionAlgebra.num ν) (GeneratedFunctionAlgebra.psi_le_num ν τ) _ _
  have hb : ∀ b, interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (GeneratedFunctionAlgebra.ControlledFiberMap b) =
      ∑ τ, ∑ ν ∈ Finset.univ.filter (fun ν => GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν = b),
        ∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x, distance_sq_extrapolation_bound GeneratedFunctionAlgebra.η (fun j => (GeneratedFunctionAlgebra.ψ ν τ j : ℝ)) (GeneratedFunctionAlgebra.start ν) u * Real.exp (-u) := by
    intro b
    unfold interval_log_integral
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← intervalIntegral.integral_finsetSum fun ν _ => hI ν τ]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [ArithmeticEstimateData.ControlledFiberMap, galois_block_weight, Finset.sum_mul]
  calc ∑ ν : Fin GeneratedFunctionAlgebra.N, interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (R.S (.inl ν))
      = ∑ τ, ∑ ν : Fin GeneratedFunctionAlgebra.N,
          ∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x, distance_sq_extrapolation_bound GeneratedFunctionAlgebra.η (fun j => (GeneratedFunctionAlgebra.ψ ν τ j : ℝ)) (GeneratedFunctionAlgebra.start ν) u * Real.exp (-u) := by
        simp only [interval_log_integral, AuxiliaryParameterBounds.S]
        exact Finset.sum_comm
    _ = ∑ τ, ∑ b, ∑ ν ∈ Finset.univ.filter (fun ν => GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν = b),
          ∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x, distance_sq_extrapolation_bound GeneratedFunctionAlgebra.η (fun j => (GeneratedFunctionAlgebra.ψ ν τ j : ℝ)) (GeneratedFunctionAlgebra.start ν) u * Real.exp (-u) :=
        Finset.sum_congr rfl fun τ _ => (Finset.sum_fiberwise _ _ _).symm
    _ = ∑ b, interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (GeneratedFunctionAlgebra.ControlledFiberMap b) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => (hb b).symm

theorem AuxiliaryParameterBounds.generated_coordinate_estimate {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B} {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ}
    (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1) :
    ∃ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses := by
  have := GeneratedFunctionAlgebra.modulus_ne_zero
  obtain ⟨E, J, -, hE, -⟩ := finsupp_dual_coordinate_relation ((R.FinitePadicDifferentialData → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) × (Fin GeneratedFunctionAlgebra.I → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q')) ∅
  exact ⟨fun k o => (E o).1 k, fun b o => (E o).2 b, hE⟩

end ExtendedRiemannHypothesis_1
