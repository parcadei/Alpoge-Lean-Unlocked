module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.CardEmbeddingsKerEqInertiaDegree_M46758

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxiliaryParameterBounds.sum_log_place_bound {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B}
    {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ} (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1) (g : ℕ → (L ≃ₐ[ℚ] L) → ℝ) :
    ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * g (p.1.1.P : ℕ) (R.L' p).DifferentialGeneratingSystem =
      ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P * ∑ c, galois_prime_weight L c P * g P c := by
  classical
  open ExtendedRiemannHypothesis_1.GaloisReduction_1 in
  have hA : ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * g (p.1.1.P : ℕ) (R.L' p).DifferentialGeneratingSystem =
      ∑ q ∈ R.supp with K₀ < (q.1.P : ℕ), GeneratedFunctionAlgebra.w.log_place_weight q * g (q.1.P : ℕ) (valuation_automorphism q) := by
    rw [AuxiliaryParameterBounds.lie_102, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_attach R.supp (fun q => if K₀ < (q.1.P : ℕ) then
        GeneratedFunctionAlgebra.w.log_place_weight q * g (q.1.P : ℕ) (valuation_automorphism q) else 0)]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [eq_frobenius_of_residue_action p.1 (R.L' p).DifferentialGeneratingSystem (R.L' p).frob]
    · rfl
  have hmaps : ∀ q ∈ R.supp.filter (fun q => K₀ < (q.1.P : ℕ)),
      (q.1.P : ℕ) ∈ (Finset.Iic (R.q₀ ^ 2)).filter (fun P => P.Prime ∧ K₀ < P) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rcases (R.mem_supp q).1 hq.1 with h | h
    · exact Finset.mem_filter.2 ⟨Finset.mem_Iic.2 h.2, q.1.P.2, hq.2⟩
    · exact absurd hq.2 (by rw [h]; exact not_lt.2 R.q_le_initial_bound)
  rw [hA, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun P hP => ?_
  obtain ⟨hle_118, hPprime, hKP⟩ : P ≤ R.q₀ ^ 2 ∧ P.Prime ∧ K₀ < P := by
    rw [Finset.mem_filter, Finset.mem_Iic] at hP; exact ⟨hP.1, hP.2⟩
  have : Fact P.Prime := ⟨hPprime⟩
  have hlo_168 : ¬ (P : ℤ) ∣ NumberField.discr L := by
    intro hdvd
    have eva_108 : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
    have h1 : (P : ℤ) ≤ |NumberField.discr L| :=
      Int.le_of_dvd (abs_pos.2 eva_108) ((dvd_abs _ _).2 hdvd)
    have h2 := R.nat_abs_discr_le_of_generator
    omega
  have : Finite (𝓞 L →+* AlgebraicClosure (ZMod P)) := Nat.finite_of_card_ne_zero (by
    rw [card_residue_maps_eq_finrank (L := L) P hlo_168]; exact Module.finrank_pos.ne')
  have : Fintype (𝓞 L →+* AlgebraicClosure (ZMod P)) := Fintype.ofFinite _
  have hB : ∑ q ∈ (R.supp.filter fun q => K₀ < (q.1.P : ℕ)) with (q.1.P : ℕ) = P,
      GeneratedFunctionAlgebra.w.log_place_weight q * g (q.1.P : ℕ) (valuation_automorphism q) =
      ∑ ι : 𝓞 L →+* AlgebraicClosure (ZMod P),
        Real.log P / Fintype.card GeneratedFunctionAlgebra.w.D * g P (frobenius_at_residue hlo_168 ι) := by
    symm
    refine Finset.sum_bij (fun ι _ => (⟨⟨⟨P, hPprime⟩, ι⟩, hlo_168⟩ : PadicComplexValuation L)) ?_ ?_ ?_ ?_
    · intro ι _
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(R.mem_supp _).2 (Or.inl ⟨hKP, hle_118⟩), hKP⟩, rfl⟩
    · intro a _ b _ h
      injection h with h1
      injection h1
    · intro q hq
      obtain ⟨⟨P', ι'⟩, hg'⟩ := q
      have hP' : P' = ⟨P, hPprime⟩ := Subtype.ext (Finset.mem_filter.1 hq).2
      subst hP'
      exact ⟨ι', Finset.mem_univ _, rfl⟩
    · intro ι _
      rfl
  rw [hB, ← Finset.mul_sum, sum_frobenius_eq_weighted_sum hlo_168 (g P), Module.finrank_eq_card_basis GeneratedFunctionAlgebra.w.b]
  have has_matrix_derivative_at_ratio : (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) ≠ 0 := by
    have : 0 < Fintype.card GeneratedFunctionAlgebra.w.D := by
      rw [← Module.finrank_eq_card_basis GeneratedFunctionAlgebra.w.b]; exact Module.finrank_pos
    exact_mod_cast this.ne'
  field_simp

end ExtendedRiemannHypothesis_1
