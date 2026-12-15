import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition
open w_arith.E (augmented_index_sum uniform_polynomial_criterion permute_configuration)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

namespace prime_ideal_condition_33

private theorem smooth_pullback_at_zero {σ τ C : Type} (f : τ → σ)
    (Z : σ × C → augmented_index_sum) (p : ℝ) :
    uniform_polynomial_criterion (permute_configuration 1 (Z ∘ Prod.map f id)) (cont_diff_at_complex_linear_apply (fun v => v ∘ Prod.map f id) Z) ((0 : ℕ) * p) := by
  have h : ∀ ω, ¬∃ x, permute_configuration 1 (Z ∘ Prod.map f id) x ω ≠ cont_diff_at_complex_linear_apply (fun v => v ∘ Prod.map f id) Z x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [permute_configuration, cont_diff_at_complex_linear_apply, PrimeLocalAnalysis.reindex_eq_self_iff_mem_stabilizer.mpr (one_mem _)]
    rfl
  simp only [uniform_polynomial_criterion, Nat.cast_zero, zero_mul]
  exact (PrimeLocalAnalysis.FiniteMeasureModels.measure_eq_zero_of_forall_not h).le

end prime_ideal_condition_33

theorem core_estimate : core_finiteness_1 := by
  intro arithmetic_bound_condition_2 scale_compatibility measure_independence_eq finite_family_eq_1 A n K hK σ _ _ _ τ _ _ _ f Z a b y e i c int_109 hf hint hab
    house_zero_2 hrep
  have hrows := (finite_family_eq_1 K).1 σ
  have hsub : K.LieRepresentationData Z (K.exists_complementary_rank_minor σ ∘ f) b y e i c := by
    have h := (measure_independence_eq K hK (Z ∘ Prod.map f id) (K.exists_complementary_rank_minor τ)).carry Z (fun v => v ∘ Prod.map f id)
      (K.exists_complementary_rank_minor σ ∘ f) 1 b y e i 0 c (fun _ => int_109 _) (prime_ideal_condition_33.smooth_pullback_at_zero f Z _)
      (hrows.comp f hf hint) hrep
    rwa [one_smul] at h
  refine ⟨hsub.1, (arithmetic_bound_condition_2 K.S).mono hsub.2 le_rfl fun P hP h_loc_4793 => ⟨hrows.frame P, fun E hE => ?_⟩⟩
  rw [((scale_compatibility K.S P (K.exists_complementary_rank_minor σ) E hP (hrows.frame P) hE.1).sub f a b hf hab house_zero_2).2]
  exact h_loc_4793.2 E hE

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
