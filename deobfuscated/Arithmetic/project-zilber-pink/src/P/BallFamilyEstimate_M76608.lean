module

public import P.UltrascaleValuationFamily_M97227
public import P.InvariantSiegelFamilyComparison_M07382
public import P.PrimePowerLiftConditionReindex_M74183

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.GlobalVolume_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ball_family_estimate {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ}
    {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind} {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω} (hG : UltrascaleValuationFamily K Alg_100 a Λ X pos ω W) (α : κ) :
    thi_100 (fun o => residue_coordinates p (extend_coordinate_family w X pos W (pos α)) o ≠ residue_coordinates p (X (pos α)) o + residue_coordinates p (W α) o) ≤ sc.τ / 4 := by
  have hc : extend_coordinate_family w X pos W (pos α) = w.galois_translate 1 (X (pos α)) (w.conjugate_integer_family 1 (W α)) := by
    unfold extend_coordinate_family
    split_ifs with h
    · rw [show h.choose = α from hG.inj h.choose_spec]
    · exact absurd ⟨α, rfl⟩ h
  have h_le_2645 : siegel_uniformization_1 (exi_114 (X (pos α)) (W α)) := by
    let f : ((∀ γ, mem_of_coordinate_extension w.D (Alg_100 γ)) × (κ → mem_of_coordinate_extension w.D ω)) →+ mem_of_coordinate_extension w.D (Alg_100 (pos α)) × mem_of_coordinate_extension w.D ω :=
      ((Pi.evalAddMonoidHom (fun γ => mem_of_coordinate_extension w.D (Alg_100 γ)) (pos α)).comp (AddMonoidHom.fst _ _)).prod
        ((Pi.evalAddMonoidHom (fun _ : κ => mem_of_coordinate_extension w.D ω) α).comp (AddMonoidHom.snd _ _))
    have hf : Function.Surjective f := by
      rintro ⟨x, y⟩
      refine ⟨(Function.update 0 (pos α) x, Function.update 0 α y), ?_⟩
      simp [f]
    exact siegel_uniformization_1.comp hG.inherited_identity (prime_condition_of_surjective f hf)
  have wed_100 := AdelicIntegration_4.conjugate_integer_matrix_product w h_le_2645 1
  simp only [Int.cast_one, one_mul, Int.natAbs_one, Nat.cast_one, mul_one] at wed_100
  have hQ : (0 : ℝ) < Alg_100 (pos α) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hb : (Fintype.card w.D : ℝ) * ω / Alg_100 (pos α) ≤ sc.τ / 4 := by
    rw [div_le_iff₀ hQ]
    have := hG.side α
    linarith only [this]
  refine le_trans ?_ (wed_100.trans hb)
  unfold thi_100
  refine measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)
  simp only [Set.mem_setOf_eq] at ho ⊢
  intro he
  apply ho
  simp only [residue_coordinates, hc, he, map_add]

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.GlobalVolume_1
