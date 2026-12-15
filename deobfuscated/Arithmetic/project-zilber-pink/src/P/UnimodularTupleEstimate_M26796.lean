module
public import P.ExistsMaximalIdealOfValuation_M25131

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field.AdelicMeasure_6.GaloisMeasure_2.GaloisIntegration.GaloisMeasure_6
open Ari_102

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem unimodular_tuple_estimate {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) (hS : h.W.GeneratedSublattice S) :
    (∀ q : PadicComplexValuation L, (h.eval_sum_elim_eq_algebra_map_mul q).local_component_lifting t S ≠ ∞) ∧ ∀ s : Finset (PadicComplexValuation L),
      ∑ q ∈ s, ((h.eval_sum_elim_eq_algebra_map_mul q).local_component_lifting t S).toReal * h.log_place_weight q ≤ h.A.local_component_lifting (derivation_frame_base_change h.ω t) (h.e κ S) / Fintype.card h.D := by
  classical
  have hW : h.A.GeneratedSublattice (h.e κ S) := h.generated_sublattice_restrict_scalars S hS
  have h_loc_16865 : h.A.matrix_subspace_measure (derivation_frame_base_change h.ω t) (h.e κ S) ≠ ∞ := h.deg.summable _ _ hW
  have h_finite_8 : ∀ P : Nat.Primes, h.A.local_matrix_error P (derivation_frame_base_change h.ω t) (h.e κ S) ≠ ∞ := fun P =>
    DenseRationalPlaceSystem.prime_bound_sum_ne_top P h_loc_16865
  have eva_108 : ∀ q : PadicComplexValuation L, (h.eval_sum_elim_eq_algebra_map_mul q).local_component_lifting t S ≠ ∞ := by
    intro q
    have hs := h.lift_eq_sum_outer_products q.1.P {q} (by simp) t S
    rw [Finset.sum_singleton] at hs
    exact ne_top_of_le_ne_top (h_finite_8 _) hs
  refine ⟨eva_108, fun s => ?_⟩
  set T := s.image fun p : PadicComplexValuation L => p.1.P with hT
  have hP : ∀ P : Nat.Primes, ∑ q ∈ s with q.1.P = P, ((h.eval_sum_elim_eq_algebra_map_mul q).local_component_lifting t S).toReal ≤
      h.A.prime_subspace_weight P (derivation_frame_base_change h.ω t) (h.e κ S) := by
    intro P
    have hs := h.lift_eq_sum_outer_products P (s.filter fun q => q.1.P = P) (fun q hq => (Finset.mem_filter.1 hq).2) t S
    rw [DenseRationalPlaceSystem.matrix_weight_eq_to_real, ← ENNReal.toReal_sum (fun q _ => eva_108 q)]
    exact ENNReal.toReal_mono (h_finite_8 P) hs
  have exh_100 : ∀ P : Nat.Primes, 0 ≤ Real.log (P : ℕ) := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hlo_133 : ∑ q ∈ s, ((h.eval_sum_elim_eq_algebra_map_mul q).local_component_lifting t S).toReal * h.log_place_weight q =
      (∑ P ∈ T, Real.log (P : ℕ) * ∑ q ∈ s with q.1.P = P, ((h.eval_sum_elim_eq_algebra_map_mul q).local_component_lifting t S).toReal) /
        (Fintype.card h.D : ℝ) := by
    rw [Finset.sum_div]
    conv_lhs => rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : PadicComplexValuation L => p.1.P) (t := T)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q hq => ?_
    have h_loc_17231 := (Finset.mem_filter.1 hq).2
    simp only [Ext.log_place_weight, h_loc_17231]
    ring
  rw [hlo_133]
  gcongr
  calc ∑ P ∈ T, Real.log (P : ℕ) * ∑ q ∈ s with q.1.P = P, ((h.eval_sum_elim_eq_algebra_map_mul q).local_component_lifting t S).toReal
      ≤ ∑ P ∈ T, Real.log (P : ℕ) * h.A.prime_subspace_weight P (derivation_frame_base_change h.ω t) (h.e κ S) :=
        Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (hP P) (exh_100 P)
    _ ≤ ∑' P : Nat.Primes, Real.log (P : ℕ) * h.A.prime_subspace_weight P (derivation_frame_base_change h.ω t) (h.e κ S) :=
        Summable.sum_le_tsum T (fun P _ => mul_nonneg (exh_100 P)
          (by rw [DenseRationalPlaceSystem.matrix_weight_eq_to_real]; exact ENNReal.toReal_nonneg)) (DenseRationalPlaceSystem.summable_log_prime_matrix_measure h_loc_16865)
    _ = h.A.local_component_lifting (derivation_frame_base_change h.ω t) (h.e κ S) := rfl

end com_125.Field.AdelicMeasure_6.GaloisMeasure_2.GaloisIntegration.GaloisMeasure_6
