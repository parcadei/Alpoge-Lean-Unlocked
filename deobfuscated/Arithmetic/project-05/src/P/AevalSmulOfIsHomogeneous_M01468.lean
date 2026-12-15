module
public import P.ExistsChartForParameterFiber_M04861
public import P.RelationsOfTrdeg_M33687

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}

namespace intermediate_field_condition_108

theorem aeval_smul_of_is_homogeneous {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

theorem aeval_alg_hom_apply {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

end intermediate_field_condition_108

namespace HomogeneousCoefficientSystem
variable {E K L L' R : Type} [Field E] [Field K] [Field L] [Field L'] [Algebra k E] [Algebra k K] [Algebra k L] [Algebra k L']
  [Algebra E K] [Algebra E L] [Algebra E L']

theorem FieldValuedPoint.Specialises_1.trans {P : ω.FieldValuedPoint K} {p : ω.FieldValuedPoint L} {p' : ω.FieldValuedPoint L'} (h : P.Specialises_1 E p)
    (h' : p.Specialises_1 E p') : P.Specialises_1 E p' :=
  fun q e hq h0 => h' q e hq (h q e hq h0)

theorem FieldValuedPoint.point_specialization_of_base_change [CommRing R] [Algebra E R] (i : R →ₐ[E] K) (hi : Function.Injective i)
    (φ : R →ₐ[E] L) {P : ω.FieldValuedPoint K} {p : ω.FieldValuedPoint L} (z : Fin (r + 1) → R) (hP : P.BaseChangeCompatibility fun l => i (z l))
    (hp : p.BaseChangeCompatibility fun l => φ (z l)) : P.Specialises_1 E p := by
  intro q e hq h0
  obtain ⟨u, hu, hrep⟩ := hP.exists_nonzero_smul_of_common_image (FieldValuedPoint.base_change_compatible_rep P)
  rw [hrep, intermediate_field_condition_108.aeval_smul_of_is_homogeneous hq, intermediate_field_condition_108.aeval_alg_hom_apply] at h0
  have h1 : aeval z q = 0 := hi (by rw [map_zero]; exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hu))
  obtain ⟨v, -, h_loc_13598⟩ := hp.exists_nonzero_smul_of_common_image (FieldValuedPoint.base_change_compatible_rep p)
  rw [h_loc_13598, intermediate_field_condition_108.aeval_smul_of_is_homogeneous hq, intermediate_field_condition_108.aeval_alg_hom_apply, h1, map_zero,
    mul_zero]

theorem FieldValuedPoint.Specialises_1.exists_siegel_combination_matrix (hρ : Homogeneous_1 ρ) {P : ω.FieldValuedPoint K} {p : ω.FieldValuedPoint L}
    (h : P.Specialises_1 E p) : ∃ (b : Fin (r + 1)) (ξ : Fin (r + 1) → K) (x : Fin (r + 1) → L), P.BaseChangeCompatibility ξ ∧ p.BaseChangeCompatibility x ∧
      ω.projective_chart_condition_1 b ξ ∧ ω.projective_chart_condition_1 b x ∧ ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 := by
  obtain ⟨b, x, hx, hpx⟩ := FieldValuedPoint.exists_compatible_coordinates hρ p
  have h_ne_zero_246 : P.1.rep b ≠ 0 := h.local_factor_congruence (FieldValuedPoint.base_change_compatible_rep P) hpx (by rw [hx.2.1]; exact one_ne_zero)
  have h_loc_17812 : P.BaseChangeCompatibility ((P.1.rep b)⁻¹ • P.1.rep) := (FieldValuedPoint.base_change_compatible_rep P).smul (inv_ne_zero h_ne_zero_246)
  have h_mem_1352 : ((P.1.rep b)⁻¹ • P.1.rep) b = 1 := by simp [h_ne_zero_246]
  refine ⟨b, _, x, h_loc_17812, hpx, ⟨hx.1, h_mem_1352, h_loc_17812.polynomial_window_estimate hρ⟩, hx, ?_⟩
  exact (FieldValuedPoint.specialises_iff_vanishing h_loc_17812 hpx h_mem_1352 hx.2.1).1 h

theorem FieldValuedPoint.Specialises_1.normalized_coordinate_transcendence_bound {P : ω.FieldValuedPoint K} {p : ω.FieldValuedPoint L} {ξ : Fin (r + 1) → K}
    {x : Fin (r + 1) → L} {b : Fin (r + 1)} (h : P.Specialises_1 E p) (hP : P.BaseChangeCompatibility ξ) (hp : p.BaseChangeCompatibility x) (hξ : ξ b = 1)
    (hx : x b = 1) (ht : Algebra.trdeg E (IntermediateField.adjoin E (Set.range ξ)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range x))) : p.Specialises_1 E P := by
  rw [FieldValuedPoint.specialises_iff_vanishing hp hP hx hξ]
  exact fun q hq => intermediate_field_condition_108.relations_of_trdeg ξ x ((FieldValuedPoint.specialises_iff_vanishing hP hp hξ hx).1 h) ht q hq

end HomogeneousCoefficientSystem
end Corollaries_1.LogCotangent_1
