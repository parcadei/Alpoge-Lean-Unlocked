module
public import P.NonarchimedeanPlaceBound_M37235
public import P.AlgebraicIndependentIffRat_M57073
public import P.SpecializationComparison_M44924

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_bound_8
open MvPolynomial w_arith.V.EffectiveForm_1

namespace FractionalIdealHeight

theorem is_algebraic_adjoin_of_alg_of_size {E K τ : Type} [Field E] [CharZero E] [Field K] [Algebra E K] {y : τ → K}
    (hy : AlgebraicIndependent E y) {g : ℕ} {x : K} (hx : Alg_102 g y x) :
    IsAlgebraic (IntermediateField.adjoin E (Set.range y)) x := by
  obtain ⟨H, h_ne_zero_173, -, hH⟩ := hx
  have h : IsAlgebraic (Algebra.adjoin E (Set.range y)) x := by
    refine not_not.mp fun h => h_ne_zero_173 ?_
    have hind := (hy.option_iff_transcendental x).mpr h
    refine MvPolynomial.map_injective (algebraMap ℤ E) (RingHom.injective_int _) (hind ?_)
    rw [aeval_map_algebraMap, map_zero, map_zero]
    exact hH
  exact h.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin E _)

theorem point_derivation_coordinate_nsmul (S : SmoothHomogeneousPresentation) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (D : Derivation S.E Ω Ω) (P : S.G.FieldValuedPoint Ω) (n : ℕ) : S.point_derivation_coordinate D (n • P) = n • S.point_derivation_coordinate D P := by
  funext a
  simp only [SmoothHomogeneousPresentation.point_derivation_coordinate, map_nsmul, Pi.smul_apply]

theorem derivation_constraint_of_etale (S : SmoothHomogeneousPresentation) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {P : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (ho : S.ω.projective_chart_condition_1 o ξ) (hP : P.BaseChangeCompatibility ξ)
    (hb : IsTranscendenceBasis S.E fun t : T => ξ t) {R : ℕ} (hR : R ≠ 0) {o' : Fin (S.r + 1)}
    {coordinate_values : Fin (S.r + 1) → Ω} (ho' : S.ω.projective_chart_condition_1 o' coordinate_values) (hP' : (R • P).BaseChangeCompatibility coordinate_values) (D : Derivation S.E Ω Ω)
    (hD : ∀ l, D (coordinate_values l) = 0) : D = 0 := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have wed_100 : ∀ a, S.point_derivation_coordinate D (R • P) a = 0 := fun a => by
    rw [SmoothHomogeneousPresentation.point_derivation_coordinate, S.G.sum_assignment_terms S.homogeneous a _ hP' ho']
    simp [HomogeneousCoefficientSystem.value_1, hD]
  have hv' : ∀ a, S.ω.value_1 a o ξ (D.restrictScalars S.k) = 0 := fun a => by
    have h := wed_100 a
    rw [point_derivation_coordinate_nsmul, Pi.smul_apply, nsmul_eq_mul, SmoothHomogeneousPresentation.point_derivation_coordinate, S.G.sum_assignment_terms S.homogeneous a _ hP ho] at h
    exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hR)
  have hξ := S.spanning Ω o ξ ho (D.restrictScalars S.k) hv'
  ext f
  rw [Derivation.zero_apply]
  exact IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin D (S := Set.range fun t : T => ξ t)
    (by rintro _ ⟨t, rfl⟩; exact hξ t) (hb.isAlgebraic_field.isAlgebraic f)

end FractionalIdealHeight

open FractionalIdealHeight in
theorem smooth_presentation_growth_bound {G : ℕ → ℕ} (hT : GrowthDualityHypotheses G) (submodule_integrality : has_bounded_valuations G) (hG : Num_100 G) (S : SmoothHomogeneousPresentation)
    {g : ℕ} {θ : S.k} (hS : S.homogeneous_chart_data g θ) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.field_point_coordinate_condition_1 g P o ξ T) (hb : IsTranscendenceBasis S.E fun t : T => ξ t)
    {R : ℕ} (hR : R ≠ 0) (h_le_663 : R ≤ g) :
    ∃ (o' : Fin (S.r + 1)) (coordinate_values : Fin (S.r + 1) → Ω) (T' : Finset (Fin (S.r + 1))),
      S.field_point_coordinate_condition_1 (G (G g)) (R • P) o' coordinate_values T' ∧ IsTranscendenceBasis S.E (fun t : T' => coordinate_values t) ∧
        ∀ l, Alg_102 (G g) (fun t : T => ξ t) (coordinate_values l) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hr : S.r + 1 ≤ g := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1
  have hcard : Fintype.card T ≤ g := by
    have h := Finset.card_le_univ T
    rw [Fintype.card_fin] at h
    rw [Fintype.card_coe]
    omega
  have h_le_422 : g ≤ G g := ((Nat.le_self_pow (by omega : g + 2 ≠ 0) (g + 2)).trans' (by omega)).trans (hG.2 g)
  obtain ⟨o', coordinate_values, ho', hP', hs⟩ := submodule_integrality S g θ hS Ω T (fun t : T => ξ t) 0 (fun _ => P) (fun _ => ξ)
    (fun _ => (R : ℤ)) (by simpa using hcard) hP.2.2.1 fun _ => ⟨hP.2.1, by simpa using h_le_663, hP.2.2.2⟩
  have hP'' : (R • P).BaseChangeCompatibility coordinate_values := by simpa using hP'
  obtain ⟨T', h_arg_6522, h_arg_7260⟩ := S.exists_finite_algebraic_coordinates hT.1.2.2.1 hG
    ((S.algebraic_independent_iff_rat _).1 hP.2.2.1) (hcard.trans h_le_422) coordinate_values (hr.trans h_le_422) hs
  have hind : AlgebraicIndependent S.E (fun t : T' => coordinate_values t) := (S.algebraic_independent_iff_rat _).2 h_arg_6522
  refine ⟨o', coordinate_values, T', ⟨ho', hP'', hind, h_arg_7260⟩, ?_, hs⟩
  rw [hind.isTranscendenceBasis_iff_isAlgebraic]
  refine ⟨fun c => ?_⟩
  by_contra hc
  obtain ⟨D, hD⟩ := IntegralExtensions_2.exists_derivation_of_algebraic_independent (K := Ω) ((hind.option_iff_transcendental c).2 hc)
    fun j => j.elim (1 : Ω) fun _ => 0
  have h_loc_5765 : ∀ l, D (coordinate_values l) = 0 := fun l =>
    IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin D (S := Set.range fun t : T' => coordinate_values t)
      (by rintro _ ⟨t, rfl⟩; simpa using hD (some t)) (is_algebraic_adjoin_of_alg_of_size hind (h_arg_7260 l))
  have h1 := hD none
  rw [derivation_constraint_of_etale S hP.1 hP.2.1 hb hR ho' hP'' D h_loc_5765] at h1
  simp at h1

end Corollaries_1.LogCotangent_1.number_field_valuation_bound_8
