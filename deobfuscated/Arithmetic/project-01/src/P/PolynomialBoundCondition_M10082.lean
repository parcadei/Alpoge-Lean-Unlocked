module
public import P.WittTransformOfLinearIndependent_M60335

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open MvPolynomial w_arith.number_field_valuation_condition_1 TensorProduct valuation_level_condition

def polynomial_bound_substitution_condition : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K], Function.Injective (algebraMap R K) →
    ∀ h : R, h ≠ 0 → IsLocalization.Away h (localization_relation_of_weighted_sum_eq_zero K h) ∧ ∀ h', h' ∣ h → localization_relation_of_weighted_sum_eq_zero K h' ≤ localization_relation_of_weighted_sum_eq_zero K h

def chart_tensor_equiv_of_localization : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (c : ι),
    ∃ e : B ⊗[A] exists_chart_for_parameter_fiber A y c ≃ₐ[B] exists_chart_for_parameter_fiber B y c, ∀ t : exists_chart_for_parameter_fiber A y c, (e ((1 : B) ⊗ₜ[A] t) : K) = t

def polynomial_bound_condition_3 : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K),
    (∀ c, Algebra.Smooth A (exists_chart_for_parameter_fiber A y c) → Algebra.Smooth B (exists_chart_for_parameter_fiber B y c)) ∧
    (∀ (L : Type) [CommRing L] [Algebra A L] [Algebra B L] [IsScalarTower A B L],
      chart_ratios_regular_after_base_change A L y → chart_ratios_regular_after_base_change B L y) ∧
    ∀ (L : Type) [CommRing L] (c : ι) (x : B →+* L) (e : exists_chart_for_parameter_fiber A y c →+* L),
      (∀ a, e (algebraMap A _ a) = x (algebraMap A B a)) →
        ∃ e' : exists_chart_for_parameter_fiber B y c →+* L, ∀ b, e' (algebraMap B _ b) = x b

def polynomial_integrability_property : Prop := chart_tensor_equiv_of_localization → polynomial_bound_condition_3

def admissible_coordinates_base_change : Prop :=
  ∀ (A B K ι ν : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
    [Algebra B K] [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (g : ℕ) (y : ι → K)
    (P : GeneratingPointData A ν g y), ∃ P' : GeneratingPointData B ν g y,
      (∀ j f, P'.deriv j f = P.deriv j f) ∧ P'.index_eq = P.index_eq ∧ P'.volume = P.volume ∧
      (∀ E, P'.minor E = algebraMap A B (P.minor E)) ∧ ∀ c, P.is_admissible_coordinate c → P'.is_admissible_coordinate c

def evaluation_ideal_and_point_localization : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K),
    witt_constraint_polynomials B y = evaluation_ideal A B y ∧ (coordinate_tuple_condition_2 A y → coordinate_tuple_condition_2 B y)

def dual_frame_extension_condition : Prop :=
  ∀ (A B K ι J : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
    [Algebra B K] [IsScalarTower A B K] [Fintype J] (M : Submonoid A) [IsLocalization M B]
    (y : ι → K) (m : ℕ) (l : J → local_sq_error_cutoff_estimate A y m →ₗ[A] A),
    (∃ s : J → local_sq_error_cutoff_estimate A y m, ∀ t, t = ∑ j, l j t • s j) →
      ∃ l' : J → local_sq_error_cutoff_estimate B y m →ₗ[B] B,
        (∀ j (t : K) (ht : t ∈ local_sq_error_cutoff_estimate A y m), ∃ ht' : t ∈ local_sq_error_cutoff_estimate B y m,
          l' j ⟨t, ht'⟩ = algebraMap A B (l j ⟨t, ht⟩)) ∧
        ∃ s : J → local_sq_error_cutoff_estimate B y m, ∀ t, t = ∑ j, l' j t • s j

def rank_le_of_finrank_eq_base_change : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] [Finite ι] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (m r : ℕ),
    Function.Injective (algebraMap A K) → Function.Injective (algebraMap B K) →
    Module.finrank A (local_sq_error_cutoff_estimate A y m) = r → Module.rank B (local_sq_error_cutoff_estimate B y m) ≤ r

def scaled_coordinate_derivations_localization : Prop :=
  ∀ (A B σ : Type) [CommRing A] [CommRing B] [Algebra A B] [Fintype σ] [DecidableEq σ]
    (M : Submonoid A) [IsLocalization M B] (f : σ → A) (W : A), ScaledCoordinateDerivations ℤ f W →
      Nonempty (ScaledCoordinateDerivations ℤ (fun i => algebraMap A B (f i)) (algebraMap A B W))

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
