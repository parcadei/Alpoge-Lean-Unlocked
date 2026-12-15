import P.AbelianUniformizationData_M61882

namespace NumberFieldEmbeddings_1

open Eff_100 CategoryTheory

variable {K : Equ_100} {A B : Abe_100 K}

def threshold_hom_compatible (φ : TranslatedThresholdFamily B →+ TranslatedThresholdFamily A) : Prop :=
  Function.Injective φ ∧ ∃ f : B.X ⟶ A.X, ∀ Q, (φ Q).hom = Q.hom ≫ f

def witt_coordinate_lift_id_condition (P : WittCoordinateLift A (RingHom.id K)) : Prop := ∀ (B : Abe_100 K) (φ : TranslatedThresholdFamily B →+ TranslatedThresholdFamily A) (n : ℕ),
  threshold_hom_compatible φ → dim B < dim A → n ≠ 0 → WittCoordinateLift.map A (algebraMap K Alg_100) rfl (n • P) ∉ φ.range

def projective_coordinate_condition (A : Abe_100 K) : Prop := ∀ (B : Abe_100 K) (φ : TranslatedThresholdFamily B →+ TranslatedThresholdFamily A), threshold_hom_compatible φ → dim B < dim A → dim B = 0

def number_field_descent_condition_4 : Prop := ∀ (K : Equ_100) [NumberField K] (A : Abe_100 K) (P : WittCoordinateLift A (RingHom.id K)),
  (witt_coordinate_lift_id_condition P → witt_lift_compatibility P) ∧ (projective_coordinate_condition A → ¬ IsOfFinAddOrder P → witt_coordinate_lift_id_condition P)

def number_field_extension_hypothesis_2 : Prop := (∀ g ≠ 0, ∃ N, uniform_curve_bound g N) ∧ ∀ (K : Equ_100) [NumberField K] (A : Abe_100 K)
  (e : Alg_100 →+* ℂ), ∃ k, ∀ N ≠ 0, 16 ∣ N → ∃ m, Nonempty (AbelianUniformizationData A (e.comp (algebraMap K Alg_100)) (dim A) k N m)

end NumberFieldEmbeddings_1
