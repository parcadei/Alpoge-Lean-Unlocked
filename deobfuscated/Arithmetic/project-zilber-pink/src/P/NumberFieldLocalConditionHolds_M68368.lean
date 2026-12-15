import Mathlib
import P.WittCoordinateLift_M28223
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.IntegralMatrixWitness_M45796
import P.ExistsQuarticDuplicationMatrix_M72940

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.G

open NumberField IsDedekindDomain

noncomputable section

def dedekind_height_condition_34 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    Height.logHeight₁ x = (Module.finrank ℚ F : ℝ) * affineHeight_1 x

def number_field_local_condition_18 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [CharZero E] [CharZero F] (φ : E →+* F) (x : E),
    affineHeight_1 (φ x) = affineHeight_1 x

def arithmetic_valuation_condition_18 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (ι : Type) [Fintype ι] (v : ι → E), v ≠ 0 →
    Height.logHeight (fun i => φ (v i)) / (Module.finrank ℚ F : ℝ) =
      Height.logHeight v / (Module.finrank ℚ E : ℝ)

theorem dedekind_height_condition_holds_2 : dedekind_height_condition_34 := log_height_eq_finrank_mul_affine_height

theorem number_field_local_condition_holds_1 : number_field_local_condition_18 := affine_height_map

theorem arithmetic_valuation_condition_holds_1 : arithmetic_valuation_condition_18 := normalized_log_height_map

def extend_five_tuple {F : Type} [Field F] (y : Fin 5 → F) : Fin 6 → F := ![1, y 0, y 1, y 2, y 3, y 4]

def number_field_condition_41 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F),
    Height.logHeight (Core.paired_coordinate_vector y q) ≤ Height.logHeight (extend_five_tuple y) + Height.logHeight (extend_five_tuple q)

def discriminant_divisibility_condition : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : F),
    affineHeight_1 (1 - x) ≤ affineHeight_1 x + Real.log 2 ∧ affineHeight_1 x⁻¹ = affineHeight_1 x

def exists_compatible_finite_place_valuation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
    (∀ x : F, Core.finite_place_absolute_value w x = 1 ↔ w.valuation F x = 1) ∧
    (∀ x : F, Core.finite_place_absolute_value w x ≤ 1 ↔ w.valuation F x ≤ 1) ∧
    (∀ x : F, Core.finite_place_absolute_value w x < 1 → Core.finite_place_absolute_value w x ≤ (Ideal.absNorm w.asIdeal : ℝ)⁻¹) ∧
    (∀ m : ℤ, Core.finite_place_absolute_value w (m : F) ≤ 1 ∧ ((m : 𝓞 F) ∈ w.asIdeal ↔ Core.finite_place_absolute_value w (m : F) < 1)) ∧
    (∀ p : ℕ, p.Prime → (p : 𝓞 F) ∈ w.asIdeal →
      (p : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) ∧ ∀ m : ℤ, ((m : 𝓞 F) ∈ w.asIdeal ↔ (p : ℤ) ∣ m)) ∧
    ∃ O : ValuationSubring F, ∀ x : F,
      (O.valuation x ≤ 1 ↔ Core.finite_place_absolute_value w x ≤ 1) ∧ (O.valuation x = 1 ↔ Core.finite_place_absolute_value w x = 1)

def ramification_bound_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ sum_range_mul_projector : HeightOneSpectrum (𝓞 F) → FinitePlace F, Function.Injective sum_range_mul_projector ∧
      ∀ (w : HeightOneSpectrum (𝓞 F)) (x : F), sum_range_mul_projector w x = Core.finite_place_absolute_value w x

def dedekind_localization_condition : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)), ∃ (wei_121 : HeightOneSpectrum (𝓞 E)) (c : ℕ), 0 < c ∧
      ∀ x : E, Core.finite_place_absolute_value w (φ x) = Core.finite_place_absolute_value wei_121 x ^ c

def valuation_realizes_local_ring : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (v : HeightOneSpectrum (𝓞 E)), ∃ (w : HeightOneSpectrum (𝓞 F)) (c : ℕ), 0 < c ∧
      ∀ x : E, Core.finite_place_absolute_value w (φ x) = Core.finite_place_absolute_value v x ^ c

def dedekind_number_field_condition_53 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F)) (c : ℕ), 0 < c →
    (∀ x : E, Core.finite_place_absolute_value w (φ x) = Core.finite_place_absolute_value v x ^ c) →
    ∃ (va : AddValuation E (WithTop ℤ)) (weight_add : AddValuation F (WithTop ℤ)) (e : ℕ), 0 < e ∧
      (∀ x : E, weight_add (φ x) = e • va x) ∧
      (∀ (x : E) (k : ℤ), va x = (k : WithTop ℤ) →
        Core.finite_place_absolute_value v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-k)) ∧
      (∀ (x : F) (k : ℤ), weight_add x = (k : WithTop ℤ) →
        Core.finite_place_absolute_value w x = (Ideal.absNorm w.asIdeal : ℝ) ^ (-k))

def dedekind_field_condition_32 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m : ℕ), 0 < m →
    ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, (m : 𝓞 F) ∈ w.asIdeal) →
      ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ) ≤ (Module.finrank ℚ F : ℝ) * Real.log m

def dedekind_field_condition_51 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : F), t ≠ 0 → t ≠ 1 →
    0 ≤ number_field_height_1 F t ∧ ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ w, w ∈ S ↔ (w.valuation F t ≠ 1 ∨ w.valuation F (1 - t) ≠ 1)) ∧
      number_field_height_1 F t = (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ)) / (Module.finrank ℚ F : ℝ)

def dedekind_domain_hypothesis : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F) (t : E),
    t ≠ 0 → t ≠ 1 →
    (Module.finrank ℚ E : ℝ) * number_field_height_1 E t ≤ (Module.finrank ℚ F : ℝ) * number_field_height_1 F (φ t)

def local_taylor_congruence_descent : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)) (wei_121 : HeightOneSpectrum (𝓞 E)) (c : ℕ), 0 < c →
    (∀ x : E, Core.finite_place_absolute_value w (φ x) = Core.finite_place_absolute_value wei_121 x ^ c) →
    ∀ (y q : Fin 5 → E) (T : ℕ), Core.local_taylor_congruence w (fun i => φ (y i)) (fun i => φ (q i)) T →
      Core.local_taylor_congruence wei_121 y q T

def finite_embedding_condition : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (y : Fin 5 → E) (M : ℕ),
    (Num_100 (fun i => φ (y i)) ↔ Num_100 y) ∧ (Core.IntegralMatrixWitness (fun i => φ (y i)) M ↔ Core.IntegralMatrixWitness y M)

def automorphic_forms_1 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (t : F), t ≠ 0 → t ≠ 1 →
    affineHeight_1 (256 * (t ^ 2 - t + 1) ^ 3 / (t ^ 2 * (t - 1) ^ 2)) ≤ 6 * affineHeight_1 t + Real.log 6912

end

end residue_matrix_condition_6.G
