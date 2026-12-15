module
public import P.BaseChangeCompatibility_M95510
public import P.ExistsAevalCompatibleSpecialization_M56185
public import P.NumberFieldCoordinateConditions_M14197
public import P.ExistsIntermediateFieldWithIndepGenera_M67832

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

open Classical in
def reduce_to_prime_closure (P : Nat.Primes) : 𝓞 L → prime_field_alg_closure P :=
  if hP : P ∈ w.GermExpressionBound then w.ι P hP else fun _ => 0

end FlatUltrafilterModel

structure SeparatedUnimodularFamily {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L) (Hn : ℕ)
    (t₀ lam σ : ℝ) where
  k : ℕ
  exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)
  det_eq : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1
  exists_uniform_weight_relation : Pairwise fun v v' : Fin k => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 ≠ exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0
  norm_embedding_le_mul_height_of_ne_zero : ∀ v i j, NumberField.house ((exists_factorial_unit_threshold_of_std v i j : 𝓞 L) : L) ≤ Hn
  residue_data_eq : (k : ℝ) * t₀ = lam
  differential_height_data_of_coordinates_2 : Fin k → configuration_space prime_measure_index
  configurations : Fin k → configuration_space prime_measure_index
  plus : ∀ v, (differential_height_data_of_coordinates_2 v).EventualResidueModel ∧ (configurations v).EventualResidueModel
  exists_uniform_weight_power_bound : ∀ v, isi_100 (w.W.F (differential_height_data_of_coordinates_2 v)) ≤ σ ∧ isi_100 (w.W.F (configurations v)) ≤ σ
  read : ∀ v, exists_factorial_unit_threshold_of_std v 0 1 ≠ 0

namespace SeparatedUnimodularFamily
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {Hn : ℕ} {t₀ lam σ : ℝ}
  (D : SeparatedUnimodularFamily w Hn t₀ lam σ)

open Classical in
def prime_ideal_extension_step (P : Nat.Primes) (v : Fin D.k) : OnePoint (prime_field_alg_closure P) :=
  if w.reduce_to_prime_closure P (D.exists_factorial_unit_threshold_of_std v 0 0) = 0 then OnePoint.infty
  else ((-(w.reduce_to_prime_closure P (D.exists_factorial_unit_threshold_of_std v 0 1)) / w.reduce_to_prime_closure P (D.exists_factorial_unit_threshold_of_std v 0 0) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))

def Num_100 (P : Nat.Primes) : Prop :=
  Function.Injective (D.prime_ideal_extension_step P) ∧ ∀ v, D.prime_ideal_extension_step P v ≠ ((0 : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))

open Classical in
def modulus_error_estimate (P : Nat.Primes) (W : NormalizedMeasureAction (prime_field_alg_closure P)) (u : W.M.F) : W.M.F :=
  lam.toNNReal⁻¹ • finite_point_modification (P : ℕ) (Finset.univ.image (D.prime_ideal_extension_step P))
    (fun x => if h : ∃ v, D.prime_ideal_extension_step P v = x then
      t₀.toNNReal • ((u ⊞₂ W.F (D.differential_height_data_of_coordinates_2 h.choose)) ⊞₂ W.F (D.configurations h.choose)) else 0)
    ((0 : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))

end SeparatedUnimodularFamily

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

open Classical in
def local_measure_estimate (ω : indexed_polynomial_family_parameter_condition) (S : ℝ) (n : ℕ) (V : Fin 2 → characteristic_locus → 𝓞 L) (γ : ℝ → ℝ) (e : ℝ) (i₀ : ℕ)
    (o : ℝ) (Hn : ℕ) (t₀ lam σ : ℝ) : Prop :=
  ∀ om : ℕ → ℝ → ℝ≥0, nonnegative_function_family_bound i₀ om → (∀ i μ, (om i μ : ℝ) ≤ S) →
    (∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (γ μ) 0) →
    (∀ i μ μ', 0 < μ → 0 < μ' → |(om i μ : ℝ) - om i μ'| ≤ S * |Real.log μ - Real.log μ'|) →
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (D : Θ → SeparatedUnimodularFamily w Hn t₀ lam σ), ∀ P ∈ ω.S,
      ((Finset.univ.filter fun θ => ¬ (D θ).Num_100 P).card : ℝ) / Fintype.card Θ ≤ o ∧
      ∃ E : Fin 2 → characteristic_locus → ZMod ((P : ℕ) ^ n), w.prime_power_residue_condition_1 P n (local_component_lifting S) E V ∧
        (∑ θ, if (D θ).Num_100 P then
            dist ((D θ).modulus_error_estimate P (w.A.res P) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![om, om] E))
              (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![com_125.function_adjusted_bound γ e om, com_125.adjusted_scale_bound e om] E)
          else 0) / Fintype.card Θ ≤ o

def admissible_observable_pair (ω : indexed_polynomial_family_parameter_condition) (S G : ℝ) (n : ℕ) (V : Fin 2 → characteristic_locus → 𝓞 L) : Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), nonnegative_function_family_bound n a → nonnegative_function_family_bound n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.prime_weight_estimate_1 ω S n (fun _ => ![a, c]) V B e →
      w.prime_weight_estimate_1 ω S n (fun _ => ![fun i μ => (a i μ + c i μ) / 2, fun i μ => (a i μ + c i μ) / 2]) V
        (B + S ^ 30) (e + 2 / S)

def parameter_pair_condition_1 (ω : indexed_polynomial_family_parameter_condition) (S G : ℝ) (n : ℕ) (V : Fin 2 → characteristic_locus → 𝓞 L) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] :
    Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), nonnegative_function_family_bound n a → nonnegative_function_family_bound n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.prime_weight_estimate_1 ω S n (fun _ => ![a, c]) V B e →
      w.BaseChangeCompatibility ω S n (fun _ _ => a) β (fun _ : Unit => q) (B + S ^ 30) (e + 1 / S)

def galois_congruence_condition (ω : indexed_polynomial_family_parameter_condition) (S : ℝ) (n : ℕ) (V : Fin 2 → characteristic_locus → 𝓞 L) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] :
    Prop :=
  (∀ i, Loc (V i)) ∧ (∃ U : characteristic_locus → mem_of_coordinate_extension w.D q, siegel_uniformization_1 U ∧ V 0 = w.conjugate_integer_family β U) ∧
    (∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g (V 0) = (fun o => V 0 o + V 1 o) ∧ prime_power_lift_condition_reindex g (V 1) = fun o => -V 1 o) ∧
    ∀ P ∈ ω.S, ∃ E : Fin 2 → characteristic_locus → ZMod ((P : ℕ) ^ n), w.prime_power_residue_condition_1 P n (local_component_lifting S) E V ∧
      Indep (E 1) (exi_114 (V 0) (E 0))

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
