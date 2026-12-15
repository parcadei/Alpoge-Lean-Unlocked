module
public import P.LocalComponentLifting_M51577
public import P.ExistsAevalCompatibleSpecialization_M56185
public import P.ExistsIntermediateFieldWithIndepGenera_M67832

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

structure SeparatedUnimodularFamily (A : DenseRationalPlaceSystem) (Hn : ℕ) (t₀ lam σ : ℝ) where
  k : ℕ
  exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  det_eq : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1
  exists_uniform_weight_relation : Pairwise fun v v' : Fin k => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 ≠ exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0
  sup_le : ∀ v, valued_linear_size (exists_factorial_unit_threshold_of_std v) ≤ Hn
  residue_data_eq : (k : ℝ) * t₀ = lam
  differential_height_data_of_coordinates_2 : Fin k → configuration_space prime_measure_index
  configurations : Fin k → configuration_space prime_measure_index
  plus : ∀ v, (differential_height_data_of_coordinates_2 v).EventualResidueModel ∧ (configurations v).EventualResidueModel
  exists_uniform_weight_power_bound : ∀ v, isi_100 (A.F (differential_height_data_of_coordinates_2 v)) ≤ σ ∧ isi_100 (A.F (configurations v)) ≤ σ
  read : ∀ v, exists_factorial_unit_threshold_of_std v 0 1 ≠ 0

namespace SeparatedUnimodularFamily
variable {A : DenseRationalPlaceSystem} {Hn : ℕ} {t₀ lam σ : ℝ} (D : SeparatedUnimodularFamily A Hn t₀ lam σ)

open Classical in
def prime_ideal_extension_step (P : Nat.Primes) (v : Fin D.k) : OnePoint (prime_field_alg_closure P) :=
  if ((D.exists_factorial_unit_threshold_of_std v 0 0 : ℤ) : prime_field_alg_closure P) = 0 then OnePoint.infty
  else ((-((D.exists_factorial_unit_threshold_of_std v 0 1 : ℤ) : prime_field_alg_closure P) / ((D.exists_factorial_unit_threshold_of_std v 0 0 : ℤ) : prime_field_alg_closure P) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))

def Num_100 (P : Nat.Primes) : Prop :=
  Function.Injective (D.prime_ideal_extension_step P) ∧ ∀ v, D.prime_ideal_extension_step P v ≠ ((0 : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))

open Classical in
def modulus_error_estimate (P : Nat.Primes) (W : NormalizedMeasureAction (prime_field_alg_closure P)) (u : W.M.F) : W.M.F :=
  lam.toNNReal⁻¹ • finite_point_modification (P : ℕ) (Finset.univ.image (D.prime_ideal_extension_step P))
    (fun x => if h : ∃ v, D.prime_ideal_extension_step P v = x then
      t₀.toNNReal • ((u ⊞₂ W.F (D.differential_height_data_of_coordinates_2 h.choose)) ⊞₂ W.F (D.configurations h.choose)) else 0)
    ((0 : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))

end SeparatedUnimodularFamily

def function_adjusted_bound (γ : ℝ → ℝ) (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (RealMeasure_1.function_adjusted_bound (γ μ) e (fun j => (om j μ : ℝ)) i).toNNReal

def adjusted_scale_bound (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (RealMeasure_1.adjusted_scale_bound e (fun j => (om j μ : ℝ)) i).toNNReal

def exists_aeval_compatible_specialization (γ : ℝ → ℝ) (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (RealMeasure_1.exists_aeval_compatible_specialization (γ μ) e (fun j => (om j μ : ℝ)) i).toNNReal

def exists_uniform_auxiliary_parameters (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) : ℕ → ℝ → ℝ≥0 := fun i μ => (RealMeasure_1.exists_uniform_auxiliary_parameters (γ μ) e N i).toNNReal

open Classical in
def local_measure_estimate (w : FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) (S : ℝ) (n : ℕ) (V : Fin 2 → characteristic_locus → ℤ) (γ : ℝ → ℝ) (e : ℝ) (i₀ : ℕ)
    (o : ℝ) (Hn : ℕ) (t₀ lam σ : ℝ) : Prop :=
  ∀ om : ℕ → ℝ → ℝ≥0, nonnegative_function_family_bound i₀ om → (∀ i μ, (om i μ : ℝ) ≤ S) →
    (∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (γ μ) 0) →
    (∀ i μ μ', 0 < μ → 0 < μ' → |(om i μ : ℝ) - om i μ'| ≤ S * |Real.log μ - Real.log μ'|) →
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (D : Θ → SeparatedUnimodularFamily w.A Hn t₀ lam σ), ∀ P ∈ ω.S,
      ((Finset.univ.filter fun θ => ¬ (D θ).Num_100 P).card : ℝ) / Fintype.card Θ ≤ o ∧
      ∃ E : Fin 2 → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 (local_component_lifting S) E V ∧
        (∑ θ, if (D θ).Num_100 P then
            dist ((D θ).modulus_error_estimate P (w.A.res P) (w.homogeneous_mem_span_of_degree_gt P n ![om, om] E)) (w.homogeneous_mem_span_of_degree_gt P n ![function_adjusted_bound γ e om, adjusted_scale_bound e om] E)
          else 0) / Fintype.card Θ ≤ o

def admissible_observable_pair (w : FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) (S G : ℝ) (n : ℕ) (V : Fin 2 → characteristic_locus → ℤ) : Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), nonnegative_function_family_bound n a → nonnegative_function_family_bound n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.prime_weight_estimate_1 ω S n (fun _ => ![a, c]) V B e →
      w.prime_weight_estimate_1 ω S n (fun _ => ![fun i μ => (a i μ + c i μ) / 2, fun i μ => (a i μ + c i μ) / 2]) V (B + S ^ 30)
        (e + 2 / S)

def parameter_pair_condition_1 (w : FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) (S G : ℝ) (n : ℕ) (V : Fin 2 → characteristic_locus → ℤ) (q : ℕ) [NeZero q] : Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), nonnegative_function_family_bound n a → nonnegative_function_family_bound n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.prime_weight_estimate_1 ω S n (fun _ => ![a, c]) V B e →
      w.BaseChangeCompatibility ω S n (fun _ _ => a) (fun _ : Unit => q) (B + S ^ 30) (e + 1 / S)

def galois_congruence_condition (ω : indexed_polynomial_family_parameter_condition) (S : ℝ) (n : ℕ) (V : Fin 2 → characteristic_locus → ℤ) (q : ℕ) [NeZero q] (finite_place_sum : ℕ) : Prop :=
  (∃ U : characteristic_locus → ZMod q, siegel_uniformization_1 U ∧ V 0 = exists_uniform_adjoint_residual_bound U) ∧
    (∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g (V 0) = (fun o => V 0 o + (finite_place_sum : ℤ) * V 1 o) ∧ prime_power_lift_condition_reindex g (V 1) = fun o => -V 1 o) ∧
    ∀ P ∈ ω.S, ¬ (P : ℕ) ∣ finite_place_sum ∧
      ∃ E : Fin 2 → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 (local_component_lifting S) E V ∧ Indep (E 1) (exi_114 (V 0) (E 0))

end com_125
