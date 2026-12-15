module
public import P.HomogeneousBinaryMap_M53531
public import P.PolynomialDependencyCondition_M08075
public import P.BinaryFormChangeOfVariables_M07793
public import P.BinaryMapMatrixReduction_M87487
public import P.BinaryFormEqZeroOfEval_M70360
public import P.ResidueFieldSpecialization_M00443

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def sum_infinite_places_comap_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (φ : InfinitePlace E → ℝ),
    ∑ v : InfinitePlace F, (v.mult : ℝ) * φ (v.comap (algebraMap E F)) = finrank E F * ∑ w : InfinitePlace E, (w.mult : ℝ) * φ w

def has_unique_ideal_factorization : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (ι : Type) [Finite ι] (x : ι → E), x ≠ 0 →
    ∑ᶠ v : FinitePlace F, log (⨆ i, v.val (x i : F)) = finrank E F * ∑ᶠ w : FinitePlace E, log (⨆ i, w.val (x i))

def dedekind_local_bound_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (ι : Type) [Finite ι] (x : ι → E),
    logHeight (fun i => (x i : F)) = finrank E F * logHeight x

def dedekind_prime_ideal_condition : Prop := sum_infinite_places_comap_1 → has_unique_ideal_factorization → dedekind_local_bound_1

def prime_ideal_condition_32 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : HomogeneousBinaryMap F δ) (c : F), c ≠ 0 →
    (∀ e m, c * (f.form e).coeff m ∈ E) → ∃ h : HomogeneousBinaryMap E δ, ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e

def binary_form_base_change : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : HomogeneousBinaryMap F δ) (h : HomogeneousBinaryMap E δ) (c : F),
    c ≠ 0 → (∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) →
      ∀ x : Fin 2 → E, h.projective_iterates_proportional x ↔ f.projective_iterates_proportional (fun i => (x i : F))

def number_field_global_bound : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : HomogeneousBinaryMap F δ) (h : HomogeneousBinaryMap E δ) (c : F),
    c ≠ 0 → (∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) →
      (∀ t : F, f.projective_iterates_proportional ![t, 1] → t ∈ E) → ∀ B, h.binary_map_bound_condition B → f.binary_map_bound_condition B

def dedekind_ideal_condition_10 : Prop := binary_form_base_change → polynomial_dependency_condition → number_field_global_bound

def arithmetic_uniform_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (f : HomogeneousBinaryMap F δ) (c : F)
    (h : HomogeneousBinaryMap (IntermediateField.adjoin ℚ {t : F | f.projective_iterates_proportional ![t, 1]}) δ),
    binary_map_arithmetic_condition f → c ≠ 0 → (∀ e, (h.form e).map (algebraMap _ F) = C c * f.form e) → h.RelatedMatrixImages

def dedekind_arithmetic_condition_6 : Prop := binary_form_base_change → exists_binary_map_matrix_expansion → dedekind_local_bound_1 → arithmetic_uniform_bound

def index_block_hypothesis_1 : Prop :=
  binary_map_bound_iff_of_matrix_expansion → binary_map_matrix_reduction → dedekind_specialization_condition → prime_ideal_condition_32 → number_field_global_bound → arithmetic_uniform_bound → ResidueFieldSpecialization

end w_arith.uniform_boundedness_of_preperiodic_points
