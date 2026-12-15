import P.NumberFieldCoordinateConditions_M69038
import P.SeparatingFormFamily_M24717

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1
open IntermediateField GT ValuedFieldExtensions_6 Set
def general_type_transfer_of_specialization : Prop := PrimeFamilyCompatibility fun k Ω L _ _ _ _ _ _ => ∀ (S τ κ : Type) [Field S] [Algebra k S] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
  (t : τ → Ω) (y : κ → L) i (O : ValuationSubring L) (φ : O →+* S) (s : {j // j ≠ i} → S), extension_valuation_condition k L →
  IsTranscendenceBasis k t → is_valuation_minimal k O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i) → Function.Surjective φ → IsLocalHom φ →
  (∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t j.1), h⟩ = s j) →
  GeneralType_1 (adjoin k (range s)) S → GeneralType_1 Ω L
def valued_extension_of_parabolic_elimination : Prop := valuation_minimal_transcendence_basis_criterion → parabolic_automorphism_condition → mv_polynomial_elimination_condition → normalized_weight_valuation_condition → general_type_transfer_of_specialization
def uniform_rational_points_of_valued_extension : Prop := parabolic_automorphism_condition → general_type_transfer_of_specialization → uniform_rational_point_condition
def uniform_hypersurface_condition (p : ∀ (k : Type) [Field k], Prop) : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], p k
def local_compatibility_valuation_condition : Prop := uniform_hypersurface_condition fun k _ => ∀ (L ι ν μ : Type) [Field L] [Algebra k L] [Fintype ι] [Fintype ν] [Fintype μ] (c : ι → L) (ξ : ν → L) (e : μ → ν), ∃ s ∉ eval_eq_zero_of_mapped_theta_vanishing k c,
  ∀ (c' : ι → k) (L' : Type) [Field L'] [Algebra k L'] (coordinate_values : ν → L'), s ∉ eval_eq_zero_of_mapped_theta_vanishing k c' → eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim c ξ) ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (algebraMap _ L' ∘ c') coordinate_values) →
    (∀ x : ν → k, eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim c ξ) ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim c' x) → eval_eq_zero_of_mapped_theta_vanishing k coordinate_values ≤ eval_eq_zero_of_mapped_theta_vanishing k x) → GeneralType_1 k (adjoin k (range (coordinate_values ∘ e))) →
    GeneralType_1 (adjoin k (range c)) (adjoin (adjoin k (range c)) (range (ξ ∘ e)))
def valuation_extension_condition_144 : Prop := PrimeFamilyCompatibility fun Ω F L _ _ _ _ _ _ => ∀ [CharZero Ω], IsAlgClosed F → TorusCoordinateRealization ℚ Ω → ∀ U : Submodule Ω F, U.FG → ∀ (ν : Type) [Fintype ν] (ξ : ν → L),
  adjoin F (range ξ) = ⊤ → (∀ P ∉ eval_eq_zero_of_mapped_theta_vanishing F ξ, ∃ x : ν → F, (∀ i, x i ∈ U) ∧ eval_eq_zero_of_mapped_theta_vanishing F ξ ≤ eval_eq_zero_of_mapped_theta_vanishing F x ∧ P ∉ eval_eq_zero_of_mapped_theta_vanishing F x) → ∀ W : IntermediateField F L, GeneralType_1 F W → W = ⊥
def valuation_extension_condition_136 : Prop := parabolic_automorphism_condition → valuation_extension_condition_144 → local_compatibility_valuation_condition → GeneralPosition_1.Uniform_1
def uniform_irreducible_cover_bound : Prop := uniform_hypersurface_condition fun k _ => ∀ N δ, ∃ B : ℕ, ∀ X : Set (Fin N → k), GeneralPosition_1.CutOutInWeight_1 δ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, DynamicalSetting_1.Irred_1 X Z ∧ GeneralPosition_1.CutOutInWeight_1 B Z
def intermediate_valuation_condition_43 : Prop := uniform_irreducible_cover_bound → GeneralPosition_1.Uniform_1 → GeneralPosition_1.SeparatingFormFamily
def count_of_invariant_set_family : Prop := GeneralPosition_1.SeparatingFormFamily → GeneralPosition_1.Count_1
def valuation_intermediate_field_condition_2 : Prop := (GeneralPosition_1.Uniform_1 → Uniform_1) ∧ (GeneralPosition_1.SeparatingFormFamily → SeparatingFormFamily) ∧ (GeneralPosition_1.Count_1 → Count_1)
def intermediate_field_valuation_condition_62 : Prop := dehomogenization_coeff_spec_1 → parabolic_automorphism_condition → mv_polynomial_elimination_condition → prime_arithmetic_condition → intermediate_field_valuation_extension_condition_2 → prime_power_window_valuation_extension_condition → local_compatibility_valuation_condition → uniform_irreducible_cover_bound → GeneralPosition_1.sequence_relation_property
theorem compatibility_of_local_conditions (g : exists_general_type_subfield_algebraic_over_join ∧ general_type_transitivity) (dvd_of_frequently_pow_dvd : valuation_minimal_transcendence_basis_criterion) (sub : parabolic_automorphism_condition) (exi_145 : mv_polynomial_elimination_condition) (l : normalized_weight_valuation_condition) (transcendence_basis_specialization_step : valued_extension_of_parabolic_elimination) (automorphism_compatible_of_map_constants : uniform_rational_points_of_valued_extension) (pro_100 : general_type_transfer_of_specialization → local_compatibility_valuation_condition) (weierstrass_prime_specialization : valuation_extension_condition_144) (exists_ultraproduct_field_maps : valuation_extension_condition_136)
    (comp : uniform_irreducible_cover_bound) (local_orbit_comparison : intermediate_valuation_condition_43) (lie_102 : count_of_invariant_set_family) (q : valuation_intermediate_field_condition_2) (hyp : intermediate_field_valuation_condition) (derivation_relation_of_vanishing : GT.shafarevich_finiteness_condition) : Quantitative_1 ∧ GeneralPosition_1.Quantitative_1 :=
  have k := transcendence_basis_specialization_step dvd_of_frequently_pow_dvd sub exi_145 l
  have u := exists_ultraproduct_field_maps sub weierstrass_prime_specialization (pro_100 k)
  have c := local_orbit_comparison comp u
  ⟨⟨⟨g.1, g.2, automorphism_compatible_of_map_constants sub k⟩, q.1 u, q.2.1 c, q.2.2 (lie_102 c), hyp derivation_relation_of_vanishing sub (q.2.2 (lie_102 c))⟩, u, c, lie_102 c⟩
end UniformBounds_1
