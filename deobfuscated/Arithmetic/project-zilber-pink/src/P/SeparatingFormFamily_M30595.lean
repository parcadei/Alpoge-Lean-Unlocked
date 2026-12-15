import P.WittCoordinateLift_M04243
import P.ArithmeticAction_M57602

set_option autoImplicit false
noncomputable section
namespace Sym_100
open Matrix finite_scale_index
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation exi_130 is_compatible_complex_structure_1)

variable {n : ℕ} (L : IntegralLieBracket n) (J₀ : Fin n → ℝ)

structure SeparatingFormFamily (g m : ℕ) where
  ρ : Fin n → upper_half_plane_relation g ℚ
  z : Fin m → upper_half_plane_relation g ℚ
  t : Fin m → ℝ
  τ₀ : WittCoordinateLift g
  ind : LinearIndependent ℚ ρ
  lie : ∀ i j, ρ i * ρ j - ρ j * ρ i = ∑ k, (L.c i k j : ℚ) • ρ k
  infinitesimally_symplectic : ∀ i, (ρ i)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * ρ i = 0
  mem_of_same_polynomial_relations : ∀ k, (z k)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * z k = 0
  exists_common_valuation_denominator : ∀ k, (∀ i, z k * ρ i = ρ i * z k) ∧ ∀ l, z k * z l = z l * z k
  mem : τ₀ ∈ exi_130 g
  complex_of_rooted_direction_system : is_compatible_complex_structure_1 τ₀ ((2 : ℝ) • ∑ i, J₀ i • (ρ i).map (Rat.cast : ℚ → ℝ) + ∑ k, t k • (z k).map (Rat.cast : ℚ → ℝ))

def matrix_differential_hypothesis_1 : Prop :=
  ∀ (n : ℕ) (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ homogeneous_system_of_integral_extension L →
    (∃ g m, Nonempty (SeparatingFormFamily L J₀ g m)) → is_arithmetic_subgroup L J₀ Γ → search_procedure_spec L J₀ Γ ∧
      (∀ V, matrix_domain_condition L J₀ Γ V → {W | domain_pair_condition L J₀ Γ V W}.Finite) ∧ matrix_differential_condition_5 L J₀ Γ

end Sym_100
