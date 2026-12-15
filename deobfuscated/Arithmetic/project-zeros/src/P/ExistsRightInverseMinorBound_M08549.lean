module
public import P.DifferentialCoverTransform_M59972
public import P.ExistsUniformAdjointResidualBound_M84161

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

structure IntegralBasisPrimeParameters (b : Module.Basis D ℤ (𝓞 L)) (c : ℝ) where
  q₀ : Nat.Primes
  e : ℕ
  n : ℕ
  N : ℕ
  B₀ : ℕ
  R' : ℕ
  [galois_action_eq : NeZero B₀]
  [galois_map_eq : NeZero R']
  π : ℕ → 𝓞 L
  prime_weight_2 : ℝ
  law : ResidueRepresentativeBound b c
  one_le_exponent : 1 ≤ e
  one_le_value : 1 ≤ prime_weight_2
  norm_embedding_le_mul_height_of_ne_zero : ∀ k, NumberField.house (π k : L) ≤ prime_weight_2
  le_u : c ^ 4 * prime_weight_2 ≤ (((q₀ : ℕ) ^ e : ℕ) : ℝ)
  scaled_prime_power_le : c ^ 4 * prime_weight_2 * (((q₀ : ℕ) ^ (2 * e * n) * R' : ℕ) : ℝ) ≤ (B₀ : ℝ)
  prime_pow_dvd : (q₀ : ℕ) ^ e ∣ B₀
  X : (k : ℕ) → characteristic_locus → mem_of_coordinate_extension D ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀)
  Z : characteristic_locus → mem_of_coordinate_extension D B₀
  R : characteristic_locus → mem_of_coordinate_extension D ((q₀ : ℕ) ^ (2 * e * n) * R')
  admissible_parameter_pair : ℕ → characteristic_locus → mem_of_coordinate_extension D ((q₀ : ℕ) ^ (2 * e * n) * R')
  hypersurface_coefficient_family : ℕ → characteristic_locus → mem_of_coordinate_extension D B₀
  eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 fun ω => ((fun k : Fin n => X k ω), Z ω, R ω, fun j : Fin N => (admissible_parameter_pair j ω, hypersurface_coefficient_family j ω))

namespace IntegralBasisPrimeParameters
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)

attribute [instance] IntegralBasisPrimeParameters.galois_action_eq IntegralBasisPrimeParameters.galois_map_eq

abbrev u : ℕ := (G.q₀ : ℕ) ^ G.e
abbrev s : ℕ := (G.q₀ : ℕ) ^ (2 * G.e)
abbrev S : ℕ := (G.q₀ : ℕ) ^ (2 * G.e * G.n)
abbrev M (k : ℕ) : ℕ := (G.q₀ : ℕ) ^ (2 * G.e * (G.n - k)) * G.B₀
abbrev MonotoneOrbitBounds (k : ℕ) : ℕ := (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀
abbrev is_conjugate_at_level : ℕ := (G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R'

instance inst_ne_zero_modulus (k : ℕ) : NeZero (G.M k) := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩
instance orbit_bound_ne_zero (k : ℕ) : NeZero (G.MonotoneOrbitBounds k) := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩
instance level_ne_zero : NeZero G.is_conjugate_at_level := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩

theorem base_bound_pos : 0 < G.B₀ := Nat.pos_of_ne_zero (NeZero.ne _)

def scaled_coordinate_measure (k : ℕ) : 𝓞 L := ∏ j ∈ Finset.Ico k G.n, G.π j

def loc_100 : 𝓞 L := ∑ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * G.scaled_coordinate_measure k

def recursive_residue_lift_1 : ℕ → characteristic_locus → 𝓞 L
  | 0 => fun ω => exists_uniform_adjoint_residual_bound b (G.Z ω)
  | j + 1 => fun ω => exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b (G.M (G.n - (j + 1)))
      (exists_uniform_adjoint_residual_bound b (G.X (G.n - (j + 1)) ω) + (G.s : 𝓞 L) * recursive_residue_lift_1 j ω))

def exi_138 (k : ℕ) : characteristic_locus → 𝓞 L := G.recursive_residue_lift_1 (G.n - k)

def backward_lift (top : characteristic_locus → 𝓞 L) : ℕ → characteristic_locus → 𝓞 L
  | 0 => top
  | j + 1 => fun ω => exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b (G.MonotoneOrbitBounds (G.n - (j + 1)))
      (exists_uniform_adjoint_residual_bound b (G.X (G.n - (j + 1)) ω) + G.π (G.n - (j + 1)) * backward_lift top j ω))

def small (top : characteristic_locus → 𝓞 L) (k : ℕ) : characteristic_locus → 𝓞 L := G.backward_lift top (G.n - k)

def integral_coordinate_family (k j : ℕ) : characteristic_locus → 𝓞 L := if j < k then fun ω => exists_uniform_adjoint_residual_bound b (G.X j ω) else G.exi_138 j

def witt_root_polynomial_bounds (c₀ : ℤ) : characteristic_locus → 𝓞 L := fun ω => (c₀ : 𝓞 L) * exists_uniform_adjoint_residual_bound b (G.R ω)

def integral_prime_coordinate (c₀ : ℤ) (k j : ℕ) : characteristic_locus → 𝓞 L :=
  if j < k then fun ω => exists_uniform_adjoint_residual_bound b (G.X j ω) else if j = G.n then fun ω => exists_uniform_adjoint_residual_bound b (G.R ω) else G.small (G.witt_root_polynomial_bounds c₀) j

end IntegralBasisPrimeParameters
end com_125.Field
