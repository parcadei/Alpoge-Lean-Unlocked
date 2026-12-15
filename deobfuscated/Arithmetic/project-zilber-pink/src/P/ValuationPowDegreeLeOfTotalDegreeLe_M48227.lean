module
public import P.ModelTransformBounds_M87682

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

def restrict_fixed_pair (c : FixedPairDecomposition M) : FixedPairDecomposition R where
  step a := Z.restrict_model (c.step a)
  fin := by
    have : (Set.range fun a => Z.restrict_model (c.step a)) = Z.restrict_model '' Set.range c.step := by
      ext x; simp
    rw [this]; exact c.fin.image _
  deg a := (Z.model_transform_bounds (c.deg a)).1
  anti _ _ h := Z.restrict_model_mono (c.anti h)
  left a := by
    obtain ⟨ε, hε, h⟩ := c.left a
    exact ⟨ε, hε, fun s hs => by simp only [h s hs]⟩
  low := by
    obtain ⟨a, ha⟩ := c.low
    exact ⟨a, by simp only [ha, Z.restrict_model_const, Z.red_top]⟩
  high := by
    obtain ⟨a, ha⟩ := c.high
    exact ⟨a, by simp only [ha, Z.restrict_model_const, Z.reduction_bot_1]⟩

def residue_pair_value_2 (c : FixedPairDecomposition M) (p : prime_field_alg_closure P × prime_field_alg_closure P) : R.F := (Z.restrict_fixed_pair c).exi_113 p

def model_fiber_subspace (𝔟 : SaturatedSiegelFamilyData M) (x : OnePoint (prime_field_alg_closure P)) (q : ℕ) : R.Sub (Fin q) :=
  ⨆ e, (Z.restrict_siegel_family 𝔟 e).map (induced_rectangular_matrix (projective_point_matrix x) q e)

def valuation_pow_degree_le_of_total_degree_le (𝔟 : SaturatedSiegelFamilyData M) (x : OnePoint (prime_field_alg_closure P)) (q : ℕ) : ℝ := q * 𝔟.exi_111 - Fin_101.eta_100 (Z.model_fiber_subspace 𝔟 x q)

def valuation_neighborhood_condition (c : FixedPairDecomposition M) (x : OnePoint (prime_field_alg_closure P)) (q : ℕ) : ℝ := ∫ a, Z.valuation_pow_degree_le_of_total_degree_le (c.step a) x q

end GradedCoefficientSystem

end com_125.Field
