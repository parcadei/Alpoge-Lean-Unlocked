module
public import P.RationalUltrascale_M24752
public import P.ExistsRightInverseMinorBound_M48473

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

def Tow_100.trunc {g : FiniteSetWithZeroAndFinset} {L : ℕ} (t : Tow_100 g L) (r : ℕ) : ValuativeRankOneBounds g where
  φ := fun _ => 1
  f := fun i => min (t.exists_common_period_mod_ideal i) r - min (t.exists_common_period_mod_ideal (i + L)) r
  pointwise_le := fun _ => le_rfl
  φ_one := fun _ _ => rfl

namespace PrimeBoundParameters
variable (w : FlatUltrafilterModel) {sc : RationalUltrascale} (L : PrimeBoundParameters) {G₀ e₀ ε₀ : ℝ} (a : ℕ → ℕ → ℝ → ℝ≥0)

def point_x_coord (J : ∀ r k, w.EquivariantApproximation sc.ω (L.MonotoneOrbitBounds k) sc.n (a r) G₀ G₀ e₀ sc.τ ε₀) : w.A.M.F :=
  prime_power_fiber_scaling_finset_sum (Finset.range L.n) fun k => (J (L.n - k) k).Y (L.X k)

def galois_approximation_vector (J : ∀ r k, w.EquivariantApproximation sc.ω (L.M k) sc.n (a r) G₀ G₀ e₀ sc.τ ε₀) : w.A.M.F :=
  prime_power_fiber_scaling_finset_sum (Finset.range L.n) fun k => (J (L.n - k) k).Y (derivation_residue_set (L.M k) (L.exi_138 k))

structure AuxiliarySizeBounds (L : PrimeBoundParameters) (c : ℕ) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) {Lp : ℕ} (t : Tow_100 g Lp) (G₀ e₀ ε₀ : ℝ) :
    Prop where
  log_terms_le_fractional_powers : FiniteMeasureScaleBounds c sc g
  modulus_le_two_mul_pow : ((L.q₀ : ℕ) : ℝ) ≤ sc.T
  n_eq : t.n = L.n
  scale_error_le_fourth_pow : L.n ≤ sc.n
  card_le : (L.n : ℝ) + 2 ≤ sc.T
  weight_sequence_bounds : Real.exp (Lp * g.η) ≤ ((L.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T)
  prime_power_scale_le : sc.T ^ c ≤ (L.u : ℝ)
  residue_condition : 8 * ((L.n : ℝ) + 1) / L.u ≤ sc.τ
  exists_uniform_witt_lifts : ∀ P ∈ sc.ω.S, 4 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ sc.τ / 8
  scaled_product_le_1 : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁
  size_le : ((L.n : ℝ) + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁) * Real.log (L.q₀ : ℕ) ≤ sc.T
  parameter_pos_2 : 0 < e₀
  share : ((L.n : ℝ) + 1) * ε₀ + sc.e / 2 ≤ 1 / 10
  residue_condition_2 : 60 * ((L.n : ℝ) + 1) * e₀ ≤ sc.e
  one_le_power : 1 ≤ G₀
  prime_residue_compatibility_2 : Real.log (G₀ / e₀) ≤ sc.T
  prime_power_condition : 10 ^ 5 * ((L.n : ℝ) + 1) ^ 2 * sc.T * G₀ ≤ sc.G

end PrimeBoundParameters
end com_125
