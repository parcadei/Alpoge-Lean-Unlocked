module

public import P.AevalPreservesCongruence_M85574

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition

open MetricCone
namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)
def X : Type := S.SublatticeShiftAndTailConditions
instance : MetricConeWithPairing S.X := MetricConeWithPairing.subcone_with_pairing S.SublatticeShiftAndTailConditions S.zero_mem_bounded_sum S.smul_mem_bounded_sum S.bounded_square_range_card
instance : MulAction ProjectiveVarieties_1 S.X where
  smul g x := ⟨S.projective_action g x.1, S.projective_action_mem_bounded_sum g x.1 x.2⟩
  one_smul x := Subtype.ext (S.projective_action_one x.1)
  mul_smul g h x := Subtype.ext (S.projective_action_mul g h x.1)
def D (x : S.X) : ℝ := S.prime_measure_value x.1
def derivation_coordinate_valuation (a : ℝ≥0) : Set S.X := {x | x.1 ∈ S.DifferentialComparisonFamily a}
def prime_weight_bound_of_uniform_estimate (a : ℝ≥0) (x : S.X) : S.X := ⟨S.root_span_scale a x.1, DifferentialComparisonFamily.inertia_action_of_finite_order (S.comparison_mem_double_radius a x.1 x.2)⟩
def rep (x : S.X) : ℕ → S.A.M.F := x.2.1.choose
theorem rep_limit_model (x : S.X) : S.SubmoduleLimitModel (S.rep x) x.1 := x.2.1.choose_spec

def CompatibleValuationFamily (x : S.X) (w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F) : Prop := LocalPolynomialReduction S.d R S.lam x.1 w
open Classical in
def K {σ : Type} [Fintype σ] (Z : σ → prime_residue_family) (a : σ × Fin R.n → ℝ≥0) : S.X :=
  if h : (∀ α i, Loc (Z α i)) ∧ ∃ x : S.X, ∃ E, R.prime_power_residue_family_condition Z E ∧ S.CompatibleValuationFamily x fun p => S.ζ p (E p) a then
    h.2.choose
  else 0
def exi_200 (x y z : S.A.M.F) : S.A.M.F := affine_pair_value S.A.mass (integral_block_form ℚ) ![x, y, z] (0, 1)
def rel_101 (x y z : S.X) : ℝ :=
  exists_pointwise_ultrafilter_limit R.U fun i => MetricCone.isi_100 (S.exi_200 (S.rep x i) (S.rep y i) (S.rep z i)) / S.lam i
def configuration_distance (v : ℕ → ℕ) (y z : S.X) : ℝ :=
  exists_pointwise_ultrafilter_limit R.U fun i => S.A.local_exponent_sum_sub_correction (v i) (S.rep y i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i)

structure HadamardAction : Type 1 where
  B : Type
  [mul_pair_indexed_matrix_apply : MetricSpace B]
  [coordinate_transform : Had_100 B]
  [integral_mem_local_ring : MulAction ProjectiveVarieties_1 B]
  [mem_period_index_set : IsIsometricSMul ProjectiveVarieties_1 B]
  ν : S.X → B
  modular_matrix_entry : S.X → B → ℝ
attribute [instance] HadamardAction.mul_pair_indexed_matrix_apply HadamardAction.coordinate_transform HadamardAction.integral_mem_local_ring HadamardAction.mem_period_index_set
variable {S}
structure HadamardAction.EquivariantRadialContraction (v : S.HadamardAction) : Prop where
  map_smul_1 : ∀ (g : ProjectiveVarieties_1) x, v.ν (g • x) = g • v.ν x
  dist_map_le_1 : ∀ x y, dist (v.ν x) (v.ν y) ≤ dist x y
  dist_origin : ∀ x, dist (v.ν x) (v.ν 0) = isi_100 x
  busemann_function_condition : ∀ x, Had_100.real_function_measure_condition (v.modular_matrix_entry x)
  busemann_basepoint_eq_zero : ∀ x, v.modular_matrix_entry x (v.ν 0) = 0
  bound_smul : ∀ (t : ℝ≥0) x p, v.modular_matrix_entry (t • x) p = t * v.modular_matrix_entry x p
  pairing_smul_invariant : ∀ (g : ProjectiveVarieties_1) x p, v.modular_matrix_entry (g • x) (g • p) = v.modular_matrix_entry x p
  abs_sub_le_mul_dist : ∀ x y p q, (v.modular_matrix_entry x p - v.modular_matrix_entry y p) - (v.modular_matrix_entry x q - v.modular_matrix_entry y q) ≤ dist x y * dist p q
  pairing_le_busemann : ∀ x z, matrix_family_bilinear_form x z ≤ v.modular_matrix_entry x (v.ν z)
  dist_sq_le : ∀ x p, dist p (v.ν x) ^ 2 ≤ dist p (v.ν 0) ^ 2 + isi_100 x ^ 2 - 2 * v.modular_matrix_entry x p
variable (S)
def ultrametric_theta_torsion_criterion (m : ℕ) : Finset Nat.Primes := (m.primeFactors.subtype Nat.Prime :)
abbrev TorusCoordinateRealization := ℕ → ∀ ℓ, S.A.X ℓ
def torus_coordinate_gap (u : ℕ → ℕ) (n n' : S.TorusCoordinateRealization) (i : ℕ) : ℝ :=
  (∑ ℓ ∈ ultrametric_theta_torsion_criterion (u i), Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2) /
    (Real.log (u i) * (S.lam i : ℝ) ^ 2)
def torus_sequence_condition (u : ℕ → ℕ) (n : S.TorusCoordinateRealization) : Prop :=
  (∀ i ℓ, (S.A.pl ℓ).compact_chart_density_gluing (n i ℓ) = 0) ∧
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), S.torus_coordinate_gap u n (fun _ _ => ProjectiveKobayashiChain.o) i ≤ C
variable {S}
structure MetricLimitRealization (u : ℕ → ℕ) (v : S.HadamardAction) (pt : S.TorusCoordinateRealization → v.B) : Prop where
  surj : ∀ p, ∃ n, S.torus_sequence_condition u n ∧ pt n = p
  dist_eq_sqrt_sum_sq : ∀ n n', S.torus_sequence_condition u n → S.torus_sequence_condition u n' →
    Tendsto (S.torus_coordinate_gap u n n') (R.U : Filter ℕ) (𝓝 (dist (pt n) (pt n') ^ 2))
  invariant_siegel_family_comparison_2 : ∀ (g : ProjectiveVarieties_1) n, S.torus_sequence_condition u n →
    S.torus_sequence_condition u (fun i ℓ => g i • n i ℓ) ∧ g • pt n = pt fun i ℓ => g i • n i ℓ
  submodule_limit_compatibility : ∀ (x : S.X) y, S.SubmoduleLimitModel y x.1 →
    S.torus_sequence_condition u (fun i ℓ => (S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (((u i).factorization ℓ : ℝ≥0) • y i)) ∧
    v.ν x = pt fun i ℓ => (S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (((u i).factorization ℓ : ℝ≥0) • y i)
  tendsto_of_limit_model : ∀ (x : S.X) y n, S.SubmoduleLimitModel y x.1 → S.torus_sequence_condition u n → Tendsto (fun i =>
    (∑ ℓ ∈ ultrametric_theta_torsion_criterion (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) /
      (Real.log (u i) * (S.lam i : ℝ) ^ 2))
    (R.U : Filter ℕ) (𝓝 (v.modular_matrix_entry x (pt n)))
structure FilteredLimitComparison (u : ℕ → ℕ) (v : S.HadamardAction) : Prop where
  leading_derivative_estimate : ∀ (x z : S.X) y y' (ρ ρ' : ℕ → ℕ) (c : ℝ) (t : ℕ → ℚ) (ξ : ℝ≥0),
    S.SubmoduleLimitModel y x.1 → S.SubmoduleLimitModel y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), weighted_atlas_transform.is_bounded_integral_filtration (y i) (ρ i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y' i) (ρ' i) ∧
      (ρ i : ℝ) ≤ c * S.lam i ∧ (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|) →
    Tendsto (fun i => Real.log |(t i : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ξ) →
    Tendsto (fun i =>
        S.d.leading_derivative_estimate (y i) (y' i) (ρ i) (ρ' i) (t i) / ((S.lam i : ℝ) ^ 2 * Real.log (u i)))
      (R.U : Filter ℕ) (𝓝 (v.modular_matrix_entry x (v.ν (ξ • z))))
  col : ∀ (x z : S.X) y y' (c : ℕ) (e : ℝ), S.SubmoduleLimitModel y x.1 → S.SubmoduleLimitModel y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), weighted_atlas_transform.is_bounded_integral_filtration (y i) (c * S.lam i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y' i) (c * S.lam i) ∧
      S.d.profile_distance (y i) (y' i) ≤ e * ((S.lam i : ℝ) ^ 2 * Real.log (u i))) →
    ∀ n, v.modular_matrix_entry x n + v.modular_matrix_entry z n - e ≤ v.modular_matrix_entry (x ⊞ z) n
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
