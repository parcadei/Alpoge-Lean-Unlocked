module
public import P.ValuationEstimateOfLocalCoordinates_M45997
public import P.IsIntegralOfPrimeLocalTests_M22940
public import P.RationalUltrascale_M69931

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.number_field_zeta_condition
open MetricCone

namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)

abbrev IteratedIdealBounds : Type := ℕ → S.A.M.Sub Unit

theorem exists_complete_valued_lattice_ultraproduct_1 :
    ∃ (N : Type) (_ : CompleteValuedLattice N), Nonempty (CompleteValuedLattice.UltraproductQuotient R.U (fun _ => S.A.M.Sub Unit) N) := by
  obtain ⟨N, ⟨U⟩⟩ := Fin_101.exists_complete_valued_lattice_ultraproduct_1 R.U (fun _ => S.A.M) _ fun _ => le_rfl
  exact ⟨_, inferInstance, ⟨U.submodule_ultraproduct_quotient Unit⟩⟩

def prime_measure_space : Type := S.exists_complete_valued_lattice_ultraproduct_1.choose

instance : CompleteValuedLattice S.prime_measure_space := S.exists_complete_valued_lattice_ultraproduct_1.choose_spec.choose

def exists_adic_ultraproduct_field : CompleteValuedLattice.UltraproductQuotient R.U (fun _ => S.A.M.Sub Unit) S.prime_measure_space :=
  S.exists_complete_valued_lattice_ultraproduct_1.choose_spec.choose_spec.some

abbrev exists_multiple_of_eigenvalue_mem : LatticeHom S.IteratedIdealBounds S.prime_measure_space := S.exists_adic_ultraproduct_field.cls

theorem submodule_transfer_sup (T T' : S.IteratedIdealBounds) : S.exists_multiple_of_eigenvalue_mem (T ⊔ T') = S.exists_multiple_of_eigenvalue_mem T ⊔ S.exists_multiple_of_eigenvalue_mem T' :=
  map_sup _ _ _

theorem class_inf (T T' : S.IteratedIdealBounds) : S.exists_multiple_of_eigenvalue_mem (T ⊓ T') = S.exists_multiple_of_eigenvalue_mem T ⊓ S.exists_multiple_of_eigenvalue_mem T' :=
  map_inf _ _ _

def differential_elimination_bound (T : S.prime_measure_space) : S.IteratedIdealBounds := (S.exists_adic_ultraproduct_field.surj T).choose

theorem eigenvalue_multiple_right_inverse (T : S.prime_measure_space) : S.exists_multiple_of_eigenvalue_mem (S.differential_elimination_bound T) = T :=
  (S.exists_adic_ultraproduct_field.surj T).choose_spec

def compatible_add_and_sub (y : ℕ → S.A.M.F) (i : ℕ) : S.A.M.F := (S.lam i : ℝ≥0)⁻¹ • y i

def exists_map_of_aeval_eq_zero_iff (x : S.X) : Mri_100 S.prime_measure_space := S.exists_adic_ultraproduct_field.uniform_bound_of_projective_generators (S.compatible_add_and_sub (S.rep x))

structure IsTerm (T : S.IteratedIdealBounds) : Prop where
  word : ∀ i, S.A.GeneratedSublattice (T i)
  deg : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i)

def ideal_bound_term (T : S.IteratedIdealBounds) (i : ℕ) : S.A.M.F :=
  ((S.lam i : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top (T i)).represents_ultralimit_scalar_action (-(⌊(S.lam i : ℝ) * Fin_101.eta_100 (T i)⌋ : ℤ))

open Classical in
def is_algebraic_of_mem_adjoin_1 (T : S.IteratedIdealBounds) : S.X := if h : ∃ x : S.X, S.SubmoduleLimitModel (S.ideal_bound_term T) x.1 then h.choose else 0

def coefficient_bound_of_algebraic_independence (T : S.IteratedIdealBounds) : ℝ := exists_pointwise_ultrafilter_limit R.U fun i => S.d.deg (T i) / (S.lam i * R.J i)

abbrev P₀ (R : UltrafilterScale) : PadicComplexValuation := .inf (u₀ R)

def point_pair_value (x z : S.X) : ℝ := S.valuation_estimate_of_local_coordinates.modular_matrix_entry (P₀ R) x (S.valuation_estimate_of_local_coordinates.ν (P₀ R) z)

def subspace_weight (z : S.X) (T : S.IteratedIdealBounds) : ℝ := S.coefficient_bound_of_algebraic_independence T + S.point_pair_value (S.is_algebraic_of_mem_adjoin_1 T) z

def ultrafilter_bounded (z : S.X) (T : S.IteratedIdealBounds) : Prop := S.IsTerm T ∧ S.subspace_weight z T = 0

def exists_padic_embedding (T T' : S.IteratedIdealBounds) : ℝ :=
  exists_pointwise_ultrafilter_limit R.U fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.prime_local_discrepancy ℓ (T i) (T' i)) / (S.lam i * R.J i)

def subobject_comparison_value (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ *
    ((S.A.pl ℓ).T.rel (S.A.disjoint_average_norm_dist_bounds ℓ U)
      ((S.A.pl ℓ).T.exists_group_factorization (φ * m.factorization ℓ) (S.A.disjoint_average_norm_dist_bounds ℓ U'))).toReal

def sum_nat_abs_coeff_le (u : ℕ → ℕ) (g : ℝ) (T T' : S.IteratedIdealBounds) : ℝ :=
  exists_pointwise_ultrafilter_limit R.U fun i => S.subobject_comparison_value (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)

abbrev coordinate_neighborhood : Type := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.Sub Unit

structure IdealTermConvergence (T : S.IteratedIdealBounds) (V : S.coordinate_neighborhood) : Prop where
  tm : S.IsTerm T
  mab_100 : Tendsto (fun p : ℕ × Nat.Primes => Con_101.is_term_conditional_prod (S.A.red p.2 (T p.1)) (V p))
    R.prime_scale_filter (𝓝 0)

end ResidueDerivationData

def filtration_pair_condition_1 {L : Type*} [CompleteValuedLattice L] (y y' : Mri_100 L) : Prop :=
  ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a

end Ari_102.number_field_zeta_condition
