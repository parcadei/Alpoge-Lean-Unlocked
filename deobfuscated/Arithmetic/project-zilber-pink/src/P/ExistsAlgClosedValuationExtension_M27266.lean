module
public import P.PointedFieldMatrixRelation_M17735
public import P.FullDataNonempty_M35659
public import P.ArithmeticBoundsGeneratedFamily_M52081
public import P.PairedBoundOfEightDvd_M80899

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

theorem PureSubobjectMap.exists_filtration_point {M : Fin_101.{0} ℚ} {T : Closed_1} (b : PureSubobjectMap M T) (hm : M.paired_integrals_eq_diagonal = 1) :
    ∃ filtration_point : M.F → T.X, Continuous filtration_point ∧ ∀ y : M.F, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.exists_uniform_valuation_bound_of_is_algebraic (-β) (b.disjoint_average_norm_dist_bounds (y.step β))) (filtration_point y).pt.1 := by
  exact T.exists_filtration_point (𝔏 := M.Sub Unit) hm b.disjoint_average_norm_dist_bounds (fun S => (b.pure S).1) fun S => (b.pure S).2

def PureSubobjectMap.exists_alg_closed_valuation_extension {M : Fin_101.{0} ℚ} {T : Closed_1} (b : PureSubobjectMap M T) (hm : M.paired_integrals_eq_diagonal = 1) : Place_1 (M.Sub Unit) where
  T := T
  pairing_singleton_eq_integral := hm
  disjoint_average_norm_dist_bounds := b.disjoint_average_norm_dist_bounds
  pure S := (b.pure S).1
  lift_value_eq S := (b.pure S).2
  B := Set.univ
  clo_100 := haveI : Nonempty T.X := ⟨(b.exists_filtration_point hm).choose 0⟩; NonemptyClosedConvexSet.exists_etale_algebra_of_polynomials
  filtration_point := (b.exists_filtration_point hm).choose
  point_mem_unit_carrier _ := trivial
  continuous_val_1 := (b.exists_filtration_point hm).choose_spec.1
  finite_range_condition := (b.exists_filtration_point hm).choose_spec.2

theorem Full_1.nonempty_dense_rational_place_system (Z : Full_1) : Nonempty DenseRationalPlaceSystem := by
  let D : ∀ ℓ : Nat.Primes, Z.Local_1 ℓ := fun ℓ => (Z.exists_chart_denominator_outside_prime ℓ.2).some
  let R : ∀ P : Nat.Primes, ResidueFieldSpecialization Z.rational_measure_action (D P).prime_measure_data_1 (prime_field_alg_closure P) :=
    fun P => (Full_1.Local_1.paired_bound_of_eight_dvd P (D P)).some
  have hm : Z.M.paired_integrals_eq_diagonal = 1 := Z.rational_measure_action.mass
  exact ⟨{ Z.rational_measure_action with
    prod := Z.prod
    dense := fun ι _ S ε hε => by
      have h : S ∈ Z.M.SubspaceDivisorData (configuration_submodules configuration_space.EventualResidueModel Z.F) ι := (Z.gen ι).symm ▸ Set.mem_univ S
      exact h ε hε
    pl := fun ℓ => (D ℓ).prime_measure_data_1.exists_alg_closed_valuation_extension hm
    pointwise_refl := fun _ => rfl
    exists_monic_annihilator_of_commute := fun ℓ => Full_1.Local_1.prime_condition_of_integral_family ℓ.2 (D ℓ)
    disjoint_average_norm_dist_bounds := fun ℓ => (D ℓ).prime_measure_data_1.disjoint_average_norm_dist_bounds
    pointwise_eq := fun _ _ => rfl
    prime_congruence_1 := fun ℓ _ _ S => (D ℓ).prime_measure_data_1.pure S
    prime_comparison_eq := fun ℓ _ _ _ _ => (D ℓ).prime_measure_data_1.sum_index_submodule
    local_lattice_map_eq_inf := fun ℓ _ _ _ _ => (D ℓ).prime_measure_data_1.comap
    local_subspace_map := fun ℓ _ _ _ _ => (D ℓ).prime_measure_data_1.map
    exists_universal_polynomial_system := fun ℓ => (D ℓ).act
    finite_set_identity_at_prime := fun ℓ g ι _ S => Full_1.Local_1.average_equivariant ℓ.2 (D ℓ) g S
    exists_prime_matrix := Z.arithmetic_bounds_generated_family D
    res := fun P => (R P).res
    red := fun P => (R P).red
    eventually_exists_bounded_ratio_multiplier_1 := fun P => (R P).eventually_exists_bounded_ratio_multiplier_1
    residue_mem_adjoin := fun P => (R P).residue_mem_adjoin
    specialize_action := fun P => (R P).specialize_action
    scalar_extension_subspace_comparison := fun P => (R P).scalar_extension_subspace_comparison
    relation_bound_map_int_matrix := fun P => (R P).relation_bound_map_int_matrix }⟩

theorem nonempty_dense_rational_places (m : ProjectiveImageCriterion) : Nonempty DenseRationalPlaceSystem :=
  let ⟨n⟩ := m.projective_measure_model.pointed_field_matrix_relation
  let ⟨p⟩ := n.configuration_measure_data_nonempty
  let ⟨z⟩ := p.full_data_nonempty
  z.nonempty_dense_rational_place_system

end Ari_102
