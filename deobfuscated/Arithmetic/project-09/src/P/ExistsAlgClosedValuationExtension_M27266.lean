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
      IsLUB (Set.range fun β : ℝ => T.exists_uniform_valuation_bound_of_is_algebraic (-β) (b.disjoint_average_norm_dist_bounds (y.step β))) (filtration_point y).pt.1 :=
  T.exists_filtration_point (𝔏 := M.Sub Unit) hm b.disjoint_average_norm_dist_bounds (fun S => (b.pure S).1) fun S => (b.pure S).2

def PureSubobjectMap.exists_alg_closed_valuation_extension {M : Fin_101.{0} ℚ} {T : Closed_1} (b : PureSubobjectMap M T) (hm : M.paired_integrals_eq_diagonal = 1) : Place_1 (M.Sub Unit) where
  T := T
  pairing_singleton_eq_integral := hm
  disjoint_average_norm_dist_bounds := b.disjoint_average_norm_dist_bounds
  pure S := (b.pure S).1
  lift_value_eq S := (b.pure S).2
  B := Set.univ
  clo_100 := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨ProjectiveKobayashiChain.o, trivial⟩⟩
  filtration_point := (b.exists_filtration_point hm).choose
  point_mem_unit_carrier _ := trivial
  continuous_val_1 := (b.exists_filtration_point hm).choose_spec.1
  finite_range_condition := (b.exists_filtration_point hm).choose_spec.2

theorem Full_1.nonempty_dense_rational_place_system (Z : Full_1) : Nonempty DenseRationalPlaceSystem := by
  have D : ∀ ℓ : Nat.Primes, Z.Local_1 ℓ := fun ℓ => (Z.exists_chart_denominator_outside_prime ℓ.2).some
  have r : ∀ P : Nat.Primes, ResidueFieldSpecialization Z.rational_measure_action (D P).prime_measure_data_1 (prime_field_alg_closure P) :=
    fun P => ((D P).paired_bound_of_eight_dvd P).some
  exact ⟨{
    toNormalizedMeasureAction := Z.rational_measure_action
    prod := Z.prod
    dense := fun ι _ S => (Z.gen ι).ge (Set.mem_univ S)
    pl := fun ℓ => (D ℓ).prime_measure_data_1.exists_alg_closed_valuation_extension Z.rep.mass
    pointwise_refl := fun _ => rfl
    exists_monic_annihilator_of_commute := fun ℓ => (D ℓ).prime_condition_of_integral_family ℓ.2
    disjoint_average_norm_dist_bounds := fun ℓ => (D ℓ).prime_measure_data_1.disjoint_average_norm_dist_bounds
    pointwise_eq := fun _ _ => rfl
    prime_congruence_1 := fun ℓ => (D ℓ).prime_measure_data_1.pure
    prime_comparison_eq := fun ℓ => (D ℓ).prime_measure_data_1.sum_index_submodule
    local_lattice_map_eq_inf := fun ℓ => (D ℓ).prime_measure_data_1.comap
    local_subspace_map := fun ℓ => (D ℓ).prime_measure_data_1.map
    exists_universal_polynomial_system := fun ℓ => (D ℓ).act
    finite_set_identity_at_prime := fun ℓ g _ _ S => (D ℓ).average_equivariant ℓ.2 g S
    exists_prime_matrix := Z.arithmetic_bounds_generated_family D
    res := fun P => (r P).res
    red := fun P => (r P).red
    eventually_exists_bounded_ratio_multiplier_1 := fun P => (r P).eventually_exists_bounded_ratio_multiplier_1
    residue_mem_adjoin := fun P => (r P).residue_mem_adjoin
    specialize_action := fun P => (r P).specialize_action
    scalar_extension_subspace_comparison := fun P => (r P).scalar_extension_subspace_comparison
    relation_bound_map_int_matrix := fun P => (r P).relation_bound_map_int_matrix }⟩

theorem nonempty_dense_rational_places (m : ProjectiveImageCriterion) : Nonempty DenseRationalPlaceSystem :=
  let ⟨m'⟩ := m.projective_measure_model.pointed_field_matrix_relation
  let ⟨P⟩ := m'.configuration_measure_data_nonempty
  let ⟨Z⟩ := P.full_data_nonempty
  Z.nonempty_dense_rational_place_system

end Ari_102
