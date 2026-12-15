module
public import P.EquivariantPrimeFamilyBound_M08845

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteIncidence
open Finset FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

abbrev BoundedLieFiltration (J : Type) (x : ℕ) := J ⊕ PrimitiveIdempotentData x × J × Bool
abbrev uniform_lie_comparison (J : Type) (x w : ℕ) := J × (period_block_projection x w ⊕ HomogeneousMonomialCircuit x w) ⊕ Bool × BoundedLieFiltration J x
abbrev binary_lie_comparison_property (J T : Type) (x w : ℕ) := PrimitiveIdempotentData x × weighted_index_family J T x w ⊕ Bool × BoundedLieFiltration J x
abbrev adjoint_orbit_functions (J PrimeAdicLiftingHypotheses T : Type) (x w : ℕ) := (finite_pair_index J PrimeAdicLiftingHypotheses x w ⊕ uniform_lie_comparison J x w) ⊕ binary_lie_comparison_property J T x w
abbrev theta_pair_condition (J : Type) (x : ℕ) := Option (arithmetic_compatibility_of_three_comparisons x) × J ⊕ PrimitiveIdempotentData x × J × finite_index_bound_2 (x + 1)
abbrev NormalizedWeightCoordinates (J PrimeAdicLiftingHypotheses : Type) (x : ℕ) :=
  (J × (Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ J × CompatibleLevelCorrespondences x) ⊕ PrimitiveIdempotentData x × J × finite_index_bound_2 (x + 1) ⊕ Bool × BoundedLieFiltration J x ⊕ Bool × BoundedLieFiltration J x

variable {x w D i s u m : ℕ} {p : MonomialParameters} {J PrimeAdicLiftingHypotheses T T' : Type} [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype T] [Fintype T']
  (A : finite_window x w) (CompatibleTorsionAction : finite_index_family_3 J PrimeAdicLiftingHypotheses T x w) (exists_unique_adic_variable_lift : PrimeAdicLiftingHypotheses ↪ T) (em : CompatibleLevelCorrespondences x ↪ Fin w) (e : (Option (arithmetic_compatibility_of_three_comparisons x) ⊕ PrimitiveIdempotentData x) ⊕ T ↪ T')

def lie_filtration_coordinate (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (m : J → CompatibleLevelCorrespondences x → F) (q : Bool × BoundedLieFiltration J x) : F :=
  q.2.elim (fun j => m j (.inl (.inl q.1)) * c j (.inl false)) fun _ => 0
def exists_common_number_field_1 (Y : PrimitiveIdempotentData x → weighted_index_family J T x w → F) (q : Bool × BoundedLieFiltration J x) : F :=
  q.2.elim (fun _ => 0) fun r => Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl true)) *
    Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl false))
def differential_height_data_of_coordinates_1 (z : finite_pair_index J PrimeAdicLiftingHypotheses x w → F) (a : uniform_lie_comparison J x w → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top ((fun q => a (.inr q)) = lie_filtration_coordinate (fun j k => z (.inl (j, .inl k))) fun j k => a (.inl (j, .inl (.inl k))))
def assemble_coefficient_data (z : finite_pair_index J PrimeAdicLiftingHypotheses x w → F) (a : uniform_lie_comparison J x w → F) : DifferentialHeightData :=
  differential_height_data_of_coordinates_1 z a * constraint_indicator_product A (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    (fun j q => z (.inr (q.1, j, q.2))) fun j k => a (.inl (j, k))
def galois_double_theta_translate (z : adjoint_orbit_functions J PrimeAdicLiftingHypotheses T x w → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top ((fun q => z (.inr (.inr q))) = exists_common_number_field_1 fun κ k => z (.inr (.inl (κ, k)))) *
    (differential_height_data_of_coordinates_1 (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
      RootedDirectionSystem A CompatibleTorsionAction (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2))))) (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) fun κ k => z (.inr (.inl (κ, k))))
def theta_pair_coordinate (z : adjoint_orbit_functions J PrimeAdicLiftingHypotheses T x w → F) (q : theta_pair_condition J x × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  q.1.elim (fun o => auxiliary_quartic_bounds exists_unique_adic_variable_lift em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) o.1 (o.2, q.2)) fun κ => z (.inr (.inl (κ.1, κ.2, q.2)))
def commute_or_bounded_common_multiple (z : adjoint_orbit_functions J PrimeAdicLiftingHypotheses T x w → F) : theta_pair_condition J x × ((Bool ⊕ T') ⊕ Fin w) → F :=
  exists_common_support e (Sum.map Prod.fst Prod.fst) (theta_pair_coordinate exists_unique_adic_variable_lift em z)
def orbit_function_of_coordinates : NormalizedWeightCoordinates J PrimeAdicLiftingHypotheses x → adjoint_orbit_functions J PrimeAdicLiftingHypotheses T x w :=
  Sum.elim (Sum.elim (fun q => .inl (.inl (.inl (q.1, .inl q.2)))) fun q => .inl (.inr (.inl (q.1, .inl (.inl q.2)))))
    (Sum.elim (fun q => .inr (.inl (q.1, q.2, .inl (.inl true))))
      (Sum.elim (fun q => .inl (.inr (.inr q))) fun q => .inr (.inr q)))

lemma integral_realization_of_orbit_coordinates (z : adjoint_orbit_functions J PrimeAdicLiftingHypotheses T x w → F) : IntegralFieldRealization (commute_or_bounded_common_multiple exists_unique_adic_variable_lift em e z) = differential_height_data_of_coordinates exists_unique_adic_variable_lift em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) fun κ k => z (.inr (.inl (κ, k))) :=
  integral_split_product e (theta_pair_coordinate exists_unique_adic_variable_lift em z)

lemma weight_coordinate_eq_mul (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (m : J → CompatibleLevelCorrespondences x → F) (b : Bool) :
    wt (fun j => lie_filtration_coordinate c m (b, j)) = wt fun j => m j (.inl (.inl b)) * c j (.inl false) := by
  rw [differential_height_block_diagonal]
  exact (congrArg _ weight_zero_1).trans (add_zero _)
private lemma mul_eq_one_iff_both_eq_one {a b : F} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  revert a b
  decide

lemma weight_family_eq_sum (Y : PrimitiveIdempotentData x → weighted_index_family J T x w → F) (b : Bool) : wt (fun j => exists_common_number_field_1 Y (b, j)) = ∑ κ, trace_square_real_le (Y κ) b := by
  rw [differential_height_block_diagonal, show (fun j => exists_common_number_field_1 Y (b, Sum.inl j)) = fun _ => 0 from rfl, weight_zero_1, zero_add, differential_height_finset_prod]
  refine Finset.sum_congr rfl fun κ _ => ?_
  simp only [wt, trace_square_real_le, exists_common_number_field_1, Sum.elim_inr, mul_eq_one_iff_both_eq_one]

variable {A}
lemma assembled_diagonal_condition (h0 : relation_supported_on A) (h1 : coefficient_order_condition A) (h2 : monomial_support_condition A D i p) :
    finite_family_count_condition D i p (card J) 0 (fun z : finite_pair_index J PrimeAdicLiftingHypotheses x w → F => IntegralFieldRealization (fun j => z (.inl j)) *
      algebraic_independent_of_adjoin_eq_top (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) (assemble_coefficient_data A) fun _ a c => wt fun j => a (.inr (c, j)) := by
  refine filtration_indicator_bound (f' := fun (z : finite_pair_index J PrimeAdicLiftingHypotheses x w → F) (a : J × (period_block_projection x w ⊕ HomogeneousMonomialCircuit x w) → F) => constraint_indicator_product A (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    (fun j q => z (.inr (q.1, j, q.2))) fun j k => a (j, k))
    (g := fun (z : finite_pair_index J PrimeAdicLiftingHypotheses x w → F) (a : J × (period_block_projection x w ⊕ HomogeneousMonomialCircuit x w) → F) => lie_filtration_coordinate (fun j k => z (.inl (j, .inl k))) fun j k => a (j, .inl (.inl k))) ?_
  refine masked_coefficient_pair_identity fun z => ?_
  refine (exists_independent_lifting_coefficients h0 h1 h2 (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    fun j q => z (.inr (q.1, j, q.2))).congr (fun _ => ?_) fun _ k => ?_
  · simp only [LevelCorrespondenceLifting, prod_indicator_eq_indicator_forall]
    congr 1
    exact indicator_congr ⟨fun h j k => h (j, k), fun h q => h q.1 q.2⟩
  · simp only [weight_coordinate_eq_mul]
    exact sum_curry_eq_sum fun v => algebraic_independent_of_adjoin_eq_top ((fun b => wt fun j => v j (exists_unimodular_of_eval_independent b) * z (.inl (j, .inl (.inl false)))) = k) *
      constraint_indicator_product A _ _ _ v

lemma primitive_idempotent_card_bound (h1 : coefficient_order_condition A) (hA : ∀ b y, LieSupportProjector i (i + 1) (A b y) ∧ isi_100 D (A b y) ≤ 2 ^ (2 * s))
    (h3 : monomial_parameter_condition_1 CompatibleTorsionAction D (i + 1) p u m) :
    finite_family_count_condition D (i + 1) p (card (PrimitiveIdempotentData x) * u) (card J * (2 * s) + card (PrimitiveIdempotentData x) * m)
      (fun z : (finite_pair_index J PrimeAdicLiftingHypotheses x w → F) × (uniform_lie_comparison J x w → F) => assemble_coefficient_data A z.1 z.2)
      (fun z a => galois_double_theta_translate A CompatibleTorsionAction (Sum.elim (Sum.elim z.1 z.2) a) * IntegralFieldRealization (commute_or_bounded_common_multiple exists_unique_adic_variable_lift em e (Sum.elim (Sum.elim z.1 z.2) a)))
      fun _ a c => wt fun j => a (.inr (c, j)) := by
  simp only [galois_double_theta_translate, integral_realization_of_orbit_coordinates, mul_assoc]
  refine filtration_indicator_bound (f' := fun (z : (finite_pair_index J PrimeAdicLiftingHypotheses x w → F) × (uniform_lie_comparison J x w → F)) (a : PrimitiveIdempotentData x × weighted_index_family J T x w → F) => differential_height_data_of_coordinates_1 z.1 z.2 *
    (RootedDirectionSystem A CompatibleTorsionAction (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.1 (.inl (j, .inr k)))
      (fun j q => z.1 (.inr (q.1, j, q.2))) (fun j k => z.2 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inr k)))
      (fun κ k => a (κ, k)) *
      differential_height_data_of_coordinates exists_unique_adic_variable_lift em (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inl k))) fun κ k => a (κ, k)))
    (g := fun (_ : (finite_pair_index J PrimeAdicLiftingHypotheses x w → F) × (uniform_lie_comparison J x w → F)) (a : PrimitiveIdempotentData x × weighted_index_family J T x w → F) => exists_common_number_field_1 fun κ k => a (κ, k)) ?_
  refine masked_coefficient_pair_identity fun z => ?_
  have h := family_count_mul (m' := 0) (family_count_of_projector_bound CompatibleTorsionAction exists_unique_adic_variable_lift em (c := fun j k => z.1 (.inl (j, .inl k)))
    (y := fun j k => z.1 (.inl (j, .inr k))) (t := fun j q => z.1 (.inr (q.1, j, q.2))) h1 hA h3
    fun j k => z.2 (.inl (j, k))) (fun _ => differential_height_data_of_coordinates_1 z.1 z.2) (fun _ => is_admissible_scalar.f670928 (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _))
    fun _ => (integral_bound_le_one _).trans (by norm_num)
  refine (h.mono le_rfl (zero_add _).le).congr (fun _ => rfl) fun _ k => ?_
  simp only [weight_family_eq_sum]
  exact sum_curry_eq_sum fun Y => algebraic_independent_of_adjoin_eq_top ((fun b => ∑ κ, trace_square_real_le (Y κ) b) = k) * (differential_height_data_of_coordinates_1 z.1 z.2 *
    (RootedDirectionSystem A CompatibleTorsionAction _ _ _ _ _ Y * differential_height_data_of_coordinates exists_unique_adic_variable_lift em _ _ Y))

lemma lifted_coordinate_compatibility (z z' : adjoint_orbit_functions J PrimeAdicLiftingHypotheses T x w → F) (h : (fun q => z (orbit_function_of_coordinates q)) = fun q => z' (orbit_function_of_coordinates q)) :
    (∀ j, commute_or_bounded_common_multiple exists_unique_adic_variable_lift em e z (j, .inl (.inl true)) = commute_or_bounded_common_multiple exists_unique_adic_variable_lift em e z' (j, .inl (.inl true))) ∧
    ∀ c j, z (.inl (.inr (.inr (c, j)))) = z' (.inl (.inr (.inr (c, j)))) ∧
      z (.inr (.inr (c, j))) = z' (.inr (.inr (c, j))) := by
  have H := congrFun h
  refine ⟨fun j => ?_, fun c j => ⟨H (.inr (.inr (.inl (c, j)))), H (.inr (.inr (.inr (c, j))))⟩⟩
  rcases j with ⟨_ | r, j⟩ | κ
  · exact H (.inl (.inl (j, .inl true)))
  · exact H (.inl (.inr (j, .inl r)))
  · exact H (.inr (.inl κ))

end
end Ari_102.PolynomialEliminationData.FiniteIncidence
