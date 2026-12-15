import P.AdmissiblePairOfWeightNonpos_M74285
import P.FiltrationEstimateOfIndep_M32113

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

namespace modular_lifting_condition
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} {η : ℝ} {l : ℝ≥0} {n : ℕ}

theorem scaled_filtration_equivariant_le (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (L : FiltrationBreakpoints D η l) (i : Fin n) :
    EquivariantFiltrationAssignment (fun A : characteristic_locus → ZMod (p ^ n) => scale_tolerance η l • (L.G (n - i)).up n A) ∧
      Le (fun A : characteristic_locus → ZMod (p ^ n) => scale_tolerance η l • (L.G (n - i)).up n A) fun A => scale_tolerance η l • witt_lift_matrix_condition W A := by
  obtain ⟨equivariant_filtration_assignment_of_approx, -, le, -⟩ := Num_100.lifted_filtration_properties h (L.good (n - i)) (Nat.sub_le n i)
  exact ⟨⟨fun g E hE => by rw [smul_comm, equivariant_filtration_assignment_of_approx.eqv g E hE], fun E hE => (equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift E hE).smul _⟩, le.smul _⟩

theorem truncated_geometric_transform_equiv (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (L : FiltrationBreakpoints D η l) : Eqv (truncated_geometric_transform L n) := fun g E hE => by
  rw [truncated_geometric_transform, truncated_geometric_transform, smul_finset_sum_character_1]
  exact finset_sum_character_congr_1 fun i _ => (scaled_filtration_equivariant_le h L i).1.eqv g _ (((joint_iff_marginals_and_independence (E := fun i ω => E ω i)).1 hE).1 i)

theorem truncated_transform_affine_formula (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (L : FiltrationBreakpoints D η l) : Le (truncated_geometric_transform L n) fun E => scale_tolerance η l • witt_lift_matrix_condition W E :=
    fun E E' hE => by
  have encard_bounded_polynomial_pairs_le : siegel_uniformization_1 fun ω (i : Fin n) => (E ω i, E' ω i) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv hE (Equiv.arrowProdEquivProdArrow _ _ _).symm
  obtain ⟨eventually_norm_sub_fderiv_le_second_variable, ind⟩ := (joint_iff_marginals_and_independence (E := fun i ω => (E ω i, E' ω i))).1 encard_bounded_polynomial_pairs_le
  have one := fun i => uniform_pair_iff.1 (eventually_norm_sub_fderiv_le_second_variable i)
  have exists_full_root_presentation := fun i => ModularMeasure_3.shift (one i).1 (one i).2.2 (ModularMeasure_3.random_variable_relation_refl (fun ω => E' ω i))
  beta_reduce
  rw [valuation_condition_joint_eq_sum (W := W) (e := fun i ω => E' ω i) (uniform_pair_iff.1 hE).2.1 Finset.univ (Z := E')
    fun ω ω' => by simp [funext_iff]]
  have split : ∀ A : characteristic_locus → Fin n → ZMod (p ^ n), (∀ i, siegel_uniformization_1 (fun ω => A ω i) ∧ Indep (fun ω => A ω i) (fun ω => E' ω i) ∧
      observable_relation (fun ω => A ω i) fun ω => (E ω i, E' ω i)) →
      truncated_geometric_transform L n A ⊞₂ scale_tolerance η l • prime_power_fiber_scaling_finset_sum Finset.univ (fun i => witt_lift_matrix_condition W fun ω => E' ω i) =
        prime_power_fiber_scaling_finset_sum Finset.univ fun i : Fin n => scale_tolerance η l • (L.G (n - i)).up n (fun ω => A ω i) ⊞₂ scale_tolerance η l • witt_lift_matrix_condition W fun ω => E' ω i :=
    fun A hA => by
    have hx := fun i => (scaled_filtration_equivariant_le h L i).1.eqv.exists_base_coordinates_of_galois_stable_line (hA i).1
    have hV := fun i => bounded_parameter_set_of_loc (W := W) (one i).2.1.1
    refine sum_character_add_smul ind (fun i => ⟨(scaled_filtration_equivariant_le h L i).1.preserved_under_nonneg_shift _ (hA i).1, (hx i).mono (hA i).2.2⟩)
      (fun i => ⟨mem_polar_cone_of_local (one i).2.1.1, (hV i).mono (ModularMeasure_3.coordinate_pair_relation _ _)⟩) (fun i => ?_) _
    exact (indep_sum_polar_properties (hA i).2.1 ((scaled_filtration_equivariant_le h L i).1.preserved_under_nonneg_shift _ (hA i).1) (hx i) (hV i)).2 (mem_polar_cone_of_local (one i).2.1.1)
  rw [split (fun ω => E ω + E' ω) fun i => ⟨(exists_full_root_presentation i).1, (exists_full_root_presentation i).2, fun _ _ e => by
      simp only [Prod.mk.injEq] at e; simp only [Pi.add_apply, e.1, e.2]⟩,
    split E fun i => ⟨(one i).1, (one i).2.2, ModularMeasure_3.observable_relation_prime_power_zero_one _ _⟩]
  exact finset_sum_character_congr_1 fun i _ => independent_shift_identity (scaled_filtration_equivariant_le h L i).1.eqv (scaled_filtration_equivariant_le h L i).2 (one i).1 (one i).2.2 id

end modular_lifting_condition

theorem modular_lifting : modular_lifting_condition := by
  intro p _ _ W _ n l θ R t J η D L q _ ch I _ h _ _ hI E hE hind
  have names : observable_relation (fun ω (i : Fin n) => ch.X i ω) (fin_110 I) := fun ω ω' e => funext fun i => by
    have := congrFun e ⟨ch.name i, hI i i.2⟩
    show ((ω (ch.name i) : ℕ) : ZMod (q i)) = ((ω' (ch.name i) : ℕ) : ZMod (q i))
    rw [show ω (ch.name i) = ω' (ch.name i) from this]
  refine (dist_eq_zero.2 ?_).le
  exact independent_shift_identity (modular_lifting_condition.truncated_geometric_transform_equiv h L) (modular_lifting_condition.truncated_transform_affine_formula h L) hE (hind.mono (ModularMeasure_3.random_variable_relation_refl E) names)
    fun z i => (((z i).val : ℤ) : ZMod (p ^ n))

end w_arith.E.PrimePowerResidues
