import P.PolynomialAtlasHypotheses_M38138
import P.FilteredSpanBound_M60705
import P.ArithmeticFunctionFamilyOfIntertwining_M16955
import P.FiniteRelationWitnesses_M29448
import P.ExistsUniformTraceBound_M44118
import P.MemIffSupportWeightLe_M28137

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.G
open Ari_102
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (ModularDivisibilityData shear_residue_pairs paired_coordinate_weights analytic_relation_fraction transform_germ_unique polynomial_expression_bound_map_of_monomials elliptic_quotient_parameter Ari_100 exists_bounded_eliminant_of_invariant_family exists_field_extension_of_integral HomogeneousEliminationData TranslatedThresholdFamily measurable_quotient_parameter)

namespace PrimeResidueFields

section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [CompleteValuedLattice L] (C : Fin_102 Ω L) {F : B → Set Ω}

theorem cell_finite_inter (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cell_univ
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert, C.cell_inter _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih,
      Finset.inf_insert]

theorem cell_finite_union (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cell_empty
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert, C.cell_union _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih,
      Finset.sup_insert]

variable [Fintype B]

theorem le_cell_forall_iff_1 (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_finite_inter C hF]
  simp

theorem cell_exists_le_iff (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_finite_union C hF]
  simp
end Finite

section DifferentialExactness
variable {B : Type} [Fintype B] [DecidableEq B] (β : B) (ω : Ari_100 B)

theorem single_pair_eq_elliptic_parameter : polynomial_expression_bound_map_of_monomials (Pi.single β 1) (Pi.single β 1) ω = elliptic_quotient_parameter ω β := by
  simp [polynomial_expression_bound_map_of_monomials, elliptic_quotient_parameter, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]

theorem zero_single_eq_second_coordinate : polynomial_expression_bound_map_of_monomials 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [polynomial_expression_bound_map_of_monomials, Pi.single_apply, apply_ite NNReal.toReal]

theorem linear_map_eq_sum_matrix_units : polynomial_expression_bound_map_of_monomials 0 1 ω = ∑ β, (ω β).2 := by
  simp [polynomial_expression_bound_map_of_monomials]

theorem measurable_set_le_elliptic_parameter (a : ℝ) : MeasurableSet {ω : Ari_100 B | a ≤ elliptic_quotient_parameter ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp measurable_quotient_parameter)
theorem measurable_nonnegative_coordinate : MeasurableSet {ω : Ari_100 B | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)
end DifferentialExactness

section Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem nonempty_filtered_generators_of_pos (hι : Nonempty ι) (h_linIndep_45 : ∀ l, 0 < dep l) : Nonempty (FilteredNilpotentGenerators dep) :=
  ⟨⟨(hι.some, 0), h_linIndep_45 hι.some⟩⟩

theorem prime_index_count_eq_card (T : Finset ι) : o097893 dep T = (exists_field_extension_of_integral dep T).card := by
  unfold o097893 exists_field_extension_of_integral FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain
  congr 1
  exact Finset.filter_congr_decidable _ _ _

theorem le_ultrascale_filtration {L : Type} [Lattice L] (s : RationalUltrascale) {V : Type} [Zero V] (f : WeightedResidueData dep V → L)
    (hB : Nonempty (FilteredNilpotentGenerators dep)) (S : L) :
    S ≤ (RationalUltrascale.M dep s (V := V)).eval f ↔ ∀ β, S ≤ (RationalUltrascale.generator_lattice_pairs dep s β).eval f := by
  have hmem : ∀ β : FilteredNilpotentGenerators dep, β ∈ (Finset.univ : Finset (FilteredNilpotentGenerators dep)).toList :=
    fun β => Finset.mem_toList.2 (Finset.mem_univ β)
  unfold RationalUltrascale.M
  split
  next h =>
    have := hmem hB.some
    rw [h] at this
    exact absurd this List.not_mem_nil
  next β₀ l h =>
    rw [BoundedLatticePairs.le_combined_eval_iff]
    simp only [List.forall_mem_map]
    constructor
    · rintro ⟨h0, hl⟩ β
      have hβ := hmem β
      rw [h] at hβ
      rcases List.mem_cons.1 hβ with rfl | hβ
      exacts [h0, hl β hβ]
    · intro H
      exact ⟨H β₀, fun β _ => H β⟩
end Blocks

section Atoms
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : number_field_zeta_condition.IndependentSum W n} {κ : ℝ}

omit [Fact p.Prime] in
theorem normalized_coordinates_mem_adjoin (y : ι → ZMod (p ^ n)) (E : NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)) :
    exists_fraction_of_adjoin_eq dep y E = shear_residue_pairs (fun β : FilteredNilpotentGenerators dep => ((y β.1.1).val : ℤ)) E := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
  funext ⟨β, b⟩
  cases b
  · show E (β, false) + y β.1.1 • E (β, true) = E (β, false) + (((y β.1.1).val : ℤ) : ZMod (p ^ n)) • E (β, true)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rfl

theorem term_eq_of_weight_eq (s t : FilteredNilpotentGenerators dep → ℝ≥0) : wt dep (n := n) s t = paired_coordinate_weights n (transform_germ_unique dep) s t := rfl

variable {E : NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)} (d : ModularDivisibilityData ζ κ (transform_germ_unique dep) E) (σ : ℝ)

include d in
theorem configuration_reindex_1 (x : WeightedResidueData dep (ι → ZMod (p ^ n))) : independent_residue_weight ζ E σ x =
    d.exists_iterate_stable_prime_subset.Y (fun β => ((x.y β.1.1).val : ℤ)) x.s x.t (x.β * σ) := by
  unfold independent_residue_weight
  rw [normalized_coordinates_mem_adjoin, term_eq_of_weight_eq]
  rfl

theorem exists_fraction_bound (s t : FilteredNilpotentGenerators dep → ℝ≥0) (c : ℝ) :
    independent_residue_weight ζ E σ ⟨0, s, t, c⟩ = d.exists_iterate_stable_prime_subset.C.cell {ω | c * σ ≤ polynomial_expression_bound_map_of_monomials s t ω} := by
  rw [configuration_reindex_1 d, ← d.exists_iterate_stable_prime_subset.value_zero_eq_one]
  congr 1
  funext β
  simp

theorem quotient_cell_shift (β : FilteredNilpotentGenerators dep) (α : ℝ) :
    independent_residue_weight ζ E σ (RationalUltrascale.compact_chart_density_gluing dep β α) = d.exists_iterate_stable_prime_subset.C.cell {ω | α * σ ≤ elliptic_quotient_parameter ω β} := by
  simp only [RationalUltrascale.compact_chart_density_gluing, exists_fraction_bound d, single_pair_eq_elliptic_parameter]

theorem cell_eq_nonnegative_halfspace (β : FilteredNilpotentGenerators dep) :
    independent_residue_weight ζ E σ ⟨0, 0, Pi.single β 1, 0⟩ = d.exists_iterate_stable_prime_subset.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [exists_fraction_bound d, zero_single_eq_second_coordinate, zero_mul]

variable {σ} {s : RationalUltrascale} {P : HomogeneousEliminationData} (hB : Nonempty (FilteredNilpotentGenerators dep)) (hA : P.A = s.A * σ) (hN : P.N = s.N * σ)
  (hΔ : P.Δ = s.ε * P.N)
include hB hA in
theorem eval_prime_model : (RationalUltrascale.M dep s (V := ι → ZMod (p ^ n))).eval (independent_residue_weight ζ E σ) = d.exists_iterate_stable_prime_subset.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := le_cell_forall_iff_1 d.exists_iterate_stable_prime_subset.C (S := S) fun β => (measurable_set_le_elliptic_parameter (B := FilteredNilpotentGenerators dep) β P.A).inter (measurable_nonnegative_coordinate β)
  simp only [d.exists_iterate_stable_prime_subset.C.cell_inter _ _ (measurable_set_le_elliptic_parameter _ _) (measurable_nonnegative_coordinate _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  rw [le_ultrascale_filtration s _ hB]
  simp only [RationalUltrascale.generator_lattice_pairs, BoundedLatticePairs.eval_inf, BoundedLatticePairs.eval_atom_1, le_inf_iff, quotient_cell_shift d, cell_eq_nonnegative_halfspace d, hA]

include hB hA hN hΔ
theorem eval_polynomial_atlas : (RationalUltrascale.Pol_101 dep s (V := ι → ZMod (p ^ n))).eval (independent_residue_weight ζ E σ) = d.exists_iterate_stable_prime_subset.Pol_101 P := by
  have h_measurable_44 : MeasurableSet {ω : Ari_100 (FilteredNilpotentGenerators dep) | ∃ β, P.A + P.Δ ≤ elliptic_quotient_parameter ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => measurable_set_le_elliptic_parameter β _
  have h_measurable_22 : MeasurableSet {ω : Ari_100 (FilteredNilpotentGenerators dep) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut : independent_residue_weight ζ E σ (RationalUltrascale.mat_100 dep s 1 1) = d.exists_iterate_stable_prime_subset.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [RationalUltrascale.mat_100, exists_fraction_bound d, one_mul, hN]
    congr 1
    ext ω
    simp [polynomial_expression_bound_map_of_monomials]
  have scale : (s.A + s.ε * s.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [RationalUltrascale.Pol_101, BoundedLatticePairs.eval_inf, eval_prime_model d hB hA, TranslatedThresholdFamily.Pol_101, HomogeneousEliminationData.prime_function_set,
    d.exists_iterate_stable_prime_subset.C.cell_inter _ _ P.measurable_set_arithmetic_family (h_measurable_44.union h_measurable_22), d.exists_iterate_stable_prime_subset.C.cell_union _ _ h_measurable_44 h_measurable_22]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right' (cell_exists_le_iff d.exists_iterate_stable_prime_subset.C fun β => measurable_set_le_elliptic_parameter (B := FilteredNilpotentGenerators dep) β (P.A + P.Δ)).symm)
  simp only [BoundedLatticePairs.fold_eval_le_iff, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, BoundedLatticePairs.eval_atom_1,
    quotient_cell_shift d, cut, scale]

theorem eva_107 (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ) :
    (RationalUltrascale.S dep s (.t z T θ)).eval (independent_residue_weight ζ E σ) =
      d.exists_iterate_stable_prime_subset.M P ⊓ d.exists_iterate_stable_prime_subset.Y (fun β => ((z β.1.1).val : ℤ)) (exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T)) 0
        ((exists_field_extension_of_integral dep T).card * P.A - θ * P.N) ⊔ d.exists_iterate_stable_prime_subset.Pol_101 P := by
  have weight : (fun β : FilteredNilpotentGenerators dep => if FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β ∈ T then (1 : ℝ≥0) else 0) = exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T) := by
    funext β
    by_cases h : β.1.1 ∈ T <;> simp [exists_bounded_eliminant_of_invariant_family, exists_field_extension_of_integral, FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain, h]
  have scale : (o097893 dep T * s.A - θ * s.N) * σ = (exists_field_extension_of_integral dep T).card * P.A - θ * P.N := by
    rw [prime_index_count_eq_card, hA, hN]; ring
  simp only [RationalUltrascale.S, BoundedLatticePairs.eval_sup, BoundedLatticePairs.eval_inf, BoundedLatticePairs.eval_atom_1, eval_prime_model d hB hA, eval_polynomial_atlas d hB hA hN hΔ, configuration_reindex_1 d,
    RationalUltrascale.mab_100, weight, scale]

theorem eval_weighted_constraint (ω : ι → ℝ≥0) (γ : ℝ) :
    (RationalUltrascale.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (independent_residue_weight ζ E σ) =
      d.exists_iterate_stable_prime_subset.M P ⊓ d.exists_iterate_stable_prime_subset.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.exists_iterate_stable_prime_subset.Pol_101 P := by
  simp only [RationalUltrascale.S, BoundedLatticePairs.eval_sup, BoundedLatticePairs.eval_inf, BoundedLatticePairs.eval_atom_1, eval_prime_model d hB hA, eval_polynomial_atlas d hB hA hN hΔ, RationalUltrascale.mat_100,
    exists_fraction_bound d, d.exists_iterate_stable_prime_subset.value_zero_eq_one, FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain, hN, mul_assoc]

end Atoms

section Mirror
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {n : ℕ}

theorem zmod_val_mod_eq_of_le {m : ℕ} (hm : m ≤ n) (y : ℤ) : (((y : ZMod (p ^ n)).val : ℤ)) ≡ y [ZMOD (p : ℤ) ^ m] := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold Int.ModEq
  rw [ZMod.val_intCast]
  push_cast
  exact Int.emod_emod_of_dvd y (pow_dvd_pow _ hm)

theorem elimination_submodule_eq (h_linIndep_45 : ∀ l, dep l ≤ n) (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ) :
    Pri_101.PolynomialElimination_2.weight_filtration_submodule dep (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pri_101.PolynomialElimination_2.integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) y) w θ =
      Pri_101.PolynomialElimination_2.weight_filtration_submodule dep (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (Pri_101.PolynomialElimination_2.integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) fun l => (((y l : ZMod (p ^ n))).val : ℤ)) w θ :=
  Pri_101.PolynomialElimination_2.weight_filtration_congr_1 fun l _ =>
    Pri_101.PolynomialElimination_2.witt_lift_truncate_congr (zmod_val_mod_eq_of_le (h_linIndep_45 l) _).symm

variable (p dep) {V : Type} (N : ℝ)
theorem constraint_submodule_cast_val (h_linIndep_45 : ∀ l, dep l ≤ n) (y : V → ι → ℤ) (a : SevenIndexConstraint ι V) :
    constraint_submodule_1 p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) a = constraint_submodule_1 p dep N y a := by
  cases a with
  | t z T θ =>
    exact congrArg (Pri_101.PolynomialElimination_2.exists_bounded_integral_polynomial p dep _ N)
      (Pri_101.PolynomialElimination_2.weight_filtration_congr_1 fun l _ =>
        Pri_101.PolynomialElimination_2.witt_lift_truncate_congr (zmod_val_mod_eq_of_le (h_linIndep_45 l) _))
  | c ω γ => rfl

theorem complexity_invariant_under_residue_lift (h_linIndep_45 : ∀ l, dep l ≤ n) (y : V → ι → ℤ) (x x' : BoundedLatticePairs (SevenIndexConstraint ι V)) :
    bounded_complexity_of_uniform_implication p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) x x' = bounded_complexity_of_uniform_implication p dep N y x x' := by
  have e : constraint_submodule_1 p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) = constraint_submodule_1 p dep N y :=
    funext (constraint_submodule_cast_val p dep N h_linIndep_45 y)
  rw [bounded_complexity_of_uniform_implication, bounded_complexity_of_uniform_implication, e]
end Mirror

end PrimeResidueFields

theorem prime_residue_principles : PrimeResiduePrinciples :=
  ⟨fun d => PrimeResidueFields.eval_prime_model d, fun d => PrimeResidueFields.eval_polynomial_atlas d, fun d => PrimeResidueFields.eva_107 d,
    fun d => PrimeResidueFields.eval_weighted_constraint d, PrimeResidueFields.elimination_submodule_eq⟩
end w_arith.G
