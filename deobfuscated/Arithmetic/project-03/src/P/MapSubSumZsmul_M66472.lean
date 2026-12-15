module

public import P.ArithmeticFunctionFamilyOfIntertwining_M16955
public import P.FiniteRelationWitnesses_M29448
public import P.WittCoordinateLift_M41727

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} {ζ : number_field_zeta_condition.IndependentSum W n} {κ : ℝ}

private def generator_relation_term (n : ℕ) : FilteredNilpotentGenerators n → Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n)
  | none => Pri_101.PolynomialElimination_2.distinguished_relation_term_1 n
  | some q => Pri_101.PolynomialElimination_2.six_row_relation_term q

private theorem prime_pair_fst (β : FilteredNilpotentGenerators n) : (generator_relation_term n β).1 = (β.matrix_evaluations_eq_on_domain, β.mul_mem_of_compatible_extension) := by cases β <;> rfl

private theorem measure_reindex_bijective (n : ℕ) : Function.Bijective (generator_relation_term n) := by
  constructor
  · intro β β' h
    have h' : (β.matrix_evaluations_eq_on_domain, β.mul_mem_of_compatible_extension) = (β'.matrix_evaluations_eq_on_domain, β'.mul_mem_of_compatible_extension) := by rw [← prime_pair_fst, ← prime_pair_fst, h]
    obtain ⟨hl, hj⟩ := Prod.mk.inj h'
    rcases β with _ | ⟨l, j⟩ <;> rcases β' with _ | ⟨l', j'⟩
    · rfl
    · exact absurd hl.symm (Fin.castSucc_lt_last l').ne
    · exact absurd hl (Fin.castSucc_lt_last l).ne
    · exact congrArg some (Prod.ext (Fin.castSucc_injective _ hl) (Fin.ext hj))
  · rintro ⟨⟨l, j⟩, hj⟩
    induction l using Fin.lastCases with
    | last =>
      have : j = 0 := by simpa [Pri_101.PolynomialElimination_2.seven_component_weight] using hj
      subst this
      exact ⟨none, rfl⟩
    | cast l =>
      have hl : l.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last l).ne
      exact ⟨some (l, ⟨j, by simpa [Pri_101.PolynomialElimination_2.seven_component_weight, hl] using hj⟩), rfl⟩

theorem equivalence_preserves_components (n : ℕ) : ∃ e : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n) ≃ FilteredNilpotentGenerators n, ∀ β, (e β).matrix_evaluations_eq_on_domain = β.1.1 ∧ (e β).mul_mem_of_compatible_extension = β.1.2 := by
  refine ⟨(Equiv.ofBijective _ (measure_reindex_bijective n)).symm, fun β => ?_⟩
  obtain ⟨β, rfl⟩ := (measure_reindex_bijective n).2 β
  rw [Equiv.ofBijective_symm_apply_apply, prime_pair_fst]
  exact ⟨rfl, rfl⟩
def map_sub_sum_zsmul (n : ℕ) : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n) ≃ FilteredNilpotentGenerators n := (equivalence_preserves_components n).choose
theorem eqv_mul_left (β : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n)) : (map_sub_sum_zsmul n β).matrix_evaluations_eq_on_domain = β.1.1 := ((equivalence_preserves_components n).choose_spec β).1
theorem relation_term_weight_compatibility (β : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n)) : (map_sub_sum_zsmul n β).mul_mem_of_compatible_extension = β.1.2 := ((equivalence_preserves_components n).choose_spec β).2
def characteristic_coordinate_map (E : NormalizedWeightCoordinates n → characteristic_locus → ZMod (p ^ n)) : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n) × Bool → characteristic_locus → ZMod (p ^ n) :=
  fun q => E (map_sub_sum_zsmul n q.1, q.2)
private def normalized_weight_equiv (n : ℕ) : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n) × Bool ≃ NormalizedWeightCoordinates n := (map_sub_sum_zsmul n).prodCongr (Equiv.refl Bool)
omit [Fact p.Prime] in
private theorem siegel_uniformization_reindex {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (i : τ ≃ σ)
    {E : σ → characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 fun ω α => E α ω) : siegel_uniformization_1 fun ω α => E (i α) ω :=
  h.comp (uniform_fibers_of_equiv (i.symm.arrowCongr (Equiv.refl _)))
theorem siegel_uniformization_mod {E : NormalizedWeightCoordinates n → characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 fun ω α => E α ω) : siegel_uniformization_1 fun ω α => characteristic_coordinate_map E α ω :=
  siegel_uniformization_reindex (normalized_weight_equiv n) h
theorem transform_germ_lt (hn : 0 < n) (β : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n)) : transform_germ_unique _ β < n := by
  refine β.2.trans_le ?_
  unfold Pri_101.PolynomialElimination_2.seven_component_weight
  split_ifs
  exacts [hn, le_rfl]
theorem exists_tensor_power_bound_of_monotone (hn : 0 < n) (l : Fin 7) : ∃ β : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n), β.1.1 = l := by
  refine ⟨⟨(l, 0), ?_⟩, rfl⟩
  unfold Pri_101.PolynomialElimination_2.seven_component_weight
  split_ifs
  exacts [one_pos, hn]
theorem seven_component_extension_nonempty (hn : 0 < n) {T : Finset (Fin 7)} (h : T.Nonempty) : (exists_field_extension_of_integral (Pri_101.PolynomialElimination_2.seven_component_weight n) T).Nonempty := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨β, rfl⟩ := exists_tensor_power_bound_of_monotone hn l
  exact ⟨β, Finset.mem_filter.2 ⟨Finset.mem_univ β, hl⟩⟩
private theorem prime_index_count_eq_card (T : Finset (Fin 7)) : o097893 n T = (exists_field_extension_of_integral (Pri_101.PolynomialElimination_2.seven_component_weight n) T).card :=
  (Finset.card_equiv (map_sub_sum_zsmul n) fun β => by simp [exists_field_extension_of_integral, eqv_mul_left]).symm

section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [CompleteValuedLattice L] (C : Fin_102 Ω L) {F : B → Set Ω}

private theorem cell_finite_inter (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cell_univ
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert, C.cell_inter _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih,
      Finset.inf_insert]

private theorem cell_finite_union (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cell_empty
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert, C.cell_union _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih,
      Finset.sup_insert]

variable [Fintype B]

private theorem le_cell_forall_iff_1 (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_finite_inter C hF]
  simp

private theorem cell_exists_le_iff (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_finite_union C hF]
  simp
end Finite

section DifferentialExactness
variable (β : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n)) (ω : Ari_100 (Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n)))

private theorem single_comp_generator_map : (Pi.single (map_sub_sum_zsmul n β) 1 : FilteredNilpotentGenerators n → ℝ≥0) ∘ map_sub_sum_zsmul n = Pi.single β 1 := by
  ext β'
  simp [Pi.single_apply]

private theorem single_pair_eq_elliptic_parameter : polynomial_expression_bound_map_of_monomials (Pi.single β 1) (Pi.single β 1) ω = elliptic_quotient_parameter ω β := by
  simp [polynomial_expression_bound_map_of_monomials, elliptic_quotient_parameter, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]

private theorem zero_single_eq_second_coordinate : polynomial_expression_bound_map_of_monomials 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [polynomial_expression_bound_map_of_monomials, Pi.single_apply, apply_ite NNReal.toReal]

private theorem linear_map_eq_sum_matrix_units : polynomial_expression_bound_map_of_monomials 0 1 ω = ∑ β, (ω β).2 := by
  simp [polynomial_expression_bound_map_of_monomials]
end DifferentialExactness

variable {E : NormalizedWeightCoordinates n → characteristic_locus → ZMod (p ^ n)} (d : ModularDivisibilityData ζ κ (transform_germ_unique (Pri_101.PolynomialElimination_2.seven_component_weight n)) (characteristic_coordinate_map E)) (σ : ℝ)
omit [Fact p.Prime] in
private theorem residue_pairs_eq_shear (y : WittCoordinateLift (ZMod (p ^ n))) (E : NormalizedWeightCoordinates n → characteristic_locus → ZMod (p ^ n)) :
    exists_fraction_of_adjoin_eq y E ∘ normalized_weight_equiv n = shear_residue_pairs (fun β => ((y β.1.1).val : ℤ)) (characteristic_coordinate_map E) := by
  funext ⟨β, b⟩
  cases b
  · simp [normalized_weight_equiv, exists_fraction_of_adjoin_eq, shear_residue_pairs, characteristic_coordinate_map, eqv_mul_left]
  · rfl
include d in
theorem configuration_reindex_1 (x : WeightedResidueData (WittCoordinateLift (ZMod (p ^ n))) n) : independent_residue_weight ζ E σ x =
    d.exists_iterate_stable_prime_subset.Y (fun β => ((x.y β.1.1).val : ℤ)) (x.s ∘ map_sub_sum_zsmul n) (x.t ∘ map_sub_sum_zsmul n) (x.β * σ) := by
  obtain ⟨κ₁, l, hζ⟩ := d.ex.zeta
  have eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 fun ω α => exists_fraction_of_adjoin_eq x.y E α ω := by
    have h := siegel_uniformization_reindex (normalized_weight_equiv n).symm (d.uniformization_shear_2 fun β => ((x.y β.1.1).val : ℤ))
    simpa only [← residue_pairs_eq_shear, Function.comp_apply, Equiv.apply_symm_apply] using h
  have sub := hζ.sub (exists_fraction_of_adjoin_eq x.y E) (normalized_weight_equiv n).toEmbedding (wt x.s x.t) eventually_norm_sub_fderiv_le_second_variable
    fun q hq => absurd ((normalized_weight_equiv n).surjective q.1) hq
  have weights : (fun q : (Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n) × Bool) × Fin n => wt x.s x.t (normalized_weight_equiv n q.1, q.2)) =
      paired_coordinate_weights n (transform_germ_unique _) (x.s ∘ map_sub_sum_zsmul n) (x.t ∘ map_sub_sum_zsmul n) := by
    funext q
    simp [wt, paired_coordinate_weights, normalized_weight_equiv, relation_term_weight_compatibility]
  rw [Equiv.coe_toEmbedding, residue_pairs_eq_shear, weights] at sub
  exact congrArg (fun y : W.M.F => y.step (x.β * σ)) sub
private theorem exists_fraction_bound (s t : FilteredNilpotentGenerators n → ℝ≥0) (c : ℝ) :
    independent_residue_weight ζ E σ ⟨0, s, t, c⟩ = d.exists_iterate_stable_prime_subset.C.cell {ω | c * σ ≤ polynomial_expression_bound_map_of_monomials (s ∘ map_sub_sum_zsmul n) (t ∘ map_sub_sum_zsmul n) ω} := by
  rw [configuration_reindex_1 d, ← d.exists_iterate_stable_prime_subset.value_zero_eq_one]
  simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]
  rfl
private theorem quotient_cell_shift (β : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n)) (α : ℝ) :
    independent_residue_weight ζ E σ (RationalUltrascale.compact_chart_density_gluing n (map_sub_sum_zsmul n β) α) = d.exists_iterate_stable_prime_subset.C.cell {ω | α * σ ≤ elliptic_quotient_parameter ω β} := by
  simp only [RationalUltrascale.compact_chart_density_gluing, exists_fraction_bound d, single_comp_generator_map, single_pair_eq_elliptic_parameter]
private theorem cell_eq_nonnegative_halfspace (β : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n)) :
    independent_residue_weight ζ E σ ⟨0, 0, Pi.single (map_sub_sum_zsmul n β) 1, 0⟩ = d.exists_iterate_stable_prime_subset.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [exists_fraction_bound d, single_comp_generator_map, Pi.zero_comp, zero_single_eq_second_coordinate, zero_mul]
private theorem measurable_set_le_elliptic_parameter (β : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n)) (a : ℝ) : MeasurableSet {ω : Ari_100 _ | a ≤ elliptic_quotient_parameter ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp measurable_quotient_parameter)
private theorem measurable_nonnegative_coordinate (β : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n)) : MeasurableSet {ω : Ari_100 _ | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)

variable {σ} {s : RationalUltrascale} {P : HomogeneousEliminationData} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
include hA in
theorem eval_prime_model : (s.M n).eval (independent_residue_weight ζ E σ) = d.exists_iterate_stable_prime_subset.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := le_cell_forall_iff_1 d.exists_iterate_stable_prime_subset.C (S := S) fun β => (measurable_set_le_elliptic_parameter (n := n) β P.A).inter (measurable_nonnegative_coordinate β)
  simp only [d.exists_iterate_stable_prime_subset.C.cell_inter _ _ (measurable_set_le_elliptic_parameter _ _) (measurable_nonnegative_coordinate _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  simp only [RationalUltrascale.M, BoundedLatticePairs.le_combined_eval_iff, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const,
    BoundedLatticePairs.eval_inf, BoundedLatticePairs.eval_atom_1, le_inf_iff, (map_sub_sum_zsmul n).forall_congr_right.symm, quotient_cell_shift d, cell_eq_nonnegative_halfspace d, hA]
  refine and_iff_right_of_imp fun h => ?_
  rw [← (map_sub_sum_zsmul n).apply_symm_apply none, quotient_cell_shift d]
  exact (h _).1
include hA hN hΔ
theorem eval_polynomial_atlas : (s.Pol_101 n).eval (independent_residue_weight ζ E σ) = d.exists_iterate_stable_prime_subset.Pol_101 P := by
  have h_measurable_44 : MeasurableSet {ω : Ari_100 (Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n)) | ∃ β, P.A + P.Δ ≤ elliptic_quotient_parameter ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => measurable_set_le_elliptic_parameter β _
  have h_measurable_22 : MeasurableSet {ω : Ari_100 (Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n)) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut : independent_residue_weight ζ E σ (s.mat_100 n 1 1) = d.exists_iterate_stable_prime_subset.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [RationalUltrascale.mat_100, exists_fraction_bound d, ← linear_map_eq_sum_matrix_units, one_mul, hN]
    rfl
  have scale : (s.A + s.ε * s.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [RationalUltrascale.Pol_101, BoundedLatticePairs.eval_inf, eval_prime_model d hA, TranslatedThresholdFamily.Pol_101, HomogeneousEliminationData.prime_function_set, d.exists_iterate_stable_prime_subset.C.cell_inter _ _ P.measurable_set_arithmetic_family (h_measurable_44.union h_measurable_22),
    d.exists_iterate_stable_prime_subset.C.cell_union _ _ h_measurable_44 h_measurable_22]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right' (cell_exists_le_iff d.exists_iterate_stable_prime_subset.C fun β => measurable_set_le_elliptic_parameter (n := n) β (P.A + P.Δ)).symm)
  simp only [BoundedLatticePairs.fold_eval_le_iff, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, BoundedLatticePairs.eval_atom_1,
    (map_sub_sum_zsmul n).forall_congr_right.symm, quotient_cell_shift d, cut, scale]
theorem eva_107 (z : WittCoordinateLift (ZMod (p ^ n))) (T : Finset (Fin 7)) (θ : ℝ) : (s.S n (.t z T θ)).eval (independent_residue_weight ζ E σ) =
    d.exists_iterate_stable_prime_subset.M P ⊓ d.exists_iterate_stable_prime_subset.Y (fun β => ((z β.1.1).val : ℤ)) (exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral _ T)) 0
      ((exists_field_extension_of_integral (Pri_101.PolynomialElimination_2.seven_component_weight n) T).card * P.A - θ * P.N) ⊔ d.exists_iterate_stable_prime_subset.Pol_101 P := by
  have weight : (fun β : FilteredNilpotentGenerators n => if β.matrix_evaluations_eq_on_domain ∈ T then (1 : ℝ≥0) else 0) ∘ map_sub_sum_zsmul n = exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral _ T) := by
    funext β
    simp [exists_bounded_eliminant_of_invariant_family, exists_field_extension_of_integral, eqv_mul_left]
  have scale : (o097893 n T * s.A - θ * s.N) * σ = (exists_field_extension_of_integral (Pri_101.PolynomialElimination_2.seven_component_weight n) T).card * P.A - θ * P.N := by
    rw [prime_index_count_eq_card, hA, hN]; ring
  simp only [RationalUltrascale.S, BoundedLatticePairs.eval_sup, BoundedLatticePairs.eval_inf, BoundedLatticePairs.eval_atom_1, eval_prime_model d hA, eval_polynomial_atlas d hA hN hΔ, configuration_reindex_1 d, RationalUltrascale.mab_100,
    weight, scale, Pi.zero_comp]
theorem eval_weighted_constraint (ω : Fin 7 → ℝ≥0) (γ : ℝ) : (s.S n (.c ω γ)).eval (independent_residue_weight ζ E σ) =
    d.exists_iterate_stable_prime_subset.M P ⊓ d.exists_iterate_stable_prime_subset.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.exists_iterate_stable_prime_subset.Pol_101 P := by
  have weight : (fun β : FilteredNilpotentGenerators n => ω β.matrix_evaluations_eq_on_domain) ∘ map_sub_sum_zsmul n = fun β => ω β.1.1 := funext fun β => congrArg ω (eqv_mul_left β)
  simp only [RationalUltrascale.S, BoundedLatticePairs.eval_sup, BoundedLatticePairs.eval_inf, BoundedLatticePairs.eval_atom_1, eval_prime_model d hA, eval_polynomial_atlas d hA hN hΔ, RationalUltrascale.mat_100, exists_fraction_bound d,
    d.exists_iterate_stable_prime_subset.value_zero_eq_one, weight, Pi.zero_comp, hN, mul_assoc]

end Ari_102.Pri_101.prime_power_bound_condition
