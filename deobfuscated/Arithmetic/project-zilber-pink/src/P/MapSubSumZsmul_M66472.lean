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
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} {ζ : number_field_zeta_condition.IndependentSum W n}
  {κ : ℝ}

private def generator_relation_term (n : ℕ) :
    FilteredNilpotentGenerators n → Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n)
  | none => Pri_101.PolynomialElimination_2.distinguished_relation_term_1 n
  | some q => Pri_101.PolynomialElimination_2.six_row_relation_term q

private theorem prime_pair_fst (β : FilteredNilpotentGenerators n) : (generator_relation_term n β).1 = (β.matrix_evaluations_eq_on_domain, β.mul_mem_of_compatible_extension) := by
  cases β <;> rfl
private theorem measure_reindex_bijective (n : ℕ) : Function.Bijective (generator_relation_term n) := by
  refine ⟨fun a b h => ?_, fun ⟨⟨l, k⟩, hk⟩ => ?_⟩
  · have h' := congrArg Subtype.val h
    rw [prime_pair_fst, prime_pair_fst] at h'
    rcases a with _ | ⟨a, i⟩ <;> rcases b with _ | ⟨b, k⟩ <;>
      simp_all [FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain, FilteredNilpotentGenerators.mul_mem_of_compatible_extension, Fin.ext_iff, Prod.ext_iff] <;> omega
  by_cases hl : l = 6
  · subst hl
    obtain rfl : k = 0 := by simpa [Pri_101.PolynomialElimination_2.seven_component_weight] using hk
    exact ⟨none, rfl⟩
  exact ⟨some (⟨l, Fin.lt_last_iff_ne_last.2 hl⟩,
    ⟨k, by simpa [Pri_101.PolynomialElimination_2.seven_component_weight, hl] using hk⟩),
    Subtype.ext (by rw [prime_pair_fst]; rfl)⟩
theorem equivalence_preserves_components (n : ℕ) :
    ∃ e : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n) ≃ FilteredNilpotentGenerators n,
    ∀ β, (e β).matrix_evaluations_eq_on_domain = β.1.1 ∧ (e β).mul_mem_of_compatible_extension = β.1.2 := by
  refine ⟨(Equiv.ofBijective _ (measure_reindex_bijective n)).symm, fun β => ?_⟩
  have h := prime_pair_fst ((Equiv.ofBijective _ (measure_reindex_bijective n)).symm β)
  rw [Equiv.ofBijective_apply_symm_apply _ (measure_reindex_bijective n)] at h
  exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
def map_sub_sum_zsmul (n : ℕ) : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n) ≃ FilteredNilpotentGenerators n :=
  (equivalence_preserves_components n).choose
theorem eqv_mul_left (β : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n)) :
    (map_sub_sum_zsmul n β).matrix_evaluations_eq_on_domain = β.1.1 :=
  ((equivalence_preserves_components n).choose_spec β).1
theorem relation_term_weight_compatibility (β : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n)) :
    (map_sub_sum_zsmul n β).mul_mem_of_compatible_extension = β.1.2 :=
  ((equivalence_preserves_components n).choose_spec β).2
def characteristic_coordinate_map (E : NormalizedWeightCoordinates n → characteristic_locus → ZMod (p ^ n)) :
    Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n) × Bool → characteristic_locus → ZMod (p ^ n) :=
  fun q => E (map_sub_sum_zsmul n q.1, q.2)
private def normalized_weight_equiv (n : ℕ) :
    Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n) × Bool ≃ NormalizedWeightCoordinates n :=
  (map_sub_sum_zsmul n).prodCongr (Equiv.refl Bool)
omit [Fact p.Prime] in
private theorem siegel_uniformization_reindex {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (i : τ ≃ σ) {E : σ → characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 fun ω α => E α ω) :
    siegel_uniformization_1 fun ω α => E (i α) ω :=
  h.comp (uniform_fibers_of_equiv (i.symm.arrowCongr (Equiv.refl _)))
theorem siegel_uniformization_mod {E : NormalizedWeightCoordinates n → characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 fun ω α => E α ω) :
    siegel_uniformization_1 fun ω α => characteristic_coordinate_map E α ω :=
  siegel_uniformization_reindex (normalized_weight_equiv n) h
theorem transform_germ_lt (hn : 0 < n) (β : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n)) :
    transform_germ_unique _ β < n := by
  show β.1.2 < n
  have h := β.2
  unfold Pri_101.PolynomialElimination_2.seven_component_weight at h
  split_ifs at h <;> omega
theorem exists_tensor_power_bound_of_monotone (hn : 0 < n) (l : Fin 7) :
    ∃ β : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n), β.1.1 = l := by
  refine ⟨⟨(l, 0), ?_⟩, rfl⟩
  show 0 < Pri_101.PolynomialElimination_2.seven_component_weight n l
  unfold Pri_101.PolynomialElimination_2.seven_component_weight
  split_ifs <;> omega
theorem seven_component_extension_nonempty (hn : 0 < n) {T : Finset (Fin 7)} (h : T.Nonempty) :
    (exists_field_extension_of_integral (Pri_101.PolynomialElimination_2.seven_component_weight n) T).Nonempty := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨β, rfl⟩ := exists_tensor_power_bound_of_monotone hn l
  exact ⟨β, by simp [exists_field_extension_of_integral, hl]⟩
private theorem prime_index_count_eq_card (T : Finset (Fin 7)) :
    o097893 n T = (exists_field_extension_of_integral (Pri_101.PolynomialElimination_2.seven_component_weight n) T).card := by
  unfold o097893 exists_field_extension_of_integral
  refine Finset.card_equiv (map_sub_sum_zsmul n).symm fun β => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← eqv_mul_left ((map_sub_sum_zsmul n).symm β), Equiv.apply_symm_apply]
section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [CompleteValuedLattice L] (C : Fin_102 Ω L) {F : B → Set Ω}

variable [Fintype B]

private theorem le_cell_forall_iff [Nonempty B] {q : B → Ω → Prop} (hq : ∀ β, MeasurableSet {ω | q β ω})
    {S : L} : S ≤ C.cell {ω | ∀ β, q β ω} ↔ ∀ β, S ≤ C.cell {ω | q β ω} := by
  obtain ⟨e, he⟩ := exists_surjective_nat B
  rw [Set.ofPred_forall, ← he.iInter_comp, C.cell_iinter fun k => hq (e k), le_iInf_iff, he.forall]
private theorem cell_exists_le_iff_1 [Nonempty B] {q : B → Ω → Prop} (hq : ∀ β, MeasurableSet {ω | q β ω})
    {S : L} : C.cell {ω | ∃ β, q β ω} ≤ S ↔ ∀ β, C.cell {ω | q β ω} ≤ S := by
  obtain ⟨e, he⟩ := exists_surjective_nat B
  rw [Set.ofPred_exists, ← he.iUnion_comp, C.cell_countable_union fun k => hq (e k), iSup_le_iff, he.forall]
end Finite

section DifferentialExactness
variable (β : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n))
  (ω : Ari_100 (Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n)))

private theorem single_comp_generator_map :
    (Pi.single (map_sub_sum_zsmul n β) 1 : FilteredNilpotentGenerators n → ℝ≥0) ∘ map_sub_sum_zsmul n = Pi.single β 1 := by
  funext γ
  simp [Pi.single_apply, (map_sub_sum_zsmul n).injective.eq_iff]
private theorem single_pair_eq_elliptic_parameter : polynomial_expression_bound_map_of_monomials (Pi.single β 1) (Pi.single β 1) ω = elliptic_quotient_parameter ω β := by
  rw [polynomial_expression_bound_map_of_monomials, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp [elliptic_quotient_parameter]
private theorem zero_single_eq_second_coordinate : polynomial_expression_bound_map_of_monomials 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [polynomial_expression_bound_map_of_monomials, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp
private theorem linear_map_eq_sum_matrix_units : polynomial_expression_bound_map_of_monomials 0 1 ω = ∑ β, (ω β).2 := by
  simp [polynomial_expression_bound_map_of_monomials]
end DifferentialExactness

variable {E : NormalizedWeightCoordinates n → characteristic_locus → ZMod (p ^ n)}
  (d : ModularDivisibilityData ζ κ (transform_germ_unique (Pri_101.PolynomialElimination_2.seven_component_weight n)) (characteristic_coordinate_map E)) (σ : ℝ)
omit [Fact p.Prime] in
private theorem residue_pairs_eq_shear (y : WittCoordinateLift (ZMod (p ^ n))) (E : NormalizedWeightCoordinates n → characteristic_locus → ZMod (p ^ n)) :
    exists_fraction_of_adjoin_eq y E ∘ normalized_weight_equiv n = shear_residue_pairs (fun β => ((y β.1.1).val : ℤ)) (characteristic_coordinate_map E) := by
  funext ⟨β, b⟩
  cases b <;> simp [exists_fraction_of_adjoin_eq, shear_residue_pairs, characteristic_coordinate_map, normalized_weight_equiv, eqv_mul_left]
include d in
theorem configuration_reindex_1 (x : WeightedResidueData (WittCoordinateLift (ZMod (p ^ n))) n) : independent_residue_weight ζ E σ x =
    d.exists_iterate_stable_prime_subset.Y (fun β => ((x.y β.1.1).val : ℤ)) (x.s ∘ map_sub_sum_zsmul n) (x.t ∘ map_sub_sum_zsmul n) (x.β * σ) := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  refine congrArg (fun y : W.M.F => y.step (x.β * σ)) (Eq.trans ?_ (zeta.sub _
    (normalized_weight_equiv n).symm.toEmbedding _ (d.uniformization_shear_2 _) fun q hq => (hq ⟨normalized_weight_equiv n q.1, by simp⟩).elim).symm)
  congr 1
  · rw [Equiv.coe_toEmbedding, ← residue_pairs_eq_shear x.y E, Function.comp_assoc, Equiv.self_comp_symm,
      Function.comp_id]
  · funext ⟨⟨β, b⟩, k⟩
    simp [wt, paired_coordinate_weights, normalized_weight_equiv, transform_germ_unique, ← relation_term_weight_compatibility]
private theorem exists_fraction_bound (s t : FilteredNilpotentGenerators n → ℝ≥0) (c : ℝ) :
    independent_residue_weight ζ E σ ⟨0, s, t, c⟩ = d.exists_iterate_stable_prime_subset.C.cell {ω | c * σ ≤ polynomial_expression_bound_map_of_monomials (s ∘ map_sub_sum_zsmul n) (t ∘ map_sub_sum_zsmul n) ω} := by
  rw [configuration_reindex_1 d, ← d.exists_iterate_stable_prime_subset.value_zero_eq_one]
  congr 1
  funext β
  simp
private theorem quotient_cell_shift (β : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n))
    (α : ℝ) :
    independent_residue_weight ζ E σ (RationalUltrascale.compact_chart_density_gluing n (map_sub_sum_zsmul n β) α) = d.exists_iterate_stable_prime_subset.C.cell {ω | α * σ ≤ elliptic_quotient_parameter ω β} := by
  rw [RationalUltrascale.compact_chart_density_gluing, exists_fraction_bound d, single_comp_generator_map]
  simp only [single_pair_eq_elliptic_parameter]
private theorem cell_eq_nonnegative_halfspace (β : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n)) :
    independent_residue_weight ζ E σ ⟨0, 0, Pi.single (map_sub_sum_zsmul n β) 1, 0⟩ = d.exists_iterate_stable_prime_subset.C.cell {ω | 0 ≤ (ω β).2} := by
  rw [exists_fraction_bound d, single_comp_generator_map]
  simp only [Pi.zero_comp, zero_mul, zero_single_eq_second_coordinate]
private theorem measurable_set_le_elliptic_parameter (β : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n))
    (a : ℝ) :
    MeasurableSet {ω : Ari_100 _ | a ≤ elliptic_quotient_parameter ω β} :=
  measurableSet_le measurable_const (by unfold elliptic_quotient_parameter; fun_prop)
private theorem measurable_nonnegative_coordinate (β : Pri_101.PolynomialElimination_2.RelationTerm (Pri_101.PolynomialElimination_2.seven_component_weight n)) :
    MeasurableSet {ω : Ari_100 _ | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)
variable {σ} {s : RationalUltrascale} {P : HomogeneousEliminationData} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ)
  (hΔ : P.Δ = s.ε * P.N)
include hA in
theorem eval_prime_model : (s.M n).eval (independent_residue_weight ζ E σ) = d.exists_iterate_stable_prime_subset.M P := by
  have key : ∀ β, independent_residue_weight ζ E σ (RationalUltrascale.compact_chart_density_gluing n (map_sub_sum_zsmul n β) s.A) ⊓ independent_residue_weight ζ E σ
      ⟨0, 0, Pi.single (map_sub_sum_zsmul n β) 1, 0⟩ =
      d.exists_iterate_stable_prime_subset.C.cell {ω | P.A ≤ elliptic_quotient_parameter ω β ∧ 0 ≤ (ω β).2} := fun β => by
    rw [quotient_cell_shift d, cell_eq_nonnegative_halfspace d, ← d.exists_iterate_stable_prime_subset.C.cell_inter _ _ (measurable_set_le_elliptic_parameter β _) (measurable_nonnegative_coordinate β), hA]
    rfl
  have := (map_sub_sum_zsmul n).nonempty
  refine eq_of_forall_le_iff fun S => ?_
  unfold TranslatedThresholdFamily.M HomogeneousEliminationData.represents_uniformized_map
  rw [le_cell_forall_iff _ ?_]
  · simp only [RationalUltrascale.M, BoundedLatticePairs.le_combined_eval_iff, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ,
      true_implies, BoundedLatticePairs.eval_inf, BoundedLatticePairs.eval_atom_1, ← key]
    refine ⟨fun h β => h.2 _, fun h => ⟨?_, fun b => ?_⟩⟩
    · simpa only [Equiv.apply_symm_apply] using (le_inf_iff.1 (h ((map_sub_sum_zsmul n).symm none))).1
    · simpa only [Equiv.apply_symm_apply] using h ((map_sub_sum_zsmul n).symm b)
  exact fun β => (measurable_set_le_elliptic_parameter β _).inter (measurable_nonnegative_coordinate β)
include hA hN hΔ
theorem eval_polynomial_atlas : (s.Pol_101 n).eval (independent_residue_weight ζ E σ) = d.exists_iterate_stable_prime_subset.Pol_101 P := by
  have := (map_sub_sum_zsmul n).nonempty
  have h_loc_11894 : independent_residue_weight ζ E σ (s.mat_100 n 1 1) = d.exists_iterate_stable_prime_subset.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    rw [RationalUltrascale.mat_100, exists_fraction_bound d, hN, one_mul]
    congr 1; ext ω; simp [polynomial_expression_bound_map_of_monomials]
  have hvol : ∀ β, independent_residue_weight ζ E σ (RationalUltrascale.compact_chart_density_gluing n (map_sub_sum_zsmul n β) (s.A + s.ε * s.N)) =
      d.exists_iterate_stable_prime_subset.C.cell {ω | P.A + P.Δ ≤ elliptic_quotient_parameter ω β} := fun β => by
    rw [quotient_cell_shift d, hΔ, hA, hN, show (s.A + s.ε * s.N) * σ = s.A * σ + s.ε * (s.N * σ) by ring]
  rw [RationalUltrascale.Pol_101, BoundedLatticePairs.eval_inf, eval_prime_model d hA, TranslatedThresholdFamily.Pol_101, HomogeneousEliminationData.prime_function_set,
    d.exists_iterate_stable_prime_subset.C.cell_inter _ _ P.measurable_set_arithmetic_family (.union ?_ ?_), d.exists_iterate_stable_prime_subset.C.cell_union _ _ ?_ ?_]
  · refine congrArg₂ (· ⊓ ·) rfl (eq_of_forall_ge_iff fun S => ?_)
    rw [BoundedLatticePairs.fold_eval_le_iff, sup_le_iff, cell_exists_le_iff_1 _ fun β => measurable_set_le_elliptic_parameter β (P.A + P.Δ)]
    simp only [BoundedLatticePairs.eval_atom_1, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, true_implies,
      h_loc_11894, ← hvol]
    refine and_comm.trans (and_congr_left' ⟨fun h β => h _, fun h b => ?_⟩)
    simpa only [Equiv.apply_symm_apply] using h ((map_sub_sum_zsmul n).symm b)
  all_goals first
    | exact measurableSet_le measurable_const (by fun_prop)
    | (rw [Set.ofPred_exists]; exact .iUnion fun β => measurable_set_le_elliptic_parameter β _)
theorem eva_107 (z : WittCoordinateLift (ZMod (p ^ n))) (T : Finset (Fin 7)) (θ : ℝ) :
    (s.S n (.t z T θ)).eval (independent_residue_weight ζ E σ) =
    d.exists_iterate_stable_prime_subset.M P ⊓ d.exists_iterate_stable_prime_subset.Y (fun β => ((z β.1.1).val : ℤ)) (exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral _ T)) 0
      ((exists_field_extension_of_integral (Pri_101.PolynomialElimination_2.seven_component_weight n) T).card * P.A - θ * P.N) ⊔ d.exists_iterate_stable_prime_subset.Pol_101 P := by
  rw [RationalUltrascale.S, BoundedLatticePairs.eval_sup, BoundedLatticePairs.eval_inf, BoundedLatticePairs.eval_atom_1, eval_prime_model d hA, eval_polynomial_atlas d hA hN hΔ,
    RationalUltrascale.mab_100, configuration_reindex_1 d]
  refine congrArg (d.exists_iterate_stable_prime_subset.M P ⊓ · ⊔ d.exists_iterate_stable_prime_subset.Pol_101 P) ?_
  congr 1 <;> first
    | rfl
    | (funext β; simp [exists_bounded_eliminant_of_invariant_family, exists_field_extension_of_integral, eqv_mul_left])
    | (dsimp only; rw [prime_index_count_eq_card, hA, hN]; ring)
theorem eval_weighted_constraint (ω : Fin 7 → ℝ≥0) (γ : ℝ) : (s.S n (.c ω γ)).eval (independent_residue_weight ζ E σ) =
    d.exists_iterate_stable_prime_subset.M P ⊓ d.exists_iterate_stable_prime_subset.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.exists_iterate_stable_prime_subset.Pol_101 P := by
  rw [RationalUltrascale.S, BoundedLatticePairs.eval_sup, BoundedLatticePairs.eval_inf, BoundedLatticePairs.eval_atom_1, eval_prime_model d hA, eval_polynomial_atlas d hA hN hΔ,
    RationalUltrascale.mat_100, configuration_reindex_1 d]
  refine congrArg (d.exists_iterate_stable_prime_subset.M P ⊓ · ⊔ d.exists_iterate_stable_prime_subset.Pol_101 P) ?_
  congr 1 <;> first
    | rfl
    | (funext β; simp [eqv_mul_left])
    | (dsimp only; rw [hN]; ring)
end Ari_102.Pri_101.prime_power_bound_condition
