module

public import P.ExistsGeneratorsWithCoordinateRatios_M43738

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace con_103
variable {𝓛 : FiniteAdditiveEncoding} {x c s α sc h_arg_2989 : ℕ}

def exists_common_coordinate_indexing (γ : 𝓛.ConvexEquivariantParametrization) (g : modular_matrix_space 𝓛.T) (k : Fin 𝓛.k₀) : F := γ g (.inl k)

def term (P : AdmissibleIndexSplitting 𝓛 x) (PolarizedPeriodData : Fin (𝓛.H + 1) → (modular_matrix_space 𝓛.T → 𝓛.IterateGrowthBounds ⊕ Bool × 𝓛.AuxiliaryHypotheses → F) → DifferentialHeightData)
    (w : modular_matrix_space 𝓛.T → chart_arithmetic_condition 𝓛 → F) (γ : 𝓛.ConvexEquivariantParametrization) (u : modular_matrix_space 𝓛.T → finite_index_type_3 𝓛 → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (P.good (exists_common_coordinate_indexing γ)) * ((P.exists_bounded_multiplicities (exists_common_coordinate_indexing γ)).differential_height_data_of_convex_param γ (split_lattice_pair w) * (P.exists_bounded_multiplicities (exists_common_coordinate_indexing γ)).orbit_height_data 0 γ (weighted_adjoint_orbit 0 w) (exists_generators_with_coordinate_ratios u 0)) *
    (P.exists_bounded_multiplicities (exists_common_coordinate_indexing γ)).orbit_height_data 1 γ (weighted_adjoint_orbit 1 w) (exists_generators_with_coordinate_ratios u (.last _)) *
    ∏ c, PolarizedPeriodData c fun g i => extend_frame_evaluation (P.exists_bounded_multiplicities (exists_common_coordinate_indexing γ)) w γ u g (iterate_tensor_coordinate c i)

def orbit_coordinate_equiv_1 (𝓛 : FiniteAdditiveEncoding) : (modular_matrix_space 𝓛.T → finite_index_type_3 𝓛 → F) ≃ (Fin (𝓛.H + 1 + 1) → 𝓛.Adj_101) where
  toFun := exists_generators_with_coordinate_ratios
  invFun sg g k := sg k.1 g k.2
  left_inv _ := rfl
  right_inv _ := rfl

lemma sum_assignment_terms (P : AdmissibleIndexSplitting 𝓛 x) (PolarizedPeriodData : Fin (𝓛.H + 1) → (modular_matrix_space 𝓛.T → 𝓛.IterateGrowthBounds ⊕ Bool × 𝓛.AuxiliaryHypotheses → F) → DifferentialHeightData)
    (w : modular_matrix_space 𝓛.T → chart_arithmetic_condition 𝓛 → F) :
    ∑ b : modular_matrix_space 𝓛.T → rational_matrix_algebra_extension_condition 𝓛 ⊕ finite_index_type_3 𝓛 → F, term P PolarizedPeriodData w (fun g k => b g (.inl k)) (fun g k => b g (.inr k)) =
      P.gram_form_eq_quadratic_of_sum (split_lattice_pair w) (fun c z a b => PolarizedPeriodData c (polynomial_matrix_induction_step z a b)) (weighted_adjoint_orbit 0 w) (weighted_adjoint_orbit 1 w) := by
  rw [@sum_fun_sum_equiv Val.aeval_zero_of_universal_vanishing]
  refine sum_congr rfl fun γ _ => Fintype.sum_equiv (orbit_coordinate_equiv_1 𝓛) _ _ fun u => ?_
  simp only [term, extend_frame_evaluation_component]
  rfl

def additive_encoding_relation (𝓛 : FiniteAdditiveEncoding) (x sc h_arg_2989 : ℕ) : Prop :=
  @differential_height_family_condition Val.aeval_zero_of_universal_vanishing _ _ _ sc h_arg_2989 fun (P : AdmissibleIndexSplitting 𝓛 x) (y : modular_matrix_space 𝓛.T → Fin 𝓛.k₀ ⊕ is_valuation_admissible 𝓛 → F) =>
    algebraic_independent_of_adjoin_eq_top (P.good (fun g k => y g (.inl k)) ∧ (fun g k => y g (.inr k)) = lie_100 (P.exists_bounded_multiplicities fun g k => y g (.inl k)))

lemma exists_residual_coordinates {p : SplitIndexSystem 𝓛} {y : modular_matrix_space 𝓛.T → is_valuation_admissible 𝓛 → F} : y = lie_100 p ↔ ∀ g,
    (∀ c k, y g (.inl (c, k)) = p.derivation_relation_of_vanishing c g k) ∧ (∀ q t, y g (.inr (.inl (q, t))) = p.addition_formula_derivatives (g, q) t) ∧
    ∀ r, y g (.inr (.inr r)) = algebraic_independent_of_adjoin_eq_top (p.selected_weight_index (g, .inr (.inl (r, false))) ≠ none) := by
  refine ⟨fun h g => by subst h; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩, fun h => ?_⟩
  funext g i
  rcases i with k | k | r
  exacts [(h g).1 _ _, (h g).2.1 _ _, (h g).2.2 r]

lemma abs_block_entry_le (V : Val) : Val.aeval_zero_of_universal_vanishing.Le V := fun t => Empty.elim t

variable [V : Val] {PolarizedPeriodData : Fin (𝓛.H + 1) → (modular_matrix_space 𝓛.T → 𝓛.IterateGrowthBounds ⊕ Bool × 𝓛.AuxiliaryHypotheses → F) → DifferentialHeightData}

lemma encoding_size_bound (hc : additive_encoding_relation 𝓛 x sc h_arg_2989) (hn : 𝓛.finite_family_bound_1 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (hB : ∀ c, differential_height_functional_condition s α (PolarizedPeriodData c)) :
    differential_height_family_condition (card (is_valuation_admissible 𝓛) + (sc + (2 ^ (𝓛.l + 1) * (𝓛.ArithmeticProjectorData + 𝓛.skew_adjoint_of_hermitian_contraction) + 2 * (c * card 𝓛.integer_index * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) +
             (𝓛.H + 1) * s))) (h_arg_2989 + (𝓛.H + 1) * α)
      fun (P : AdmissibleIndexSplitting 𝓛 x) (y : modular_matrix_space 𝓛.T → chart_arithmetic_condition 𝓛 ⊕ rational_matrix_algebra_extension_condition 𝓛 ⊕ finite_index_type_3 𝓛 → F) => term P PolarizedPeriodData (fun g k => y g (.inl k))
        (fun g k => y g (.inr (.inl k))) fun g k => y g (.inr (.inr k)) := by
  obtain ⟨h_arg_13011, evr_100, blm_100⟩ := theta_extend_frame_evaluation (𝓛 := 𝓛)
  obtain ⟨h_arg_1659, l1, exists_square_decomposition_of_quartic⟩ := exists_bounded_split_parameters hn hb 0 0
  obtain ⟨h_loc_1304, r1, r2⟩ := exists_bounded_split_parameters hn hb 1 (.last _)
  have derivation_relation_of_vanishing := (differential_height_family_condition.lift' (abs_block_entry_le V) hc).exists_polynomial_lift_with_support
    (κ := is_projective_tensor_power 𝓛) (Sum.elim (fun k => .inl (.inr (.inl (.inl k)))) .inr)
  have cells := differential_height_family_condition.witt_filtration_finset_prod fun c => ((hB c).pro_100 fun _ : AdmissibleIndexSplitting 𝓛 x => ()).exists_polynomial_lift_with_support (iterate_tensor_coordinate c)
  have operator_family_lipschitz_bound := derivation_relation_of_vanishing.mul ((differential_height_family_condition.reindex_bounded_family (exists_nonzero_twisted_power_sum.mul (exists_nonzero_twisted_power_sum.mul evr_100 l1) r1)).mul cells)
  refine (differential_height_family_condition.elim operator_family_lipschitz_bound (fun P y => lie_100 (P.exists_bounded_multiplicities fun g k => y g (.inr (.inl (.inl k))))) fun P y b => ?_).mono
    (by simp only [Fintype.card_fin]; omega) (by simp) fun _ _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases hg : P.good (fun g k => y g (.inr (.inl (.inl k)))) ∧ b = lie_100 (P.exists_bounded_multiplicities fun g k => y g (.inr (.inl (.inl k))))
  · obtain ⟨hg, rfl⟩ := hg
    have e : (fun g => Sum.elim (y g) (lie_100 (P.exists_bounded_multiplicities fun g k => y g (.inr (.inl (.inl k)))) g)) =
        extend_frame_evaluation (P.exists_bounded_multiplicities (exists_common_coordinate_indexing fun g k => y g (.inr (.inl k)))) (fun g k => y g (.inl k))
          (fun g k => y g (.inr (.inl k))) fun g k => y g (.inr (.inr k)) := by
      funext g i
      rcases i with (i | i | i) | i <;> rfl
    have hg' : P.good (exists_common_coordinate_indexing fun g k => y g (.inr (.inl k))) := hg
    rw [indicator_eq_one_of_true ⟨hg, rfl⟩, indicator_eq_one_of_true rfl, term, indicator_eq_one_of_true hg', e, blm_100, exists_square_decomposition_of_quartic _ (P.ok _ hg'), r2 _ (P.ok _ hg')]
    simp only [congrFun e, one_mul]
  · rw [indicator_eq_zero_of_not hg, zero_mul]
    by_cases h : b = lie_100 (P.exists_bounded_multiplicities fun g k => y g (.inr (.inl (.inl k))))
    · have hg' : ¬ P.good (exists_common_coordinate_indexing fun g k => y g (.inr (.inl k))) := fun h' => hg ⟨h', h⟩
      rw [term, indicator_eq_zero_of_not hg']
      simp only [zero_mul, mul_zero]
    · rw [indicator_eq_zero_of_not h, zero_mul]

lemma exists_paired_lattice_coordinates (𝓛 : FiniteAdditiveEncoding) : differential_height_functional_condition (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.integer_index + 𝓛.skew_adjoint_of_hermitian_contraction)) 𝓛.T
    fun y : modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation ⊕ chart_arithmetic_condition 𝓛 → F =>
      algebraic_independent_of_adjoin_eq_top ((fun g k => y g (.inr k)) = fun g (k : chart_arithmetic_condition 𝓛) => 𝓛.indexed_lattice_pair (fun g i => y g (.inl i)) (g, k.1) k.2) := by
  refine ((differential_height_family_condition.lift' (abs_block_entry_le V) (finite_family_height_bound 𝓛.ε (𝓛.integer_index ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction) fun _ => True)).exists_polynomial_lift_with_support
    (Sum.map id fun k => (k.1, k.2.1))).mono (by simp) le_rfl fun _ y => indicator_congr ⟨fun h => ?_, fun h g a q j => ?_⟩
  · funext g k
    simpa [FiniteAdditiveEncoding.indexed_lattice_pair] using h (𝓛.ε.symm g).1 (𝓛.ε.symm g).2 k.1 ⟨k.2, trivial⟩
  · simpa [FiniteAdditiveEncoding.indexed_lattice_pair] using congrFun₂ h (𝓛.ε (g, a)) (q, j.1)

lemma index_cardinality_bound_1 (hc : additive_encoding_relation 𝓛 x sc h_arg_2989) (hn : 𝓛.finite_family_bound_1 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (hB : ∀ c, differential_height_functional_condition s α (PolarizedPeriodData c)) :
    differential_height_family_condition (card (chart_arithmetic_condition 𝓛) + (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.integer_index + 𝓛.skew_adjoint_of_hermitian_contraction) + (card (rational_matrix_algebra_extension_condition 𝓛 ⊕ finite_index_type_3 𝓛) +
             (card (is_valuation_admissible 𝓛) + (sc + (2 ^ (𝓛.l + 1) * (𝓛.ArithmeticProjectorData + 𝓛.skew_adjoint_of_hermitian_contraction) + 2 * (c * card 𝓛.integer_index * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) +
             (𝓛.H + 1) * s)))))) (𝓛.T + (h_arg_2989 + (𝓛.H + 1) * α)) fun (P : AdmissibleIndexSplitting 𝓛 x) (y : modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) =>
      P.gram_form_eq_quadratic_of_sum (fun a => 𝓛.indexed_lattice_pair y (a.1, .inr a.2)) (fun c z a b => PolarizedPeriodData c (polynomial_matrix_induction_step z a b)) (𝓛.mat_110 0 y) (𝓛.mat_110 1 y) := by
  have differential_membership_iff : differential_height_family_condition _ _ fun (P : AdmissibleIndexSplitting 𝓛 x) (w : modular_matrix_space 𝓛.T → chart_arithmetic_condition 𝓛 → F) =>
      P.gram_form_eq_quadratic_of_sum (split_lattice_pair w) (fun c z a b => PolarizedPeriodData c (polynomial_matrix_induction_step z a b)) (weighted_adjoint_orbit 0 w) (weighted_adjoint_orbit 1 w) :=
    (encoding_size_bound hc hn hb hB).pol_100.mono le_rfl le_rfl fun P w => sum_assignment_terms P PolarizedPeriodData w
  refine differential_height_family_condition.elim (((exists_paired_lattice_coordinates 𝓛).pro_100 fun _ => ()).mul (differential_membership_iff.exists_polynomial_lift_with_support (κ := 𝓛.PadicComplexValuation ⊕ chart_arithmetic_condition 𝓛) .inr))
    (fun _ y g k => 𝓛.indexed_lattice_pair y (g, k.1) k.2) fun P y w => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases h : w = fun g k => 𝓛.indexed_lattice_pair y (g, k.1) k.2
  · subst h; rfl
  · rw [indicator_eq_zero_of_not h, zero_mul, zero_mul]

omit V in
lemma fro_100 {k₀ A W b c T x : ℕ} (h5 : 10 ^ 8 ≤ T) (abv_100 : b ≤ T) {A' : ℕ} (hA : A ≤ A')
    (h7 : (k₀ + A' + (c + 1) * (W + 1)) * T ^ 5 ≤ x) : k₀ + A + W * b + 2 * (c * W * (T + 1) ^ 4) ≤ 10 * x * T ^ 4 := by
  have hT : 1 ≤ T := by omega
  have integral_base_of_positive_level : (T + 1) ^ 4 ≤ T ^ 5 := calc
    (T + 1) ^ 4 ≤ (2 * T) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ = 16 * T ^ 4 := by ring
    _ ≤ T * T ^ 4 := Nat.mul_le_mul_right _ (by omega)
    _ = T ^ 5 := by ring
  have valuation_of_lie_reduction_1 : T ≤ T ^ 5 := Nat.le_self_pow (by omega) T
  have a1 : k₀ + A ≤ x := calc
    k₀ + A ≤ (k₀ + A' + (c + 1) * (W + 1)) * 1 := by omega
    _ ≤ _ := (Nat.mul_le_mul_left _ (hT.trans valuation_of_lie_reduction_1)).trans h7
  have a2 : W * b ≤ x := (Nat.mul_le_mul (by nlinarith [Nat.zero_le (c * W)]) (abv_100.trans valuation_of_lie_reduction_1)).trans h7
  have a3 : c * W * (T + 1) ^ 4 ≤ x := (Nat.mul_le_mul (by nlinarith) integral_base_of_positive_level).trans h7
  have le_one_sub_inv_mul : 10 * x * 1 ≤ 10 * x * T ^ 4 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hT)
  omega

omit V in
lemma projector_complexity_bound (W skew_adjoint_of_hermitian_contraction ThetaAdditionLaw ArithmeticProjectorData H l c : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (W + skew_adjoint_of_hermitian_contraction) * (L * 2) + 1000 * (l + 2) * (L * 2) * (W + skew_adjoint_of_hermitian_contraction) + (ThetaAdditionLaw + (ArithmeticProjectorData + skew_adjoint_of_hermitian_contraction)) * (L * 2) + (H + 1 + 1) * (W * L) + ArithmeticProjectorData +
      L * 2 * (ArithmeticProjectorData + skew_adjoint_of_hermitian_contraction) + 2 * (c * W * L) ≤ 10 ^ 4 * L * ((c + l + H + 2) * W + (l + 2) * (ThetaAdditionLaw + (ArithmeticProjectorData + skew_adjoint_of_hermitian_contraction))) := by
  have := Nat.mul_le_mul_left ArithmeticProjectorData hL
  nlinarith [Nat.zero_le (W * L), Nat.zero_le (skew_adjoint_of_hermitian_contraction * L), Nat.zero_le (ThetaAdditionLaw * L), Nat.zero_le (ArithmeticProjectorData * L),
    Nat.zero_le (l * W * L), Nat.zero_le (l * skew_adjoint_of_hermitian_contraction * L), Nat.zero_le (l * ThetaAdditionLaw * L), Nat.zero_le (l * ArithmeticProjectorData * L),
    Nat.zero_le (H * W * L), Nat.zero_le (c * W * L)]

omit V in
lemma auxiliary_index_card_le (h5 : 10 ^ 8 ≤ 𝓛.T) (abv_100 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.has_scaled_derivative_denominators + 1) + (c + 1) * (card 𝓛.integer_index + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (chart_arithmetic_condition 𝓛) + (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.integer_index + 𝓛.skew_adjoint_of_hermitian_contraction) + (card (rational_matrix_algebra_extension_condition 𝓛 ⊕ finite_index_type_3 𝓛) +
        (card (is_valuation_admissible 𝓛) + (10 * x * 𝓛.T ^ 4 + (2 ^ (𝓛.l + 1) * (𝓛.ArithmeticProjectorData + 𝓛.skew_adjoint_of_hermitian_contraction) +
        2 * (c * card 𝓛.integer_index * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) + (𝓛.H + 1) * s))))) ≤
      20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
        10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.integer_index + (𝓛.l + 2) * card 𝓛.finite_family_3) := by
  have h1 := fro_100 (A := (𝓛.H + 1) * card 𝓛.has_scaled_derivative_denominators) h5 abv_100 (Nat.mul_le_mul_left _ (Nat.le_succ _)) h7
  have h2 := projector_complexity_bound (card 𝓛.integer_index) 𝓛.skew_adjoint_of_hermitian_contraction 𝓛.ThetaAdditionLaw 𝓛.ArithmeticProjectorData 𝓛.H 𝓛.l c (Nat.one_le_two_pow (n := 𝓛.l))
  have c1 : card (chart_arithmetic_condition 𝓛) = (card 𝓛.integer_index + 𝓛.skew_adjoint_of_hermitian_contraction) * (2 ^ 𝓛.l * 2) := by simp [pow_succ]
  have c2 : card (rational_matrix_algebra_extension_condition 𝓛 ⊕ finite_index_type_3 𝓛) = 𝓛.k₀ + (𝓛.ThetaAdditionLaw + (𝓛.ArithmeticProjectorData + 𝓛.skew_adjoint_of_hermitian_contraction)) * (2 ^ 𝓛.l * 2) +
      (𝓛.H + 1 + 1) * (card 𝓛.integer_index * 2 ^ 𝓛.l) := by simp [pow_succ]
  have curve_point_vanishing_of_fiber_hypotheses : card (is_valuation_admissible 𝓛) = (𝓛.H + 1) * card 𝓛.has_scaled_derivative_denominators + (card 𝓛.integer_index * 𝓛.b + 𝓛.ArithmeticProjectorData) := by simp
  have integer_ring_criterion_of_saturation : card 𝓛.finite_family_3 = 𝓛.ThetaAdditionLaw + (𝓛.ArithmeticProjectorData + 𝓛.skew_adjoint_of_hermitian_contraction) := by simp
  have e : 20 * x * 𝓛.T ^ 4 = 10 * x * 𝓛.T ^ 4 + 10 * x * 𝓛.T ^ 4 := by ring
  rw [c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, e, pow_succ 2 𝓛.l, mul_add (c * card 𝓛.integer_index)]
  omega

omit V in
lemma linear_add_quadratic_le {A W T : ℕ} (h5 : 10 ^ 8 ≤ T) (h7 : (A + (c + 1) * (W + 1)) * T ^ 5 ≤ x) :
    T + (2 * x * T ^ 2 + α) ≤ 3 * x * T ^ 2 + α := by
  have a1 : 1 * T ≤ x := (Nat.mul_le_mul (by nlinarith [Nat.zero_le (c * W)]) (Nat.le_self_pow (by omega) T)).trans h7
  have a2 : x * 1 ≤ x * T ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
  nlinarith

end con_103

end
end Ari_102.PolynomialEliminationData
