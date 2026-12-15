module
public import P.PadicComplexValuation_M36468
public import P.ProjectiveGeneratorsTrdegBound_M88508
public import P.AdmissibleSubobjectAction_M84920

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

lemma differential_height_family_condition.elim [Val] {ι κ I : Type} {T s α : ℕ} [Fintype κ] {Φ : I → (modular_matrix_space T → ι ⊕ κ → F) → DifferentialHeightData}
    {Ψ : I → (modular_matrix_space T → ι → F) → DifferentialHeightData} (h : differential_height_family_condition s α Φ) (G : I → (modular_matrix_space T → ι → F) → modular_matrix_space T → κ → F)
    (e : ∀ i x b, Φ i (fun g => Sum.elim (x g) (b g)) = algebraic_independent_of_adjoin_eq_top (b = G i x) * Ψ i x) : differential_height_family_condition (card κ + s) α Ψ :=
  h.pol_100.mono le_rfl le_rfl fun i x => by simp only [e]; exact sum_indicator_eq_mul (G i x) fun _ => Ψ i x

namespace con_103
variable (𝓛 : FiniteAdditiveEncoding)

abbrev chart_arithmetic_condition := (𝓛.integer_index ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction) × modular_matrix_space (𝓛.l + 1)
abbrev rational_matrix_algebra_extension_condition := Fin 𝓛.k₀ ⊕ 𝓛.finite_family_3 × modular_matrix_space (𝓛.l + 1)
abbrev finite_index_type_3 := Fin (𝓛.H + 1 + 1) × 𝓛.integer_index × modular_matrix_space 𝓛.l
abbrev is_valuation_admissible := Fin (𝓛.H + 1) × 𝓛.has_scaled_derivative_denominators ⊕ 𝓛.integer_index × Fin 𝓛.b ⊕ Fin 𝓛.ArithmeticProjectorData
abbrev is_projective_tensor_power := (chart_arithmetic_condition 𝓛 ⊕ rational_matrix_algebra_extension_condition 𝓛 ⊕ finite_index_type_3 𝓛) ⊕ is_valuation_admissible 𝓛

variable {𝓛}

def lie_100 (p : SplitIndexSystem 𝓛) (g : modular_matrix_space 𝓛.T) : is_valuation_admissible 𝓛 → F :=
  Sum.elim (fun k => p.derivation_relation_of_vanishing k.1 g k.2) (Sum.elim (fun k => p.addition_formula_derivatives (g, k.1) k.2)
    fun r => algebraic_independent_of_adjoin_eq_top (p.selected_weight_index (g, .inr (.inl (r, false))) ≠ none))
def weighted_adjoint_orbit (s : F) (w : modular_matrix_space 𝓛.T → chart_arithmetic_condition 𝓛 → F) : 𝓛.Adj_101 := fun g k => w g (.inl k.1, Fin.cons s k.2)
def split_lattice_pair (w : modular_matrix_space 𝓛.T → chart_arithmetic_condition 𝓛 → F) (a : modular_matrix_space 𝓛.T × Fin 𝓛.skew_adjoint_of_hermitian_contraction) : BoundedLatticePairs (𝓛.l + 1) := fun j => w a.1 (.inr a.2, j)
def exists_generators_with_coordinate_ratios (u : modular_matrix_space 𝓛.T → finite_index_type_3 𝓛 → F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.Adj_101 := fun g k => u g (e, k)
def extend_frame_evaluation (p : SplitIndexSystem 𝓛) (w : modular_matrix_space 𝓛.T → chart_arithmetic_condition 𝓛 → F) (γ : 𝓛.ConvexEquivariantParametrization) (u : modular_matrix_space 𝓛.T → finite_index_type_3 𝓛 → F) (g : modular_matrix_space 𝓛.T) : is_projective_tensor_power 𝓛 → F :=
  Sum.elim (Sum.elim (w g) (Sum.elim (γ g) (u g))) (lie_100 p g)

def theta_tensor_coordinate (s : F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.integer_index × Fin 𝓛.b ⊕ (𝓛.integer_index ⊕ 𝓛.integer_index ⊕ Fin 𝓛.ThetaAdditionLaw) × modular_matrix_space 𝓛.l → is_projective_tensor_power 𝓛 :=
  Sum.elim (fun k => .inr (.inr (.inl k))) fun k => .inl (k.1.elim (fun q => .inl (.inl q, Fin.cons s k.2))
    (Sum.elim (fun q => .inr (.inr (e, q, k.2))) fun r => .inr (.inl (.inr (.inl r, Fin.cons s k.2)))))

lemma exists_bounded_split_parameters [V : Val] {c : ℕ} (hn : 𝓛.finite_family_bound_1 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (s : F) (e : Fin (𝓛.H + 1 + 1)) :
    ∃ Θ : (modular_matrix_space 𝓛.T → is_projective_tensor_power 𝓛 → F) → DifferentialHeightData, has_prescribed_valuation_exponents (c * card 𝓛.integer_index * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) Θ ∧
      ∀ p : SplitIndexSystem 𝓛, p.AffineRelationSystem → ∀ w γ u, Θ (extend_frame_evaluation p w γ u) = p.orbit_height_data s γ (weighted_adjoint_orbit s w) (exists_generators_with_coordinate_ratios u e) := by
  obtain ⟨Θ, hΘ, wed_100⟩ := hn (modular_matrix_space 𝓛.l)
  refine ⟨fun x => Θ fun g k => x g (theta_tensor_coordinate s e k), prescribed_exponents_mono_congr (has_prescribed_valuation_exponents.lift (by let _ : Val := Val.aeval_zero_of_universal_vanishing; exact prescribed_exponents_comp_coordinatewise hΘ fun k => depends_on_one_coordinate.exists_complex_lattice_realization (theta_tensor_coordinate s e k)))
    (by simp) fun x => rfl, fun p ok w γ u => ?_⟩
  have hk : (fun (o : modular_matrix_space 𝓛.T × 𝓛.integer_index) t => extend_frame_evaluation p w γ u o.1 (theta_tensor_coordinate s e (.inl (o.2, t)))) = p.addition_formula_derivatives := rfl
  have hk' (o : modular_matrix_space 𝓛.T × 𝓛.integer_index) : (fun t => extend_frame_evaluation p w γ u o.1 (theta_tensor_coordinate s e (.inl (o.2, t)))) = p.addition_formula_derivatives o := rfl
  show Θ (fun g k => extend_frame_evaluation p w γ u g (theta_tensor_coordinate s e k)) = _
  rw [wed_100 _ (fun c' => by simp only [hk']; exact SplitIndexSystem.card_derivative_fiber_le hb ok c') (fun o => by rw [hk']; exact SplitIndexSystem.derivative_coordinate_norm_lt hb ok o)]
  rw [hk]
  refine indicator_congr (forall_congr' fun g => ?_)
  simp only [Sum.forall, forall_and]
  exact and_congr forall_comm forall_comm

lemma theta_extend_frame_evaluation [V : Val] : ∃ Θ : (modular_matrix_space 𝓛.T → is_projective_tensor_power 𝓛 → F) → DifferentialHeightData, has_prescribed_valuation_exponents (2 ^ (𝓛.l + 1) * (𝓛.ArithmeticProjectorData + 𝓛.skew_adjoint_of_hermitian_contraction)) Θ ∧
    ∀ (p : SplitIndexSystem 𝓛) w γ u, Θ (extend_frame_evaluation p w γ u) = p.differential_height_data_of_convex_param γ (split_lattice_pair w) := by
  let P : modular_matrix_space (𝓛.l + 1) × (Fin 𝓛.ArithmeticProjectorData ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction) → (is_projective_tensor_power 𝓛 → F) → Prop := fun j y => j.2.elim
    (fun r => y (.inr (.inr (.inr r))) ≠ 1 → y (.inl (.inr (.inl (.inr (.inr (.inl r), j.1))))) = 0)
    fun a => y (.inl (.inr (.inl (.inr (.inr (.inr a), j.1))))) = y (.inl (.inl (.inr a, j.1)))
  have hP : joint_weight_filtration (2 ^ (𝓛.l + 1) * (𝓛.ArithmeticProjectorData + 𝓛.skew_adjoint_of_hermitian_contraction)) fun y => algebraic_independent_of_adjoin_eq_top (∀ j, P j y) := by
    refine growth_le_of_power_bound (joint_weight_filtration_forall (s := 1) fun j => ?_) (by simp)
    rcases j with ⟨j, r | a⟩
    · exact joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr (Sum.inr (Sum.inr r)))) fun a b _ => a ≠ 1 → b = 0
    · exact joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inl (Sum.inl (Sum.inr a, j)))) fun a b _ => a = b
  refine ⟨fun x => ∏ g, algebraic_independent_of_adjoin_eq_top (∀ j, P j (x g)),
    prescribed_exponents_mono_congr (prescribed_exponents_of_prefix_permutation (joint_weight_filtration_reindex hP fun i => ((0 : modular_matrix_space 𝓛.T), i))) le_rfl fun x => by simp only [add_zero], ?_⟩
  intro p w γ u
  have h1 (q : Prop) : (algebraic_independent_of_adjoin_eq_top q : F) ≠ 1 ↔ ¬ q := by by_cases hq : q <;> simp [indicator_eq_one_of_true, indicator_eq_zero_of_not, hq]
  dsimp only
  rw [prod_indicator_eq_indicator_forall]
  refine indicator_congr (forall_congr' fun g => ?_)
  simp only [Prod.forall, Sum.forall, P, extend_frame_evaluation, lie_100, split_lattice_pair, Sum.elim_inl, Sum.elim_inr, h1, ne_eq, not_not, forall_and]

def iterate_tensor_coordinate (c : Fin (𝓛.H + 1)) : 𝓛.IterateGrowthBounds ⊕ Bool × 𝓛.AuxiliaryHypotheses → is_projective_tensor_power 𝓛 :=
  Sum.elim (Sum.elim (fun k => .inr (.inl (c, k))) (Sum.elim (fun k => .inl (.inr (.inl (.inr k))))
      fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c, k.2.1), k.2.2)))))
    fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c.succAbove k.2.1, k.2.2.1), k.2.2.2)))

lemma extend_frame_evaluation_component (p : SplitIndexSystem 𝓛) (w γ u) (c : Fin (𝓛.H + 1)) : (fun g i => extend_frame_evaluation p w γ u g (iterate_tensor_coordinate c i)) =
    polynomial_matrix_induction_step (p.commuting_span_involution_bound c (γ, (𝓛.orbit_approximation_equiv_prod c (exists_generators_with_coordinate_ratios u c.castSucc)).1, (𝓛.orbit_approximation_equiv_prod c (exists_generators_with_coordinate_ratios u c.succ)).1))
      (𝓛.orbit_approximation_equiv_prod c (exists_generators_with_coordinate_ratios u c.castSucc)).2 (𝓛.orbit_approximation_equiv_prod c (exists_generators_with_coordinate_ratios u c.succ)).2 := by
  funext g i
  rcases i with (k | k | ⟨_ | _, k⟩) | ⟨_ | _, k⟩ <;> rfl

end con_103

end
end Ari_102.PolynomialEliminationData
