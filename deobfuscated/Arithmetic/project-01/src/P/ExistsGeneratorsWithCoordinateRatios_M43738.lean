module

public import P.PadicComplexValuation_M36468
public import P.ProjectiveGeneratorsTrdegBound_M88508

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
  h.pol_100.mono le_rfl le_rfl fun i x => by
    simp only [e]
    exact sum_indicator_eq_mul (G i x) fun _ => Ψ i x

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

lemma selected_index_and_derivative_bounds (p : SplitIndexSystem 𝓛) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : modular_matrix_space 𝓛.T × 𝓛.integer_index) :
    integral_field_realization_norm_of_coords (p.addition_formula_derivatives o) = (p.selected_weight_index (o.1, .inl o.2)).elim 0 Fin.val ∧ integral_field_realization_norm_of_coords (p.addition_formula_derivatives o) < 𝓛.H + 1 := by
  have h : (p.selected_weight_index (o.1, .inl o.2)).elim 0 Fin.val < 𝓛.H + 1 := by
    cases p.selected_weight_index (o.1, .inl o.2) with
    | none => exact Nat.succ_pos _
    | some c => exact c.2
  have e : integral_field_realization_norm_of_coords (p.addition_formula_derivatives o) = _ := decode_encode_of_lt_two_pow (h.trans_le hb)
  exact ⟨e, e ▸ h⟩

lemma card_derivative_fiber_le {p : SplitIndexSystem 𝓛} (hp : p.AffineRelationSystem) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (c : Fin (𝓛.H + 1)) :
    #{o : modular_matrix_space 𝓛.T × 𝓛.integer_index | integral_field_realization_norm_of_coords (p.addition_formula_derivatives o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  refine le_trans (card_le_card fun o ho => ?_) (hp.2.2.2.2 c)
  rw [mem_filter, (selected_index_and_derivative_bounds p hb o).1] at ho
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  rw [hd] at ho
  exact mem_filter.2 ⟨mem_univ _, hd.trans (congrArg some (Fin.ext ho.2))⟩

def theta_tensor_coordinate (s : F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.integer_index × Fin 𝓛.b ⊕ (𝓛.integer_index ⊕ 𝓛.integer_index ⊕ Fin 𝓛.ThetaAdditionLaw) × modular_matrix_space 𝓛.l → is_projective_tensor_power 𝓛 :=
  Sum.elim (fun k => .inr (.inr (.inl k))) fun k => .inl (k.1.elim (fun q => .inl (.inl q, Fin.cons s k.2))
    (Sum.elim (fun q => .inr (.inr (e, q, k.2))) fun r => .inr (.inl (.inr (.inl r, Fin.cons s k.2)))))

lemma exists_bounded_split_parameters [V : Val] {c : ℕ} (hn : 𝓛.finite_family_bound_1 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (s : F) (e : Fin (𝓛.H + 1 + 1)) :
    ∃ Θ : (modular_matrix_space 𝓛.T → is_projective_tensor_power 𝓛 → F) → DifferentialHeightData, has_prescribed_valuation_exponents (c * card 𝓛.integer_index * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) Θ ∧
      ∀ p : SplitIndexSystem 𝓛, p.AffineRelationSystem → ∀ w γ u, Θ (extend_frame_evaluation p w γ u) = p.orbit_height_data s γ (weighted_adjoint_orbit s w) (exists_generators_with_coordinate_ratios u e) := by
  obtain ⟨Θ, h1, h2⟩ := hn (modular_matrix_space 𝓛.l)
  refine ⟨fun x => Θ fun g i => x g (theta_tensor_coordinate s e i), ?_, fun p hp w γ u => ?_⟩
  · refine exists_nonzero_twisted_power_sum.mono (exists_nonzero_twisted_power_sum.comp (f := fun x i => x (theta_tensor_coordinate s e i)) (has_prescribed_valuation_exponents.lift h1) fun _ => .exists_complex_lattice_realization _) (le_of_eq ?_)
    simp
  · have hk : ∀ o : modular_matrix_space 𝓛.T × 𝓛.integer_index,
        (fun t => extend_frame_evaluation p w γ u o.1 (theta_tensor_coordinate s e (.inl (o.2, t)))) = p.addition_formula_derivatives o := fun _ => rfl
    refine (h2 (fun g i => extend_frame_evaluation p w γ u g (theta_tensor_coordinate s e i)) (by simpa only [hk] using card_derivative_fiber_le hp hb)
      fun o => by simpa only [hk] using (selected_index_and_derivative_bounds p hb o).2).trans (indicator_congr ?_)
    exact ⟨fun h g j => ⟨fun q => h g (.inl q) j, fun r => h g (.inr r) j⟩, fun h g q j => by
      cases q with
      | inl q => exact (h g j).1 q
      | inr r => exact (h g j).2 r⟩

lemma theta_extend_frame_evaluation [V : Val] : ∃ Θ : (modular_matrix_space 𝓛.T → is_projective_tensor_power 𝓛 → F) → DifferentialHeightData, has_prescribed_valuation_exponents (2 ^ (𝓛.l + 1) * (𝓛.ArithmeticProjectorData + 𝓛.skew_adjoint_of_hermitian_contraction)) Θ ∧
    ∀ (p : SplitIndexSystem 𝓛) w γ u, Θ (extend_frame_evaluation p w γ u) = p.differential_height_data_of_convex_param γ (split_lattice_pair w) := by
  have modular_matrix_entry : ∀ k : 𝓛.finite_family_3 × modular_matrix_space (𝓛.l + 1), depends_on_one_coordinate fun x : is_projective_tensor_power 𝓛 → F => x (.inl (.inr (.inl (.inr k)))) :=
    fun _ => .exists_complex_lattice_realization _
  have h := joint_weight_filtration_forall fun j : modular_matrix_space (𝓛.l + 1) => joint_weight_filtration_and
    (joint_weight_filtration_forall fun r : Fin 𝓛.ArithmeticProjectorData => joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (.inr (.inr (.inr r)))) (modular_matrix_entry (.inr (.inl r), j))
      (modular_matrix_entry (.inr (.inl r), j)) fun a b _ => a ≠ 1 → b = 0)
    (joint_weight_filtration_forall fun a : Fin 𝓛.skew_adjoint_of_hermitian_contraction => joint_weight_filtration_ternary (modular_matrix_entry (.inr (.inr a), j)) (depends_on_one_coordinate.exists_complex_lattice_realization (.inl (.inl (.inr a, j))))
      (modular_matrix_entry (.inr (.inr a), j)) fun a b _ => a = b)
  refine ⟨_, exists_nonzero_twisted_power_sum.mono (exists_nonzero_twisted_power_sum.loc h) (by simp), fun p w γ u => ?_⟩
  rw [prod_indicator_eq_indicator_forall]
  refine indicator_congr (forall₂_congr fun g j => and_congr_left' (forall_congr' fun r => imp_congr_left ?_))
  simp [extend_frame_evaluation, lie_100, indicator_eq_one_iff_2]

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
