module

public import P.BlockMemLieAlgebraIff_M44252

@[expose] public section

namespace Ari_102.PolynomialEliminationData.HeightTransfer_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J PrimeAdicLiftingHypotheses L : Type} [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype L] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ)
  (e₄ : PrimeAdicLiftingHypotheses ↪ Fin t) (e₅ : Fin n ↪ Fin t)

def finite_degree_bound (D : ℕ) : ℕ := (D + 1) * (2 * 6 ^ D + 2 * 6 ^ D) + (D + 1) + 5

abbrev finite_index_type_1 (D : ℕ) := ((Fin (D + 1) → Prop) × (Fin (D + 1) → F)) × (Bool → Prop) × F × F

lemma residual_independence_filtration_bound {κ : Type} (ρ : J × (Bool ⊕ PrimeAdicLiftingHypotheses) → κ) (o : κ) (y : J) {v : (κ → F) → J → F} {u : (κ → F) → F}
    (wed_100 : ∀ j, depends_on_one_coordinate (v · j)) (hu : depends_on_one_coordinate u) (ψ : finite_index_type_1 D → F) : joint_weight_filtration (8 * 2 ^ finite_degree_bound D) fun z => algebraic_independent_of_adjoin_eq_top (z o =
      ψ ((height_bound_of_local_estimates g (lie_projection_bound_mono fun p => z (ρ p)) D y, fun s => v z ((aeval_preserves_congruence g D s)⁻¹ y)), lie_projection_bound_mono (fun p => z (ρ p)) y, v z y, u z)) := by
  have l : ∀ {f : (κ → F) → F}, depends_on_one_coordinate f → linear_transform_condition 1 f := fun ⟨i, φ, h⟩ => funext h ▸ linear_transform_condition.tendsto_of_flat_valuation_transfer i φ
  have t : ∀ j, linear_transform_condition 2 fun z : κ → F => lie_projection_bound_mono (fun p => z (ρ p)) j := fun j => (linear_transform_condition.exists_complex_lattice_realization _).exists_rescaled_parameter_bounds (.exists_complex_lattice_realization _) fun a b t =>
    a = 1 ∧ (b = 1 ↔ t = true)
  have f := fun (s : Fin (D + 1)) j => (linear_transform_condition_pair g t s j).mono
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) s.is_le))
  have valuation_transfer_of_weights := linear_transform_condition_pi fun s => (f s ((aeval_preserves_congruence g D s)⁻¹ y)).exists_rescaled_parameter_bounds (f s y) fun a b =>
    a.1 false ∧ a.2 ∧ b.2 ∧ (s.1 ≠ D → b.1 true)
  have view := (valuation_transfer_of_weights.exists_rescaled_parameter_bounds (linear_transform_condition_pi fun s => l (wed_100 ((aeval_preserves_congruence g D s)⁻¹ y))) Prod.mk).exists_rescaled_parameter_bounds
    ((t y).exists_rescaled_parameter_bounds ((l (wed_100 y)).exists_rescaled_parameter_bounds (l hu) Prod.mk) Prod.mk) fun a b => ψ (a, b)
  exact admissible_linear_transform (((linear_transform_condition.exists_complex_lattice_realization o).exists_rescaled_parameter_bounds view fun a b => algebraic_independent_of_adjoin_eq_top (a = b)).mono (by simp [finite_degree_bound]; omega))

def finite_index_type_1.exists_local_analytic_test {D : ℕ} (b : Bool) (p : finite_index_type_1 D) : Prop := cond b (p.1.1 (.last D)) (p.2.1 true ∧ ¬ ∃ s, p.1.1 s)
def finite_index_type_1.algebraic_dependence_over_tower {D : ℕ} (b : Bool) (p : finite_index_type_1 D) : F := cond b (algebraic_independent_of_adjoin_eq_top (p.2.1 true) * p.2.2.1) (complexity_select_option p.1.1 p.1.2)

variable {ι : Type} [Nonempty ι] (ρ : J × (Bool ⊕ PrimeAdicLiftingHypotheses) → ι) (ρ' : J × L → ι)

lemma local_test_algebraic_independence : Mie_100 (card (Bool × J) * (8 * 2 ^ finite_degree_bound D))
    fun (z : ι → F) (p : Bool × J) => algebraic_independent_of_adjoin_eq_top (exists_local_analytic_test g D (fun p => z (ρ p)) p.1 p.2) := by
  let _ := Val.aeval_zero_of_universal_vanishing
  exact joint_weight_filtration_congr (joint_weight_filtration_forall fun p : Bool × J => residual_independence_filtration_bound g D (fun p => .inl (ρ p)) (.inr p) p.2 (fun _ => .const 0)
    (.const 0) fun u => algebraic_independent_of_adjoin_eq_top (u.exists_local_analytic_test p.1)) fun z => indicator_congr funext_iff

lemma coordinate_reduction_condition (hk : card J < 2 ^ n) (r : Bool × J → ι) : Mie_100 (card Bool * ((card J + 1) * (6 * n + 1)))
    fun (z : ι → F) (p : Bool × Fin (card J + 1) × Fin n) => valuation_nat_cast_eq_one_of_ne_zero n (matrix_reduction_of_auxiliary_bounds (fun j => z (r (p.1, j)) = 1) p.2.1) p.2.2 := by
  let _ := Val.aeval_zero_of_universal_vanishing
  refine joint_weight_filtration_congr (joint_weight_filtration_forall fun b => joint_weight_of_coordinate_dependence (act := fun z j => z (.inl (r (b, j))))
    (r := fun z t i => z (.inr (b, t, i))) (fun _ => .exists_complex_lattice_realization _) fun _ _ => .exists_complex_lattice_realization _) fun z => indicator_congr ?_
  simp only [funext_iff, Prod.forall]
  exact forall₂_congr fun b t => ⟨fun h => by rw [funext h]; exact decode_encode_of_lt_two_pow ((card_le_univ _).trans_lt hk),
    fun h => congrFun (tuple_eq_of_code h)⟩

def transformed_pair_mem (c : J × (Bool ⊕ PrimeAdicLiftingHypotheses) → F) (ν : Bool → J → Fin n → F) (z : J × L → F) (j : J) : RationalMatrixFamilyBounds (t + 1) L → F :=
  Sum.elim (block_mem_lie_algebra_iff g D e₄ e₅ c ν j) fun p => algebraic_dependence_over_tower g D c (fun y => z (y, p.2)) p.1 j

lemma pair_membership_of_substitution (r : Bool → J → Fin n → ι) : Mie_100 (card (J × RationalMatrixFamilyBounds (t + 1) L) * (8 * 2 ^ finite_degree_bound D))
    fun (z : ι → F) (p : J × RationalMatrixFamilyBounds (t + 1) L) =>
      transformed_pair_mem g D e₄ e₅ (fun p => z (ρ p)) (fun b y i => z (r b y i)) (fun p => z (ρ' p)) p.1 p.2 := by
  let _ := Val.aeval_zero_of_universal_vanishing
  let κ := ι ⊕ J × RationalMatrixFamilyBounds (t + 1) L
  refine joint_weight_filtration_congr (joint_weight_filtration_forall ?_) fun z => indicator_congr funext_iff
  rintro ⟨y, (_ | ⟨b, i⟩) | i⟩
  · exact residual_independence_filtration_bound g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => algebraic_independent_of_adjoin_eq_top (u.2.1 true ∨ u.exists_local_analytic_test true)
  · refine i.cases (residual_independence_filtration_bound g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => algebraic_independent_of_adjoin_eq_top (u.exists_local_analytic_test b)) fun j => ?_
    exact residual_independence_filtration_bound g D (κ := κ) (fun p => .inl (ρ p)) _ y
      (fun y => depends_on_one_coordinate_extend e₄ (fun i => Sum.inl (ρ (y, .inr i))) j) (depends_on_one_coordinate_extend e₅ (fun i => Sum.inl (r b y i)) j)
      fun u => if u.exists_local_analytic_test b then u.2.2.2 else u.algebraic_dependence_over_tower b
  · exact residual_independence_filtration_bound g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun y => .exists_complex_lattice_realization (.inl (ρ' (y, i.2)))) (.const 0)
      (finite_index_type_1.algebraic_dependence_over_tower i.1)

lemma finite_family_specialization_bound [Nonempty J] (hk : card J < 2 ^ n) {s : ℕ} {Φ : (ι ⊕ J × RationalMatrixFamilyBounds (t + 1) L → F) → DifferentialHeightData} (h : joint_weight_filtration s Φ) :
    joint_weight_filtration (card J * (50 * 2 ^ finite_degree_bound D * (n + card (RationalMatrixFamilyBounds (t + 1) L) + 1)) + s) fun z : ι → F => Φ (Sum.elim z fun p =>
      transformed_pair_mem g D e₄ e₅ (fun p => z (ρ p)) (weighted_product_pos_and_bound g D (fun p => z (ρ p)) n) (fun p => z (ρ' p)) p.1 p.2) := by
  have f := (local_test_algebraic_independence g D ρ).use ((coordinate_reduction_condition hk Sum.inr).use
    ((pair_membership_of_substitution g D e₄ e₅ (fun p => .inl (.inl (ρ p))) (fun p => .inl (.inl (ρ' p)))
      fun b y i => .inr (b, (Fintype.equivFin J y).castSucc, i)).use
      (joint_weight_filtration_reindex h (Sum.map (fun i => .inl (.inl i)) id))))
  refine growth_le_of_power_bound (joint_weight_filtration_congr f fun z => congrArg Φ ?_) ?_
  · ext (i | i)
    · rfl
    · simp only [Sum.map_inr, id, Sum.elim_inl, Sum.elim_inr, indicator_eq_one_iff_2]; congr!
  · have n0 : 1 ≤ card J := Fintype.card_pos
    have exists_square_decomposition_of_quartic : 1 ≤ 2 ^ finite_degree_bound D := Nat.one_le_two_pow
    simp only [Fintype.card_prod J, Fintype.card_prod Bool, Fintype.card_prod (Fin _), Fintype.card_fin,
      Fintype.card_bool]
    clear f h
    generalize card J = N, 2 ^ finite_degree_bound D = a, card (RationalMatrixFamilyBounds (t + 1) L) = l at *
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le n0
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le exists_square_decomposition_of_quartic
    ring_nf
    omega

end
end Ari_102.PolynomialEliminationData.HeightTransfer_1
