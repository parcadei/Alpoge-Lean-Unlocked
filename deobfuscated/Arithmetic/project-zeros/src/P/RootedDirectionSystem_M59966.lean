module

public import P.ExistsUnimodularOfEvalIndependent_M33103
import P.PrimeIdealExtensionStep_M03968

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteIncidence
open Finset FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i s u m : ℕ} {p : MonomialParameters} {J PrimeAdicLiftingHypotheses T : Type} [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype T]
  (A : finite_window x w) (CompatibleTorsionAction : finite_index_family_3 J PrimeAdicLiftingHypotheses T x w) (exists_unique_adic_variable_lift : PrimeAdicLiftingHypotheses ↪ T) (em : CompatibleLevelCorrespondences x ↪ Fin w) (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F)
  (y : J → BranchedFiberData x w → F) (t : J → Bool × BranchedFiberData x w → F)

def projective_residue_value (u : J → period_block_projection x w → F) (σ : J → HomogeneousMonomialCircuit x w → F) : DifferentialHeightData := ∏ j, exists_scaled_comparison_maps A (c j) (u j) (σ j) (y j) (t j)
def RootedDirectionSystem (u : J → period_block_projection x w → F) (σ : J → HomogeneousMonomialCircuit x w → F) (Y : PrimitiveIdempotentData x → weighted_index_family J T x w → F) : DifferentialHeightData :=
  projective_residue_value A c y t u σ * ∏ κ, trdeg_of_independent_coordinate_polynomials CompatibleTorsionAction c (fun j k => u j (.inl k)) σ κ (Y κ)
def differential_height_data_of_coordinates (u : J → period_block_projection x w → F) (Y : PrimitiveIdempotentData x → weighted_index_family J T x w → F) : DifferentialHeightData :=
  (∏ o, IntegralFieldRealization (auxiliary_quartic_bounds exists_unique_adic_variable_lift em c u o)) * ∏ κ, IntegralFieldRealization (Y κ)
def monomial_parameter_condition_1 (D i : ℕ) (p : MonomialParameters) (u m : ℕ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ PrimeAdicLiftingHypotheses) → F),
  lifting_coefficient_condition (fun j k => c (j, k)) → finite_family_count_condition D i p u m
    (fun z : J × BranchedFiberData κ w → F =>
      algebraic_independent_of_adjoin_eq_top (∀ a b, compatible_rows (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => CompatibleTorsionAction κ (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y) fun _ y => trace_square_real_le y

variable {A c y t}
lemma support_constraints_of_nonzero_residue (h1 : coefficient_order_condition A) {u σ} (h : projective_residue_value A c y t u σ ≠ 0) (j : J) :
    level_correspondence_condition (c j (.inl true)) (fun k => u j (.inl k)) ∧
    (∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) ∧
    ∀ h c i, u j (.inl (.inr (h, c))) = 0 → σ j (h, ⟨c, i⟩) = 0 :=
  ultrametric_theta_torsion_criterion h1 fun e => h (prod_eq_zero (mem_univ j) e)

lemma comap_height_product_bound (h1 : coefficient_order_condition A) (u σ Y) : RootedDirectionSystem A CompatibleTorsionAction c y t u σ Y * differential_height_data_of_coordinates exists_unique_adic_variable_lift em c u Y =
    algebraic_independent_of_adjoin_eq_top (lifting_coefficient_condition c ∧ ∀ j, u j = u (bool_pair_map c j)) * projective_residue_value A c y t u σ *
      ∏ κ, trdeg_of_independent_coordinate_polynomials CompatibleTorsionAction c (fun j k => u j (.inl k)) σ κ (Y κ) * IntegralFieldRealization (Y κ) := by
  by_cases h : projective_residue_value A c y t u σ = 0
  · simp [RootedDirectionSystem, h]
  rw [RootedDirectionSystem, differential_height_data_of_coordinates, lift_eq_coefficient_indicator exists_unique_adic_variable_lift em fun j => ⟨(support_constraints_of_nonzero_residue h1 h j).1, (support_constraints_of_nonzero_residue h1 h j).2.1⟩,
    prod_mul_distrib]
  ring

lemma indicator_product_bound {a : DifferentialHeightData} {r : ℝ} (h : isi_100 D a ≤ r) (q : Prop) : isi_100 D (a * algebraic_independent_of_adjoin_eq_top q) ≤ r := by
  rw [mul_comm]
  exact HeightTransfer_1.indicator_mul_norm.trans h
lemma product_height_le {I : Type} [Fintype I] {f : I → DifferentialHeightData} {n : ℕ} (h : ∀ j, isi_100 D (f j) ≤ 2 ^ n) :
    isi_100 D (∏ j, f j) ≤ 2 ^ (card I * n) :=
  HeightTransfer_1.product_height_le h

lemma residue_weight_card_le (hA : ∀ b y, LieSupportProjector i (i + 1) (A b y) ∧ isi_100 D (A b y) ≤ 2 ^ (2 * s)) (u σ) :
    LieSupportProjector i (i + 1) (projective_residue_value A c y t u σ) ∧ isi_100 D (projective_residue_value A c y t u σ) ≤ 2 ^ (card J * (2 * s)) := by
  have h j : LieSupportProjector i (i + 1) (exists_scaled_comparison_maps A (c j) (u j) (σ j) (y j) (t j)) ∧
      isi_100 D (exists_scaled_comparison_maps A (c j) (u j) (σ j) (y j) (t j)) ≤ 2 ^ (2 * s) := by
    unfold exists_scaled_comparison_maps LevelCorrespondenceLifting
    split_ifs
    · exact hA _ _
    · exact ⟨(hA _ _).1.mul (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928, indicator_product_bound (hA _ _).2 _⟩
    · rw [indicator_mul_indicator]
      exact ⟨(is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928, (integral_bound_le_one _).trans (one_le_pow₀ one_le_two)⟩
  exact ⟨LieSupportProjector.witt_filtration_finset_prod fun j _ => (h j).1, product_height_le fun j => (h j).2⟩

lemma finite_family_count_succ (h1 : coefficient_order_condition A) (hA : ∀ b y, LieSupportProjector i (i + 1) (A b y) ∧ isi_100 D (A b y) ≤ 2 ^ (2 * s))
    (h3 : monomial_parameter_condition_1 CompatibleTorsionAction D (i + 1) p u m) (U : J → period_block_projection x w → F) (σ : J → HomogeneousMonomialCircuit x w → F) :
    finite_family_count_condition D (i + 1) p (card (PrimitiveIdempotentData x) * u) (card J * (2 * s) + card (PrimitiveIdempotentData x) * m)
      (fun _ : Unit => algebraic_independent_of_adjoin_eq_top (lifting_coefficient_condition c ∧ ∀ j, U j = U (bool_pair_map c j)) * projective_residue_value A c y t U σ *
        algebraic_independent_of_adjoin_eq_top (∀ j, σ j = σ (bool_pair_map c j)))
      (fun _ (Y : PrimitiveIdempotentData x → weighted_index_family J T x w → F) => algebraic_independent_of_adjoin_eq_top (lifting_coefficient_condition c ∧ ∀ j, U j = U (bool_pair_map c j)) * projective_residue_value A c y t U σ *
        ∏ κ, trdeg_of_independent_coordinate_polynomials CompatibleTorsionAction c (fun j k => U j (.inl k)) σ κ (Y κ) * IntegralFieldRealization (Y κ))
      fun _ Y b => ∑ κ, trace_square_real_le (Y κ) b := by
  by_cases h0 : algebraic_independent_of_adjoin_eq_top (lifting_coefficient_condition c ∧ ∀ j, U j = U (bool_pair_map c j)) * projective_residue_value A c y t U σ = 0
  · exact count_condition_of_zero (fun _ => by rw [h0, zero_mul]) fun _ _ => by rw [h0, zero_mul]
  have wed_100 := of_indicator_ne_zero (left_ne_zero_of_mul h0)
  have hi := positive_trace_bool_pair c wed_100.1
  have z := support_constraints_of_nonzero_residue h1 (right_ne_zero_of_mul h0)
  have e j : (fun k => U j (.inl k)) = fun k => U (bool_pair_map c j) (.inl k) := by rw [wed_100.2 j]
  rw [indicator_congr (permutation_invariant_of_support hi (fun j => (z j).1) (fun j => (z j).2.2) e), ← prod_indicator_eq_indicator_forall]
  exact family_count_mul (finite_family_count_condition.witt_filtration_finset_prod fun κ : PrimitiveIdempotentData x => finite_condition_specialize (h3 κ.2 _ (matrix_base_change_criterion (L := Unit) hi
      (fun j => (z j).1) e κ).1) fun q => σ q.1 (κ.1, ⟨κ.2, q.2⟩)) _
    (fun _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul ((residue_weight_card_le hA U σ).1.mono (Nat.zero_le _) le_rfl))
    fun _ => HeightTransfer_1.indicator_mul_norm.trans (residue_weight_card_le hA U σ).2

lemma family_count_of_projector_bound (h1 : coefficient_order_condition A) (hA : ∀ b y, LieSupportProjector i (i + 1) (A b y) ∧ isi_100 D (A b y) ≤ 2 ^ (2 * s))
    (h3 : monomial_parameter_condition_1 CompatibleTorsionAction D (i + 1) p u m) (v : J → period_block_projection x w ⊕ HomogeneousMonomialCircuit x w → F) :
    finite_family_count_condition D (i + 1) p (card (PrimitiveIdempotentData x) * u) (card J * (2 * s) + card (PrimitiveIdempotentData x) * m)
      (fun _ : Unit => constraint_indicator_product A c y t v)
      (fun _ Y => RootedDirectionSystem A CompatibleTorsionAction c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) Y *
        differential_height_data_of_coordinates exists_unique_adic_variable_lift em c (fun j k => v j (.inl k)) Y) fun _ Y b => ∑ κ, trace_square_real_le (Y κ) b := by
  refine (finite_family_count_succ CompatibleTorsionAction h1 hA h3 (fun j k => v j (.inl k)) fun j k => v j (.inr k)).congr
    (fun _ => ?_) fun _ _ => sum_congr rfl fun Y _ => congrArg _ (comap_height_product_bound CompatibleTorsionAction exists_unique_adic_variable_lift em h1 _ _ Y)
  simp only [constraint_indicator_product, projective_residue_value, ← indicator_mul_indicator, funext_iff, Sum.forall, forall_and]
  ring

end
end Ari_102.PolynomialEliminationData.FiniteIncidence
