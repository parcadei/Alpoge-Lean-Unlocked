module

public import P.AffineRelationSystem_M35346
public import P.DerivationResidueSet_M48178

@[expose] public section

namespace Ari_102.PolynomialEliminationData.complex_pair_condition
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

variable {T η : ℕ} {ι PrimeAdicLiftingHypotheses Kv : Type}

lemma card_iterated_function_operator : card (iterated_function_operator T η) = 2 ^ T * 2 ^ η := by simp
lemma card_finite_scale_index : card (finite_scale_index T η) = 2 * (2 ^ T * 2 ^ η) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin]
  ring

namespace TranslatedThresholdFamily
variable (G : TranslatedThresholdFamily T η) {m : (ι → F) → iterated_function_operator T η → modular_matrix_space η}
lemma signed_term_depends_on_one_coordinate (hm : ∀ i t, depends_on_one_coordinate (m · i t)) (s i t) : depends_on_one_coordinate fun x => G.signed_matrix_term s (m x) i t :=
  (hm i t).map (· + G.weighted_sum_on_count_fibre s i.1 t)
lemma mid_depends_on_one_coordinate [Nonempty ι] (hm : ∀ i t, depends_on_one_coordinate (m · i t)) (i t) : depends_on_one_coordinate fun x => G.mid (m x) i t := by
  simp only [mid_apply]
  exact depends_on_one_coordinate.depends_on_one_coordinate_dite (fun _ => hm i _) fun _ => .const _

def exists_rescaled_parameter_bounds (col : (iterated_function_operator T η → modular_matrix_space T) → iterated_function_operator T η → modular_matrix_space η) (s : Bool) : iterated_function_operator T η → modular_matrix_space η :=
  cond s (col (G.mid (col Prod.fst))) (col Prod.fst)

lemma exists_affine_relation_system_1 (hc : finite_family_condition_3) (PrimeAdicLiftingHypotheses : Type) [Fintype PrimeAdicLiftingHypotheses] (hT : 5 ≤ T) (hη : η ≤ T) :
    ∃ m : (iterated_function_operator T η → Bool ⊕ PrimeAdicLiftingHypotheses → F) → Bool → iterated_function_operator T η → modular_matrix_space η, (∀ c, lifting_coefficient_condition c → G.AffineRelationSystem c (m c)) ∧
    ∀ (ι : Type) (c : (ι → F) → iterated_function_operator T η → Bool ⊕ PrimeAdicLiftingHypotheses → F) (o : (ι → F) → Bool → finite_scale_index T η → Option (Bool × Fin η) → F),
      (∀ j t, depends_on_one_coordinate (c · j t)) → (∀ s p t, depends_on_one_coordinate (o · s p t)) →
      joint_weight_filtration (10 ^ 16 * (2 ^ T * 2 ^ η) * (card PrimeAdicLiftingHypotheses + T) ^ 5) fun x => algebraic_independent_of_adjoin_eq_top (o x = G.derivation_relation_of_vanishing (c x) (m (c x)) ∧ lifting_coefficient_condition (c x)) := by
  have blo_104 : 2 ^ T * 2 ^ η ≤ 2 ^ (2 * T) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨col, h1, h2⟩ := exists_modular_matrix_encoding hc (iterated_function_operator T η) PrimeAdicLiftingHypotheses (Fin T) (σ := 2 * T) (η := η) (card_iterated_function_operator.trans_le blo_104) (by omega)
  have ok : ∀ c, lifting_coefficient_condition c → G.AffineRelationSystem c (G.exists_rescaled_parameter_bounds (col c)) := fun c h => by
    have n0 := (h2 c Prod.fst h).2 Prod.snd fun i j _ _ e _ e' => Prod.ext e e'
    refine ⟨?_, ?_⟩ <;> rintro (_ | _)
    exacts [(h2 c _ h).1, (h2 c _ h).1, n0, (h2 c _ h).2 _ (indexed_presentation_signed_false n0)]
  refine ⟨fun c => G.exists_rescaled_parameter_bounds (col c), ok, fun ι c o lc lo => ?_⟩
  have : Nonempty ι := ⟨(lo true (0, 0, 0) none).choose⟩
  let B := Option Bool × iterated_function_operator T η × Fin η
  have lb : ∀ b j t, depends_on_one_coordinate fun x : ι ⊕ B → F => x (.inr (b, j, t)) := fun _ _ _ => .exists_complex_lattice_realization _
  have h_loc_10770 : ∀ j t, depends_on_one_coordinate fun x : ι ⊕ B → F => c (fun i => x (.inl i)) j t := fun j t => (lc j t).exists_polynomial_lift_with_support Sum.inl
  let m : (ι ⊕ B → F) → Bool → iterated_function_operator T η → modular_matrix_space η := fun x s j t => x (.inr (some s, j, t))
  have separating_coordinates_smul : ∀ s j t, depends_on_one_coordinate fun x => G.rational_bound_of_scaled_adjoint_pair (m x) s j t := by
    rintro (_ | _) j t
    exacts [.const _, G.mid_depends_on_one_coordinate (lb _) j t]
  have lp : ∀ (s : Bool) (j : iterated_function_operator T η) t, depends_on_one_coordinate fun x => cond s (G.signed_matrix_term false (m x false) j) j.2 t := by
    rintro (_ | _) j t
    exacts [.const _, G.signed_term_depends_on_one_coordinate (lb _) _ j t]
  have hM : 3 * (2 ^ T * 2 ^ η) ≤ 2 ^ (2 * T + 2) := by rw [pow_add]; omega
  refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and (joint_weight_filtration_and
    (joint_weight_filtration_forall fun s : Bool => h1 _ _ (fun x => G.rational_bound_of_scaled_adjoint_pair (m x) s) (fun x => m x s) h_loc_10770 (separating_coordinates_smul s) (lb (some s)))
    (tagged_family_size_bound (b := 10 * (card PrimeAdicLiftingHypotheses + T)) (scaled_pair_sum := fun x => G.signed_matrix_term true (m x true)) h_loc_10770 (G.signed_term_depends_on_one_coordinate (lb _) _)
      (lb none) (card_iterated_function_operator.le.trans (by omega)) hM (by simp; omega)))
    (joint_weight_filtration_forall fun s : Bool => coordinate_dependence_of_action (b := 10 * (card PrimeAdicLiftingHypotheses + T)) (ν := fun x => G.slice_intersection_dimension_bound (c fun i => x (.inl i)) (m x) s)
      (val := fun x i => correspondence_growth_conditions (cond s (G.signed_matrix_term false (m x false) i) i.2) fun t => x (.inr (none, i, t))) flatten_block_vector
      (fun j => h_loc_10770 j (.inl true)) (fun j => depends_on_one_coordinate_combination (separating_coordinates_smul s j) (h_loc_10770 j _) (G.signed_term_depends_on_one_coordinate (lb _) s j))
      (fun j => depends_on_one_coordinate_pair (lp s j) (lb none j)) (fun p t => (lo s p t).exists_polynomial_lift_with_support Sum.inl)
      ((congrArg₂ (· + ·) card_iterated_function_operator card_finite_scale_index).le.trans (by omega)) hM (by simp; omega)))
    (fun x p => p.1.elim (lead (c x) (G.signed_matrix_term true (G.exists_rescaled_parameter_bounds (col (c x)) true)) p.2.1 p.2.2)
      fun s => G.exists_rescaled_parameter_bounds (col (c x)) s p.2.1 p.2.2) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, leading_coordinate_iff_repr]
    constructor
    · rintro ⟨⟨e1, e2, h⟩, spe_100⟩
      have e : m (Sum.elim x b) = G.exists_rescaled_parameter_bounds (col (c x)) := by
        have e0 : m (Sum.elim x b) false = col (c x) Prod.fst := e1 false
        funext s
        cases s
        · exact e0
        · exact (e1 true).trans (congrArg (fun y => col (c x) (G.mid y)) e0)
      rw [e] at e2 spe_100
      refine ⟨funext ?_, funext fun s => ?_, h⟩
      · rintro ⟨_ | s, j, t⟩
        exacts [congrFun₂ e2 j t, congrFun₃ e s j t]
      · simpa only [derivation_relation_of_vanishing, ← e2] using (output_condition_iff flatten_block_vector_injective ((ok _ h).eq_of_slice_invariant_eq s)).1 (spe_100 s)
    · rintro ⟨rfl, e, h⟩
      refine ⟨⟨?_, rfl, h⟩, fun s => (output_condition_iff flatten_block_vector_injective ((ok _ h).eq_of_slice_invariant_eq s)).2 (congrFun e s)⟩
      rintro (_ | _) <;> rfl
  · simp only [B, Fintype.card_prod (Option Bool), Fintype.card_prod (iterated_function_operator T η), card_iterated_function_operator, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_option]
    have a1 : (card PrimeAdicLiftingHypotheses + T + 2 * T + 1) ^ 5 ≤ (4 * (card PrimeAdicLiftingHypotheses + T)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have a2 : (card PrimeAdicLiftingHypotheses + T) ^ 3 ≤ (card PrimeAdicLiftingHypotheses + T) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : η ≤ (card PrimeAdicLiftingHypotheses + T) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
    rw [mul_pow] at a1
    rw [mul_pow]
    generalize (card PrimeAdicLiftingHypotheses + T) ^ 5 = y, (card PrimeAdicLiftingHypotheses + T) ^ 3 = z, (card PrimeAdicLiftingHypotheses + T + 2 * T + 1) ^ 5 = w,
      2 ^ T * 2 ^ η = n at *
    nlinarith [Nat.mul_le_mul_left n a1, Nat.mul_le_mul_left n a2, Nat.mul_le_mul_left n a3]
end TranslatedThresholdFamily

end
end Ari_102.PolynomialEliminationData.complex_pair_condition
