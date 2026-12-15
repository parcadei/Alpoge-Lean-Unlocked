module

public import P.GenericPointDegreeComparison_M58773
public import P.LocalSumAddBaseLeBound_M06569

@[expose] public section

namespace Ari_102.PolynomialEliminationData.SiegelGeneratorStep
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
noncomputable section

lemma weight_cutout_sum_bound {complex_scalar_tuple_condition Λ A NormalizedWeightCoordinates : Type} [Fintype complex_scalar_tuple_condition] [Fintype A] [Fintype NormalizedWeightCoordinates] {sd : Λ → Bool} (G : (Λ → F) → A → DifferentialHeightData)
    (nm : (Λ → F) → A → NormalizedWeightCoordinates → F) (b : (NormalizedWeightCoordinates → F) → ℝ)
    (hb : ∀ ν, CutOutInWeight_1 sd (b ν) fun z => ∑ a, algebraic_independent_of_adjoin_eq_top (nm z a = ν) * G z a) (P : (complex_scalar_tuple_condition → Λ → F) → (complex_scalar_tuple_condition → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → P z a → P z' a') {B : ℝ}
    (hB : ∀ z a, P z a → (∀ t, G (z t) (a t) ≠ 0) → ∑ t, b (nm (z t) (a t)) ≤ B) :
    CutOutInWeight_1 (fun p : complex_scalar_tuple_condition × Λ => sd p.2) (B + (card complex_scalar_tuple_condition * card NormalizedWeightCoordinates : ℕ)) fun z =>
      ∑ a : complex_scalar_tuple_condition → A, algebraic_independent_of_adjoin_eq_top (P (fun t l => z (t, l)) a) * ∏ t, G (fun l => z (t, l)) (a t) := by
  let circuit_assignment_condition : (complex_scalar_tuple_condition → NormalizedWeightCoordinates → F) → Prop := fun ν =>
    ∃ z a, (∀ t, nm (z t) (a t) = ν t) ∧ P z a ∧ ∀ t, G (z t) (a t) ≠ 0
  have one : ∀ ν, CutOutInWeight_1 (fun p : complex_scalar_tuple_condition × Λ => sd p.2) B fun z => algebraic_independent_of_adjoin_eq_top (circuit_assignment_condition ν) *
      ∏ t, ∑ a, algebraic_independent_of_adjoin_eq_top (nm (fun l => z (t, l)) a = ν t) * G (fun l => z (t, l)) a := fun ν => by
    by_cases hν : circuit_assignment_condition ν
    · obtain ⟨z, a, e, p, g⟩ := id hν
      refine ((CutOutInWeight_1.witt_filtration_finset_prod fun t => (hb (ν t)).exists_polynomial_lift_with_support (t, ·) fun _ => rfl).mono ?_).congr fun _ => by
        rw [indicator_eq_one_of_true hν, one_mul]
      simpa only [e] using hB z a p g
    · exact CutOutInWeight_1.exists_bounded_local_ideal_expansion.congr fun _ => by rw [indicator_eq_zero_of_not hν, zero_mul]
  refine (CutOutInWeight_1.valuation_monomial_lt_comparison (by simp [← pow_mul, mul_comm]) one).congr fun z => ?_
  simp only [← sum_pi_prod_eq_prod_sum, mul_sum, prod_mul_distrib, prod_indicator_eq_indicator_forall, ← funext_iff]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_left_comm (algebraic_independent_of_adjoin_eq_top (circuit_assignment_condition _)), sum_indicator_unique]
  by_cases g : ∀ t, G (fun l => z (t, l)) (a t) ≠ 0
  · exact congrArg (· * _)
      (indicator_congr ⟨fun p => ⟨_, _, fun _ => rfl, p, g⟩, fun ⟨z', a', e, p, _⟩ => hP _ _ _ _ e p⟩)
  · obtain ⟨t, ht⟩ := not_forall.1 g
    rw [prod_eq_zero (mem_univ t) (not_not.1 ht), mul_zero, mul_zero]

variable {T : ℕ} {Q Λ S : Type}

def exists_map_of_aeval_eq_zero_iff (q : Q) : Λ ⊕ Bool × S → Q × Λ ⊕ Bool × Q × S := Sum.map (q, ·) fun p => (p.1, q, p.2)
def reindex_modular_coordinates (x : modular_matrix_space T → Q × Λ ⊕ Bool × Q × S → F) (t : modular_matrix_space T × Q) : Λ ⊕ Bool × S → F := fun v => x t.1 (exists_map_of_aeval_eq_zero_iff t.2 v)

lemma finite_product_card_estimate [Fintype Q] [Fintype S] {Δ : ℕ} {B : ℝ} {Φ : ((modular_matrix_space T × Q) × (Λ ⊕ Bool × S) → F) → DifferentialHeightData} (c : Bool)
    (H : CutOutInWeight_1 (fun p => Sum.elim (fun _ => false) (fun q : Bool × S => q.1 == c) p.2) B Φ)
    (hB : B ≤ (card (Q × S) * 2 ^ T : ℕ) - Δ) :
    weighted_order_ideal (card (modular_matrix_space T → Q × S → F) / 2 ^ Δ) (fun (q : (modular_matrix_space T → Q × Λ → F) × (modular_matrix_space T → Q × S → F)) b =>
      Φ fun p => reindex_modular_coordinates (polynomial_matrix_induction_step q.1 (cond c q.2 b) (cond c b q.2)) p.1 p.2) := by
  refine ((weighted_order_ideal.comp H (fun q p => reindex_modular_coordinates (polynomial_matrix_induction_step q.1 q.2 q.2) p.1 p.2) fun b p => reindex_modular_coordinates (polynomial_matrix_induction_step 0 b b) p.1 p.2).mono
    ?_).congr fun q b => congrArg Φ (funext fun p => ?_)
  · refine (Real.rpow_le_rpow_of_exponent_le one_le_two hB).trans_eq ?_
    rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast, card_function_space, card_function_space]
    simp [pow_mul]
  · rcases p with ⟨t, l | ⟨_ | _, s⟩⟩ <;> cases c <;> rfl

lemma differential_height_family_bound [Fintype Q] [Fintype Λ] [Fintype S] {A NormalizedWeightCoordinates : Type} [Fintype A] [Fintype NormalizedWeightCoordinates] {DifferentialGeneratingSystem : Frame}
    {h i c m m' : ℕ} (hF : DifferentialGeneratingSystem.Flat i (i + 1) h) (G : (Λ ⊕ Bool × S → F) → A → DifferentialHeightData)
    (nm : (Λ ⊕ Bool × S → F) → A → NormalizedWeightCoordinates → F) (b : (NormalizedWeightCoordinates → F) → Bool → ℝ)
    (hG : ∀ z a, LieSupportProjector 0 i (G z a) ∧ isi_100 DifferentialGeneratingSystem.D (G z a) ≤ 2 ^ m) (hA : card A ≤ 2 ^ m')
    (hc : c + card (modular_matrix_space T × Q) * (m' + m) ≤ h)
    (hb : ∀ ν c, CutOutInWeight_1 (Sum.elim (fun _ => false) fun q : Bool × S => q.1 == c) (b ν c)
      fun z => ∑ a, algebraic_independent_of_adjoin_eq_top (nm z a = ν) * G z a)
    (has_normalized_inverse_data PairedRepresentationBounds : (modular_matrix_space T × Q → Λ ⊕ Bool × S → F) → (modular_matrix_space T × Q → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → (has_normalized_inverse_data z a → has_normalized_inverse_data z' a') ∧ (PairedRepresentationBounds z' a' → PairedRepresentationBounds z a))
    (hB : ∀ z a, has_normalized_inverse_data z a → ¬ PairedRepresentationBounds z a → (∀ t, G (z t) (a t) ≠ 0) →
      ∑ t, (b (nm (z t) (a t)) false + b (nm (z t) (a t)) true) ≤
        2 * ((card (Q × S) * 2 ^ T : ℕ) - DifferentialGeneratingSystem.Δ - (card (modular_matrix_space T × Q) * card NormalizedWeightCoordinates : ℕ))) :
    frame_kernel_comparison DifferentialGeneratingSystem h i 1 c
      (fun z a a' => ∑ y, algebraic_independent_of_adjoin_eq_top (has_normalized_inverse_data (reindex_modular_coordinates (polynomial_matrix_induction_step z a a')) y) * ∏ t, G (reindex_modular_coordinates (polynomial_matrix_induction_step z a a') t) (y t))
      fun z a a' => ∑ y, algebraic_independent_of_adjoin_eq_top (has_normalized_inverse_data (reindex_modular_coordinates (polynomial_matrix_induction_step z a a')) y ∧ PairedRepresentationBounds (reindex_modular_coordinates (polynomial_matrix_induction_step z a a')) y) *
        ∏ t, G (reindex_modular_coordinates (polynomial_matrix_induction_step z a a') t) (y t) := by
  let sd : (modular_matrix_space T × Q → Λ ⊕ Bool × S → F) → (modular_matrix_space T × Q → A) → Bool := fun z a =>
    decide (∑ t, b (nm (z t) (a t)) true ≤ ∑ t, b (nm (z t) (a t)) false)
  let P := fun c z a => has_normalized_inverse_data z a ∧ ¬ PairedRepresentationBounds z a ∧ sd z a = c
  have cut := fun c => finite_product_card_estimate (Δ := DifferentialGeneratingSystem.Δ) c (weight_cutout_sum_bound G nm (b · c) (hb · c) (P c)
    (B := (card (Q × S) * 2 ^ T : ℕ) - DifferentialGeneratingSystem.Δ - (card (modular_matrix_space T × Q) * card NormalizedWeightCoordinates : ℕ))
    (fun z a z' a' e p => ⟨(hP _ _ _ _ e).1 p.1, mt (hP _ _ _ _ e).2 p.2.1, by simpa only [sd, e] using p.2.2⟩)
    fun z a p g => by
      have := hB z a p.1 p.2.1 g
      have e := p.2.2
      rw [sum_add_distrib] at this
      cases c <;> simp only [sd, decide_eq_true_eq, decide_eq_false_iff_not, not_le] at e <;> linarith)
    (by linarith)
  have f670928 : ∀ (R : (modular_matrix_space T × Q → A) → Prop) (z : modular_matrix_space T × Q → _), LieSupportProjector 0 i (∑ y, algebraic_independent_of_adjoin_eq_top (R y) * ∏ t, G (z t) (y t)) :=
    fun R z => LieSupportProjector.pol_100 fun _ _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul (LieSupportProjector.witt_filtration_finset_prod fun _ _ => (hG _ _).1)
  have galois_valuation_estimate : ∀ (R : (modular_matrix_space T × Q → A) → Prop) (z : modular_matrix_space T × Q → _),
      isi_100 DifferentialGeneratingSystem.D (∑ y, algebraic_independent_of_adjoin_eq_top (R y) * ∏ t, G (z t) (y t)) ≤ 2 ^ (card (modular_matrix_space T × Q) * (m' + m)) := fun R z => by
    refine (differential_height_data_sum_le _ _).trans ((sum_le_card_nsmul _ _ ((2 ^ m) ^ card (modular_matrix_space T × Q)) fun y _ => ?_).trans ?_)
    · refine nonarchimedean_matrix_mul_bound.trans ((mul_le_of_le_one_left (matrix_norm_nonneg _ _) (integral_bound_le_one _)).trans ?_)
      refine (size_prod_le _ _).trans ((prod_le_prod₀ (fun _ _ => matrix_norm_nonneg _ _) fun _ _ => (hG _ _).2).trans_eq ?_)
      rw [prod_const, card_univ]
    · rw [card_univ, card_function_space, nsmul_eq_mul, mul_comm _ (m' + m), pow_mul, pow_add, mul_pow]
      gcongr
      exact_mod_cast Nat.pow_le_pow_left hA _
  refine frame_kernel_comparison.drop (BoundedTranscendenceData := fun z a a' => ∑ y, algebraic_independent_of_adjoin_eq_top (P false (reindex_modular_coordinates (polynomial_matrix_induction_step z a a')) y) * ∏ t, G (reindex_modular_coordinates (polynomial_matrix_induction_step z a a') t) (y t))
    (DualDerivationBasis := fun z a a' => ∑ y, algebraic_independent_of_adjoin_eq_top (P true (reindex_modular_coordinates (polynomial_matrix_induction_step z a a')) y) * ∏ t, G (reindex_modular_coordinates (polynomial_matrix_induction_step z a a') t) (y t)) hF
    (fun z a a' => ?_) (fun _ _ _ => ⟨f670928 _ _, f670928 _ _, f670928 _ _⟩) (fun _ _ _ => ⟨galois_valuation_estimate _ _, galois_valuation_estimate _ _⟩) hc (cut false).swap
    (cut true)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← add_mul, ← add_mul]
  generalize reindex_modular_coordinates (polynomial_matrix_induction_step z a a') = x
  by_cases h1 : has_normalized_inverse_data x y <;> by_cases h2 : PairedRepresentationBounds x y <;> cases h3 : sd x y <;> simp [P, h1, h2, h3]

end
end Ari_102.PolynomialEliminationData.SiegelGeneratorStep
