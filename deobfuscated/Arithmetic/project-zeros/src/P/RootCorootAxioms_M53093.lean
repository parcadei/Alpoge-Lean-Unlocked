module

public import P.ExistsPolynomialLiftWithSupport_M32581
public import P.ProjectiveGeneratorsTrdegBound_M88508
import P.ShiftedEvaluationComplexity_M65418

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
set_option maxRecDepth 8000
variable {l a n analytic_growth_bound_of_local_estimates : ℕ} {𝓜 : FiniteEvaluationScheme l} (e : ∀ k, 𝓜.ConjugateIntegralOrder k ↪ Fin a) (cd : 𝓜.PrimitiveIdempotentData → Fin analytic_growth_bound_of_local_estimates → F)
abbrev RootCorootAxioms (analytic_growth_bound_of_local_estimates l a n : ℕ) := Fin analytic_growth_bound_of_local_estimates ⊕ Fin a × Fin l ⊕ Fin a × Fin n
def differential_height_of_lattice_pairs (h_loc_6176 : Fin analytic_growth_bound_of_local_estimates → F) (sh : Fin a × Fin l → F) (u : Fin a → BoundedLatticePairs l) : DifferentialHeightData :=
  ∏ k, if h_loc_6176 = cd k then 𝓜.base k fun r p => u (e k r) (p + fun i => sh (e k r, i)) else 1
def FiniteReductionBounds {J T V : Type} [Zero T] [Zero V] (t : J → T) (v : J → V) : Prop :=
  ∀ j j' : Option J, j.elim 0 t = j'.elim 0 t → j.elim 0 v = j'.elim 0 v
lemma exists_weights_on_image {J A T V : Type} [Zero T] [Zero V] {c : Option A ↪ T} (hc : c none = 0)
    (t : J → Option A)
    (v : J → V) : FiniteReductionBounds (fun j => c (t j)) v ↔
      ∃ w : A → V, (∀ i, (∀ j, t j ≠ some i) → w i = 0) ∧ ∀ j, v j = (t j).elim 0 w := by
  have e1 : ∀ j : Option J, j.elim 0 (fun j => c (t j)) = c (j.bind t) := by
    rintro (_ | j) <;> simp [hc]
  constructor
  · intro h
    refine ⟨fun i => if hi : ∃ j, t j = some i then v hi.choose else 0,
      fun i hi => dif_neg fun ⟨j, hj⟩ => hi j hj, fun j => ?_⟩
    cases integral_polynomial_relation_holds : t j with
    | none => simpa using h (some j) none (by simp [integral_polynomial_relation_holds, hc])
    | some i =>
      have hi : ∃ j, t j = some i := ⟨j, integral_polynomial_relation_holds⟩
      simp only [Option.elim_some, dif_pos hi]
      exact h (some j) (some hi.choose) (by simp [integral_polynomial_relation_holds, hi.choose_spec])
  · rintro ⟨w, -, hw⟩ j j' h
    have e2 : ∀ j : Option J, j.elim 0 v = (j.bind t).elim 0 w := by
      rintro (_ | j) <;> simp [hw]
    simp only [e1, c.injective.eq_iff] at h
    rw [e2, e2, h]

variable {finite_index_type_3 model_pair_subobject : Type} [Fintype finite_index_type_3] [Fintype model_pair_subobject]
def IntegralMatrixHypotheses (derivative_transformed_section : finite_index_type_3 → RootCorootAxioms analytic_growth_bound_of_local_estimates l a n → F) (exi_145 : model_pair_subobject → Fin n → F) (w : model_pair_subobject → BoundedLatticePairs l) : DifferentialHeightData :=
  ∑ u : finite_index_type_3 × Fin a → BoundedLatticePairs l, algebraic_independent_of_adjoin_eq_top (FiniteReductionBounds (Sum.elim (fun j k => derivative_transformed_section j.1 (.inr (.inr (j.2, k)))) exi_145)
      (Sum.elim u w)) *
    ∏ j, differential_height_of_lattice_pairs e cd (fun k => derivative_transformed_section j (.inl k)) (fun k => derivative_transformed_section j (.inr (.inl k))) fun r => u (j, r)

private lemma auxiliary_coefficient_complexity [Val] {ι : Type} {s : ℕ} (h : ∀ k, auxiliary_coefficient_polynomial s (𝓜.base k)) (h_loc_6176 : Fin analytic_growth_bound_of_local_estimates → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → modular_matrix_space l → ι) :
    joint_weight_filtration (card 𝓜.PrimitiveIdempotentData + (card 𝓜.PrimitiveIdempotentData * (5 * analytic_growth_bound_of_local_estimates + 1) + (a * 2 ^ l +
      (a * (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) + card 𝓜.PrimitiveIdempotentData * (10 * s)))))
    fun x =>
      differential_height_of_lattice_pairs e cd (fun k => x (h_loc_6176 k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  have h_loc_17867 := Mie_100.lie_100 fun k => indicator_constraint_complexity h_loc_6176 (cd k)
  have args := Mie_100.wei_100 fun r => shifted_evaluation_complexity (ι := ι ⊕ 𝓜.PrimitiveIdempotentData)
    (fun i => .inl (sh (r, i))) fun p => .inl (u r p)
  have ops := joint_weight_filtration_prod fun k => finite_configuration_condition_holds_2 _ _ _
    (fun z : (ι ⊕ 𝓜.PrimitiveIdempotentData) ⊕ Fin a × modular_matrix_space l → F => z (.inl (.inr k))) (depends_on_one_coordinate.exists_complex_lattice_realization _)
    (joint_weight_filtration_reindex (h k) fun exists_finite_level_representatives : 𝓜.ConjugateIntegralOrder k × modular_matrix_space l => .inr (e k exists_finite_level_representatives.1, exists_finite_level_representatives.2))
  refine (h_loc_17867.use (args.use ops)).mono (by simp) fun x => ?_
  simp only [differential_height_of_lattice_pairs]
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : (fun i => x (h_loc_6176 i)) = cd k <;> simp [hk]

private lemma auxiliary_complexity_le_power [Val] {ι : Type} {s q : ℕ} (h : ∀ k, auxiliary_coefficient_polynomial s (𝓜.base k)) (h_loc_6176 : Fin analytic_growth_bound_of_local_estimates → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → modular_matrix_space l → ι) (h2 : card 𝓜.PrimitiveIdempotentData + analytic_growth_bound_of_local_estimates ≤ q) (h3 : a + 999 ≤ q)
    (h_loc_24669 : 1000 ≤ q) (h4 : l ≤ q) (abv_100 : 2 ^ l ≤ s) : joint_weight_filtration (s * q ^ 25) fun x =>
      differential_height_of_lattice_pairs e cd (fun k => x (h_loc_6176 k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  haveI : Fact (2 ≤ q) := ⟨by omega⟩
  refine growth_le_of_power_bound (auxiliary_coefficient_complexity e cd h h_loc_6176 sh u) ?_
  have hs1 : 1 ≤ s := le_trans Nat.one_le_two_pow abv_100
  have hK : card 𝓜.PrimitiveIdempotentData ≤ s * q ^ 1 := by nlinarith
  have residue_matrix_finset_property : 5 * analytic_growth_bound_of_local_estimates + 1 ≤ q ^ 2 := by nlinarith
  have hl : l + 1 + 1 ≤ q ^ 2 := by nlinarith
  generalize 2 ^ l = t at *
  refine le_mul_pow_of_le_exponent (add_le_scaled_power hK (add_le_scaled_power (mul_le_mul_pow_add hK residue_matrix_finset_property) (add_le_scaled_power (exists_uniform_correspondence_bound_1 (le_mul_pow_zero abv_100) (valuation_mul_le_of_le_one_1 (by omega)))
    (add_le_scaled_power (exists_uniform_correspondence_bound_1 (mul_le_mul_pow_add (mul_le_mul_pow_add (exists_uniform_correspondence_bound_1 (add_le_scaled_power (le_mul_pow_zero abv_100) (le_mul_pow_zero abv_100)) (valuation_mul_le_of_le_one_1 h_loc_24669)) hl) (pow_le_pow_mul_of_le_pow_2 2 hl)) (valuation_mul_le_of_le_one_1 (by omega)))
      (exists_uniform_correspondence_bound_1 (exists_uniform_correspondence_bound_1 (le_mul_pow_zero le_rfl) (valuation_mul_le_of_le_one_1 (by omega))) (valuation_mul_le_of_le_one_1 (by omega))))))) (by omega)

private lemma finite_index_complexity_bound [Val] {ι : Type} [Nonempty ι] {s σ q N : ℕ} (h : ∀ k, auxiliary_coefficient_polynomial s (𝓜.base k))
    (derivative_transformed_section : finite_index_type_3 → RootCorootAxioms analytic_growth_bound_of_local_estimates l a n → ι) (exi_145 : model_pair_subobject → Fin n → ι) (w : model_pair_subobject → modular_matrix_space l → ι) (hi : card finite_index_type_3 ≤ N)
    (ho : card model_pair_subobject ≤ N) (hN : 1 ≤ N) (hσ : N * (a + 2) ≤ 2 ^ σ) (hσ' : σ + 1 ≤ q ^ 2)
    (h2 : card 𝓜.PrimitiveIdempotentData + analytic_growth_bound_of_local_estimates ≤ q) (h3 : a + 999 ≤ q) (h_loc_24669 : 1000 ≤ q) (h4 : l ≤ q) (h5 : n ≤ 2 ^ l)
    (abv_100 : 2 ^ l ≤ s) : joint_weight_filtration (N * (s * q ^ 50)) fun x =>
      IntegralMatrixHypotheses e cd (fun j k => x (derivative_transformed_section j k)) (fun j k => x (exi_145 j k)) fun j k => x (w j k) := by
  have cons := coordinate_field_cons (ι ⊕ (finite_index_type_3 × Fin a) × modular_matrix_space l) (Option (finite_index_type_3 × Fin a ⊕ model_pair_subobject)) (Fin n) (modular_matrix_space l) σ
    (fun y j => j.elim 0 (Sum.elim (fun ad_intertwine_mul_vec k => y (.inl (derivative_transformed_section ad_intertwine_mul_vec.1 (.inr (.inr (ad_intertwine_mul_vec.2, k))))))
      fun o k => y (.inl (exi_145 o k))))
    (fun y j => j.elim 0 (Sum.elim (fun ad_intertwine_mul_vec p => y (.inr (ad_intertwine_mul_vec, p))) fun o p => y (.inl (w o p))))
    (by simp; nlinarith [Nat.mul_le_mul_right a hi])
    (by rintro (_ | (_ | _)) k <;> first | exact depends_on_one_coordinate.const 0 | exact depends_on_one_coordinate.exists_complex_lattice_realization _)
    (by rintro (_ | (_ | _)) p <;> first | exact depends_on_one_coordinate.const 0 | exact depends_on_one_coordinate.exists_complex_lattice_realization _)
  have ops := joint_weight_filtration_prod fun j : finite_index_type_3 => auxiliary_complexity_le_power e cd (ι := ι ⊕ (finite_index_type_3 × Fin a) × modular_matrix_space l) h
    (fun k => .inl (derivative_transformed_section j (.inl k))) (fun k => .inl (derivative_transformed_section j (.inr (.inl k))))
    (fun r p => .inr ((j, r), p)) h2 h3 h_loc_24669 h4 abv_100
  refine (joint_weight_sum (joint_weight_filtration.mul cons ops)).mono ?_ fun x => by
    rw [IntegralMatrixHypotheses, ← sum_curry_eq_sum (A := finite_index_type_3 × Fin a) (B := modular_matrix_space l)]; rfl
  have e1 : card finite_index_type_3 * a + card model_pair_subobject + 1 ≤ N * (a + 2) := by nlinarith [Nat.mul_le_mul_right a hi]
  haveI : Fact (2 ≤ q) := ⟨by omega⟩
  have hs1 : 1 ≤ s := le_trans Nat.one_le_two_pow abv_100
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fun, ZMod.card]
  calc _ ≤ N * a * 2 ^ l + (1000 * (N * (a + 2)) * (n + 2 ^ l + 1) * (σ + 1) ^ 2 +
        N * (s * q ^ 25)) := by gcongr
    _ = N * (a * 2 ^ l + 1000 * (a + 2) * (n + 2 ^ l + 1) * (σ + 1) ^ 2 + s * q ^ 25) := by ring
    _ ≤ N * (s * q ^ 50) := Nat.mul_le_mul_left _ (by
      generalize 2 ^ l = t at *
      exact le_mul_pow_of_le_exponent (add_le_scaled_power (add_le_scaled_power (exists_uniform_correspondence_bound_1 (le_mul_pow_zero abv_100) (valuation_mul_le_of_le_one_1 (by omega))) (mul_le_mul_pow_add (exists_uniform_correspondence_bound_1 (add_le_scaled_power (add_le_scaled_power (le_mul_pow_zero (by omega))
        (le_mul_pow_zero abv_100)) (le_mul_pow_zero hs1)) (int_cast_matrix_mul (valuation_mul_le_of_le_one_1 h_loc_24669) (valuation_mul_le_of_le_one_1 (by omega)))) (pow_le_pow_mul_of_le_pow_2 2 hσ')))
        (mul_le_mul_pow_add (le_mul_pow_zero le_rfl) le_rfl)) (by omega))

private lemma eq_one_or_base (hc : cd.Injective) (h_loc_6176 sh u) :
    differential_height_of_lattice_pairs e cd h_loc_6176 sh u = 1 ∨ ∃ k x, differential_height_of_lattice_pairs e cd h_loc_6176 sh u = 𝓜.base k x := by
  unfold differential_height_of_lattice_pairs
  by_cases h : ∃ k, h_loc_6176 = cd k
  · obtain ⟨k, hk⟩ := h
    exact .inr ⟨k, _, (Fintype.prod_eq_single k fun k' hk' =>
      if_neg fun h' => hk' (hc (h'.symm.trans hk))).trans (if_pos hk)⟩
  · exact .inl (prod_eq_one fun k _ => if_neg fun h' => h ⟨k, h'⟩)

private lemma support_projector_integral_matrix {lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, LieSupportProjector lo hi (𝓜.base k x))
    (derivative_transformed_section : finite_index_type_3 → RootCorootAxioms analytic_growth_bound_of_local_estimates l a n → F)
    (exi_145 : model_pair_subobject → Fin n → F) (w : model_pair_subobject → BoundedLatticePairs l) : LieSupportProjector lo hi (IntegralMatrixHypotheses e cd derivative_transformed_section exi_145 w) := by
  have hs : ∀ h_loc_6176 sh u, LieSupportProjector lo hi (differential_height_of_lattice_pairs e cd h_loc_6176 sh u) := fun h_loc_6176 sh u => by
    rcases eq_one_or_base e cd hc h_loc_6176 sh u with h' | ⟨k, x, h'⟩ <;> rw [h']
    exacts [is_admissible_scalar.tendsto_of_flat_valuation_transfer.f670928, h k x]
  unfold IntegralMatrixHypotheses
  exact LieSupportProjector.pol_100 fun u _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul (LieSupportProjector.witt_filtration_finset_prod fun j _ => hs _ _ _)

private lemma integral_matrix_weight_bound {D local_congruence_of_intertwining : ℕ} (hc : cd.Injective) (h : ∀ k x, isi_100 D (𝓜.base k x) ≤ 2 ^ local_congruence_of_intertwining)
    (derivative_transformed_section : finite_index_type_3 → RootCorootAxioms analytic_growth_bound_of_local_estimates l a n → F) (exi_145 : model_pair_subobject → Fin n → F) (w : model_pair_subobject → BoundedLatticePairs l) :
    isi_100 D (IntegralMatrixHypotheses e cd derivative_transformed_section exi_145 w) ≤ 2 ^ (card finite_index_type_3 * (a * 2 ^ l + local_congruence_of_intertwining)) := by
  have hs : ∀ h_loc_6176 sh u, isi_100 D (differential_height_of_lattice_pairs e cd h_loc_6176 sh u) ≤ 2 ^ local_congruence_of_intertwining := fun h_loc_6176 sh u => by
    rcases eq_one_or_base e cd hc h_loc_6176 sh u with h' | ⟨k, x, h'⟩ <;> rw [h']
    exacts [by rw [local_factor_one]; exact one_le_pow₀ one_le_two, h k x]
  unfold IntegralMatrixHypotheses
  refine (differential_height_data_sum_le _ _).trans
    ((sum_le_card_nsmul _ _ (2 ^ (card finite_index_type_3 * local_congruence_of_intertwining)) fun u _ => ?_).trans ?_)
  · refine nonarchimedean_matrix_mul_bound.trans ((mul_le_of_le_one_left (matrix_norm_nonneg _ _) (integral_bound_le_one _)).trans ?_)
    refine (size_prod_le _ _).trans
      ((prod_le_prod₀ (fun j _ => matrix_norm_nonneg _ _) fun j _ => hs _ _ _).trans ?_)
    rw [prod_const, card_univ, ← pow_mul, mul_comm]
  · rw [card_univ, nsmul_eq_mul]
    simp only [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    push_cast
    rw [← pow_mul, ← pow_add]
    apply le_of_eq
    congr 1
    ring

private lemma integral_matrix_zero_eval (h0 : ∀ k, cd k ≠ 0) :
    IntegralMatrixHypotheses e cd (0 : finite_index_type_3 → RootCorootAxioms analytic_growth_bound_of_local_estimates l a n → F) (0 : model_pair_subobject → Fin n → F) 0 = 1 := by
  rw [IntegralMatrixHypotheses, Fintype.sum_eq_single 0 fun u hu => by
    rw [indicator_eq_zero_of_not, zero_mul]; exact fun h => hu (funext fun j => h (some (.inl j)) none rfl),
    indicator_eq_one_of_true, one_mul]
  · exact prod_eq_one fun j _ => prod_eq_one fun k _ => if_neg fun h => h0 k h.symm
  · intro j j' _
    rcases j with _ | (_ | _) <;> rcases j' with _ | (_ | _) <;> rfl

variable (J M γ : ℕ)
abbrev residue_finset := Σ j : Fin (J + 1), Fin (2 ^ (M - j))
abbrev residue_family_1 := Σ p : residue_finset J M, Fin (2 ^ p.1.1 * 1)
abbrev MinimalPole (analytic_growth_bound_of_local_estimates l a : ℕ) := residue_finset J M × Bool × Fin (2 ^ J * γ + 1) × RootCorootAxioms analytic_growth_bound_of_local_estimates l a J
end
noncomputable section
variable {l a analytic_growth_bound_of_local_estimates : ℕ} {𝓜 : FiniteEvaluationScheme l} (e : ∀ k, 𝓜.ConjugateIntegralOrder k ↪ Fin (a + 1)) (cd : 𝓜.PrimitiveIdempotentData → Fin analytic_growth_bound_of_local_estimates → F)
  (J M γ : ℕ)
def uniform_transport_condition (x : MinimalPole J M γ analytic_growth_bound_of_local_estimates l (a + 1) ⊕ residue_family_1 J M × modular_matrix_space l → F) : DifferentialHeightData :=
  ∏ p : residue_finset J M, IntegralMatrixHypotheses e cd (fun (s : Fin (2 ^ p.1.1 * γ)) k => x (.inl (p, false, Fin.ofNat _ s, k)))
    (fun (s : Fin (2 ^ p.1.1 * 1)) k => x (.inl (p, true, Fin.ofNat _ s, .inr (.inr (0, k)))))
    fun s b => x (.inr (⟨p, s⟩, b))
variable {J M γ}
private lemma sum_residue_weights (h : J ≤ M) (t : ℕ) : ∑ p : residue_finset J M, 2 ^ p.1.1 * t = (J + 1) * 2 ^ M * t := by
  rw [Fintype.sum_sigma]
  have hj : ∀ j : Fin (J + 1), 2 ^ (M - j) * (2 ^ (j : ℕ) * t) = 2 ^ M * t := fun j => by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by have := j.2; omega)]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hj]
  ring
lemma card_residue_family (h : J ≤ M) : card (residue_family_1 J M) = (J + 1) * 2 ^ M := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [sum_residue_weights h 1, mul_one]
lemma analytic_growth_sum_le (h : J ≤ M) :
    card (MinimalPole J M γ analytic_growth_bound_of_local_estimates l a) ≤ (J + 1) * 2 ^ M * (2 * (2 ^ J * γ + 1)) * (analytic_growth_bound_of_local_estimates + a * (l + J)) := by
  have hP : card (residue_finset J M) ≤ (J + 1) * 2 ^ M :=
    (Fintype.card_le_of_injective (fun p => (⟨p, ⟨0, by positivity⟩⟩ : residue_family_1 J M))
      fun p p' e => congrArg Sigma.fst e).trans (card_residue_family h).le
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_sum]
  exact (Nat.mul_le_mul_right _ hP).trans (le_of_eq (by ring))
lemma uniform_transport_zero (h0 : ∀ k, cd k ≠ 0) : uniform_transport_condition e cd J M γ 0 = 1 := by
  unfold uniform_transport_condition
  exact prod_eq_one fun p _ => integral_matrix_zero_eval e cd h0
theorem joint_weight_filtration_transport [Val] {s q : ℕ} (h : ∀ k, auxiliary_coefficient_polynomial s (𝓜.base k)) (hM : J ≤ M) (hγ : 1 ≤ γ)
    (h1 : 2 ^ J * γ ≤ 2 ^ l) (h2 : card 𝓜.PrimitiveIdempotentData + analytic_growth_bound_of_local_estimates ≤ q) (h3 : a + 1000 ≤ q) (h4 : l ≤ q)
    (h5 : J ≤ l) (abv_100 : 2 ^ l ≤ s) :
    joint_weight_filtration ((J + 1) * 2 ^ M * γ * (s * q ^ 50)) (uniform_transport_condition e cd J M γ) := by
  refine (joint_weight_filtration.valuation_bound_finset_prod fun p : residue_finset J M => finite_index_complexity_bound e cd (N := 2 ^ p.1.1 * γ) (σ := l + q) h _ _ _ (by simp)
    (by simp only [Fintype.card_fin, mul_one]; exact Nat.le_mul_of_pos_right _ hγ)
    (Nat.mul_pos (Nat.two_pow_pos _) hγ) ?_ (by nlinarith) h2 (by omega) (by omega) h4
    (h5.trans Nat.lt_two_pow_self.le) abv_100).mono ?_ fun x => rfl
  · have hp : 2 ^ p.1.1 * γ ≤ 2 ^ l :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 p.1.2))).trans h1
    rw [pow_add]
    exact Nat.mul_le_mul hp (by have := Nat.lt_two_pow_self (n := q); omega)
  · apply le_of_eq
    simp only [mul_assoc]
    rw [sum_residue_weights hM]
    ring
theorem uniform_transport_power_bound {D local_congruence_of_intertwining lo hi : ℕ} (hc : cd.Injective)
    (h : ∀ k x, isi_100 D (𝓜.base k x) ≤ 2 ^ local_congruence_of_intertwining ∧ LieSupportProjector lo hi (𝓜.base k x))
    (hM : J ≤ M) (x) :
    isi_100 D (uniform_transport_condition e cd J M γ x) ≤ 2 ^ ((J + 1) * 2 ^ M * γ * ((a + 1) * 2 ^ l + local_congruence_of_intertwining)) ∧
      LieSupportProjector lo hi (uniform_transport_condition e cd J M γ x) := by
  unfold uniform_transport_condition
  refine ⟨(size_prod_le _ _).trans ?_, LieSupportProjector.witt_filtration_finset_prod fun p _ => support_projector_integral_matrix e cd hc (fun k x => (h k x).2) _ _ _⟩
  refine (prod_le_prod₀ (fun p _ => matrix_norm_nonneg _ _)
    fun p _ => integral_matrix_weight_bound e cd hc (fun k x => (h k x).1) _ _ _).trans ?_
  rw [prod_pow_eq_pow_sum]
  apply le_of_eq
  congr 1
  simp only [Fintype.card_fin, mul_assoc]
  rw [sum_residue_weights hM]
  ring

end
end Ari_102.PolynomialEliminationData
