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
lemma exists_weights_on_image {J A T V : Type} [Zero T] [Zero V] {c : Option A ↪ T} (hc : c none = 0) (t : J → Option A)
    (v : J → V) : FiniteReductionBounds (fun j => c (t j)) v ↔
      ∃ w : A → V, (∀ i, (∀ j, t j ≠ some i) → w i = 0) ∧ ∀ j, v j = (t j).elim 0 w := by
  simp only [FiniteReductionBounds, Option.forall, Option.elim_none, Option.elim_some, ← hc, c.injective.eq_iff]
  refine ⟨fun h => ⟨fun i => if h : ∃ j, t j = some i then v h.choose else 0,
    fun i hi => dif_neg (not_exists.2 hi), fun j => ?_⟩, fun ⟨w, _, h⟩ => ?_⟩
  · rcases ht : t j with _ | i
    · exact (h.2 j).1 ht
    · have : ∃ j, t j = some i := ⟨j, ht⟩
      rw [Option.elim_some, dif_pos this]
      exact (h.2 j).2 _ (ht.trans this.choose_spec.symm)
  · simp only [h]
    exact ⟨⟨fun _ => trivial, fun j e => by rw [← e]; rfl⟩, fun j => ⟨fun e => by rw [e]; rfl, fun j' e => by rw [e]⟩⟩

variable {finite_index_type_3 model_pair_subobject : Type} [Fintype finite_index_type_3] [Fintype model_pair_subobject]
def IntegralMatrixHypotheses (derivative_transformed_section : finite_index_type_3 → RootCorootAxioms analytic_growth_bound_of_local_estimates l a n → F) (exi_145 : model_pair_subobject → Fin n → F) (w : model_pair_subobject → BoundedLatticePairs l) : DifferentialHeightData :=
  ∑ u : finite_index_type_3 × Fin a → BoundedLatticePairs l, algebraic_independent_of_adjoin_eq_top (FiniteReductionBounds (Sum.elim (fun j k => derivative_transformed_section j.1 (.inr (.inr (j.2, k)))) exi_145) (Sum.elim u w)) *
    ∏ j, differential_height_of_lattice_pairs e cd (fun k => derivative_transformed_section j (.inl k)) (fun k => derivative_transformed_section j (.inr (.inl k))) fun r => u (j, r)

private lemma auxiliary_coefficient_complexity [Val] {ι : Type} {s : ℕ} (h : ∀ k, auxiliary_coefficient_polynomial s (𝓜.base k)) (h_loc_6176 : Fin analytic_growth_bound_of_local_estimates → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → modular_matrix_space l → ι) :
    joint_weight_filtration (card 𝓜.PrimitiveIdempotentData + (card 𝓜.PrimitiveIdempotentData * (5 * analytic_growth_bound_of_local_estimates + 1) + (a * 2 ^ l +
      (a * (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) + card 𝓜.PrimitiveIdempotentData * (10 * s))))) fun x =>
      differential_height_of_lattice_pairs e cd (fun k => x (h_loc_6176 k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  have h_loc_17867 := Mie_100.lie_100 (g := fun (x : ι → F) k => algebraic_independent_of_adjoin_eq_top ((fun i => x (h_loc_6176 i)) = cd k)) fun k => indicator_constraint_complexity h_loc_6176 (cd k)
  have args := Mie_100.wei_100 fun r => shifted_evaluation_complexity (ι := ι ⊕ 𝓜.PrimitiveIdempotentData) (fun i => .inl (sh (r, i))) fun p => .inl (u r p)
  have ops := joint_weight_filtration_prod fun k => finite_configuration_condition_holds_2 ((ι ⊕ 𝓜.PrimitiveIdempotentData) ⊕ Fin a × modular_matrix_space l) _ _ _ (depends_on_one_coordinate.exists_complex_lattice_realization (.inl (.inr k)))
    (joint_weight_filtration_reindex (h k) fun p => .inr (e k p.1, p.2))
  refine (h_loc_17867.use (args.use ops)).mono (by simp) fun x => ?_
  simp only [differential_height_of_lattice_pairs, Sum.elim_inl, Sum.elim_inr, indicator_eq_one_iff_2]

private lemma auxiliary_complexity_le_power [Val] {ι : Type} {s q : ℕ} (h : ∀ k, auxiliary_coefficient_polynomial s (𝓜.base k)) (h_loc_6176 : Fin analytic_growth_bound_of_local_estimates → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → modular_matrix_space l → ι) (h2 : card 𝓜.PrimitiveIdempotentData + analytic_growth_bound_of_local_estimates ≤ q) (h3 : a + 999 ≤ q)
    (h_loc_24669 : 1000 ≤ q) (h4 : l ≤ q) (abv_100 : 2 ^ l ≤ s) : joint_weight_filtration (s * q ^ 25) fun x =>
      differential_height_of_lattice_pairs e cd (fun k => x (h_loc_6176 k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  refine growth_le_of_power_bound (auxiliary_coefficient_complexity e cd h h_loc_6176 sh u) ?_
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hL : 0 < 2 ^ l := by positivity
  have hl : l + 1 + 1 ≤ q ^ 2 := by nlinarith
  have hk : 5 * analytic_growth_bound_of_local_estimates + 1 ≤ q ^ 2 := by nlinarith
  have h_loc_17867 : card 𝓜.PrimitiveIdempotentData + card 𝓜.PrimitiveIdempotentData * (5 * analytic_growth_bound_of_local_estimates + 1) ≤ s * q ^ 5 :=
    le_trans (le_trans (by pb) (padic_matrix_norm_le_one (by omega))) (Nat.le_mul_of_pos_left _ (by omega))
  rw [← add_assoc]
  generalize 2 ^ l = L at *
  nb

private lemma finite_index_complexity_bound [Val] {ι : Type} [Nonempty ι] {s σ q N : ℕ} (h : ∀ k, auxiliary_coefficient_polynomial s (𝓜.base k))
    (derivative_transformed_section : finite_index_type_3 → RootCorootAxioms analytic_growth_bound_of_local_estimates l a n → ι) (exi_145 : model_pair_subobject → Fin n → ι) (w : model_pair_subobject → modular_matrix_space l → ι) (hi : card finite_index_type_3 ≤ N) (ho : card model_pair_subobject ≤ N)
    (hN : 1 ≤ N) (hσ : N * (a + 2) ≤ 2 ^ σ) (hσ' : σ + 1 ≤ q ^ 2) (h2 : card 𝓜.PrimitiveIdempotentData + analytic_growth_bound_of_local_estimates ≤ q) (h3 : a + 999 ≤ q)
    (h_loc_24669 : 1000 ≤ q) (h4 : l ≤ q) (h5 : n ≤ 2 ^ l) (abv_100 : 2 ^ l ≤ s) : joint_weight_filtration (N * (s * q ^ 50)) fun x =>
      IntegralMatrixHypotheses e cd (fun j k => x (derivative_transformed_section j k)) (fun j k => x (exi_145 j k)) fun j k => x (w j k) := by
  have encode_role_coordinates : card (Option (finite_index_type_3 × Fin a ⊕ model_pair_subobject)) ≤ N * (a + 2) := by simp; nlinarith
  have cons := coordinate_field_cons (ι ⊕ (finite_index_type_3 × Fin a) × modular_matrix_space l) _ (Fin n) (modular_matrix_space l) σ
    (fun x j => j.elim 0 (Sum.elim (fun j k => x (.inl (derivative_transformed_section j.1 (.inr (.inr (j.2, k)))))) fun j k => x (.inl (exi_145 j k))))
    (fun x j => j.elim 0 (Sum.elim (fun j p => x (.inr (j, p))) fun j p => x (.inl (w j p)))) (encode_role_coordinates.trans hσ)
    (by rintro (_ | _ | _) _; exacts [depends_on_one_coordinate.const _, depends_on_one_coordinate.exists_complex_lattice_realization _, depends_on_one_coordinate.exists_complex_lattice_realization _])
    (by rintro (_ | _ | _) _; exacts [depends_on_one_coordinate.const _, depends_on_one_coordinate.exists_complex_lattice_realization _, depends_on_one_coordinate.exists_complex_lattice_realization _])
  have h_loc_12344 := joint_weight_filtration_prod fun j => auxiliary_complexity_le_power (ι := ι ⊕ (finite_index_type_3 × Fin a) × modular_matrix_space l) e cd h (fun k => .inl (derivative_transformed_section j (.inl k)))
    (fun k => .inl (derivative_transformed_section j (.inr (.inl k)))) (fun r p => .inr ((j, r), p)) h2 h3 h_loc_24669 h4 abv_100
  refine (joint_weight_sum (cons.mul h_loc_12344)).mono ?_ fun x => by rw [IntegralMatrixHypotheses, ← sum_curry_eq_sum]; rfl
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hL : 0 < 2 ^ l := by positivity
  generalize 2 ^ l = L at *
  have h_loc_12006 := le_refl (s * q ^ 25)
  calc _ ≤ N * a * L + (1000 * (N * (a + 2)) * (n + L + 1) * (σ + 1) ^ 2 + N * (s * q ^ 25)) := by gcongr
    _ = N * (a * L + (1000 * (a + 2) * (n + L + 1) * (σ + 1) ^ 2 + s * q ^ 25)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nb)

private lemma eq_one_or_base (hc : cd.Injective) (h_loc_6176 sh u) :
    differential_height_of_lattice_pairs e cd h_loc_6176 sh u = 1 ∨ ∃ k x, differential_height_of_lattice_pairs e cd h_loc_6176 sh u = 𝓜.base k x := by
  by_cases h : ∃ k, h_loc_6176 = cd k
  · obtain ⟨k, rfl⟩ := h
    exact .inr ⟨k, _, by simp only [differential_height_of_lattice_pairs, hc.eq_iff, Fintype.prod_ite_eq]; rfl⟩
  · exact .inl (prod_eq_one fun k _ => ite_eq_right fun hk => h ⟨k, hk⟩)

private lemma support_projector_integral_matrix {lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, LieSupportProjector lo hi (𝓜.base k x)) (derivative_transformed_section : finite_index_type_3 → RootCorootAxioms analytic_growth_bound_of_local_estimates l a n → F)
    (exi_145 : model_pair_subobject → Fin n → F) (w : model_pair_subobject → BoundedLatticePairs l) : LieSupportProjector lo hi (IntegralMatrixHypotheses e cd derivative_transformed_section exi_145 w) := by
  refine LieSupportProjector.pol_100 fun u _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul (LieSupportProjector.witt_filtration_finset_prod fun j _ => ?_)
  rcases eq_one_or_base e cd hc _ _ _ with h1 | ⟨k, x, h1⟩ <;> rw [h1]
  exacts [is_admissible_scalar.tendsto_of_flat_valuation_transfer.f670928, h k x]

private lemma integral_matrix_weight_bound {D local_congruence_of_intertwining : ℕ} (hc : cd.Injective) (h : ∀ k x, isi_100 D (𝓜.base k x) ≤ 2 ^ local_congruence_of_intertwining)
    (derivative_transformed_section : finite_index_type_3 → RootCorootAxioms analytic_growth_bound_of_local_estimates l a n → F) (exi_145 : model_pair_subobject → Fin n → F) (w : model_pair_subobject → BoundedLatticePairs l) :
    isi_100 D (IntegralMatrixHypotheses e cd derivative_transformed_section exi_145 w) ≤ 2 ^ (card finite_index_type_3 * (a * 2 ^ l + local_congruence_of_intertwining)) := by
  have h_le_4808 : ∀ h_loc_6176 sh u, isi_100 D (differential_height_of_lattice_pairs e cd h_loc_6176 sh u) ≤ 2 ^ local_congruence_of_intertwining := fun h_loc_6176 sh u => by
    rcases eq_one_or_base e cd hc h_loc_6176 sh u with h1 | ⟨k, x, h1⟩ <;> rw [h1]
    exacts [local_factor_one.trans_le (one_le_pow₀ one_le_two), h k x]
  have term : ∀ (p : Prop) (f : finite_index_type_3 → DifferentialHeightData), (∀ j, isi_100 D (f j) ≤ 2 ^ local_congruence_of_intertwining) →
      isi_100 D (algebraic_independent_of_adjoin_eq_top p * ∏ j, f j) ≤ 2 ^ (card finite_index_type_3 * local_congruence_of_intertwining) := fun p f hf =>
    calc _ ≤ isi_100 D (algebraic_independent_of_adjoin_eq_top p) * isi_100 D (∏ j, f j) := nonarchimedean_matrix_mul_bound
      _ ≤ 1 * ∏ _j : finite_index_type_3, (2 : ℝ) ^ local_congruence_of_intertwining := mul_le_mul (integral_bound_le_one p)
          ((size_prod_le _ _).trans (prod_le_prod₀ (fun j _ => matrix_norm_nonneg _ _) fun j _ => hf j))
          (matrix_norm_nonneg _ _) zero_le_one
      _ = _ := by simp [← pow_mul, mul_comm]
  refine (differential_height_data_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun u _ => term _ _ fun j => h_le_4808 _ _ _).trans_eq ?_)
  simp only [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card, nsmul_eq_mul, ← pow_mul]
  push_cast
  rw [← pow_add]
  congr 1
  ring

private lemma integral_matrix_zero_eval (h0 : ∀ k, cd k ≠ 0) : IntegralMatrixHypotheses e cd (0 : finite_index_type_3 → RootCorootAxioms analytic_growth_bound_of_local_estimates l a n → F) (0 : model_pair_subobject → Fin n → F) 0 = 1 := by
  have h_loc_13213 : ∀ sh u, differential_height_of_lattice_pairs e cd (fun _ => 0) sh u = 1 := fun sh u =>
    prod_eq_one fun k _ => ite_eq_right fun hk => h0 k hk.symm
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : ∀ u : finite_index_type_3 × Fin a → BoundedLatticePairs l, FiniteReductionBounds (Sum.elim (fun (_ : finite_index_type_3 × Fin a) (_ : Fin n) => (0 : F)) (0 : model_pair_subobject → Fin n → F))
      (Sum.elim u (0 : model_pair_subobject → BoundedLatticePairs l)) ↔ u = 0 := fun u => by
    refine ⟨fun H => funext fun j => H (some (.inl j)) none rfl, ?_⟩
    rintro rfl (_ | _ | _) (_ | _ | _) - <;> rfl
  simp only [IntegralMatrixHypotheses, Pi.zero_apply, h_loc_13213, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
  exact (sum_indicator_eq_mul 0 _).trans prod_const_one

variable (J M γ : ℕ)
abbrev residue_finset := Σ j : Fin (J + 1), Fin (2 ^ (M - j))
abbrev residue_family_1 := Σ p : residue_finset J M, Fin (2 ^ p.1.1 * 1)
abbrev MinimalPole (analytic_growth_bound_of_local_estimates l a : ℕ) := residue_finset J M × Bool × Fin (2 ^ J * γ + 1) × RootCorootAxioms analytic_growth_bound_of_local_estimates l a J
end
noncomputable section
variable {l a analytic_growth_bound_of_local_estimates : ℕ} {𝓜 : FiniteEvaluationScheme l} (e : ∀ k, 𝓜.ConjugateIntegralOrder k ↪ Fin (a + 1)) (cd : 𝓜.PrimitiveIdempotentData → Fin analytic_growth_bound_of_local_estimates → F) (J M γ : ℕ)
def uniform_transport_condition (x : MinimalPole J M γ analytic_growth_bound_of_local_estimates l (a + 1) ⊕ residue_family_1 J M × modular_matrix_space l → F) : DifferentialHeightData :=
  ∏ p : residue_finset J M, IntegralMatrixHypotheses e cd (fun (s : Fin (2 ^ p.1.1 * γ)) k => x (.inl (p, false, Fin.ofNat _ s, k)))
    (fun (s : Fin (2 ^ p.1.1 * 1)) k => x (.inl (p, true, Fin.ofNat _ s, .inr (.inr (0, k)))))
    fun s b => x (.inr (⟨p, s⟩, b))
variable {J M γ}
private lemma sum_residue_weights (h : J ≤ M) (t : ℕ) : ∑ p : residue_finset J M, 2 ^ p.1.1 * t = (J + 1) * 2 ^ M * t := by
  have cls : ∀ j : Fin (J + 1), ∑ _p : Fin (2 ^ (M - j)), 2 ^ j.1 * t = 2 ^ M * t := fun j => by
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  simp only [Fintype.sum_sigma, cls]
  simp [mul_assoc]
lemma card_residue_family (h : J ≤ M) : card (residue_family_1 J M) = (J + 1) * 2 ^ M := by
  rw [Fintype.card_sigma]
  simpa only [Fintype.card_fin, mul_one] using sum_residue_weights h 1
lemma analytic_growth_sum_le (h : J ≤ M) :
    card (MinimalPole J M γ analytic_growth_bound_of_local_estimates l a) ≤ (J + 1) * 2 ^ M * (2 * (2 ^ J * γ + 1)) * (analytic_growth_bound_of_local_estimates + a * (l + J)) := by
  have exists_finsupp_finite_place_exponents : card (residue_finset J M) ≤ card (residue_family_1 J M) :=
    Fintype.card_le_of_injective (fun p => ⟨p, 0, by positivity⟩) fun _ _ h => congrArg Sigma.fst h
  rw [Fintype.card_prod, mul_assoc _ (2 * _), ← card_residue_family h]
  exact Nat.mul_le_mul exists_finsupp_finite_place_exponents (by simp [mul_assoc, mul_add a])
lemma uniform_transport_zero (h0 : ∀ k, cd k ≠ 0) : uniform_transport_condition e cd J M γ 0 = 1 := prod_eq_one fun p _ => integral_matrix_zero_eval e cd h0
theorem joint_weight_filtration_transport [Val] {s q : ℕ} (h : ∀ k, auxiliary_coefficient_polynomial s (𝓜.base k)) (hM : J ≤ M) (hγ : 1 ≤ γ) (h1 : 2 ^ J * γ ≤ 2 ^ l)
    (h2 : card 𝓜.PrimitiveIdempotentData + analytic_growth_bound_of_local_estimates ≤ q) (h3 : a + 1000 ≤ q) (h4 : l ≤ q) (h5 : J ≤ l) (abv_100 : 2 ^ l ≤ s) :
    joint_weight_filtration ((J + 1) * 2 ^ M * γ * (s * q ^ 50)) (uniform_transport_condition e cd J M γ) := by
  have : Nonempty (MinimalPole J M γ analytic_growth_bound_of_local_estimates l (a + 1) ⊕ residue_family_1 J M × modular_matrix_space l) :=
    ⟨.inr (⟨⟨0, 0, by positivity⟩, 0, by positivity⟩, 0)⟩
  have blo_104 : J ≤ 2 ^ l := h5.trans Nat.lt_two_pow_self.le
  have log_terms_le_fractional_powers : ∀ p : residue_finset J M, 2 ^ p.1.1 * γ * (a + 1 + 2) ≤ 2 ^ (l + q) := fun p => by
    have := Nat.mul_le_mul_right γ (ana_101 (by omega : p.1.1 ≤ J))
    have := Nat.lt_two_pow_self (n := q)
    rw [pow_add]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine growth_le_of_power_bound (joint_weight_filtration.valuation_bound_finset_prod fun p : residue_finset J M => finite_index_complexity_bound e cd h (N := 2 ^ p.1.1 * γ) _ _ _ (by simp) (by simpa)
    (Nat.mul_pos (by positivity) hγ) (log_terms_le_fractional_powers p) (by nlinarith) h2 (by omega) (by omega) h4 blo_104 abv_100) ?_
  simp only [mul_assoc (2 ^ _) γ, sum_residue_weights hM, mul_assoc _ γ, le_refl]
theorem uniform_transport_power_bound {D local_congruence_of_intertwining lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, isi_100 D (𝓜.base k x) ≤ 2 ^ local_congruence_of_intertwining ∧ LieSupportProjector lo hi (𝓜.base k x))
    (hM : J ≤ M) (x) : isi_100 D (uniform_transport_condition e cd J M γ x) ≤ 2 ^ ((J + 1) * 2 ^ M * γ * ((a + 1) * 2 ^ l + local_congruence_of_intertwining)) ∧
      LieSupportProjector lo hi (uniform_transport_condition e cd J M γ x) := by
  refine ⟨(size_prod_le _ _).trans ?_, LieSupportProjector.witt_filtration_finset_prod fun p _ => support_projector_integral_matrix e cd hc (fun k x => (h k x).2) _ _ _⟩
  refine (prod_le_prod₀ (fun p _ => matrix_norm_nonneg _ _) fun p _ => integral_matrix_weight_bound e cd hc (fun k x => (h k x).1) _ _ _).trans_eq ?_
  simp only [prod_pow_eq_pow_sum, Fintype.card_fin, mul_assoc (2 ^ _) γ, sum_residue_weights hM, mul_assoc _ γ]

end
end Ari_102.PolynomialEliminationData
