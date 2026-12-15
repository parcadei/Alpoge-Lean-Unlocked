module
public import P.OptionalCoordinateRow_M63457
import P.WeightedExpSumBound_M84179

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

namespace square_corner_polynomial_order_condition
variable {𝓛 : FiniteAdditiveEncoding} {RationalMatrixFamilyBounds FiniteComparisonData CompatibleLevelOperators ι : Type} [Fintype FiniteComparisonData] [Fintype CompatibleLevelOperators]

lemma matrix_family_comparison {fin_200 iterated_ratio_closure EvenHeightInequalities : Type} [Fintype fin_200] {l : ℕ} {E : (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l → F) → DifferentialHeightData} {separating_coordinates_smul : fin_200 → iterated_ratio_closure → F}
    {tg : fin_200 → EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)} {v : (RationalMatrixFamilyBounds → BoundedLatticePairs l) → DifferentialHeightData} (h : matrix_witness_selector E separating_coordinates_smul tg v) (τ : Equiv.Perm fin_200) :
    matrix_witness_selector E (fun j => separating_coordinates_smul (τ j)) (fun j => tg (τ j)) v := by
  obtain ⟨h1, h2, h3⟩ := h
  have hu : ∀ P : fin_200 × EvenHeightInequalities → Prop, (∃! s : fin_200 × EvenHeightInequalities, P (τ s.1, s.2)) ↔ ∃! s, P s := fun P =>
    Equiv.existsUnique_congr (τ.prodCongr (Equiv.refl EvenHeightInequalities)) fun _ => Iff.rfl
  have hn : ∀ t, (∀ j s, tg (τ j) s ≠ some t) ↔ ∀ j s, tg j s ≠ some t := fun t =>
    (τ.surjective.forall (p := fun j => ∀ s, tg j s ≠ some t)).symm
  refine ⟨fun o => (hu _).2 (h1 o), fun t => ?_, fun x => ?_⟩
  · rcases h2 t with h | h
    · exact .inl fun b => (hu _).2 (h b)
    · exact .inr fun b => (hn _).2 (h b)
  · rw [h3 x]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hn]
    congr 1
    exact (Equiv.prod_comp τ _).symm

variable {ν : RationalMatrixFamilyBounds ≃ GeneratedFunctionAlgebra 𝓛} {bounded_weighted_family_estimate : Option FiniteComparisonData ↪ (Option CompatibleLevelOperators → F)} {PairedRepresentationBounds : (ι → F) → Prop}
  {separating_coordinates_smul : (ι → F) → 𝓛.fin_200 → 𝓛.iterated_ratio_closure → F} {tg : (ι → F) → 𝓛.fin_200 → 𝓛.EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)}
  {E : (𝓛.differential_family_bound → F) → DifferentialHeightData} {v : (ι → F) → (RationalMatrixFamilyBounds → BoundedLatticePairs (𝓛.l + 1)) → DifferentialHeightData} {s N q σ : ℕ}

lemma exists_lie_word_permutation (hF : Mie_100 s fun x => weighted_family_map (option_function_embedding ν) bounded_weighted_family_estimate (separating_coordinates_smul x) (tg x)) (h1 : has_hilbert_growth 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ)
    (h3 : card CompatibleLevelOperators + σ + 2 * 𝓛.T + 10 ^ 5 ≤ q) : ∃ τ : (ι → F) → Equiv.Perm 𝓛.fin_200,
    Mie_100 (s + N * q ^ 50) (fun x => weighted_family_map (option_function_embedding ν) bounded_weighted_family_estimate (fun j => separating_coordinates_smul x (τ x j)) fun j => tg x (τ x j)) ∧
    ∀ x c, (𝓛.H + 1) * ∑ a : modular_matrix_space 𝓛.T × 𝓛.complex_parameter_condition_1, wt (fun s => optional_matrix_value ν ((tg x (τ x (a.1, c, a.2)) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => optional_matrix_value ν ((tg x (τ x p) s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.EvenHeightInequalities := by
  have h_le_491 : 10 ^ 5 ≤ q := by omega
  have h_loc_2950 : σ ≤ q := by omega
  have hR : card 𝓛.fin_200 * card (𝓛.iterated_ratio_closure ⊕ 𝓛.EvenHeightInequalities × ((Bool ⊕ 𝓛.PrimeAdicLiftingHypotheses) ⊕ Option CompatibleLevelOperators ⊕ Unit)) ≤ N * q := h1.relation_plane_value (by omega)
  let ac : 𝓛.EvenHeightInequalities ↪ 𝓛.iterated_ratio_closure ⊕ 𝓛.EvenHeightInequalities × ((Bool ⊕ 𝓛.PrimeAdicLiftingHypotheses) ⊕ Option CompatibleLevelOperators ⊕ Unit) :=
    ⟨fun s => .inr (s, .inl (.inl false)), fun a b h => by simpa using h⟩
  let ope_100 : (modular_matrix_space 𝓛.T × 𝓛.complex_parameter_condition_1) × Fin (𝓛.H + 1) ≃ 𝓛.fin_200 :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))
  obtain ⟨σ', hb, hn⟩ := Mie_100.finite_embedding_card_bound (q := q ^ 2) ope_100 ac hR h2 (by nlinarith)
  refine ⟨fun x => σ' (weighted_family_map (option_function_embedding ν) bounded_weighted_family_estimate (separating_coordinates_smul x) (tg x)), (hF.comp hn).le ?_ fun x => rfl, fun x c => ?_⟩
  · rw [Fintype.card_prod]
    have e : N * q * (q ^ 2) ^ 20 = N * q ^ 41 := by ring
    have h_le_8556 : q ^ 1 ≤ q ^ 41 := pow_le_pow_right₀ (by omega) (by norm_num)
    have h_loc_6805 : q ^ 1 ≤ q ^ 9 := pow_le_pow_right₀ (by omega) (by norm_num)
    rw [pow_one] at h_le_8556 h_loc_6805
    have a1 : N * q ≤ N * q ^ 41 := Nat.mul_le_mul_left _ h_le_8556
    have a2 : N * q ^ 41 * 2 ≤ N * q ^ 50 :=
      calc N * q ^ 41 * 2 ≤ N * q ^ 41 * q ^ 9 := Nat.mul_le_mul_left _ (by omega)
        _ = N * q ^ 50 := by ring
    omega
  · have := hb (weighted_family_map (option_function_embedding ν) bounded_weighted_family_estimate (separating_coordinates_smul x) (tg x)) c
    rw [Fintype.card_fin] at this
    rw [Equiv.sum_comp (σ' (weighted_family_map (option_function_embedding ν) bounded_weighted_family_estimate (separating_coordinates_smul x) (tg x)))
      (fun p => wt fun s => optional_matrix_value ν ((tg x p s).bind Sum.getLeft?))]
    exact this

theorem tag_representation_count (c0 : bounded_weighted_family_estimate none = 0) (c1 : ∀ t, bounded_weighted_family_estimate (some t) none = 1)
    (hF : Mie_100 s fun x => weighted_family_map (option_function_embedding ν) bounded_weighted_family_estimate (separating_coordinates_smul x) (tg x)) (hw : ∀ x, PairedRepresentationBounds x → matrix_witness_selector E (separating_coordinates_smul x) (tg x) (v x))
    (hc : ∀ x, PairedRepresentationBounds x → #{p : 𝓛.fin_200 × 𝓛.EvenHeightInequalities | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.ArithmeticProjectorData * 2 ^ 𝓛.T)
    (h1 : has_hilbert_growth 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ) (h3 : card CompatibleLevelOperators + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q)
    (h4 : card 𝓛.EvenHeightInequalities ≤ 2 ^ 𝓛.T) : ∃ exists_bounded_multiplicities : (ι → F) → SplitIndexSystem 𝓛,
    (∀ x, PairedRepresentationBounds x → (exists_bounded_multiplicities x).AffineRelationSystem ∧ ∀ w, (exists_bounded_multiplicities x).val E w = v x fun o => w (ν o)) ∧
    bounded_representation_on PairedRepresentationBounds (s + N * q ^ 50 + N * q ^ 100) fun x (y : modular_matrix_space 𝓛.T × Option _) => y.2.elim 1 ((exists_bounded_multiplicities x).modular_coefficient y.1) := by
  obtain ⟨τ, h_loc_1880, h_loc_19390⟩ := exists_lie_word_permutation hF h1 h2 (by omega)
  have hw' : ∀ x, PairedRepresentationBounds x → matrix_witness_selector E (fun j => separating_coordinates_smul x (τ x j)) (fun j => tg x (τ x j)) (v x) :=
    fun x hx => matrix_family_comparison (hw x hx) (τ x)
  have hc' : ∀ x, PairedRepresentationBounds x → #{p : 𝓛.fin_200 × 𝓛.EvenHeightInequalities | ∃ t, tg x (τ x p.1) p.2 = some (.inr t)} ≤ 𝓛.ArithmeticProjectorData * 2 ^ 𝓛.T :=
    fun x hx => (Finset.card_equiv ((τ x).prodCongr (Equiv.refl _)) (by simp)).trans_le (hc x hx)
  have h2' : 3 * N ≤ 2 ^ σ := by nlinarith
  refine ⟨fun x => split_index_of_tags ν (comparison_index fun j => tg x (τ x j)) (fun j => separating_coordinates_smul x (τ x j)) fun j => tg x (τ x j),
    fun x hx => ?_, control hw' c0 c1 h_loc_1880 hc' h1 h2' h3⟩
  have ho := differential_height_bound (hw' x hx) (hc' x hx)
  exact ⟨tag_weight_sum_le ho (hw' x hx) h4 (h_loc_19390 x), tag_matrix_eval ho (hw' x hx)⟩

def generated_algebra_equiv (𝓛 : FiniteAdditiveEncoding) : 𝓛.PadicComplexValuation × modular_matrix_space 𝓛.T' ≃ GeneratedFunctionAlgebra 𝓛 where
  toFun o := (𝓛.ε (o.2, o.1.1), o.1.2)
  invFun w := (((𝓛.ε.symm w.1).2, w.2), (𝓛.ε.symm w.1).1)
  left_inv o := by simp
  right_inv w := by simp

def differential_membership_iff (𝓛 : FiniteAdditiveEncoding) : (modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) ≃ (Unit → 𝓛.PadicComplexValuation × modular_matrix_space 𝓛.T' → BoundedLatticePairs (𝓛.l + 1)) where
  toFun y _ o := 𝓛.indexed_lattice_pair y (generated_algebra_equiv 𝓛 o)
  invFun w g q := w () (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2
  left_inv y := by funext g q; simp [FiniteAdditiveEncoding.indexed_lattice_pair, generated_algebra_equiv]
  right_inv w := by funext _ o j; simp [FiniteAdditiveEncoding.indexed_lattice_pair, generated_algebra_equiv]

lemma finite_matrix_family_bound {P : IndexedFrame} {k : ℕ} {R : Type} [Fintype R] {scaled_pair_sum : R → Option (ℕ × Bool)}
    {f : (modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) → DifferentialHeightData} {V : (R → F) → (𝓛.PadicComplexValuation × modular_matrix_space 𝓛.T' → BoundedLatticePairs (𝓛.l + 1)) → DifferentialHeightData}
    (h : finite_matrix_family_condition P k (fun w : 𝓛.PadicComplexValuation × modular_matrix_space 𝓛.T' → BoundedLatticePairs (𝓛.l + 1) =>
      f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2) scaled_pair_sum V) (hQ : 1 ≤ P.Q) (e : R ↪ modular_matrix_space 𝓛.T × Fin 𝓛.k₀)
    (L : (modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) → DifferentialHeightData) (h1 : ∀ y, LieSupportProjector 0 P.i₀ (L y)) (h2 : ∑ y, isi_100 P.DifferentialGeneratingSystem.D (L y) ≤ 2 ^ P.c) :
    congruent_at_prime (2 * k / 2 ^ P.DifferentialGeneratingSystem.s) (local_derivation_defect_le P.DifferentialGeneratingSystem.H P.i₀ (∑ y, L y * f y)) (local_derivation_defect_le P.DifferentialGeneratingSystem.H (P.i₀ + k) (∑ y, L y *
      ∑ κ : modular_matrix_space 𝓛.T × Fin 𝓛.k₀ → F, algebraic_independent_of_adjoin_eq_top ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ dedekind_bound_1.Num_100 P.σ scaled_pair_sum fun r => κ (e r)) *
        V (fun r => κ (e r)) fun o => 𝓛.indexed_lattice_pair y (generated_algebra_equiv 𝓛 o))) := by
  set W := differential_membership_iff 𝓛
  have H := h.2 Unit (by simpa using hQ) (fun x => L (W.symm x)) (fun x => h1 _)
    (by rw [W.symm.sum_comp (fun y => isi_100 P.DifferentialGeneratingSystem.D (L y))]; exact h2)
  have e1 : ∑ y, L y * f y = ∑ x : Unit → 𝓛.PadicComplexValuation × modular_matrix_space 𝓛.T' → BoundedLatticePairs (𝓛.l + 1), L (W.symm x) *
      ∏ q, f (fun g q' => x q (q', (𝓛.ε.symm g).1) (𝓛.ε.symm g).2) := by
    rw [← W.sum_comp]
    refine sum_congr rfl fun y _ => ?_
    rw [W.symm_apply_apply, Fintype.prod_unique]
    exact congrArg (L y * f ·) (W.symm_apply_apply y).symm
  have e2 : ∀ y, (∑ κ : modular_matrix_space 𝓛.T × Fin 𝓛.k₀ → F, algebraic_independent_of_adjoin_eq_top ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧
      dedekind_bound_1.Num_100 P.σ scaled_pair_sum fun r => κ (e r)) * V (fun r => κ (e r)) fun o => 𝓛.indexed_lattice_pair y (generated_algebra_equiv 𝓛 o)) =
      ∑ κ : Unit → R → F, algebraic_independent_of_adjoin_eq_top (∀ j, ∑ q, lie_102 scaled_pair_sum (κ q) j ≤ P.σ) * ∏ q, V (κ q) (W y q) := by
    intro y
    rw [← (Equiv.funUnique Unit (R → F)).symm.sum_comp]
    simp only [← indicator_mul_indicator, mul_assoc]
    rw [sum_extend_relation_terms (0 : F) e e.injective (fun κ => algebraic_independent_of_adjoin_eq_top (dedekind_bound_1.Num_100 P.σ scaled_pair_sum κ) * V κ fun o => 𝓛.indexed_lattice_pair y (generated_algebra_equiv 𝓛 o))]
    refine sum_congr rfl fun κ _ => ?_
    simp [dedekind_bound_1.Num_100]
    exact .inl rfl
  have spe_100 : (∑ y, L y * ∑ κ : modular_matrix_space 𝓛.T × Fin 𝓛.k₀ → F, algebraic_independent_of_adjoin_eq_top ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧
      dedekind_bound_1.Num_100 P.σ scaled_pair_sum fun r => κ (e r)) * V (fun r => κ (e r)) fun o => 𝓛.indexed_lattice_pair y (generated_algebra_equiv 𝓛 o)) =
      ∑ x, L (W.symm x) * ∑ κ : Unit → R → F, algebraic_independent_of_adjoin_eq_top (∀ j, ∑ q, lie_102 scaled_pair_sum (κ q) j ≤ P.σ) * ∏ q, V (κ q) (x q) := by
    rw [← W.sum_comp]
    refine sum_congr rfl fun y _ => ?_
    rw [W.symm_apply_apply, e2]
  rw [e1, spe_100]
  exact H

lemma hilbert_growth_and_card_bound {k u A : ℕ} (hA : 𝓛.k₀ + k + 𝓛.ArithmeticProjectorData + 𝓛.skew_adjoint_of_hermitian_contraction +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.complex_parameter_condition_1 * (u + card 𝓛.iterated_ratio_closure + card 𝓛.EvenHeightInequalities) + 1) = A) :
    𝓛.k₀ + k + 1 ≤ A ∧ has_hilbert_growth 𝓛 (A * 2 ^ 𝓛.T) ∧ card 𝓛.fin_200 * u ≤ A * 2 ^ 𝓛.T := by
  have hW : card 𝓛.fin_200 = 2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.complex_parameter_condition_1) := by simp [FiniteAdditiveEncoding.fin_200, Fintype.card_prod]
  subst hA
  refine ⟨?_, ?_, ?_⟩
  · have : 1 ≤ (𝓛.H + 1) * (𝓛.π + card 𝓛.complex_parameter_condition_1 * (u + card 𝓛.iterated_ratio_closure + card 𝓛.EvenHeightInequalities) + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  · unfold has_hilbert_growth
    rw [hW]
    have e : (𝓛.k₀ + k + 𝓛.ArithmeticProjectorData + 𝓛.skew_adjoint_of_hermitian_contraction + (𝓛.H + 1) * (𝓛.π + card 𝓛.complex_parameter_condition_1 * (u + card 𝓛.iterated_ratio_closure + card 𝓛.EvenHeightInequalities) + 1)) * 2 ^ 𝓛.T =
        2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.complex_parameter_condition_1) * (card 𝓛.iterated_ratio_closure + card 𝓛.EvenHeightInequalities) + 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π + 𝓛.ArithmeticProjectorData + 𝓛.skew_adjoint_of_hermitian_contraction + 1) +
          2 ^ 𝓛.T * (𝓛.k₀ + k + (𝓛.H + 1) * card 𝓛.complex_parameter_condition_1 * u + 𝓛.H) := by ring
    omega
  · rw [hW]
    have e : (𝓛.k₀ + k + 𝓛.ArithmeticProjectorData + 𝓛.skew_adjoint_of_hermitian_contraction + (𝓛.H + 1) * (𝓛.π + card 𝓛.complex_parameter_condition_1 * (u + card 𝓛.iterated_ratio_closure + card 𝓛.EvenHeightInequalities) + 1)) * 2 ^ 𝓛.T =
        2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.complex_parameter_condition_1) * u + 2 ^ 𝓛.T * (𝓛.k₀ + k + 𝓛.ArithmeticProjectorData + 𝓛.skew_adjoint_of_hermitian_contraction +
          (𝓛.H + 1) * (𝓛.π + card 𝓛.complex_parameter_condition_1 * (card 𝓛.iterated_ratio_closure + card 𝓛.EvenHeightInequalities) + 1)) := by ring
    omega

lemma exists_dyadic_parameters {A T q k₀ k : ℕ} (hA : k₀ + k + 1 ≤ A) (hq : 1 ≤ q) (h : A * q ^ 1030 ≤ 2 ^ T) :
    2 * (A * 2 ^ T * q) ≤ 2 ^ (2 * T + 1) ∧ A * 2 ^ T ≤ 2 ^ (2 * T) ∧ q ≤ 2 ^ (2 * T + 1) ∧
      k₀ * 2 ^ T + k + 1 ≤ A * 2 ^ T := by
  have hA1 : 1 ≤ A := by omega
  have tangent_size_one_of_height_axioms : 0 < q ^ 1030 := by positivity
  have hlo_172 : q ^ 1 ≤ q ^ 1030 := pow_le_pow_right₀ hq (by norm_num)
  rw [pow_one] at hlo_172
  have h_le_675 : A * q ≤ 2 ^ T := le_trans (Nat.mul_le_mul_left _ hlo_172) h
  have hA2 : A ≤ 2 ^ T := le_trans (Nat.le_mul_of_pos_right _ (by omega)) h_le_675
  have rat_norm_inv_two_le_one : q ≤ 2 ^ T := le_trans (Nat.le_mul_of_pos_left _ (by omega)) h_le_675
  have hT : 1 ≤ 2 ^ T := Nat.one_le_two_pow
  have e1 : 2 ^ (2 * T + 1) = 2 * (2 ^ T * 2 ^ T) := by ring
  have e2 : 2 ^ (2 * T) = 2 ^ T * 2 ^ T := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, mul_comm A, mul_assoc]; gcongr
  · rw [e2]; gcongr
  · rw [e1]; nlinarith
  · nlinarith

lemma complexity_sum_le_pow {N q a b : ℕ} (hN : 1 ≤ N) (hq : 1000 ≤ q) (ha : a ≤ 150 * (N * q)) (hb : b ≤ 5 * (N * q)) :
    1 + (a + (10 * (N * q ^ 1020 + N * q ^ 50 + N * q ^ 100) + 10 * b)) ≤ N * q ^ 1030 := by
  have tangent_size_one_of_height_axioms : 1 ≤ q := by omega
  have p1 : q ^ 1 ≤ q ^ 1020 := pow_le_pow_right₀ tangent_size_one_of_height_axioms (by norm_num)
  rw [pow_one] at p1
  have h_le_2866 : q ^ 50 ≤ q ^ 1020 := pow_le_pow_right₀ tangent_size_one_of_height_axioms (by norm_num)
  have h_le_3430 : q ^ 100 ≤ q ^ 1020 := pow_le_pow_right₀ tangent_size_one_of_height_axioms (by norm_num)
  have h_le_911 : q ^ 1 ≤ q ^ 10 := pow_le_pow_right₀ tangent_size_one_of_height_axioms (by norm_num)
  rw [pow_one] at h_le_911
  have h_loc_2733 : 1000 ≤ q ^ 10 := le_trans hq h_le_911
  have e : N * q ^ 1030 = N * q ^ 1020 * q ^ 10 := by ring
  have m1 : N * q ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ p1
  have h_le_3321 : N * q ^ 50 ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ h_le_2866
  have h_le_1598 : N * q ^ 100 ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ h_le_3430
  have m0 : 1 ≤ N * q ^ 1020 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have exponent_condition : N * q ^ 1020 * 1000 ≤ N * q ^ 1020 * q ^ 10 := Nat.mul_le_mul_left _ h_loc_2733
  omega

end square_corner_polynomial_order_condition
end
end Ari_102.PolynomialEliminationData
