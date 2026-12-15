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
  have u : ∀ z, (∃! s : fin_200 × EvenHeightInequalities, tg s.1 s.2 = z) → ∃! s : fin_200 × EvenHeightInequalities, tg (τ s.1) s.2 = z := fun z =>
    ((τ.prodCongr (Equiv.refl EvenHeightInequalities)).existsUnique_congr fun _ => Iff.rfl).2
  have n : ∀ t, (∀ b j s, tg (τ j) s ≠ some (.inr (t, b))) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := fun t =>
    forall_congr' fun b => (τ.surjective.forall (p := fun j => ∀ s, tg j s ≠ some (.inr (t, b)))).symm
  refine ⟨fun o => u _ (h.1 o), fun t => (h.2.1 t).imp (fun a b => u _ (a b)) (n t).2, fun x => ?_⟩
  rw [h.2.2]
  refine sum_congr rfl fun y _ => ?_
  simp only [n]
  exact congrArg _ (Equiv.prod_comp τ fun j => E (Sum.elim (separating_coordinates_smul j) fun p =>
    (tg j p.1).elim 0 (Sum.elim x fun t => y t.1) p.2)).symm

lemma card_right_tags_perm {fin_200 EvenHeightInequalities : Type} [Fintype fin_200] [Fintype EvenHeightInequalities] (tg : fin_200 → EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool))
    (τ : Equiv.Perm fin_200) : #{s : fin_200 × EvenHeightInequalities | ∃ t, tg (τ s.1) s.2 = some (.inr t)} =
      #{s : fin_200 × EvenHeightInequalities | ∃ t, tg s.1 s.2 = some (.inr t)} :=
  card_equiv (τ.prodCongr (Equiv.refl EvenHeightInequalities)) fun s => by simp

variable {ν : RationalMatrixFamilyBounds ≃ GeneratedFunctionAlgebra 𝓛} {bounded_weighted_family_estimate : Option FiniteComparisonData ↪ (Option CompatibleLevelOperators → F)} {PairedRepresentationBounds : (ι → F) → Prop}
  {separating_coordinates_smul : (ι → F) → 𝓛.fin_200 → 𝓛.iterated_ratio_closure → F} {tg : (ι → F) → 𝓛.fin_200 → 𝓛.EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)}
  {E : (𝓛.differential_family_bound → F) → DifferentialHeightData} {v : (ι → F) → (RationalMatrixFamilyBounds → BoundedLatticePairs (𝓛.l + 1)) → DifferentialHeightData} {s N q σ : ℕ}

lemma exists_lie_word_permutation (hF : Mie_100 s fun x => weighted_family_map (option_function_embedding ν) bounded_weighted_family_estimate (separating_coordinates_smul x) (tg x)) (h1 : has_hilbert_growth 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ)
    (h3 : card CompatibleLevelOperators + σ + 2 * 𝓛.T + 10 ^ 5 ≤ q) : ∃ τ : (ι → F) → Equiv.Perm 𝓛.fin_200,
    Mie_100 (s + N * q ^ 50) (fun x => weighted_family_map (option_function_embedding ν) bounded_weighted_family_estimate (fun j => separating_coordinates_smul x (τ x j)) fun j => tg x (τ x j)) ∧
    ∀ x c, (𝓛.H + 1) * ∑ a : modular_matrix_space 𝓛.T × 𝓛.complex_parameter_condition_1, wt (fun s => optional_matrix_value ν ((tg x (τ x (a.1, c, a.2)) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => optional_matrix_value ν ((tg x (τ x p) s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.EvenHeightInequalities := by
  have hr := h1.relation_plane_value (CompatibleLevelOperators := CompatibleLevelOperators) (q := q) (by omega)
  obtain ⟨τ, t1, t2⟩ := Mie_100.finite_embedding_card_bound (q := q ^ 2)
    ((Equiv.prodAssoc (modular_matrix_space 𝓛.T) 𝓛.complex_parameter_condition_1 (Fin (𝓛.H + 1))).trans ((Equiv.refl _).prodCongr (.prodComm ..)))
    (admissible_parameter_pair := 𝓛.iterated_ratio_closure ⊕ 𝓛.EvenHeightInequalities × ((Bool ⊕ 𝓛.PrimeAdicLiftingHypotheses) ⊕ Option CompatibleLevelOperators ⊕ Unit))
    ⟨fun s => .inr (s, .inl (.inl false)), fun _ _ h => by simpa using h⟩ hr h2 (by nlinarith)
  refine ⟨fun x => τ (weighted_family_map (option_function_embedding ν) bounded_weighted_family_estimate (separating_coordinates_smul x) (tg x)), (hF.comp t2).le ?_ fun x => rfl, fun x c => ?_⟩
  · have : Fact (2 ≤ q) := ⟨by omega⟩
    have : N * q + N * q * (q ^ 2) ^ 20 ≤ N * q ^ 50 := by
      have : N * q ≤ N * q ^ 1 := by simp
      rw [← pow_mul]; nb
    rw [Fintype.card_prod]; omega
  · have := t1 (weighted_family_map (option_function_embedding ν) bounded_weighted_family_estimate (separating_coordinates_smul x) (tg x)) c
    rw [Fintype.card_fin] at this
    rw [Equiv.sum_comp (τ _) fun p => wt fun s => optional_matrix_value ν ((tg x p s).bind Sum.getLeft?)]
    exact this

theorem tag_representation_count (c0 : bounded_weighted_family_estimate none = 0) (c1 : ∀ t, bounded_weighted_family_estimate (some t) none = 1)
    (hF : Mie_100 s fun x => weighted_family_map (option_function_embedding ν) bounded_weighted_family_estimate (separating_coordinates_smul x) (tg x)) (hw : ∀ x, PairedRepresentationBounds x → matrix_witness_selector E (separating_coordinates_smul x) (tg x) (v x))
    (hc : ∀ x, PairedRepresentationBounds x → #{p : 𝓛.fin_200 × 𝓛.EvenHeightInequalities | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.ArithmeticProjectorData * 2 ^ 𝓛.T)
    (h1 : has_hilbert_growth 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ) (h3 : card CompatibleLevelOperators + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q)
    (h4 : card 𝓛.EvenHeightInequalities ≤ 2 ^ 𝓛.T) : ∃ exists_bounded_multiplicities : (ι → F) → SplitIndexSystem 𝓛,
    (∀ x, PairedRepresentationBounds x → (exists_bounded_multiplicities x).AffineRelationSystem ∧ ∀ w, (exists_bounded_multiplicities x).val E w = v x fun o => w (ν o)) ∧
    bounded_representation_on PairedRepresentationBounds (s + N * q ^ 50 + N * q ^ 100) fun x (y : modular_matrix_space 𝓛.T × Option _) => y.2.elim 1 ((exists_bounded_multiplicities x).modular_coefficient y.1) := by
  obtain ⟨τ, t1, t2⟩ := exists_lie_word_permutation hF h1 h2 (by omega)
  have hw' := fun x hx => matrix_family_comparison (hw x hx) (τ x)
  have hc' := fun x hx => (card_right_tags_perm (tg x) (τ x)).trans_le (hc x hx)
  have ho := fun x hx => differential_height_bound (hw' x hx) (hc' x hx)
  exact ⟨_, fun x hx => ⟨tag_weight_sum_le (ho x hx) (hw' x hx) h4 (t2 x), tag_matrix_eval (ho x hx) (hw' x hx)⟩,
    control hw' c0 c1 t1 hc' h1 (le_trans (by nlinarith) h2) h3⟩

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
  have H := h.2 Unit (by simpa) (fun w => L ((differential_membership_iff 𝓛).symm w)) (fun _ => h1 _)
    (by rwa [(differential_membership_iff 𝓛).symm.sum_comp fun y => isi_100 P.DifferentialGeneratingSystem.D (L y)])
  rw [← (differential_membership_iff 𝓛).sum_comp, ← (differential_membership_iff 𝓛).sum_comp] at H
  simp only [Equiv.symm_apply_apply, Fintype.prod_unique, Fintype.sum_unique] at H
  convert H using 4 with y _ y
  · exact congrArg f ((differential_membership_iff 𝓛).left_inv y).symm
  simp only [← indicator_mul_indicator, mul_assoc]
  rw [sum_extend_relation_terms 0 e e.injective fun κ => algebraic_independent_of_adjoin_eq_top (dedekind_bound_1.Num_100 P.σ scaled_pair_sum κ) * V κ fun o => 𝓛.indexed_lattice_pair y (generated_algebra_equiv 𝓛 o)]
  exact (Fintype.sum_equiv (Equiv.funUnique Unit _) _ _ fun _ => rfl).symm

lemma hilbert_growth_and_card_bound {k u A : ℕ} (hA : 𝓛.k₀ + k + 𝓛.ArithmeticProjectorData + 𝓛.skew_adjoint_of_hermitian_contraction +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.complex_parameter_condition_1 * (u + card 𝓛.iterated_ratio_closure + card 𝓛.EvenHeightInequalities) + 1) = A) :
    𝓛.k₀ + k + 1 ≤ A ∧ has_hilbert_growth 𝓛 (A * 2 ^ 𝓛.T) ∧ card 𝓛.fin_200 * u ≤ A * 2 ^ 𝓛.T := by
  have bounded_projection_weight : card 𝓛.fin_200 = 2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.complex_parameter_condition_1) := by simp
  have e : A = 𝓛.k₀ + k + 𝓛.ArithmeticProjectorData + 𝓛.skew_adjoint_of_hermitian_contraction + (𝓛.H + 1) * 𝓛.π + (𝓛.H + 1) * card 𝓛.complex_parameter_condition_1 * u +
      (𝓛.H + 1) * card 𝓛.complex_parameter_condition_1 * (card 𝓛.iterated_ratio_closure + card 𝓛.EvenHeightInequalities) + (𝓛.H + 1) := by rw [← hA]; ring
  refine ⟨by omega, ?_, ?_⟩
  · rw [has_hilbert_growth, bounded_projection_weight, mul_assoc, ← mul_add, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [bounded_projection_weight, mul_assoc, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)

lemma exists_dyadic_parameters {A T q k₀ k : ℕ} (hA : k₀ + k + 1 ≤ A) (hq : 1 ≤ q) (h : A * q ^ 1030 ≤ 2 ^ T) :
    2 * (A * 2 ^ T * q) ≤ 2 ^ (2 * T + 1) ∧ A * 2 ^ T ≤ 2 ^ (2 * T) ∧ q ≤ 2 ^ (2 * T + 1) ∧
      k₀ * 2 ^ T + k + 1 ≤ A * 2 ^ T := by
  have h_le_5948 : A * q ≤ 2 ^ T := (Nat.mul_le_mul_left A (Nat.le_self_pow (by omega) q)).trans h
  have hA2 : A ≤ 2 ^ T := (Nat.le_mul_of_pos_right _ hq).trans h_le_5948
  have rat_norm_inv_two_le_one : q ≤ 2 ^ T := (Nat.le_mul_of_pos_left _ (by omega)).trans h_le_5948
  have e2 : 2 ^ (2 * T) = 2 ^ T * 2 ^ T := by rw [two_mul, pow_add]
  clear h
  refine ⟨?_, by rw [e2]; gcongr, rat_norm_inv_two_le_one.trans (ana_101 (by omega)), ?_⟩
  · rw [pow_succ, e2, mul_right_comm A, mul_comm 2]; gcongr
  · have h1 := Nat.mul_le_mul_right (2 ^ T) hA
    have h2 := Nat.le_mul_of_pos_right (k + 1) (Nat.two_pow_pos T)
    rw [add_assoc, add_mul] at h1
    omega

lemma complexity_sum_le_pow {N q a b : ℕ} (hN : 1 ≤ N) (hq : 1000 ≤ q) (ha : a ≤ 150 * (N * q)) (hb : b ≤ 5 * (N * q)) :
    1 + (a + (10 * (N * q ^ 1020 + N * q ^ 50 + N * q ^ 100) + 10 * b)) ≤ N * q ^ 1030 := by
  have p : ∀ i j, i ≤ j → N * q ^ i ≤ N * q ^ j := fun i j h =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
  have h0 := p 0 1020 (by omega)
  have h1 := p 1 1020 (by omega)
  have h2 := p 50 1020 (by omega)
  have h3 := p 100 1020 (by omega)
  have h4 := p (1020 + 1) 1030 (by omega)
  have h5 := Nat.mul_le_mul_left (N * q ^ 1020) hq
  rw [pow_succ, ← mul_assoc] at h4
  rw [pow_zero] at h0
  rw [pow_one] at h1
  omega

end square_corner_polynomial_order_condition
end
end Ari_102.PolynomialEliminationData
