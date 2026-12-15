module

public import P.ExistsLocalAnalyticTest_M48296
public import P.SubmoduleDimensionBoundOfSpan_M61698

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

section
variable {I I' T T' U : Type} (even_height_reindex : I ≃ I') (eT : T ↪ T')
def extended_product_embedding : I × ((Bool ⊕ T) ⊕ U) ↪ I' × ((Bool ⊕ T') ⊕ U) :=
  even_height_reindex.toEmbedding.prodMap (((Function.Embedding.refl Bool).sumMap eT).sumMap (.refl U))
def reindex_coordinate_array (y : I × ((Bool ⊕ T) ⊕ U) → F) : I' × ((Bool ⊕ T') ⊕ U) → F := Function.extend (extended_product_embedding even_height_reindex eT) y 0
lemma reindex_coordinate_array_apply (y : I × ((Bool ⊕ T) ⊕ U) → F) (p) : reindex_coordinate_array even_height_reindex eT y (extended_product_embedding even_height_reindex eT p) = y p :=
  (extended_product_embedding even_height_reindex eT).injective.extend_apply ..
lemma reindex_even_left (y : I × ((Bool ⊕ T) ⊕ U) → F) (i b) : reindex_coordinate_array even_height_reindex eT y (even_height_reindex i, .inl (.inl b)) = y (i, .inl (.inl b)) :=
  reindex_coordinate_array_apply even_height_reindex eT y (i, .inl (.inl b))
lemma reindex_coordinate_array_inr (y : I × ((Bool ⊕ T) ⊕ U) → F) (i u) : reindex_coordinate_array even_height_reindex eT y (even_height_reindex i, .inr u) = y (i, .inr u) :=
  reindex_coordinate_array_apply even_height_reindex eT y (i, .inr u)
lemma reindex_coordinate_array_inl_inr (y : I × ((Bool ⊕ T) ⊕ U) → F) (i t) :
    reindex_coordinate_array even_height_reindex eT y (even_height_reindex i, .inl (.inr t)) = Function.extend eT (fun t => y (i, .inl (.inr t))) 0 t := by
  by_cases q : ∃ s, eT s = t
  · obtain ⟨s, rfl⟩ := q
    exact (reindex_coordinate_array_apply even_height_reindex eT y (i, .inl (.inr s))).trans
      (eT.injective.extend_apply (fun t => y (i, .inl (.inr t))) 0 s).symm
  · rw [Function.extend_apply' _ _ _ q, reindex_coordinate_array, Function.extend_apply']; · rfl
    rintro ⟨⟨_, (_ | s) | _⟩, h⟩ <;> simp [extended_product_embedding] at h
    exact q ⟨s, h.2⟩
lemma integral_realization_invariant (y : I × ((Bool ⊕ T) ⊕ U) → F) : IntegralFieldRealization (reindex_coordinate_array even_height_reindex eT y) = IntegralFieldRealization y := by
  rw [field_realization_eq_coordinates, field_realization_eq_coordinates]
  simp only [tagged_family_compatible, even_height_reindex.surjective.forall, even_height_reindex.surjective.exists, reindex_even_left, reindex_coordinate_array_inr, reindex_coordinate_array_inl_inr, funext_iff, ext_derivation_quotient,
    even_height_reindex.injective.eq_iff]
lemma eq_reindex_of_supported {y : I' × ((Bool ⊕ T') ⊕ U) → F} (h : ∀ p, (¬ ∃ a, extended_product_embedding even_height_reindex eT a = p) → y p = 0) :
    y = reindex_coordinate_array even_height_reindex eT fun p => y (extended_product_embedding even_height_reindex eT p) := funext fun p => by
  by_cases q : ∃ a, extended_product_embedding even_height_reindex eT a = p
  · obtain ⟨a, rfl⟩ := q; rw [reindex_coordinate_array_apply]
  · rw [h p q, reindex_coordinate_array, Function.extend_apply' _ _ _ q]; rfl
end

variable {J PrimeAdicLiftingHypotheses R L S T : Type} [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype R] [Fintype L] [Fintype S] [Fintype T]
  {k t n w s D i : ℕ} {p : MonomialParameters} {γ : ℝ}

structure FiniteAdditiveEncoding (PrimeAdicLiftingHypotheses R S T : Type) (k t n w : ℕ) where
  e₁ : Bool × Fin k ↪ Fin (t + 1)
  e₂ : Fin 3 × Fin k ↪ Fin w
  e₃ : Bool ⊕ R ↪ Fin w
  e₄ : PrimeAdicLiftingHypotheses ↪ Fin t
  e₅ : Fin n ↪ Fin t
  e₆ : EvenHeightInequalities (Bool ⊕ R) ≃ (Bool × Bool) ⊕ S
  e₇ : FiniteComparisonData (Bool ⊕ R) (t + 1) ↪ T
  flag : ∀ s b, e₆ (.inr (s, some (.inl b))) = .inl (s, b)

variable (E : FiniteAdditiveEncoding PrimeAdicLiftingHypotheses R S T k t n w) (g : ℕ → Equiv.Perm J) (M : ℕ)
  (A : Bool → (weighted_index_family (Bool ⊕ R) w ⊕ Bool × L → F) → DifferentialHeightData)

def FiniteAdditiveEncoding.even_height_reindex (J : Type) : J × EvenHeightInequalities (Bool ⊕ R) ≃ J × ((Bool × Bool) ⊕ S) := (Equiv.refl J).prodCongr E.e₆
def FiniteAdditiveEncoding.exists_quartic_duplication_matrix (c : J × (Bool ⊕ PrimeAdicLiftingHypotheses) → F) (z : J × L → F) (y : (J × EvenHeightInequalities (Bool ⊕ R)) × differential_growth_estimate (Bool ⊕ R) (t + 1) w → F) : DifferentialHeightData :=
  operator_family_lipschitz_bound E.e₁ E.e₂ E.e₃ A (block_mem_lie_algebra_iff g M E.e₄ E.e₅ c (weighted_product_pos_and_bound g M c n)) (fun p => algebraic_dependence_over_tower g M c (fun y => z (y, p.2.2)) p.2.1 p.1) y
def FiniteAdditiveEncoding.CompatibleTorsionAction (z : (J × (Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (∀ p, (¬ ∃ a, extended_product_embedding (E.even_height_reindex J) E.e₇ a = p) → z (.inr p) = 0) *
    E.exists_quartic_duplication_matrix g M A (fun p => z (.inl (.inl p))) (fun p => z (.inl (.inr p))) fun p => z (.inr (extended_product_embedding (E.even_height_reindex J) E.e₇ p))

variable {A}
lemma joint_filtration_of_card_bound (hA : ∀ b, joint_weight_filtration s (A b)) (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) :
    joint_weight_filtration (card J * (card (((Bool × Bool) ⊕ S) × ((Bool ⊕ T) ⊕ Fin w)) + 50 * 2 ^ finite_degree_bound M * (n + card (RationalMatrixFamilyBounds (t + 1) L) + 1) +
      1000 * (s + card (EvenHeightInequalities (Bool ⊕ R) × differential_growth_estimate (Bool ⊕ R) (t + 1) w) + card (ApproximateDerivation_1 (Bool ⊕ R) k w L) + 1)))
      (E.CompatibleTorsionAction g M A) := by
  rcases isEmpty_or_nonempty J with blo_104 | blo_104
  · exact joint_weight_filtration_congr joint_weight_filtration_one fun z => by simp [FiniteAdditiveEncoding.CompatibleTorsionAction, FiniteAdditiveEncoding.exists_quartic_duplication_matrix, operator_family_lipschitz_bound]
  let ι := (J × (Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w)
  have nodes := joint_weight_filtration_prod fun j : J => joint_weight_filtration_reindex (κ := ι ⊕ J × RationalMatrixFamilyBounds (t + 1) L)
    (coordinate_dependence_of_encoding E.e₁ E.e₂ E.e₃ A hA ((Fintype.equivFin J j).2.trans_le hk))
    (Sum.elim (fun i => .inr (j, i)) fun p => .inl (.inr (extended_product_embedding (E.even_height_reindex J) E.e₇ ((j, p.1), p.2))))
  have derivation_relation_of_vanishing := finite_family_specialization_bound g M E.e₄ E.e₅ (ι := ι) (fun p => .inl (.inl p)) (fun p => .inl (.inr p)) hn nodes
  have zero := joint_weight_filtration_forall fun p => joint_weight_filtration_ternary (ι := ι) (.exists_complex_lattice_realization (.inr p)) (.exists_complex_lattice_realization (.inr p)) (.exists_complex_lattice_realization (.inr p)) fun a _ _ =>
    (¬ ∃ a, extended_product_embedding (E.even_height_reindex J) E.e₇ a = p) → a = 0
  refine growth_le_of_power_bound (joint_weight_filtration_congr (zero.mul derivation_relation_of_vanishing) fun z => congrArg (_ * ·) (prod_congr rfl fun j _ => congrArg _ ?_))
    (le_of_eq ?_)
  · ext ((i | i) | i) <;> rfl
  · simp only [Fintype.card_prod J, Fintype.card_prod (J × _), Fintype.card_prod (_ ⊕ S)]; ring

lemma representation_count_le_pow (hA : ∀ b y, LieSupportProjector i (i + 1) (A b y) ∧ isi_100 D (A b y) ≤ 2 ^ (2 * s)) (z) :
    LieSupportProjector i (i + 1) (E.CompatibleTorsionAction g M A z) ∧ isi_100 D (E.CompatibleTorsionAction g M A z) ≤ 2 ^ (card J * (card (ApproximateDerivation_1 (Bool ⊕ R) k w L) + 4 * s)) :=
  ⟨(is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul (.witt_filtration_finset_prod fun _ _ => (evaluation_frame_norm_bound _ _ _ A hA ..).1),
    indicator_mul_norm.trans (product_height_le fun _ => (evaluation_frame_norm_bound _ _ _ A hA ..).2)⟩

lemma torsion_action_sum (c z) (G : ((J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) → DifferentialHeightData) :
    ∑ y, G y * (E.CompatibleTorsionAction g M A (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y) =
      ∑ y, G (reindex_coordinate_array (E.even_height_reindex J) E.e₇ y) * (E.exists_quartic_duplication_matrix g M A c z y * IntegralFieldRealization y) := by
  simp only [FiniteAdditiveEncoding.CompatibleTorsionAction, Sum.elim_inl, Sum.elim_inr, mul_assoc, mul_left_comm (G _) (algebraic_independent_of_adjoin_eq_top _), sum_supported_eq_sum_extend]
  exact sum_congr rfl fun y _ => by
    change G (reindex_coordinate_array _ _ y) * (E.exists_quartic_duplication_matrix g M A c z (fun p => reindex_coordinate_array _ _ y _) * IntegralFieldRealization (reindex_coordinate_array _ _ y)) = _
    simp only [reindex_coordinate_array_apply, integral_realization_invariant]

lemma exists_even_reindex_preimage {c z y} (h : E.CompatibleTorsionAction g M A (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y ≠ 0) :
    ∃ y₀, y = reindex_coordinate_array (E.even_height_reindex J) E.e₇ y₀ ∧ E.exists_quartic_duplication_matrix g M A c z y₀ * IntegralFieldRealization y₀ ≠ 0 := by
  rw [FiniteAdditiveEncoding.CompatibleTorsionAction, mul_assoc] at h
  have e := eq_reindex_of_supported (y := y) _ _ (of_indicator_ne_zero (left_ne_zero_of_mul h))
  refine ⟨_, e, ?_⟩
  rw [← integral_realization_invariant (E.even_height_reindex J) E.e₇, ← e]
  exact right_ne_zero_of_mul h

lemma reindex_nested_left (y : (J × EvenHeightInequalities (Bool ⊕ R)) × differential_growth_estimate (Bool ⊕ R) (t + 1) w → F) (j s b r) :
    reindex_coordinate_array (E.even_height_reindex J) E.e₇ y ((j, .inl (s, b)), .inl (.inl r)) = y ((j, .inr (s, some (.inl b))), .inl (.inl r)) := by
  rw [← E.flag]; exact reindex_even_left (E.even_height_reindex J) E.e₇ y (j, _) r

def boolean_fiber_count (y : (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, b)), .inl (.inl true)) = 1 ∧ y ((p.1, .inl (p.2, b)), .inl (.inl false)) = 1}
lemma even_reindex_bound (y : (J × EvenHeightInequalities (Bool ⊕ R)) × differential_growth_estimate (Bool ⊕ R) (t + 1) w → F) : boolean_fiber_count (reindex_coordinate_array (E.even_height_reindex J) E.e₇ y) = lie_102 y := by
  funext b; simp only [boolean_fiber_count, lie_102, reindex_nested_left]

variable (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) (h : MaskedCoefficientBounds D i p γ A) {c : J × (Bool ⊕ PrimeAdicLiftingHypotheses) → F} {μ : J → J}
  (hμ : MatchingConditions c μ)
include hk hn h hμ

theorem finite_count_of_weighted_sum : finite_family_count_condition D i p (2 * card J) (card J * card L)
    (fun z : J × L → F => algebraic_independent_of_adjoin_eq_top (∀ a b, compatible_rows (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => E.CompatibleTorsionAction g M A (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y) fun _ y => boolean_fiber_count y := by
  obtain ⟨π, h1, h2⟩ := hμ.exists_perm_iff_constant_on_classes (g := g) (D := M) E.e₄ E.e₅ hn
  refine (finite_family_count_comp (lipschitz_on_paired_subspace E.e₁ E.e₂ E.e₃ hk h h1) fun (z : J × L → F) p =>
    algebraic_dependence_over_tower g M c (fun y => z (y, p.2.2)) p.2.1 p.1).congr (fun z => indicator_congr ?_) fun z m => ?_
  · exact ⟨fun H y k => (h2 fun y => z (y, k)).1 (fun a b m => H a b m k) y,
      fun H a b m k => (h2 fun y => z (y, k)).2 (fun y => H y k) a b m⟩
  · simp only [torsion_action_sum, even_reindex_bound, FiniteAdditiveEncoding.exists_quartic_duplication_matrix]

theorem slice_weight_le_twice_count (z y) (H : E.CompatibleTorsionAction g M A (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * boolean_fiber_count y b := by
  obtain ⟨π, h1, -⟩ := hμ.exists_perm_iff_constant_on_classes (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨y, rfl, H'⟩ := exists_even_reindex_preimage E g M H
  simp only [even_reindex_bound, reindex_nested_left]
  exact paired_sum_le_twice_embedding_bound E.e₁ E.e₂ E.e₃ hk h.mask h1 H' b

theorem coordinates_eq_of_nonzero_realization : ∃ ρ : J × Bool × Bool → F, ∀ z y, E.CompatibleTorsionAction g M A (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r := by
  obtain ⟨π, h1, -⟩ := hμ.exists_perm_iff_constant_on_classes (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨ρ, hρ⟩ := coordinates_of_nonzero_realization E.e₁ E.e₂ E.e₃ hk h.mask h1
  refine ⟨fun r => ρ r.1 r.2.1, fun z y H r => ?_⟩
  obtain ⟨y, rfl, H'⟩ := exists_even_reindex_preimage E g M H
  exact (reindex_nested_left E y r.1 r.2.1 r.2.2 _).trans (hρ _ _ H' ..)

theorem weighted_cutout_bound (h_ne_zero_397 : 0 ≤ γ) (α : J × ((Bool × Bool) ⊕ S) → F) :
    CutOutInWeight_1 (fun r : J × L => decide (c (r.1, .inl false) = 1))
      (wt (block_mem_lie_algebra_iff g M E.e₄ E.e₅ c (weighted_product_pos_and_bound g M c n) · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, algebraic_independent_of_adjoin_eq_top (∀ j, y (j, .inl (.inl true)) = α j) * (E.CompatibleTorsionAction g M A (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y) := by
  obtain ⟨π, h1, -⟩ := hμ.exists_perm_iff_constant_on_classes (g := g) (D := M) E.e₄ E.e₅ hn
  refine (((boolean_pair_weight_estimate E.e₁ E.e₂ E.e₃ hk h_ne_zero_397 h h1 fun j => α (E.even_height_reindex J j)).fg_adjoin_and_is_transcendence_basis (fun (z : J × L → F) p =>
    algebraic_dependence_over_tower g M c (fun y => z (y, p.2.2)) p.2.1 p.1) ?_).mono (le_of_eq ?_)).congr fun z => ?_
  · rintro ⟨y, _ | _, i⟩ x x' e
    · simp only [false_branch_evaluation]
      split_ifs with t
      exacts [e _ (by simp [(frobenius_projection_bound t).2]), rfl]
    · simp only [true_branch_evaluation]
      split_ifs with t
      exacts [e _ (by simp [t.2, projection_or_series_lift, t]), rfl]
  · have e1 : wt (fun j => α (E.even_height_reindex J j)) = wt α := card_equiv (E.even_height_reindex J) (by simp)
    rw [e1]
    simp [FiniteAdditiveEncoding.even_height_reindex, E.flag]
  · simp only [torsion_action_sum, (E.even_height_reindex J).surjective.forall, reindex_even_left, FiniteAdditiveEncoding.exists_quartic_duplication_matrix]

end
end Ari_102.PolynomialEliminationData.HeightTransfer_1
