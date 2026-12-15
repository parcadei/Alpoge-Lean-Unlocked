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
def reindex_coordinate_array (y : I × ((Bool ⊕ T) ⊕ U) → F) : I' × ((Bool ⊕ T') ⊕ U) → F :=
  Function.extend (extended_product_embedding even_height_reindex eT) y 0
lemma reindex_coordinate_array_apply (y : I × ((Bool ⊕ T) ⊕ U) → F) (p) : reindex_coordinate_array even_height_reindex eT y (extended_product_embedding even_height_reindex eT p) = y p := by
  exact (extended_product_embedding even_height_reindex eT).injective.extend_apply y 0 p
lemma reindex_even_left (y : I × ((Bool ⊕ T) ⊕ U) → F) (i b) :
    reindex_coordinate_array even_height_reindex eT y (even_height_reindex i, .inl (.inl b)) = y (i, .inl (.inl b)) := by
  exact reindex_coordinate_array_apply even_height_reindex eT y (i, .inl (.inl b))
lemma reindex_coordinate_array_inr (y : I × ((Bool ⊕ T) ⊕ U) → F) (i u) :
    reindex_coordinate_array even_height_reindex eT y (even_height_reindex i, .inr u) = y (i, .inr u) := by
  exact reindex_coordinate_array_apply even_height_reindex eT y (i, .inr u)
lemma reindex_coordinate_array_inl_inr (y : I × ((Bool ⊕ T) ⊕ U) → F) (i t) :
    reindex_coordinate_array even_height_reindex eT y (even_height_reindex i, .inl (.inr t)) =
      Function.extend eT (fun t => y (i, .inl (.inr t))) 0 t := by
  by_cases ht : ∃ a, eT a = t
  · obtain ⟨a, rfl⟩ := ht
    exact (reindex_coordinate_array_apply even_height_reindex eT y (i, .inl (.inr a))).trans
      (eT.injective.extend_apply (fun t => y (i, .inl (.inr t))) 0 a).symm
  rw [reindex_coordinate_array, Function.extend_apply', Function.extend_apply' _ _ _ ht]
  · rfl
  rintro ⟨⟨i', (b | a) | u⟩, h⟩ <;> simp_all [extended_product_embedding]
lemma integral_realization_invariant (y : I × ((Bool ⊕ T) ⊕ U) → F) : IntegralFieldRealization (reindex_coordinate_array even_height_reindex eT y) = IntegralFieldRealization y := by
  rw [field_realization_eq_coordinates, field_realization_eq_coordinates]
  refine indicator_congr ?_
  simp only [tagged_family_compatible, even_height_reindex.surjective.forall, even_height_reindex.surjective.exists, reindex_even_left, reindex_coordinate_array_inr, reindex_coordinate_array_inl_inr,
    even_height_reindex.injective.eq_iff, (Function.extend_injective eT.injective 0).eq_iff]
lemma eq_reindex_of_supported {y : I' × ((Bool ⊕ T') ⊕ U) → F}
    (h : ∀ p, (¬ ∃ a, extended_product_embedding even_height_reindex eT a = p) → y p = 0) :
    y = reindex_coordinate_array even_height_reindex eT fun p => y (extended_product_embedding even_height_reindex eT p) := by
  funext p
  by_cases hp : ∃ a, extended_product_embedding even_height_reindex eT a = p
  · obtain ⟨a, rfl⟩ := hp
    rw [reindex_coordinate_array_apply]
  rw [h p hp, reindex_coordinate_array, Function.extend_apply' _ _ _ hp]
  rfl
end

variable {J PrimeAdicLiftingHypotheses R L S T : Type} [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype R] [Fintype L] [Fintype S]
  [Fintype T]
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

def FiniteAdditiveEncoding.even_height_reindex (J : Type) : J × EvenHeightInequalities (Bool ⊕ R) ≃ J × ((Bool × Bool) ⊕ S) :=
  (Equiv.refl J).prodCongr E.e₆
def FiniteAdditiveEncoding.exists_quartic_duplication_matrix (c : J × (Bool ⊕ PrimeAdicLiftingHypotheses) → F) (z : J × L → F)
    (y : (J × EvenHeightInequalities (Bool ⊕ R)) × differential_growth_estimate (Bool ⊕ R) (t + 1) w → F) : DifferentialHeightData :=
  operator_family_lipschitz_bound E.e₁ E.e₂ E.e₃ A (block_mem_lie_algebra_iff g M E.e₄ E.e₅ c (weighted_product_pos_and_bound g M c n))
    (fun p => algebraic_dependence_over_tower g M c (fun y => z (y, p.2.2)) p.2.1 p.1) y
def FiniteAdditiveEncoding.CompatibleTorsionAction (z : (J × (Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) :
    DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (∀ p, (¬ ∃ a, extended_product_embedding (E.even_height_reindex J) E.e₇ a = p) → z (.inr p) = 0) *
    E.exists_quartic_duplication_matrix g M A (fun p => z (.inl (.inl p))) (fun p => z (.inl (.inr p)))
      fun p => z (.inr (extended_product_embedding (E.even_height_reindex J) E.e₇ p))

variable {A}
lemma joint_filtration_of_card_bound (hA : ∀ b, joint_weight_filtration s (A b)) (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) :
    joint_weight_filtration (card J * (card (((Bool × Bool) ⊕ S) × ((Bool ⊕ T) ⊕ Fin w)) +
      50 * 2 ^ finite_degree_bound M * (n + card (RationalMatrixFamilyBounds (t + 1) L) + 1) +
      1000 * (s + card (EvenHeightInequalities (Bool ⊕ R) × differential_growth_estimate (Bool ⊕ R) (t + 1) w) + card (ApproximateDerivation_1 (Bool ⊕ R) k w L) +
        1)))
      (E.CompatibleTorsionAction g M A) := by
  rcases isEmpty_or_nonempty J with blo_104 | blo_104
  · exact joint_weight_filtration_congr joint_weight_filtration_one fun z => by simp [FiniteAdditiveEncoding.CompatibleTorsionAction, FiniteAdditiveEncoding.exists_quartic_duplication_matrix, operator_family_lipschitz_bound, algebraic_independent_of_adjoin_eq_top]
  exact (finite_family_specialization_bound g M E.e₄ E.e₅ (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) hn ((joint_weight_filtration_forall fun q =>
    joint_weight_filtration_ternary (.exists_complex_lattice_realization (Sum.inl (Sum.inr q))) (.const 0) (.const 0) fun a _ _ =>
      (¬ ∃ a', extended_product_embedding (E.even_height_reindex J) E.e₇ a' = q) → a = 0).mul (joint_weight_filtration_prod fun j =>
    (coordinate_dependence_of_encoding E.e₁ E.e₂ E.e₃ A hA ((Fintype.equivFin J j).isLt.trans_le hk)).comp
      (g := fun x =>
      Sum.elim (fun q => x (Sum.inr (j, q)))
        fun q => x (Sum.inl (Sum.inr (extended_product_embedding (E.even_height_reindex J) E.e₇ ((j, q.1), q.2)))))
      fun i => by cases i <;> exact .exists_complex_lattice_realization _))).mono
    (le_of_eq (by simp only [Fintype.card_prod]; ring)) fun x => rfl

lemma representation_count_le_pow (hA : ∀ b y, LieSupportProjector i (i + 1) (A b y) ∧ isi_100 D (A b y) ≤ 2 ^ (2 * s)) (z) :
    LieSupportProjector i (i + 1) (E.CompatibleTorsionAction g M A z) ∧
      isi_100 D (E.CompatibleTorsionAction g M A z) ≤ 2 ^ (card J * (card (ApproximateDerivation_1 (Bool ⊕ R) k w L) + 4 * s)) := by
  refine ⟨(is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul (LieSupportProjector.witt_filtration_finset_prod fun j _ => (evaluation_frame_norm_bound E.e₁ E.e₂ E.e₃ A hA _ _).1),
    indicator_mul_norm.trans ?_⟩
  exact product_height_le fun j => (evaluation_frame_norm_bound E.e₁ E.e₂ E.e₃ A hA _ _).2

lemma torsion_action_sum (c z) (G : ((J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) → DifferentialHeightData) :
    ∑ y, G y * (E.CompatibleTorsionAction g M A (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y) =
      ∑ y, G (reindex_coordinate_array (E.even_height_reindex J) E.e₇ y) * (E.exists_quartic_duplication_matrix g M A c z y * IntegralFieldRealization y) := by
  simp only [FiniteAdditiveEncoding.CompatibleTorsionAction, Sum.elim_inl, Sum.elim_inr, mul_assoc, mul_left_comm (G _)]
  rw [sum_supported_eq_sum_extend]
  simp only [← reindex_coordinate_array.eq_1, reindex_coordinate_array_apply, integral_realization_invariant]

lemma exists_even_reindex_preimage {c z y} (h : E.CompatibleTorsionAction g M A (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y ≠ 0) :
    ∃ y₀, y = reindex_coordinate_array (E.even_height_reindex J) E.e₇ y₀ ∧ E.exists_quartic_duplication_matrix g M A c z y₀ * IntegralFieldRealization y₀ ≠ 0 := by
  simp only [FiniteAdditiveEncoding.CompatibleTorsionAction, Sum.elim_inl, Sum.elim_inr, mul_assoc] at h
  have hy := eq_reindex_of_supported (E.even_height_reindex J) E.e₇ (of_indicator_ne_zero (left_ne_zero_of_mul h))
  refine ⟨_, hy, ?_⟩
  rw [← integral_realization_invariant (E.even_height_reindex J) E.e₇, ← hy]
  exact right_ne_zero_of_mul h

lemma reindex_nested_left (y : (J × EvenHeightInequalities (Bool ⊕ R)) × differential_growth_estimate (Bool ⊕ R) (t + 1) w → F) (j s b r) :
    reindex_coordinate_array (E.even_height_reindex J) E.e₇ y ((j, .inl (s, b)), .inl (.inl r)) =
      y ((j, .inr (s, some (.inl b))), .inl (.inl r)) := by
  rw [← E.flag s b]
  exact reindex_even_left (E.even_height_reindex J) E.e₇ y (j, .inr (s, some (.inl b))) r

def boolean_fiber_count (y : (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, b)), .inl (.inl true)) = 1 ∧
    y ((p.1, .inl (p.2, b)), .inl (.inl false)) = 1}
lemma even_reindex_bound (y : (J × EvenHeightInequalities (Bool ⊕ R)) × differential_growth_estimate (Bool ⊕ R) (t + 1) w → F) :
    boolean_fiber_count (reindex_coordinate_array (E.even_height_reindex J) E.e₇ y) = lie_102 y := by
  funext b
  simp only [boolean_fiber_count, lie_102, reindex_nested_left]

variable (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) (h : MaskedCoefficientBounds D i p γ A) {c : J × (Bool ⊕ PrimeAdicLiftingHypotheses) → F}
  {μ : J → J}
  (hμ : MatchingConditions c μ)
include hk hn h hμ

theorem finite_count_of_weighted_sum : finite_family_count_condition D i p (2 * card J) (card J * card L)
    (fun z : J × L → F =>
      algebraic_independent_of_adjoin_eq_top (∀ a b, compatible_rows (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => E.CompatibleTorsionAction g M A (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y) fun _ y => boolean_fiber_count y := by
  obtain ⟨π, hc, wed_100⟩ := hμ.exists_perm_iff_constant_on_classes (g := g) (D := M) E.e₄ E.e₅ hn
  refine (finite_family_count_comp (lipschitz_on_paired_subspace E.e₁ E.e₂ E.e₃ hk h hc)
    fun z q => algebraic_dependence_over_tower g M c (fun y => z (y, q.2.2)) q.2.1 q.1).congr (fun z => indicator_congr
      ⟨fun H y l => (wed_100 _).1 (fun a b m => H a b m l) y,
        fun H a b m l => (wed_100 _).2 (fun y => H y l) a b m⟩)
    fun z k => (torsion_action_sum E g M c z _).trans ?_
  simp only [even_reindex_bound, FiniteAdditiveEncoding.exists_quartic_duplication_matrix]

theorem slice_weight_le_twice_count (z y) (H : E.CompatibleTorsionAction g M A (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * boolean_fiber_count y b := by
  obtain ⟨π, hc, -⟩ := hμ.exists_perm_iff_constant_on_classes (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨y₀, rfl, H₀⟩ := exists_even_reindex_preimage E g M H
  rw [even_reindex_bound]
  simp only [reindex_nested_left]
  exact paired_sum_le_twice_embedding_bound E.e₁ E.e₂ E.e₃ hk h.mask hc H₀ b

theorem coordinates_eq_of_nonzero_realization : ∃ ρ : J × Bool × Bool → F, ∀ z y,
    E.CompatibleTorsionAction g M A (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r := by
  obtain ⟨π, hc, -⟩ := hμ.exists_perm_iff_constant_on_classes (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨ρ, hρ⟩ := coordinates_of_nonzero_realization E.e₁ E.e₂ E.e₃ hk h.mask hc
  refine ⟨fun r => ρ r.1 r.2.1, fun z y H r => ?_⟩
  obtain ⟨y₀, rfl, H₀⟩ := exists_even_reindex_preimage E g M H
  obtain ⟨j, s, b⟩ := r
  rw [reindex_nested_left]
  exact hρ _ _ H₀ _ _ _

theorem weighted_cutout_bound (h_ne_zero_397 : 0 ≤ γ) (α : J × ((Bool × Bool) ⊕ S) → F) :
    CutOutInWeight_1 (fun r : J × L => decide (c (r.1, .inl false) = 1))
      (wt (block_mem_lie_algebra_iff g M E.e₄ E.e₅ c (weighted_product_pos_and_bound g M c n) · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, algebraic_independent_of_adjoin_eq_top (∀ j, y (j, .inl (.inl true)) = α j) *
        (E.CompatibleTorsionAction g M A (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y) := by
  obtain ⟨π, hc, -⟩ := hμ.exists_perm_iff_constant_on_classes (g := g) (D := M) E.e₄ E.e₅ hn
  have e1 : wt (α ∘ E.even_height_reindex J) = wt α := Finset.card_equiv (E.even_height_reindex J) (by simp)
  refine (((boolean_pair_weight_estimate E.e₁ E.e₂ E.e₃ hk h_ne_zero_397 h hc (α ∘ E.even_height_reindex J)).fg_adjoin_and_is_transcendence_basis
    (fun z q => algebraic_dependence_over_tower g M c (fun y => z (y, q.2.2)) q.2.1 q.1) ?_).congr
    fun z => (torsion_action_sum E g M c z _).trans ?_).mono (by rw [e1]; simp [FiniteAdditiveEncoding.even_height_reindex, E.flag])
  · rintro ⟨j, _ | _, l⟩ x y H
    · simp only [false_branch_evaluation]; split_ifs with hs; exacts [H _ (by simp [(frobenius_projection_bound hs).2]), rfl]
    simp only [true_branch_evaluation]; split_ifs with ht
    exacts [H _ (by simp [ht.2.2 rfl, (projection_or_series_lift E.e₄ E.e₅ _ j).2 (.inl ht)]), rfl]
  simp only [(E.even_height_reindex J).surjective.forall, reindex_even_left, Function.comp_apply, FiniteAdditiveEncoding.exists_quartic_duplication_matrix]

end
end Ari_102.PolynomialEliminationData.HeightTransfer_1
