module
public import P.PadicComplexValuation_M36468
public import P.ProjectiveGeneratorsTrdegBound_M88508
import P.NonnegOfInvariantApproximation_M55494
import P.GenericPointDegreeComparison_M44891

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

variable {ι κ κ' : Type} {T : ℕ}

def FermionicVacuumRelations [Val] (DifferentialGeneratingSystem : Frame) (i c : ℕ) (p : FiniteCountingParameters) [Fintype ι] (f : (modular_matrix_space T → ι → F) → DifferentialHeightData)
    (g : (modular_matrix_space T → κ → F) → DifferentialHeightData) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (modular_matrix_space T → ι ⊕ A → F) → DifferentialHeightData) (r : (ι ⊕ A → F) → κ → F), card A ≤ p.S ∧
    differential_height_functional_condition p.s p.α L ∧ (∀ x, isi_100 DifferentialGeneratingSystem.D (L x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ LieSupportProjector 0 (i + p.f670928) (L x)) ∧ (∀ k, depends_on_one_coordinate (r · k)) ∧
    ∀ h, frame_kernel_comparison DifferentialGeneratingSystem h i p.f670928 c (fun z (_ _ : Unit) => f z) fun z _ _ => ∑ u : modular_matrix_space T → A → F,
      L (fun g => Sum.elim (z g) (u g)) * g fun h => r (Sum.elim (z h) (u h))

private lemma depends_on_one_coordinate_comp_1 {φ : (κ → F) → F} {r : (ι → F) → κ → F} (hφ : depends_on_one_coordinate φ) (hr : ∀ k, depends_on_one_coordinate (r · k)) :
    depends_on_one_coordinate fun x => φ (r x) := by
  obtain ⟨k, ψ, hψ⟩ := hφ
  obtain ⟨i, χ, hχ⟩ := hr k
  exact ⟨i, ψ ∘ χ, fun x => by simp [hψ, hχ]⟩

private lemma sum_norm_le_pow {A : Type} [Fintype A] {D a m : ℕ} (h : card A ≤ a) {w : (modular_matrix_space T → A → F) → DifferentialHeightData}
    (hw : ∀ u, isi_100 D (w u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, isi_100 D (w u) ≤ 2 ^ ((a + m) * 2 ^ T) := by
  exact (sum_le_double_exponential hw).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega)))

private lemma scaled_power_le_two_pow {m m' : ℕ} (h : m ≤ m') : (2 : ℝ) ^ (m * 2 ^ T) ≤ 2 ^ (m' * 2 ^ T) := by
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

private lemma frame_kernel_comparison.differential_height_comparison_1 {DifferentialGeneratingSystem : Frame} {h i k c m : ℕ} {Z Z' A : Type} [Fintype Z] [Fintype Z'] [Fintype A]
    {Φ Φ' : Z → DifferentialHeightData} (H : frame_kernel_comparison DifferentialGeneratingSystem h i k (c + m) (fun z (_ _ : Unit) => Φ z) fun z _ _ => Φ' z) (M : Z' → A → DifferentialHeightData)
    (r : Z' → A → Z) (he : ∀ z y, LieSupportProjector 0 i (M z y)) (hn : ∀ z, ∑ y, isi_100 DifferentialGeneratingSystem.D (M z y) ≤ 2 ^ m) :
    frame_kernel_comparison DifferentialGeneratingSystem h i k c (fun z (_ _ : Unit) => ∑ y, M z y * Φ (r z y)) fun z _ _ => ∑ y, M z y * Φ' (r z y) := by
  exact ((H.combine_projector_height_bounds (fun z (_ _ : Unit) y => M z y) (fun z _ _ y => r z y) (fun z _ _ y => he z y)
    (fun z _ _ => hn z)).generating_system_reindex (Equiv.punitProd Unit).symm).congr (fun _ _ _ => rfl) fun _ _ _ => rfl

private lemma Box.box_mono_of_eq [Val] [Fintype ι] {DifferentialGeneratingSystem : Frame} {h i : ℕ} {p q : FiniteCountingParameters} {f : (modular_matrix_space T → ι → F) → DifferentialHeightData}
    (H : Box DifferentialGeneratingSystem h i p f) (h0 : p.f670928 = q.f670928) (e : p.Le q) : Box DifferentialGeneratingSystem h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩ := e
  refine ⟨S, inferInstance, B, hS.trans integral_polynomial_hypothesis_of_aux_conditions, differential_height_family_condition.mono hB spe_100 finite_prime_condition_of_max_valuation_diff fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (scaled_power_le_two_pow e2), h0 ▸ (hn x).2⟩, fun c hc => ?_⟩
  rw [← h0]
  exact hR c (le_trans (by have := Nat.mul_le_mul_right (2 ^ T) e2; omega) hc)

section
variable [V : Val] [Fintype ι] [Fintype κ] [Fintype κ'] {DifferentialGeneratingSystem : Frame} {i c c' s α a : ℕ} {p q : FiniteCountingParameters}
  {f : (modular_matrix_space T → ι → F) → DifferentialHeightData} {g : (modular_matrix_space T → κ → F) → DifferentialHeightData} {k : (modular_matrix_space T → κ' → F) → DifferentialHeightData}
lemma FermionicVacuumRelations.mono (H : FermionicVacuumRelations DifferentialGeneratingSystem i c p f g) (hc : c' ≤ c) (h0 : p.f670928 = q.f670928) (h : p.Le q) : FermionicVacuumRelations DifferentialGeneratingSystem i c' q f g := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩ := h
  refine ⟨A, inferInstance, L, r, hA.trans integral_polynomial_hypothesis_of_aux_conditions, differential_height_family_condition.mono hL spe_100 finite_prime_condition_of_max_valuation_diff fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (scaled_power_le_two_pow e2), h0 ▸ (hn x).2⟩, hr, fun h => ?_⟩
  rw [← h0]
  exact (hR h).mono hc

lemma FermionicVacuumRelations.reindex_bounded_family (H : joint_complexity_bound s α a f g) : FermionicVacuumRelations DifferentialGeneratingSystem i c ⟨0, 0, s, α, a⟩ f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨A, inferInstance, L, r, hA, differential_height_family_condition.finite_family_condition_transfer hL, fun x => ⟨by simpa using (hs x).exists_uniform_weight_power_bound, (hs x).f670928⟩, hr,
    fun h => (frame_kernel_comparison.exists_root_reflection_matrix _).congr (fun z _ _ => e z) fun _ _ _ => rfl⟩

lemma FermionicVacuumRelations.trans (H : FermionicVacuumRelations DifferentialGeneratingSystem i c p f g) (H' : FermionicVacuumRelations DifferentialGeneratingSystem (i + p.f670928) (c + (p.S + p.cm) * 2 ^ T) q g k) :
    FermionicVacuumRelations DifferentialGeneratingSystem i c (p + q) f k := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hn', hr', hR'⟩ := H'
  let f1 : (ι ⊕ (A ⊕ A') → F) → ι ⊕ A → F := fun y => Sum.elim (fun j => y (.inl j)) fun a => y (.inr (.inl a))
  let f2 : (ι ⊕ (A ⊕ A') → F) → κ ⊕ A' → F := fun y => Sum.elim (r (f1 y)) fun a => y (.inr (.inr a))
  have l1 : ∀ j, depends_on_one_coordinate (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ => rfl⟩
  have exists_square_decomposition_of_quartic : ∀ j, depends_on_one_coordinate (f2 · j) := by
    rintro (j | a)
    exacts [depends_on_one_coordinate_comp_1 (hr j) l1, ⟨_, id, fun _ => rfl⟩]
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => f1 (x g)) * L' (fun g => f2 (x g)), fun y => r' (f2 y),
    ?_, (hL.comp f1 l1).mul (hL'.comp f2 exists_square_decomposition_of_quartic), fun x => ⟨?_, ?_⟩, fun j => depends_on_one_coordinate_comp_1 (hr' j) exists_square_decomposition_of_quartic, fun h => ?_⟩
  · simp only [Fintype.card_sum]
    exact Nat.add_le_add hA hA'
  · have := height_mul_le_pow_add (hn fun g => f1 (x g)).1 (hn' fun g => f2 (x g)).1
    rwa [← add_mul] at this
  · exact ((hn _).2.mono le_rfl (by change i + p.f670928 ≤ i + (p.f670928 + q.f670928); omega)).mul
      ((hn' _).2.mono le_rfl (by change i + p.f670928 + q.f670928 ≤ i + (p.f670928 + q.f670928); omega))
  · have H2 := frame_kernel_comparison.differential_height_comparison_1 (hR' h) (fun (z : modular_matrix_space T → ι → F) (u : modular_matrix_space T → A → F) => L fun g => Sum.elim (z g) (u g))
      (fun (z : modular_matrix_space T → ι → F) (u : modular_matrix_space T → A → F) g => r (Sum.elim (z g) (u g))) (fun z u => (hn _).2) fun z => sum_norm_le_pow hA fun u => (hn _).1
    refine ((hR h).trans H2).congr (fun _ _ _ => rfl) fun z _ _ => ?_
    rw [sum_fun_sum_equiv]
    simp only [Finset.mul_sum, mul_assoc]
    rfl

lemma FermionicVacuumRelations.both (H : FermionicVacuumRelations DifferentialGeneratingSystem i c p f g) (hk : ∀ x, is_admissible_scalar (k x)) : FermionicVacuumRelations DifferentialGeneratingSystem i c p (both k f) (both k g) := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  let f1 : ((κ' ⊕ ι) ⊕ A → F) → ι ⊕ A → F := fun y => Sum.elim (fun j => y (.inl (.inr j))) fun a => y (.inr a)
  have l1 : ∀ j, depends_on_one_coordinate (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ => rfl⟩
  have exists_square_decomposition_of_quartic : ∀ j, depends_on_one_coordinate fun y : (κ' ⊕ ι) ⊕ A → F => Sum.elim (fun j => y (.inl (.inl j))) (r (f1 y)) j := by
    rintro (j | j)
    exacts [⟨_, id, fun _ => rfl⟩, depends_on_one_coordinate_comp_1 (hr j) l1]
  refine ⟨A, inferInstance, fun x => L fun g => f1 (x g),
    fun y => Sum.elim (fun j => y (.inl (.inl j))) (r (f1 y)), hA, hL.comp f1 l1, fun x => hn _, exists_square_decomposition_of_quartic, fun h => ?_⟩
  refine (frame_kernel_comparison.differential_height_comparison_1 (m := 0) (hR h) (fun (z : modular_matrix_space T → κ' ⊕ ι → F) (_ : Unit) => k fun g j => z g (.inl j))
    (fun z _ g j => z g (.inr j)) (fun _ _ => (hk _).f670928) fun _ => ?_).congr (fun z _ _ => ?_) fun z _ _ => ?_
  · simpa using (hk _).exists_uniform_weight_power_bound
  · rw [Fintype.sum_unique]
    rfl
  · simp only [Fintype.sum_unique, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => mul_left_comm _ _ _
end

lemma joint_differential_height_bound (𝓛 : FiniteAdditiveEncoding) (Φ : (modular_matrix_space 𝓛.T → 𝓛.complex_parameter_condition_1 × 𝓛.differential_family_bound → F) → DifferentialHeightData) :
    joint_complexity_bound (card 𝓛.complex_parameter_condition_1 * card 𝓛.EvenHeightInequalities * 2 ^ (𝓛.l + 1)) 0 (card 𝓛.complex_parameter_condition_1 * card 𝓛.EvenHeightInequalities * 2 ^ (𝓛.l + 1)) (𝓛.one_le_valuation_of_integral_ratios Φ)
      (both (indexed_differential_height_data (J := 𝓛.complex_scalar_tuple_condition) (PrimeAdicLiftingHypotheses := 𝓛.PrimeAdicLiftingHypotheses) (Kv := modular_matrix_space (𝓛.l + 1))) Φ) := by
  let _ : Val := Val.aeval_zero_of_universal_vanishing
  let P : (𝓛.IterateGrowthBounds ⊕ (𝓛.complex_parameter_condition_1 × 𝓛.EvenHeightInequalities) × modular_matrix_space (𝓛.l + 1) → F) → Prop :=
    fun z => ∀ s j, z (.inl (.inl (.inr (.inl s, .inl true)))) = 0 → z (.inr (s, j)) = 0
  have hP : joint_weight_filtration (card 𝓛.complex_parameter_condition_1 * card 𝓛.EvenHeightInequalities * 2 ^ (𝓛.l + 1)) fun z => algebraic_independent_of_adjoin_eq_top (P z) := by
    refine growth_le_of_power_bound (joint_weight_filtration_forall fun s => joint_weight_filtration_forall fun j => joint_weight_filtration_ternary
      (f := fun z : 𝓛.IterateGrowthBounds ⊕ (𝓛.complex_parameter_condition_1 × 𝓛.EvenHeightInequalities) × modular_matrix_space (𝓛.l + 1) → F => z (.inl (.inl (.inr (.inl s, .inl true)))))
      (g := fun z : 𝓛.IterateGrowthBounds ⊕ (𝓛.complex_parameter_condition_1 × 𝓛.EvenHeightInequalities) × modular_matrix_space (𝓛.l + 1) → F => z (.inr (s, j)))
      (k := fun z : 𝓛.IterateGrowthBounds ⊕ (𝓛.complex_parameter_condition_1 × 𝓛.EvenHeightInequalities) × modular_matrix_space (𝓛.l + 1) → F => z (.inr (s, j))) ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩
      ⟨_, id, fun _ => rfl⟩ fun a b _ => a = 0 → b = 0) (le_of_eq ?_)
    simp [Fintype.card_prod, ZMod.card, mul_assoc]
  let r : (𝓛.IterateGrowthBounds ⊕ (𝓛.complex_parameter_condition_1 × 𝓛.EvenHeightInequalities) × modular_matrix_space (𝓛.l + 1) → F) →
      (𝓛.complex_scalar_tuple_condition × ((Bool ⊕ 𝓛.PrimeAdicLiftingHypotheses) ⊕ modular_matrix_space (𝓛.l + 1))) ⊕ 𝓛.complex_parameter_condition_1 × 𝓛.differential_family_bound → F := fun y =>
    Sum.elim (fun p => p.2.elim (fun k => y (.inl (.inl (.inr (p.1, k))))) (𝓛.modular_coordinate_value (fun c => y (.inl c)) (fun a => y (.inr a)) p.1))
      fun p => p.2.elim (fun k => y (.inl (.inl (.inl (p.1, k))))) fun s => y (.inr ((p.1, s.1), s.2))
  have hr : ∀ k, depends_on_one_coordinate (r · k) := by
    rintro (⟨i, k | j⟩ | ⟨w, k | s⟩)
    · exact ⟨_, id, fun _ => rfl⟩
    · rcases i with s | p | u <;> exact ⟨_, id, fun _ => rfl⟩
    · exact ⟨_, id, fun _ => rfl⟩
    · exact ⟨_, id, fun _ => rfl⟩
  refine ⟨(𝓛.complex_parameter_condition_1 × 𝓛.EvenHeightInequalities) × modular_matrix_space (𝓛.l + 1), inferInstance, fun x => ∏ g, algebraic_independent_of_adjoin_eq_top (P (x g)), r, le_of_eq ?_, differential_height_family_condition.exists_column_choice_for_det_product hP,
    fun x => is_admissible_scalar.witt_filtration_finset_prod fun _ => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _, hr, fun x => ?_⟩
  · simp [Fintype.card_prod, ZMod.card]
  simp only [prod_indicator_eq_indicator_forall]
  exact Finset.sum_congr rfl fun u _ => rfl

def differential_counting_bound [Val] (DifferentialGeneratingSystem : Frame) (𝓛 : FiniteAdditiveEncoding) (E : (𝓛.differential_family_bound → F) → DifferentialHeightData) (h i₁ k₁ c m i₂ r : ℕ) (p : FiniteCountingParameters) : Prop :=
  ∃ mid : (modular_matrix_space 𝓛.T → 𝓛.IterateGrowthBounds → F) → DifferentialHeightData,
    frame_kernel_comparison DifferentialGeneratingSystem h i₁ k₁ c (fun z (_ _ : Unit) => 𝓛.one_le_valuation_of_integral_ratios (indexed_height_data E) z) (fun z _ _ => mid z) ∧
    (∀ x, isi_100 DifferentialGeneratingSystem.D (mid x) ≤ 2 ^ (m * 2 ^ 𝓛.T) ∧ LieSupportProjector 0 (i₁ + k₁) (mid x)) ∧
    ∀ i, i₂ ≤ i → i + p.f670928 ≤ r → Box DifferentialGeneratingSystem h i p mid

theorem indexed_height_estimate [Val] {DifferentialGeneratingSystem : Frame} {𝓛 : FiniteAdditiveEncoding} {E : (𝓛.differential_family_bound → F) → DifferentialHeightData} [Fintype κ] {g : (modular_matrix_space 𝓛.T → κ → F) → DifferentialHeightData}
    {h i₁ c i₂ r : ℕ} {p q : FiniteCountingParameters} (H : FermionicVacuumRelations DifferentialGeneratingSystem i₁ c p (𝓛.one_le_valuation_of_integral_ratios (indexed_height_data E)) g) (hg : ∀ x, is_admissible_scalar (g x))
    (hi : i₁ + p.f670928 ≤ i₂) (B : ∀ i, i₂ ≤ i → i + q.f670928 ≤ r → Box DifferentialGeneratingSystem h i q g) :
    differential_counting_bound DifferentialGeneratingSystem 𝓛 E h i₁ p.f670928 c (p.S + p.cm) i₂ r (q + ⟨0, p.S + p.cm, p.s + p.S, p.α, 0⟩) := by
  obtain ⟨A, _, L, r', hA, hL, hn, hr, hR⟩ := H
  let mid : (modular_matrix_space 𝓛.T → 𝓛.IterateGrowthBounds → F) → DifferentialHeightData :=
    fun z => ∑ u : modular_matrix_space 𝓛.T → A → F, L (fun g => Sum.elim (z g) (u g)) * g fun h => r' (Sum.elim (z h) (u h))
  refine ⟨mid, hR h, fun x => ⟨?_, LieSupportProjector.pol_100 fun u _ => (hn _).2.mul (hg _).f670928⟩, fun i norm_inv_two_mul_i_le_one hir => ?_⟩
  · calc _ ≤ _ := differential_height_data_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun u _ => nonarchimedean_matrix_mul_bound.trans (mul_le_of_le_one_right (matrix_norm_nonneg _ _) (hg _).exists_uniform_weight_power_bound)
      _ ≤ _ := sum_norm_le_pow hA fun u => (hn _).1
  let f1 : ((𝓛.IterateGrowthBounds ⊕ Bool × Empty) ⊕ A → F) → 𝓛.IterateGrowthBounds ⊕ A → F :=
    fun y => Sum.elim (fun j => y (.inl (.inl j))) fun a => y (.inr a)
  have l1 : ∀ j, depends_on_one_coordinate (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ => rfl⟩
  have := Box.exists_log_bound_of_flat (f := mid) (S := Empty) (e := 0) (m := p.cm) (fun x => L fun g => f1 (x g)) (fun y => r' (f1 y))
    (fun j => depends_on_one_coordinate_comp_1 (hr j) l1) (hL.comp f1 l1)
    (fun x => ⟨(hn _).1, (hn _).2.mono le_rfl (by omega)⟩) (fun c' _ => (frame_kernel_comparison.exists_root_reflection_matrix _).congr (fun z a b => by
      rw [Subsingleton.elim a b, indicator_eq_one_of_true rfl, mul_one]; rfl) fun _ _ _ => rfl) (B i norm_inv_two_mul_i_le_one (le_trans (by show i + q.f670928 ≤ i + (q.f670928 + 0); omega) hir))
  refine Box.box_mono_of_eq this (by show 0 + q.f670928 = q.f670928 + 0; omega) ?_
  show 0 + q.f670928 ≤ q.f670928 + 0 ∧ p.cm + card A + q.cm ≤ q.cm + (p.S + p.cm) ∧ p.s + card A + q.s ≤ q.s + (p.s + p.S) ∧
    p.α + q.α ≤ q.α + p.α ∧ card Empty + q.S ≤ q.S + 0
  simp only [Fintype.card_empty]
  omega

lemma joint_complexity_zero {Q differential_family_bound : Type} [Fintype Q] {t : ℕ} (E : (differential_family_bound → F) → DifferentialHeightData) :
    joint_complexity_bound 0 0 0 (indexed_height_data (T := T) (J := Q × modular_matrix_space t) E)
      (indexed_height_data (J := Q) fun x : modular_matrix_space t × differential_family_bound → F => ∏ g, E fun k => x (g, k)) := by
  have hr : ∀ j : Q × modular_matrix_space t × differential_family_bound, depends_on_one_coordinate fun y : (Q × modular_matrix_space t) × differential_family_bound → F => y ((j.1, j.2.1), j.2.2) :=
    fun j => ⟨_, id, fun _ => rfl⟩
  convert joint_complexity_bound.comp (T := T) (g := indexed_height_data (J := Q) fun x : modular_matrix_space t × differential_family_bound → F => ∏ g, E fun k => x (g, k))
    (fun y j => y ((j.1, j.2.1), j.2.2)) hr using 1
  funext x
  simp only [indexed_height_data, Fintype.prod_prod_type]

end
end Ari_102.PolynomialEliminationData
