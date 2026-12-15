import P.LogDerivMul_M68376
import P.AlgebraicOfLargerCoefficientRing_M96457
import P.TendstoOfFlatValuationTransfer_M13895

noncomputable section

namespace w_arith.ValuedPolynomialExtensions

open IntermediateField MvPolynomial HeightTransfer_1 ProjectiveHeights_1

variable {M r : ℕ} (X : EquivariantResidueModel M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ)

open Classical in
def encard_ge_of_short_vector (O : ValuationSubring X.K) : ℕ :=
  if (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, projective_chart_condition_1 X O b ∧ uniform_polynomial_criterion X B O b then 1 else 0

theorem short_vector_count_eq_one {O : ValuationSubring X.K}
    (h : (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, projective_chart_condition_1 X O b ∧ uniform_polynomial_criterion X B O b) : encard_ge_of_short_vector X B O = 1 := by
  unfold encard_ge_of_short_vector
  split_ifs
  rfl

theorem short_vector_count_eq_zero {O : ValuationSubring X.K}
    (h : ¬((∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, projective_chart_condition_1 X O b ∧ uniform_polynomial_criterion X B O b)) : encard_ge_of_short_vector X B O = 0 := by
  unfold encard_ge_of_short_vector
  split_ifs
  rfl

theorem det_eq_section_derivative {O : ValuationSubring X.K} (w : Fin X.n → O) :
    (Matrix.of fun i j => constant_field_coordinate_derivation X i (w j : X.K)).det = exists_section_derivative_matrix (fun j => X.D j) fun l => (w l : X.K) := by
  rw [← Matrix.det_transpose]
  rfl

theorem valuation_eq_one_of_unit_1 {K : Type} [Field K] {O : ValuationSubring K} {y : K} (hy : y ≠ 0)
    (h₁ : y ∈ O) (h₂ : y⁻¹ ∈ O) : O.valuation y = 1 := by
  have eva_108 : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have h₂' := (O.valuation_le_one_iff _).2 h₂
  rw [map_inv₀] at h₂'
  exact le_antisymm ((O.valuation_le_one_iff _).2 h₁) ((inv_le_one₀ (zero_lt_iff.2 eva_108)).1 h₂')

theorem exists_siegel_combination_matrix {O : ValuationSubring X.K} (hO : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O) :
    ∃ b, projective_chart_condition_1 X O b := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (X.x i))
    Finset.univ_nonempty
  have analytic_polynomial_condition_of_special_linear : O.valuation (X.x b) ≠ 0 := by
    intro h0
    have h1 := hb 0 (Finset.mem_univ _)
    rw [h0, X.one, map_one] at h1
    exact absurd h1 (not_le.2 zero_lt_one)
  refine ⟨b, hO, fun h => analytic_polynomial_condition_of_special_linear (by rw [h, map_zero]), fun i => ?_⟩
  rw [← O.valuation_le_one_iff, map_div₀]
  exact (div_le_one₀ (zero_lt_iff.2 analytic_polynomial_condition_of_special_linear)).2 (hb i (Finset.mem_univ _))

theorem coordinate_derivation_condition_3 {m : ℕ} {f : X.K} (hf : ∀ O b, projective_chart_condition_1 X O b → ∃ u : Fin X.n → X.K,
    (∀ l, u l ≠ 0) ∧ O.valuation f ≤ O.valuation (X.hilbert_growth_and_card_bound u) ^ m ∧ (uniform_polynomial_criterion X B O b → ∀ l, O.valuation (u l) = 1)) :
    valuation_level_condition (constant_field_coordinate_derivation X) (encard_ge_of_short_vector X B) m f := by
  classical
  intro O _ hk π hπ
  have hO : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O := fun q => by simpa using rat_cast_mem_of_constants X hk q
  by_cases hμ : (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, projective_chart_condition_1 X O b ∧ uniform_polynomial_criterion X B O b
  · obtain ⟨b, combine_arithmetic_bounds, hoff⟩ := hμ hO
    obtain ⟨u, -, hfu, hU⟩ := hf O b combine_arithmetic_bounds
    have wed_100 : O.valuation (X.hilbert_growth_and_card_bound u) = O.valuation (exists_section_derivative_matrix (fun j => X.D j) u) :=
      valuation_chart_eq_derivative_matrix O _ (hU hoff)
    refine ⟨fun l => ⟨u l, (O.valuation_le_one_iff _).1 (hU hoff l).le⟩, ?_⟩
    rw [det_eq_section_derivative, short_vector_count_eq_one X B hμ, ceilDiv_one, Nat.sub_self, pow_zero, mul_one, ← wed_100]
    exact hfu
  · obtain ⟨b, combine_arithmetic_bounds⟩ := exists_siegel_combination_matrix X hO
    obtain ⟨u, hu0, hfu, -⟩ := hf O b combine_arithmetic_bounds
    obtain ⟨w, hw, hwv⟩ := valuation_gluing_le_derivative O (fun j => X.D j) hπ hu0
    refine ⟨fun l => ⟨w l, hw l⟩, ?_⟩
    rw [det_eq_section_derivative, short_vector_count_eq_zero X B hμ, ceilDiv_zero, Nat.sub_zero, map_mul, map_pow]
    calc O.valuation f * O.valuation (π : X.K) ^ m ≤ O.valuation (X.hilbert_growth_and_card_bound u) ^ m * O.valuation (π : X.K) ^ m :=
          mul_le_mul_left hfu _
      _ = (O.valuation (π : X.K) * O.valuation (X.hilbert_growth_and_card_bound u)) ^ m := by rw [mul_pow, mul_comm]
      _ ≤ _ := pow_le_pow_left' hwv m

theorem weighted_frame_of_derivation_condition (hn : 0 < X.n) {m : ℕ} (hm : 0 < m) {g : X.K} (hg : g ≠ 0)
    (h : valuation_level_condition (constant_field_coordinate_derivation X) (encard_ge_of_short_vector X B) m g) : X.Wei_100 B m 0 g := by
  classical
  intro O b hO hb hi
  have h_loc_6526 := discrete_valuation_ring_of_divisorial X hn hO
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have uniformizer_ne_zero_1 : (π : X.K) ≠ 0 := fun h0 => hπ.ne_zero (Subtype.ext h0)
  have hq : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O := hO.1
  obtain ⟨w, hw⟩ := h O h_loc_6526 (constants_mem_of_rat_cast X hq) π hπ
  rw [det_eq_section_derivative] at hw
  have blo_104 : exists_section_derivative_matrix (fun j => X.D j) (fun l => (w l : X.K)) ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_pow hm.ne'] at hw
    apply hg
    have h1 : g * (π : X.K) ^ (m - m ⌈/⌉ encard_ge_of_short_vector X B O) = 0 := (Valuation.zero_iff _).1 (le_antisymm hw zero_le)
    exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ uniformizer_ne_zero_1)
  by_cases hμ : (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, projective_chart_condition_1 X O b ∧ uniform_polynomial_criterion X B O b
  · rw [short_vector_count_eq_one X B hμ, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at hw
    have hunit : ∀ l, IsUnit (if IsUnit (w l) then w l else w l + 1) := by
      intro l
      split_ifs with h
      · exact h
      · have h1 := IsLocalRing.isUnit_or_isUnit_one_sub_self (-w l)
        rw [IsUnit.neg_iff, sub_neg_eq_add, add_comm] at h1
        exact h1.resolve_left h
    let w' : Fin X.n → O := fun l => if IsUnit (w l) then w l else w l + 1
    have hv1 : ∀ l, O.valuation (w' l : X.K) = 1 := fun l => (O.valuation_eq_one_iff _).1 (hunit l)
    have h_loc_2086 : exists_section_derivative_matrix (fun j => X.D j) (fun l => (w' l : X.K)) = exists_section_derivative_matrix (fun j => X.D j) fun l => (w l : X.K) := by
      unfold exists_section_derivative_matrix
      congr 1
      ext i j
      by_cases h : IsUnit (w i) <;> simp [w', h]
    have hvol : O.valuation (X.hilbert_growth_and_card_bound fun l => (w' l : X.K)) =
        O.valuation (exists_section_derivative_matrix (fun j => X.D j) fun l => (w l : X.K)) := by
      rw [← h_loc_2086]
      exact valuation_chart_eq_derivative_matrix O _ hv1
    have h_ne_zero_41 : X.hilbert_growth_and_card_bound (fun l => (w' l : X.K)) ≠ 0 := fun h0 => blo_104 (by
      rw [h0, map_zero, eq_comm, Valuation.zero_iff] at hvol
      exact hvol)
    refine ⟨fun l => (w' l : X.K), h_ne_zero_41, ?_, fun _ l => hv1 l⟩
    rw [pow_zero, one_mul, ← O.valuation_le_one_iff, map_div₀, map_pow, hvol]
    exact (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 blo_104)))).2 hw
  · rw [short_vector_count_eq_zero X B hμ, ceilDiv_zero, Nat.sub_zero, map_mul, map_pow] at hw
    obtain ⟨u, hu, hle⟩ := nonzero_section_derivative_bound O (fun j => X.D j) hq hO.2.1 X.basis hπ (fun l => (w l).2) blo_104
    refine ⟨u, hu, ?_, fun hoff => ((not_imp.1 hμ).2 ⟨b, ⟨hq, hb, hi⟩, hoff⟩).elim⟩
    have h_ne_zero_271 : 0 < O.valuation (π : X.K) ^ m := zero_lt_iff.2 (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 uniformizer_ne_zero_1))
    have hvu : O.valuation (compact_chart_density_gluing (fun j => X.D j) u) ≠ 0 := (Valuation.ne_zero_iff _).2 hu
    rw [pow_zero, one_mul, ← O.valuation_le_one_iff, map_div₀, map_pow]
    refine (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ hvu))).2 ((mul_le_mul_iff_left₀ h_ne_zero_271).1 ?_)
    calc O.valuation g * O.valuation (π : X.K) ^ m ≤ O.valuation (exists_section_derivative_matrix (fun j => X.D j) fun l => (w l : X.K)) ^ m := hw
      _ ≤ (O.valuation (π : X.K) * O.valuation (compact_chart_density_gluing (fun j => X.D j) u)) ^ m := pow_le_pow_left' hle m
      _ = O.valuation (X.hilbert_growth_and_card_bound u) ^ m * O.valuation (π : X.K) ^ m := by rw [mul_pow, mul_comm]; rfl

theorem is_algebraic_of_intermediate_field_subset {k K : Type} [Field k] [Field K] [Algebra k K] {L₁ L₂ : IntermediateField k K}
    (hle : L₁ ≤ L₂) [Algebra.IsAlgebraic L₁ K] : Algebra.IsAlgebraic L₂ K := by
  let : Algebra L₁ L₂ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower L₁ L₂ K := .of_algebraMap_eq fun _ => rfl
  exact ⟨fun a => (Algebra.IsAlgebraic.isAlgebraic (R := L₁) a).extendScalars
    (IntermediateField.inclusion_injective hle)⟩

theorem coordinate_span_base_change (hL : residue_model_polynomial_condition X B) : ∃ l, Algebra.IsAlgebraic (adjoin_ratios_of_span (constant_field_coordinate_derivation X) (encard_ge_of_short_vector X B) l) X.K := by
  obtain ⟨m, f, hind, hf⟩ := hL
  have h_loc_2874 : ∀ i, valuation_level_condition (constant_field_coordinate_derivation X) (encard_ge_of_short_vector X B) m (f i) := fun i => coordinate_derivation_condition_3 X B (hf i)
  set z : Fin X.n → X.K := fun i => f i.succ / f 0
  have hz : IsTranscendenceBasis ℚ z :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite X.basis.cardinalMk_eq_trdeg.symm.le
  have integral_linear_independence := transcendence_basis_over_constants X hz
  have hle : adjoin (constant_field X) (Set.range z) ≤ adjoin_ratios_of_span (constant_field_coordinate_derivation X) (encard_ge_of_short_vector X B) m := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact subset_adjoin _ _ ⟨f i.succ, f 0, h_loc_2874 _, h_loc_2874 _, rfl⟩
  have : Algebra.IsAlgebraic (adjoin (constant_field X) (Set.range z)) X.K := integral_linear_independence.isAlgebraic_field
  exact ⟨m, is_algebraic_of_intermediate_field_subset hle⟩

theorem short_vector_bound_eq_one {j : Fin r} (hj : aeval X.x (B j) ≠ 0) (O : ValuationSubring X.K)
    (hO : ∀ t ∈ insert (aeval X.x (B j))⁻¹ (Set.range X.x), t ∈ O) : encard_ge_of_short_vector X B O = 1 := by
  refine short_vector_count_eq_one X B fun hq => ⟨0, ⟨hq, by rw [X.one]; exact one_ne_zero, fun i => ?_⟩, j, ?_⟩
  · rw [X.one, div_one]
    exact hO _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  · simp only [X.one, div_one]
    have hmem : aeval X.x (B j) ∈ O := by
      have hx : ∀ i, X.x i ∈ O := fun i => hO _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
      induction B j using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa using add_mem hp hq
      | mul_X p i hp => simpa using mul_mem hp (hx i)
    exact valuation_eq_one_of_unit_1 hj hmem (hO _ (Set.mem_insert _ _))

theorem coordinate_derivation_generators {m : ℕ} (h : adjoin (constant_field X) {a | ∃ g g', valuation_level_condition (constant_field_coordinate_derivation X) (encard_ge_of_short_vector X B) m g ∧
    valuation_level_condition (constant_field_coordinate_derivation X) (encard_ge_of_short_vector X B) m g' ∧ a = g / g'} = ⊤) :
    ∃ g g' : Fin X.n → X.K, (∀ i, valuation_level_condition (constant_field_coordinate_derivation X) (encard_ge_of_short_vector X B) m (g i)) ∧
      (∀ i, valuation_level_condition (constant_field_coordinate_derivation X) (encard_ge_of_short_vector X B) m (g' i)) ∧ AlgebraicIndependent ℚ fun i => g i / g' i := by
  set S := {a | ∃ g g', valuation_level_condition (constant_field_coordinate_derivation X) (encard_ge_of_short_vector X B) m g ∧ valuation_level_condition (constant_field_coordinate_derivation X) (encard_ge_of_short_vector X B) m g' ∧ a = g / g'}
  have halg : Algebra.IsAlgebraic (Algebra.adjoin (constant_field X) S) X.K := by
    refine ⟨fun y => ?_⟩
    have hy : y ∈ adjoin (constant_field X) S := h ▸ mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hy
    by_cases hs0 : s = 0
    · rw [hs0, div_zero]
      exact isAlgebraic_zero
    refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h0 => hs0 ?_, ?_⟩
    · have := congrArg (fun p => Polynomial.coeff p 1) h0
      simpa using congrArg Subtype.val this
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change s * (r / s) - r = 0
      field_simp
      ring
  obtain ⟨t, polynomial_criterion_of_level_bounds, ht⟩ := exists_isTranscendenceBasis_subset (R := constant_field X) S
  obtain ⟨e⟩ := Cardinal.eq.1 (ht.cardinalMk_eq (transcendence_basis_over_constants X X.basis))
  have hind : AlgebraicIndependent ℚ fun i => ((e.symm i : t) : X.K) :=
    (ht.1.comp _ e.symm.injective).restrictScalars (FaithfulSMul.algebraMap_injective ℚ (constant_field X))
  have hS : ∀ i, ((e.symm i : t) : X.K) ∈ S := fun i => polynomial_criterion_of_level_bounds (e.symm i).2
  choose g g' hg hg' hgg' using hS
  refine ⟨g, g', hg, hg', ?_⟩
  have : (fun i => g i / g' i) = fun i => ((e.symm i : t) : X.K) := funext fun i => (hgg' i).symm
  rw [this]
  exact hind


theorem intermediate_field_valuation_theorem : filtration_breakpoints_of_weighted_relations := by
  classical
  intro m₀ hm₀ hP M r X B e hn _ hB hL
  obtain ⟨j, hj⟩ := hB
  have hgen := hP X.n (constant_field X) X.K (X.x ∘ X.T) (constant_field_coordinate_derivation X) (fg_over_constant_field X) (mem_bot_of_algebraic_over_constants X)
    (transcendence_basis_over_constants X X.basis) (coordinate_derivation_matrix_eq_one X) (encard_ge_of_short_vector X B)
    (insert (aeval X.x (B j))⁻¹ (Finset.univ.image X.x))
    (fun O hO => short_vector_bound_eq_one X B hj O fun t ht => hO t (by simpa using ht)) (coordinate_span_base_change X B hL)
  obtain ⟨g, g', hg, hg', hind⟩ := coordinate_derivation_generators X B hgen
  have eva_108 : ∀ i, g i ≠ 0 ∧ g' i ≠ 0 := fun i => by
    have := hind.transcendental i
    constructor <;> intro h0 <;> exact this (by simp [h0, isAlgebraic_zero])
  have hr : ∀ i, X.Wei_100 B (m₀ X.n) 0 (g i) := fun i =>
    weighted_frame_of_derivation_condition X B hn (hm₀ _) (eva_108 i).1 (hg i)
  have hr' : ∀ i, X.Wei_100 B (m₀ X.n) 0 (g' i) := fun i =>
    weighted_frame_of_derivation_condition X B hn (hm₀ _) (eva_108 i).2 (hg' i)
  have key : ∀ a : Fin X.n → X.K, (∀ j, X.Wei_100 B (m₀ X.n) 0 (a j)) →
      X.Wei_100 B (X.n * m₀ X.n) 0 (∏ j, a j) := fun a ha => by
    simpa using Wei_100.witt_filtration_finset_prod (ha ⟨0, hn⟩) Finset.univ ha
  let f : Fin (X.n + 1) → X.K := Fin.cons (∏ j, g' j) fun i => ∏ j, if j = i then g j else g' j
  refine ⟨f, fun i => ?_, ?_⟩
  · cases i using Fin.cases with
    | zero => exact key _ hr'
    | succ i => exact key _ fun j => by split_ifs; exacts [hr j, hr' j]
  · have : (fun i : Fin X.n => f i.succ / f 0) = fun i => g i / g' i := by
      funext i
      simp only [f, Fin.cons_succ, Fin.cons_zero]
      rw [← Finset.prod_div_distrib, Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj, (eva_108 j).2]
      · simp
    rw [this]
    exact hind

end w_arith.ValuedPolynomialExtensions
