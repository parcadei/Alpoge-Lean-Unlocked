import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_extension_holds_3

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def norm_kronecker_eq_mul (h : TrivialPolynomialReduction L t) (s : Finset Ω) : IterateUpperBound L t :=
  ⟨IntermediateField.adjoin L⟮t⟯ (s : Set Ω), by
    have := h.alg
    exact IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩

theorem mem_finset_extension (h : TrivialPolynomialReduction L t) {s : Finset Ω} {x : Ω} (hx : x ∈ s) : x ∈ (norm_kronecker_eq_mul h s).1 :=
  IntermediateField.subset_adjoin _ _ hx

theorem generated_le_of_subset (h : TrivialPolynomialReduction L t) {s : Finset Ω} {N : IterateUpperBound L t} (hs : ∀ x ∈ s, x ∈ N.1) :
    (norm_kronecker_eq_mul h s).1 ≤ N.1 :=
  IntermediateField.adjoin_le_iff.mpr fun x hx => hs x hx

theorem mem_place_ring_iff (k : NormalLevelSubgroup) (h : TrivialPolynomialReduction L t) (N : IterateUpperBound L t) (π : AbsoluteValueExtensionPoint L t → Place_1 L N.1)
    (h_loc_11950 : ∀ b (a : N.1), eta_100 (b.1 a) = (π b).valuation_pow_degree_le_of_total_degree_le a * b.exists_adjoin_coeffs_of_valuation_cover N) [IsCurveFunctionField L N.1] (b : AbsoluteValueExtensionPoint L t)
    (x : N.1) : x ∈ (π b).R ↔ b.1 x ≤ 1 := by
  rw [k.has_100.field_algebra_condition_4 L N.1 (π b) x]
  unfold Place_1.finrank_le_sum_local_contributions
  by_cases hx : x = 0
  · subst hx
    simp
  have hx' : (x : Ω) ≠ 0 := fun h0 => hx (Subtype.ext h0)
  have hb : 0 < b.1 (x : Ω) := by
    rw [pos_iff_ne_zero]
    exact (Valuation.ne_zero_iff _).mpr hx'
  have hu := ((k.valuation_matrix_of_block_normal_form h).eventually_norm_sub_fderiv_le_second_variable N b).1
  have hl := h_loc_11950 b x
  unfold eta_100 at hl
  simp only [hx, false_or]
  have hb' : (0 : ℝ) < (b.1 (x : Ω) : ℝ) := by exact_mod_cast hb
  constructor
  · intro ho
    have h1 : (0 : ℝ) ≤ ((π b).valuation_pow_degree_le_of_total_degree_le x : ℝ) * b.exists_adjoin_coeffs_of_valuation_cover N :=
      mul_nonneg (by exact_mod_cast ho) hu.le
    have h2 : Real.log (b.1 (x : Ω) : ℝ) ≤ 0 := by linarith
    have h3 : (b.1 (x : Ω) : ℝ) ≤ 1 := (Real.log_nonpos_iff hb'.le).mp h2
    exact_mod_cast h3
  · intro hle
    have h3 : (b.1 (x : Ω) : ℝ) ≤ 1 := by exact_mod_cast hle
    have h2 : Real.log (b.1 (x : Ω) : ℝ) ≤ 0 := (Real.log_nonpos_iff hb'.le).mpr h3
    have h1 : (0 : ℝ) ≤ ((π b).valuation_pow_degree_le_of_total_degree_le x : ℝ) * b.exists_adjoin_coeffs_of_valuation_cover N := by linarith
    have h4 : (0 : ℝ) ≤ ((π b).valuation_pow_degree_le_of_total_degree_le x : ℝ) := nonneg_of_mul_nonneg_left h1 hu
    exact_mod_cast h4

theorem place_ext_of_ring_eq {k F : Type} [Field k] [Field F] [Algebra k F] (P Q : Place_1 k F)
    (hPQ : P.R = Q.R) : P = Q := by
  cases P
  cases Q
  cases hPQ
  rfl

theorem same_power_classes_of_unit_ball (k : NormalLevelSubgroup) (h : TrivialPolynomialReduction L t) (N : IterateUpperBound L t) (b b' : AbsoluteValueExtensionPoint L t)
    (h_ne_zero_1195 : ∀ x ∈ N.1, b.1 x ≤ 1 ↔ b'.1 x ≤ 1) : AbsoluteValueExtensionPoint.SamePowerClasses N b b' := by
  obtain ⟨hc, π, -, hiff, h_loc_11950, -⟩ := (k.valuation_matrix_of_block_normal_form h).exists_finsupp_finite_place_exponents N
  have := hc
  rw [← hiff]
  apply place_ext_of_ring_eq
  ext x
  rw [mem_place_ring_iff k h N π h_loc_11950, mem_place_ring_iff k h N π h_loc_11950]
  exact h_ne_zero_1195 x x.2

theorem exists_weighted_extension (k : NormalLevelSubgroup) (h : TrivialPolynomialReduction L t) {K : Type} [Field K] [Algebra Ω K]
    (V : ValuationSubring K) (hV : Over L Ω V) (N : IterateUpperBound L t) (a : Ω) (ha : a ∈ N.1)
    (h_subset_92 : algebraMap Ω K a ∉ V) : ∃ b : AbsoluteValueExtensionPoint L t, ∀ x ∈ N.1, b.1 x ≤ 1 ↔ algebraMap Ω K x ∈ V := by
  obtain ⟨hc, π, hsurj, -, h_loc_11950, -⟩ := (k.valuation_matrix_of_block_normal_form h).exists_finsupp_finite_place_exponents N
  have := hc
  let R : ValuationSubring N.1 := V.comap ((algebraMap Ω K).comp (algebraMap N.1 Ω))
  have hR : ∀ x : N.1, x ∈ R ↔ algebraMap Ω K x ∈ V := fun x => Iff.rfl
  let P : Place_1 L N.1 :=
    { R := R
      coefficient_map_eq := fun c => by
        rw [hR]
        exact hV c
      ne_top := fun htop => h_subset_92 (by
        have : (⟨a, ha⟩ : N.1) ∈ R := by rw [htop]; exact ValuationSubring.mem_top _
        exact (hR _).mp this) }
  obtain ⟨b, hb⟩ := hsurj P
  refine ⟨b, fun x hx => ?_⟩
  have := mem_place_ring_iff k h N π h_loc_11950 b ⟨x, hx⟩
  rw [hb] at this
  exact this.symm.trans (hR ⟨x, hx⟩)

end valuation_extension_holds_3

namespace valuation_extension_holds_3

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem exists_weighted_absolute_value (k : NormalLevelSubgroup) (h : TrivialPolynomialReduction L t) {K : Type} [Field K] [Algebra Ω K]
    (V : ValuationSubring K) (hV : Over L Ω V) (a : Ω) (h_subset_92 : algebraMap Ω K a ∉ V) :
    ∃ b : AbsoluteValueExtensionPoint L t, ∀ x, b.1 x ≤ 1 ↔ algebraMap Ω K x ∈ V := by
  have hD : ∀ s : Finset Ω, ∃ b : AbsoluteValueExtensionPoint L t,
      ∀ x ∈ (norm_kronecker_eq_mul h (insert a s)).1, b.1 x ≤ 1 ↔ algebraMap Ω K x ∈ V := fun s =>
    exists_weighted_extension k h V hV _ a (mem_finset_extension h (Finset.mem_insert_self a s)) h_subset_92
  choose B hB using hD
  let f : Ω → ℝ≥0 := fun x => (B {x}).1 x
  have hf : ∀ s x, x ∈ (norm_kronecker_eq_mul h (insert a s)).1 → f x = (B s).1 x := by
    intro s x hx
    have hle : (norm_kronecker_eq_mul h (insert a {x})).1 ≤ (norm_kronecker_eq_mul h (insert a s)).1 := by
      apply generated_le_of_subset
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact mem_finset_extension h (Finset.mem_insert_self _ _)
      · rw [Finset.mem_singleton.mp hy]
        exact hx
    have hs := same_power_classes_of_unit_ball k h (norm_kronecker_eq_mul h (insert a {x})) (B {x}) (B s) fun y hy =>
      (hB {x} y hy).trans (hB s y (hle hy)).symm
    exact hs x (mem_finset_extension h (by simp))
  have combine_arithmetic_bounds : ∀ s x, x ∈ s → x ∈ (norm_kronecker_eq_mul h (insert a s)).1 := fun s x hx =>
    mem_finset_extension h (Finset.mem_insert_of_mem hx)
  let v : Valuation Ω ℝ≥0 :=
    { toFun := f
      map_zero' := by
        show (B {0}).1 0 = 0
        exact map_zero _
      map_one' := by
        show (B {1}).1 1 = 1
        exact map_one _
      map_mul' := fun x y => by
        have hx := combine_arithmetic_bounds {x, y} x (by simp)
        have hy := combine_arithmetic_bounds {x, y} y (by simp)
        show f (x * y) = f x * f y
        rw [hf {x, y} x hx, hf {x, y} y hy, hf {x, y} (x * y) (mul_mem hx hy), map_mul]
      map_add_le_max' := fun x y => by
        have hx := combine_arithmetic_bounds {x, y} x (by simp)
        have hy := combine_arithmetic_bounds {x, y} y (by simp)
        show f (x + y) ≤ max (f x) (f y)
        rw [hf {x, y} x hx, hf {x, y} y hy, hf {x, y} (x + y) (add_mem hx hy)]
        exact Valuation.map_add _ _ _ }
  have wed_100 : ∀ x, v x = f x := fun _ => rfl
  have hcst : ∀ (N : IterateUpperBound L t) (c : L), algebraMap L Ω c ∈ N.1 := fun N c =>
    N.1.algebraMap_mem ⟨algebraMap L Ω c, L⟮t⟯.algebraMap_mem c⟩
  have ht : ∀ N : IterateUpperBound L t, t ∈ N.1 := fun N =>
    N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have commuting_matrix_polynomial_relation : (∀ c : L, c ≠ 0 → v (algebraMap L Ω c) = 1) ∧
      (eta_100 (v t) = -1 ∨ ∃ c : L, eta_100 (v (t - algebraMap L Ω c)) = 1) := by
    refine ⟨fun c hc => ?_, ?_⟩
    · rw [wed_100, hf ∅ _ (hcst _ c)]
      exact (B ∅).2.1 c hc
    · have h2 := (B ∅).2.2
      rw [wed_100, hf ∅ t (ht _)]
      simp only [wed_100]
      rcases h2 with h2 | ⟨c, hc⟩
      · exact Or.inl h2
      · refine Or.inr ⟨c, ?_⟩
        rw [hf ∅ _ (sub_mem (ht _) (hcst _ c))]
        exact hc
  refine ⟨⟨v, commuting_matrix_polynomial_relation⟩, fun x => ?_⟩
  show f x ≤ 1 ↔ _
  exact hB {x} x (combine_arithmetic_bounds {x} x (by simp))

end valuation_extension_holds_3

theorem valuation_extension_holds_3 : valuation_descent_condition_15 := by
  intro k L Ω _ _ _ t h K _ _ V
  refine ⟨⟨fun hV => ?_, fun ⟨b, hb⟩ c => ?_⟩, fun b hb => ?_⟩
  · by_cases szp_100 : ∀ a : Ω, algebraMap Ω K a ∈ V
    · obtain ⟨b⟩ := k.exists_weighted_extension h
      exact ⟨b, fun a _ => szp_100 a⟩
    · push Not at szp_100
      obtain ⟨a, h_subset_92⟩ := szp_100
      obtain ⟨b, hb⟩ := valuation_extension_holds_3.exists_weighted_absolute_value k h V hV a h_subset_92
      exact ⟨b, fun x hx => (hb x).mp hx⟩
  · show algebraMap Ω K (algebraMap L Ω c) ∈ V
    apply hb
    by_cases hc : c = 0
    · simp [hc]
    · exact (b.2.1 c hc).le
  · by_cases szp_100 : ∀ a : Ω, algebraMap Ω K a ∈ V
    · exact Or.inl szp_100
    refine Or.inr fun c => ⟨fun hc => ?_, hb c⟩
    by_contra hbc
    push Not at hbc
    apply szp_100
    intro d
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hbc
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (b.1 d) hbc
    have hpos : 0 < b.1 c ^ n := pow_pos (lt_trans zero_lt_one hbc) n
    have hq : b.1 (d / c ^ n) ≤ 1 := by
      rw [map_div₀, map_pow]
      exact (div_le_one₀ hpos).mpr hn.le
    have hd : d = c ^ n * (d / c ^ n) := by
      field_simp
    rw [hd, map_mul, map_pow]
    exact V.mul_mem _ _ (V.pow_mem hc n) (hb _ hq)

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound
