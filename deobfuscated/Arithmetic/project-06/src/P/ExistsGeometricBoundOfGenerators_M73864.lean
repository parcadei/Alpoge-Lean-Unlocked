module
public import P.ExistsUniformTraceBound_M35499
public import P.ExistsIntegralTupleNonvanishing_M69650
public import P.PrimePowerFiberScaling_M78551
public import P.LogAbsNormPos_M11957

@[expose] public section

open Corollaries_1 UpperHalfPlane Matrix Module NumberField IsDedekindDomain Polynomial
open scoped MatrixGroups Classical

namespace PrimeValuations.H

theorem exists_galois_number_field_containing {T : Set ℂ} (f : T.Finite) (h : ∀ z ∈ T, IsIntegral ℚ z) : ∃ (L : Type) (_ : Field L)
    (_ : NumberField L) (_ : IsGalois ℚ L) (ι : L →+* ℂ), ∀ z ∈ T, z ∈ ι.fieldRange := by
  lift T to Finset ℂ using f
  have := IntermediateField.adjoin_rootSet_isSplittingField (K := ℚ) (L := ℂ) (p := ∏ z ∈ T, minpoly ℚ z)
    (IsAlgClosed.splits _)
  have := IsSplittingField.finiteDimensional (IntermediateField.adjoin ℚ (rootSet (∏ z ∈ T, minpoly ℚ z) ℂ)) (∏ z ∈ T, minpoly ℚ z)
  have := Normal.of_isSplittingField (E := IntermediateField.adjoin ℚ (rootSet (∏ z ∈ T, minpoly ℚ z) ℂ)) (∏ z ∈ T, minpoly ℚ z)
  exact ⟨IntermediateField.adjoin ℚ (rootSet (∏ z ∈ T, minpoly ℚ z) ℂ), _, {}, {}, algebraMap _ ℂ, fun z hz =>
    ⟨⟨z, IntermediateField.subset_adjoin _ _ (mem_rootSet.2 ⟨Finset.prod_ne_zero_iff.2 fun y k => minpoly.ne_zero (h y k),
      by rw [map_prod]; exact Finset.prod_eq_zero hz (minpoly.aeval _ _)⟩)⟩, rfl⟩⟩

theorem coordinate_valuation_le_one (S : FilteredValuationUnit) {P : DifferentialGeneratingSystem} (h : IsIntegral ℚ P.c₄) {N : ℕ} (n : 1 < N) {a} (ha : a ≠ 0) : IsIntegral ℚ (P.x N a) := by
  have : P.x N a ∈ (integralClosure (Subring.closure ((integralClosure ℚ ℂ).toSubring : Set ℂ)) ℂ).toSubring := by
    rw [← iInf_valuationSubring_superset]
    exact Subring.mem_iInf.2 fun V => (S V.1 N P n (V.2 (show IsIntegral ℚ _ by
      simpa using isIntegral_algebraMap (A := ℂ) (x := (6 * N : ℚ)⁻¹))) (V.2 h) a ha).1
  rw [Subring.closure_eq] at this
  exact isIntegral_trans (A := integralClosure ℚ ℂ) _ this

theorem primitive_root_complex_parameter (N : ℕ) [NeZero N] : IsPrimitiveRoot (prime_complex_parameter N) N := by
  have := ZMod.stdAddChar_coe (N := N) 1
  rw [Int.cast_one, Int.cast_one, mul_one] at this
  rw [prime_complex_parameter, this]
  exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)

theorem exponent_eq_one_of_nonunit_difference {O : ValuationSubring ℂ} {N : ℕ} [NeZero N] (n : 1 < N) (o : (6 * N : ℂ)⁻¹ ∈ O) {k : ZMod N}
    (h : prime_complex_parameter N ^ k.val - prime_complex_parameter N ∈ O.nonunits) : k = 1 := by
  have r := primitive_root_complex_parameter N
  have z := r.ne_zero (NeZero.ne N)
  have := Fact.mk n
  have := root_of_unity_eq_one (z := prime_complex_parameter N ^ k.val / prime_complex_parameter N) (n := N) (O := O) (by
    convert mul_mem o (natCast_mem O 6) using 1
    field_simp; simp) (NeZero.ne N) (by rw [div_pow, pow_right_comm, r.pow_eq_one]; simp) (by
    convert value_group_bound_mul (a := (prime_complex_parameter N)⁻¹) ((O.valuation_le_one_iff _).1 ((pow_eq_one_iff_of_nonneg zero_le
      (NeZero.ne N)).1 (by rw [← map_pow, r.inv.pow_eq_one, map_one])).le) h using 1
    field_simp)
  exact ZMod.val_injective N ((r.pow_inj (ZMod.val_lt k) n (by rwa [pow_one, ← div_eq_one_iff_eq z])).trans
    (ZMod.val_one N).symm)

theorem exists_geometric_bound_of_generators {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (h2 : v 2 = 1) (h3 : v 3 = 1)
    {a b : L} (ha : v a ≤ 1) (e : a ^ 3 - 1728 = b ^ 2) : v b ≤ 1 ∧ ∃ c : Prop, ∀ a' b', a' ^ 3 - 1728 = b' ^ 2 →
      v (a' - a) < 1 → v (b' - b) < 1 → v (a' - a) ≤ v (if c then a' - a else b' - b) ∧
        v (b' - b) ≤ v (if c then a' - a else b' - b) := by
  have n : v 1728 = 1 := by rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num]; simp [h2, h3]
  have hb : v b ≤ 1 := (pow_le_one_iff two_ne_zero).1 (by
    rw [← map_pow, ← e]; exact v.map_sub_le (by rw [map_pow]; exact pow_le_one' ha _) n.le)
  refine ⟨hb, v b = 1, fun a' b' e' x y => ?_⟩
  have k := congrArg v (show (a' - a) * (3 * a ^ 2 + (a' - a) * (a' - a + 3 * a)) = (b' - b) * (2 * b + (b' - b)) by
    linear_combination e' - e)
  have s : v ((a' - a) * (a' - a + 3 * a)) < 1 := by
    rw [map_mul]; exact mul_lt_one_of_lt_of_le x (v.map_add_le x.le (by simp [h3, ha]))
  rw [map_mul, map_mul] at k
  split_ifs with c
  · rw [v.map_add_eq_of_lt_left (x := 2 * b) (by simpa [h2, c]), map_mul, h2, c, mul_one, mul_one] at k
    exact ⟨le_rfl, k ▸ mul_le_of_le_one_right' (v.map_add_le (by simpa [h3] using pow_le_one' ha 2) s.le)⟩
  · have : v a = 1 := ha.antisymm (not_lt.1 fun l => n.not_lt (by
      rw [show (1728 : L) = a ^ 3 - b ^ 2 by linear_combination -e]
      exact v.map_sub_lt (by simpa using pow_lt_one' l three_ne_zero) (by simpa using pow_lt_one' (hb.lt_of_ne c) two_ne_zero)))
    rw [v.map_add_eq_of_lt_left (x := 3 * a ^ 2) (by simpa [h3, this] using s), map_mul, map_pow, h3, this,
      one_pow, mul_one, mul_one] at k
    exact ⟨k ▸ mul_le_of_le_one_right' (v.map_add_le (by simp [h2, hb]) y.le), le_rfl⟩

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {x : L}

theorem transfer_of_surjective_reindexing (h : x ≠ 0) : w.valuation L x = WithZero.exp (-finite_place_order w x) := by
  rw [finite_place_order, neg_neg, WithZero.exp_log (by simpa)]
theorem valuation_exponent_nonneg : 0 ≤ finite_place_order w x ↔ w.valuation L x ≤ 1 := by
  by_cases h : x = 0
  · simp [h, finite_place_order]
  rw [transfer_of_surjective_reindexing h, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]
theorem valuation_factor_pos_of_finite (h : x ≠ 0) (k : w.valuation L x < 1) : 1 ≤ finite_place_order w x := by
  rwa [transfer_of_surjective_reindexing h, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero] at k
theorem valuation_nat_cast_eq_one_of_base_mem_1 (n : ℕ) : w.valuation L n ≤ 1 := by simpa using w.valuation_le_one (K := L) (n : 𝓞 L)

theorem paired_frame_bound_sum {α : Type} (s : Finset α) {b : α → HeightOneSpectrum (𝓞 L) → ℝ} (h : ∀ a ∈ s, (b a).support.Finite) :
    paired_frame_bound_of_det (fun w => ∑ a ∈ s, b a w) = ∑ a ∈ s, paired_frame_bound_of_det (b a) := by
  simp only [paired_frame_bound_of_det, Finset.sum_mul, ← Finset.sum_div]
  rw [finsum_sum_comm _ _ fun a k => (h a k).subset (Function.support_mul_subset_left _ _)]
theorem paired_frame_bound_smul (c : ℝ) (b : HeightOneSpectrum (𝓞 L) → ℝ) : paired_frame_bound_of_det (fun w => c * b w) = c * paired_frame_bound_of_det b := by
  simp only [paired_frame_bound_of_det, mul_assoc, ← mul_finsum, mul_div_assoc]
theorem finite_support_pair_bound {a b : HeightOneSpectrum (𝓞 L) → ℝ} (h : a.support.Finite) (k : b.support.Finite) :
    paired_frame_bound_of_det (fun w => a w + b w) = paired_frame_bound_of_det a + paired_frame_bound_of_det b := by
  simpa using paired_frame_bound_sum Finset.univ (b := ![a, b]) (by simp [h, k])

def LatticeSpanningWitness {p : ℕ} [Fact p.Prime] (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (σ ρ : ℂ ≃+* ℂ) (P Q : DifferentialGeneratingSystem) (φ B : residue_ring_mod_nat p)
    (X : matrix_degree_condition_1) : Prop :=
  (Q = P → preserves_edge_data σ P.τ φ) ∧ (preserves_edge_data (σ.trans ρ.symm) P.τ φ → (Q.c₄, Q.c₆) ≠ (P.c₄, P.c₆) → ∃ (g : SL(2, ℤ)) (R : DifferentialGeneratingSystem),
    R.τ = g • P.τ ∧ R.c₄ = P.c₄ ∧ R.c₆ = P.c₆ ∧ (∀ a, a ≠ 0 → congruent_at_prime ι w 1 (R.x p a) (Q.x p a)) ∧
      dist_le_of_rare_residue_error p g.1 ∈ SmallRangeSequence φ B X P.τ Q.τ)

theorem con_101 (S : FilteredValuationUnit) (C : FilteredMatrixExpansion) (I : elliptic_descent_condition) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {P Q : DifferentialGeneratingSystem} {φ B : residue_ring_mod_nat p} {X : matrix_degree_condition_1}
    (c : admissible_field_set p P.τ) (cm : WithoutComplexMultiplication_1 P.τ) (pr : PrescribedLocalFactors X P.τ Q.τ → satisfies_hypersurface_equations X) {ι : L →+* ℂ} {O : ValuationSubring ℂ}
    (o : ∀ x, (ι x ∈ O ↔ w.valuation L x ≤ 1) ∧ (ι x ∈ O.nonunits ↔ w.valuation L x < 1))
    (g : w.valuation L (6 * p) = 1) (co : P.c₄ ∈ O) {q : ℕ} [Fact q.Prime] (definable_formula_exists_arrays : 2 < q) (bracket_quadratic_form_le : w.valuation L q = 1)
    (hq : PrescribedLocalFactors X P.τ Q.τ → ¬(p : ℤ) ∣ X.det → X.det = 1 ∨ ¬IsSquare (X.det : ZMod q))
    (m : ∀ N ∈ ({p, p * q} : Set ℕ), ∀ [NeZero N], prime_complex_parameter N ∈ ι.fieldRange ∧ ∀ a, a ≠ 0 → P.x N a ∈ ι.fieldRange)
    {s : L ≃ₐ[ℚ] L} (i : preserves_valuation_subring w s) {σ ρ : ℂ ≃+* ℂ} (e : ∀ x, σ (ι x) = ι (s x)) (h : Bou_100 ρ P Q p B)
    (h4 : σ P.c₄ = Q.c₄) (abv_100 : σ P.c₆ = Q.c₆) :
    LatticeSpanningWitness ι w σ ρ P Q φ B X := by
  have p1 : 1 < p := by omega
  have n1 : 1 < p * q := one_lt_mul'' p1 (by omega)
  have def_101 : (6 * p : ℂ)⁻¹ ∈ O := by simpa [map_ofNat] using (o (6 * p)⁻¹).1.2 (by rw [map_inv₀, g, inv_one])
  have ist_100 : (6 * (p * q : ℕ) : ℂ)⁻¹ ∈ O := by
    simpa [map_ofNat, mul_assoc] using (o (6 * p * q)⁻¹).1.2 (by rw [map_inv₀, map_mul, g, bracket_quadratic_form_le, mul_one, inv_one])
  have k : ∀ z ∈ ι.fieldRange, z ∈ O → σ z - z ∈ O.nonunits ∧ σ (σ z) - z ∈ O.nonunits := by
    rintro _ ⟨y, rfl⟩ a
    have a1 := i y ((o y).1.1 a)
    have a2 := i (s y) (by simpa using Valuation.map_add_le _ a1.le ((o y).1.1 a))
    simp only [e, ← map_sub, (o _).2]
    exact ⟨a1, by simpa using Valuation.map_add_lt _ a2 a1⟩
  have r : ∀ N ∈ ({p, p * q} : Set ℕ), 1 < N → (6 * N : ℂ)⁻¹ ∈ O → preserves_hypersurface O σ P N ∧ preserves_hypersurface O (σ.trans σ) P N ∧
      ∃ M, Bou_100 σ P Q N M ∧ M.det = 1 := fun N a n o => by
    have : NeZero N := ⟨by omega⟩
    have t := fun v wed_100 => k _ ((m N a).2 v wed_100) (S O N P n o co v wed_100).1
    obtain ⟨M, b⟩ := ((C σ P).2 Q cm h4 abv_100).2 N n
    exact ⟨fun v wed_100 => (t v wed_100).1, fun v wed_100 => (t v wed_100).2, M,
      ⟨b.1, exponent_eq_one_of_nonunit_difference n o (b.2 ▸ (k _ (m N a).1 ((O.valuation_le_one_iff _).1 ((pow_eq_one_iff_of_nonneg zero_le
        (NeZero.ne N)).1 (by rw [← map_pow, (primitive_root_complex_parameter N).pow_eq_one, map_one])).le)).1)⟩⟩
  obtain ⟨ist_101, ite_101, M, a1, a2⟩ := r p (by simp) p1 def_101
  obtain ⟨-, ite_102, M', evr_100, blm_100⟩ := r _ (by simp) n1 ist_100
  refine ⟨?_, fun fx ne => ?_⟩
  · rintro rfl
    exact ⟨Q, Q, M, 1, rfl, rfl, a1, by rcases (sta_101 S p1 def_101 co rfl a1 ist_101).2.1 rfl with t | t <;> simp [t]⟩
  obtain ⟨g, rfl⟩ := IterateUpperBound.exists_integral_special_linear_lift (by omega) a2
  obtain ⟨R, r1, r2⟩ := exists_nonzero_smul_of_common_image g P
  have two : ∀ n : ℕ, 2 < n → (2 : ZMod n) ≠ 0 := fun n t z => absurd (Nat.le_of_dvd two_pos
    ((ZMod.natCast_eq_zero_iff 2 n).1 (by exact_mod_cast z))) (by omega)
  refine ⟨g, R, r1, (r2 p p1).1.symm, (r2 p p1).2.1.symm, fun a ha => ?_, a2 ▸ one_ne_zero,
    normalized_weights_of_correspondence S cm fx (bounded_correspondence_trans a1 (inverse_bounded_correspondence h)), fun hX d => gaussian_twist_jet S C I Fact.out c cm (pr hX) hX d (two q definable_formula_exists_arrays)
      (two p (by omega)) (hq hX d) ist_100 def_101 co a1 evr_100 blm_100 ist_101 ite_101 ite_102 ne⟩
  have u := matrix_mul_vec_ne_zero (isUnit_nonsing_inv_det _ a1.2.2.1) ha
  have t1 := a1.2.2.2 _ u
  have t2 := (r2 p p1).2.2.2 _ u
  rw [mulVec_mulVec, mul_nonsing_inv _ a1.2.2.1, one_mulVec] at t1 t2
  obtain ⟨y, hy⟩ := (m p (by simp)).2 _ u
  refine ⟨y - s y, by rw [map_sub, ← e, hy, t1, ← t2]; rfl, ?_⟩
  have := i y ((o y).1.1 (hy ▸ (S O p P p1 def_101 co _ u).1))
  rw [Valuation.map_sub_swap]
  by_cases z : s y - y = 0
  · simp [z]
  · rw [transfer_of_surjective_reindexing z, WithZero.exp_le_exp, neg_le_neg_iff]; exact valuation_factor_pos_of_finite z this

end PrimeValuations.H
