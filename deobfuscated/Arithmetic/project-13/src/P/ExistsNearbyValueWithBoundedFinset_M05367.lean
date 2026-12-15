import P.LogResidueNormNonneg_M89280
import P.FieldRangeLeOfRatiosGenerate_M19092
import P.ResidueMeasureTheorem_M77512

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 NumberField

section Count
variable {F : Type} [Field F] [NumberField F]

private def exists_nearby_value_with_bounded_finset (B : Finset (Pair F)) (P : Nat.Primes) : Finset (𝓞 F →+* witt_vector_ring P) :=
  B.preimage (fun τ : 𝓞 F →+* witt_vector_ring P => (⟨P, τ⟩ : Pair F)) fun _ _ _ _ h => by simpa using h

omit [NumberField F] in
private theorem mem_glued_image_iff {B : Finset (Pair F)} {P : Nat.Primes} {τ : 𝓞 F →+* witt_vector_ring P} :
    τ ∈ exists_nearby_value_with_bounded_finset B P ↔ (⟨P, τ⟩ : Pair F) ∈ B :=
  Finset.mem_preimage

omit [NumberField F] in
private theorem root_fiber_cardinality (B : Finset (Pair F)) (P : Nat.Primes) :
    (exists_nearby_value_with_bounded_finset B P).card = (B.filter fun x => x.1 = P).card := by
  classical
  refine (Finset.card_preimage _ _ _).trans
    (congrArg Finset.card (Finset.filter_congr fun x _ => ?_))
  constructor
  · rintro ⟨τ, rfl⟩
    rfl
  · obtain ⟨Q, τ⟩ := x
    rintro (rfl : Q = P)
    exact ⟨τ, rfl⟩

omit [NumberField F] in
private theorem half_card_le_weighted_log_sum (B : Finset (Pair F)) (w : Nat.Primes → ℝ)
    (hw : ∀ P, ((exists_nearby_value_with_bounded_finset B P).card : ℝ) ≤ w P) :
    (B.card : ℝ) * (1 / 2) ≤ ∑ P ∈ B.image Sigma.fst, w P * Real.log (P : ℕ) := by
  classical
  rw [Finset.card_eq_sum_card_image Sigma.fst B, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun P _ => ?_
  rw [← root_fiber_cardinality]
  have exh_100 := Ari_102.number_field_zeta_condition.prime_interval_estimate.half_le_log_prime P.2
  calc ((exists_nearby_value_with_bounded_finset B P).card : ℝ) * (1 / 2) ≤ (exists_nearby_value_with_bounded_finset B P).card * Real.log (P : ℕ) :=
        mul_le_mul_of_nonneg_left exh_100 (Nat.cast_nonneg _)
    _ ≤ w P * Real.log (P : ℕ) := mul_le_mul_of_nonneg_right (hw P) (by linarith)

private theorem prime_factor_sum_eq_log_nat_abs {m : ℤ} (hm : m ≠ 0) : w_arith.derivation_finset_prod m = Real.log (m.natAbs : ℝ) := by
  rw [w_arith.derivation_finset_prod, Nat.cast_natAbs, Int.cast_abs, max_eq_right]
  exact_mod_cast Int.one_le_abs hm

private theorem arithmetic_derivation_pow {m : ℤ} (hm : m ≠ 0) (G : ℕ) : w_arith.derivation_finset_prod (m ^ G) = G * w_arith.derivation_finset_prod m := by
  rw [prime_factor_sum_eq_log_nat_abs (pow_ne_zero G hm), prime_factor_sum_eq_log_nat_abs hm, Int.natAbs_pow, Nat.cast_pow,
    Real.log_pow]

private theorem padic_val_int_pow_2 (P : Nat.Primes) (m : ℤ) (G : ℕ) :
    padicValInt P (m ^ G) = G * padicValInt P m := by
  have := Fact.mk P.2
  simp only [padicValInt, Int.natAbs_pow, padicValNat.pow]

private def prime_nat_embedding : Nat.Primes ↪ ℕ := ⟨fun P => (P : ℕ), Subtype.coe_injective⟩

private theorem sum_padic_log_le {m : ℤ} (hm : m ≠ 0) (s : Finset Nat.Primes) :
    ∑ P ∈ s, (padicValInt P m : ℝ) * Real.log (P : ℕ) ≤ w_arith.derivation_finset_prod m := by
  classical
  set h : ℕ → ℝ := fun p => (m.natAbs.factorization p : ℝ) * Real.log p with h_def
  have hnn : ∀ p, 0 ≤ h p := fun p => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  rw [prime_factor_sum_eq_log_nat_abs hm]
  calc ∑ P ∈ s, (padicValInt P m : ℝ) * Real.log (P : ℕ)
        = ∑ p ∈ s.map prime_nat_embedding, h p := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun P _ => ?_
        change _ = (m.natAbs.factorization (P : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ)
        rw [Nat.factorization_def _ P.2]
        rfl
    _ = ∑ p ∈ (s.map prime_nat_embedding).filter (· ∈ m.natAbs.primeFactors), h p := by
        refine (Finset.sum_filter_of_ne fun p _ hp => ?_).symm
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        intro h0
        exact hp (by simp [h_def, h0])
    _ ≤ ∑ p ∈ m.natAbs.primeFactors, h p :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.1 hp).2)
          fun p _ _ => hnn p
    _ = Real.log (m.natAbs : ℝ) := by
        rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

private theorem norm_valuation_weight_bound (a : 𝓞 F) (ha : a ≠ 0) :
    prime_weight_threshold_condition (fun P => (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) (log_residue_norm a) := by
  refine ⟨fun P => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun s => ?_⟩
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  calc ∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F * Real.log (P : ℕ)
        = (∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) * Real.log (P : ℕ)) /
            Module.finrank ℚ F := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
    _ ≤ w_arith.derivation_finset_prod (Algebra.norm ℤ a) / Module.finrank ℚ F :=
        div_le_div_of_nonneg_right (sum_padic_log_le hN s) (Nat.cast_nonneg _)
    _ = log_residue_norm a := rfl

end Count

section Window
variable {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n)

private theorem valuation_family_differentiation (A : MaskedCoefficientBounds) : 0 < A.dim := zero_lt_one.trans_le A.one_le_dim

private theorem zero_locus_card_bound (B : Finset A.IntegralFieldRealization) (w : Nat.Primes → ℝ) {X : ℝ} (hX : prime_weight_threshold_condition w X)
    (hw : ∀ P, ((exists_nearby_value_with_bounded_finset B P).card : ℝ) ≤ A.dim * w P) : (B.card : ℝ) ≤ 2 * X * A.dim := by
  have h := half_card_le_weighted_log_sum B (fun P => A.dim * w P) hw
  have hs := hX.2 (B.image Sigma.fst)
  have e : ∑ P ∈ B.image Sigma.fst, A.dim * w P * Real.log (P : ℕ) =
      A.dim * ∑ P ∈ B.image Sigma.fst, w P * Real.log (P : ℕ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  nlinarith [mul_le_mul_of_nonneg_left hs (valuation_family_differentiation A).le]

private theorem holds_outside_small_exception_mono {m m' : ℝ} {q q' : A.IntegralFieldRealization → Prop} (h : S.hol_101 m q) (hm : m ≤ m')
    (hq : ∀ P ∈ S.W, q P → q' P) : S.hol_101 m' q' := by
  obtain ⟨B, hB, h_loc_18040⟩ := h
  exact ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (valuation_family_differentiation A).le),
    fun P hP h_loc_24806 => hq P hP (h_loc_18040 P hP h_loc_24806)⟩

private theorem small_exception_of_prime_weight {f : A.IntegralFieldRealization → ℝ} {g : Nat.Primes → ℝ} {X ε : ℝ} (hf : A.rooted_direction_relation f g)
    (hg : prime_weight_threshold_condition g X) (hε : 0 < ε) : S.hol_101 (2 * X / ε) fun P => f P ≤ ε := by
  classical
  refine ⟨S.W.filter fun P => ε < f P, ?_,
    fun P hP h_loc_24806 => not_lt.1 fun h => h_loc_24806 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
  have hX : prime_weight_threshold_condition (fun P => g P / ε) (X / ε) := by
    refine ⟨fun P => div_nonneg (hg.1 P) hε.le, fun s => ?_⟩
    calc ∑ P ∈ s, g P / ε * Real.log (P : ℕ) = (∑ P ∈ s, g P * Real.log (P : ℕ)) / ε := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
      _ ≤ X / ε := div_le_div_of_nonneg_right (hg.2 s) hε.le
  have hw : ∀ P, ((exists_nearby_value_with_bounded_finset (S.W.filter fun P => ε < f P) P).card : ℝ) ≤ A.dim * (g P / ε) := by
    intro P
    rw [mul_div_assoc', le_div_iff₀ hε]
    calc _ = (exists_nearby_value_with_bounded_finset (S.W.filter fun P => ε < f P) P).card • ε := (nsmul_eq_mul _ _).symm
      _ ≤ ∑ τ ∈ exists_nearby_value_with_bounded_finset (S.W.filter fun P => ε < f P) P, f ⟨P, τ⟩ :=
          Finset.card_nsmul_le_sum _ _ _ fun τ hτ => (Finset.mem_filter.1 (mem_glued_image_iff.1 hτ)).2.le
      _ ≤ A.dim * g P := hf.2 P _
  exact (zero_locus_card_bound _ _ hX hw).trans_eq (by ring)

private theorem small_exception_of_restricted_weight (pc : prime_splitting_condition_1) {g : Nat.Primes → ℝ} {X ε : ℝ} (hg : prime_weight_threshold_condition g X)
    (hε : 0 < ε) :
    S.hol_101 (2 * X / ε) fun P => g P.1 ≤ ε := by
  refine small_exception_of_prime_weight S (f := fun P => g P.1) ⟨fun P => hg.1 P.1, fun P s => ?_⟩ hg hε
  change ∑ h_arg_5252 ∈ s, g P ≤ A.dim * g P
  rw [Finset.sum_const, nsmul_eq_mul]
  have hs : (s.card : ℝ) ≤ A.dim := by
    unfold MaskedCoefficientBounds.dim
    exact_mod_cast (pc A.F).1 P s
  exact mul_le_mul_of_nonneg_right hs (hg.1 P)

end Window

theorem prime_condition_of_splitting : prime_condition_of_splitting_1 := by
  intro pc A n S
  classical
  refine
    { mono := fun h hm hq => holds_outside_small_exception_mono S h hm hq
      and := fun {m m' q q'} h h' => ?_
      all := fun {ι} s m r h => ?_
      exists_of_small_exception := fun {m q} h hm => ?_
      of_forall := fun {q} h => ⟨∅, by simp, fun P hP _ => h P hP⟩
      small_outside_exception := fun hf hg hε => small_exception_of_prime_weight S hf hg hε
      of_prime := fun hg hε => small_exception_of_restricted_weight S pc hg hε
      unit := fun u X hu hX => ?_
      ne := fun q => ?_
      depth := fun M X hM hX => ?_ }
  · obtain ⟨B, hB, hq⟩ := h
    obtain ⟨B', hB', hq'⟩ := h'
    refine ⟨B ∪ B', ?_, fun P hP h_loc_24806 => ?_⟩
    · have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by
        exact_mod_cast Finset.card_union_le B B'
      linarith
    · rw [Finset.mem_union, not_or] at h_loc_24806
      exact ⟨hq P hP h_loc_24806.1, hq' P hP h_loc_24806.2⟩
  · have h' : ∀ i ∈ s, ∃ B : Finset A.IntegralFieldRealization, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → r i P := h
    choose! B hB hr using h'
    refine ⟨s.biUnion B, ?_, fun P hP h_loc_24806 i hi =>
      hr i hi P hP fun hPi => h_loc_24806 (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
    calc ((s.biUnion B).card : ℝ) ≤ ((∑ i ∈ s, (B i).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ i ∈ s, ((B i).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _i ∈ s, m * A.dim := Finset.sum_le_sum hB
      _ = s.card * m * A.dim := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · obtain ⟨B, hB, hq⟩ := h
    have hm' : m * A.dim < S.W.card := by
      have h1 := hm
      unfold SubobjectIntervalQuotient.card at h1
      rwa [lt_div_iff₀ (valuation_family_differentiation A)] at h1
    have hlt : B.card < S.W.card := by exact_mod_cast hB.trans_lt hm'
    obtain ⟨P, h_loc_19122, h_loc_24806⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨P, h_loc_19122, hq P h_loc_19122 h_loc_24806⟩
  · refine ⟨S.W.filter fun P => ¬ IsUnit (P.2 u), ?_,
      fun P hP h_loc_24806 => not_not.1 fun h => h_loc_24806 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
    have hw : ∀ P, ((exists_nearby_value_with_bounded_finset (S.W.filter fun P => ¬ IsUnit (P.2 u)) P).card : ℝ) ≤
        A.dim * ((padicValInt P (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F) := by
      intro P
      have hc : ((exists_nearby_value_with_bounded_finset (S.W.filter fun P => ¬ IsUnit (P.2 u)) P).card : ℝ) ≤
          (padicValInt P (Algebra.norm ℤ u) : ℝ) := by
        exact_mod_cast (pc A.F).2.2 P u _ hu fun τ hτ => (Finset.mem_filter.1 (mem_glued_image_iff.1 hτ)).2
      refine hc.trans_eq ?_
      have hd : (Module.finrank ℚ A.F : ℝ) ≠ 0 := (valuation_family_differentiation A).ne'
      unfold MaskedCoefficientBounds.dim
      field_simp
    have hL := norm_valuation_weight_bound u hu
    exact zero_locus_card_bound _ _ ⟨hL.1, fun s => (hL.2 s).trans hX⟩ hw
  · have hc : ((S.W.filter fun P => P.1 = q).card : ℝ) ≤ A.dim := by
      have e := root_fiber_cardinality (S.W.filter fun P => P.1 = q) q
      rw [Finset.filter_true_of_mem fun x hx => (Finset.mem_filter.1 hx).2] at e
      rw [← e]
      unfold MaskedCoefficientBounds.dim
      exact_mod_cast (pc A.F).1 q _
    exact ⟨S.W.filter fun P => P.1 = q, by rwa [one_mul],
      fun P hP h_loc_24806 h => h_loc_24806 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
  · have hL := norm_valuation_weight_bound M hM
    have hNM : Algebra.norm ℤ M ≠ 0 := Algebra.norm_ne_zero_iff.2 hM
    refine holds_outside_small_exception_mono S (small_exception_of_restricted_weight S pc hL one_pos) (by rw [div_one]; linarith)
      fun P hP hg u G hu => ?_
    have := Fact.mk P.1.2
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hM (zero_dvd_iff.1 hu)
    have h_le_634 : Algebra.norm ℤ u ≠ 0 := Algebra.norm_ne_zero_iff.2 hu0
    have ten_101 : log_residue_norm (u ^ G) = G * log_residue_norm u := by
      simp only [log_residue_norm, map_pow, arithmetic_derivation_pow h_le_634]
      ring
    refine ⟨ten_101, ?_⟩
    have wed_100 : padicValInt P.1 (Algebra.norm ℤ u) ≤ padicValInt P.1 (Algebra.norm ℤ M) :=
      ((padicValInt_dvd_iff _ _).1
        ((padicValInt_dvd _).trans (map_dvd (Algebra.norm ℤ) hu))).resolve_left hNM
    have hd : (0 : ℝ) < Module.finrank ℚ A.F := valuation_family_differentiation A
    have hle : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F ≤ 1 :=
      (div_le_div_of_nonneg_right (by exact_mod_cast wed_100) hd.le).trans hg
    have exh_100 : Real.log (P.1 : ℕ) ≤ S.residue_polynomial_1 := (S.hP P hP).2
    have hle_124 : 0 ≤ Real.log (P.1 : ℕ) := Real.log_natCast_nonneg _
    have key : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
        Real.log (P.1 : ℕ) ≤ S.residue_polynomial_1 :=
      (mul_le_of_le_one_left hle_124 hle).trans exh_100
    rw [prime_integral_weight, ten_101, map_pow, padic_val_int_pow_2]
    push_cast
    have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg G
    have e : (G : ℝ) * (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
        Real.log (P.1 : ℕ) = G * ((padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
          Real.log (P.1 : ℕ)) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left key hG]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

private theorem exists_right_inverse_matrix {α β : Type} [Fintype α] [DecidableEq β]
    {φ : (α → ℤ) → β → ℤ} (h : matrix_row_condition φ) :
    ∃ (L : Matrix β α ℤ) (R : Matrix α β ℤ), L * R = 1 ∧ ∀ v, φ v = L.mulVec v := by
  classical
  let f : (α → ℤ) →+ (β → ℤ) := AddMonoidHom.mk' φ h.1
  have hf : ∀ v, φ v = (Matrix.of fun b a => φ (Pi.single a 1) b).mulVec v := by
    intro v
    have wed_100 : v = ∑ a, v a • Pi.single a (1 : ℤ) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    have hs : φ v = ∑ a, v a • φ (Pi.single a 1) := by
      conv_lhs => rw [wed_100]
      change f _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_zsmul f (v a) (Pi.single a 1)
    rw [hs]
    ext b
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  choose u hu using fun b : β => h.2 (Pi.single b 1)
  refine ⟨Matrix.of fun b a => φ (Pi.single a 1) b, Matrix.of fun a b => u b a, ?_, hf⟩
  ext b b'
  have hb := congrFun ((hf (u b')).symm.trans (hu b')) b
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hb
  simp only [Matrix.mul_apply, Matrix.of_apply, hb, Matrix.one_apply, Pi.single_apply]

private theorem weight_eq_sum_mul_matrix {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → R} {w' : σ → 𝒜' → R}
    (h : weight_map_compatible φ w w') {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) (α : σ) (l' : 𝒜') :
    w' α l' = ∑ l, w α l * (L l l' : R) := by
  classical
  have hα := h.2 α (Pi.single l' 1)
  simp only [gram_form_eq_quadratic_of_sum, hL] at hα
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hα

private theorem lifted_basis_of_mul_left {p : ℕ} [Fact p.Prime] {σ 𝒜 𝒜' : Type} [Fintype 𝒜]
    (M : Matrix σ 𝒜 (witt_vector_ring p)) (N : Matrix 𝒜 𝒜' (witt_vector_ring p)) (h : IntegralDifferentialBasis (M * N)) : IntegralDifferentialBasis M := by
  have key : (fun α l' => ((M * N) α l').coeff 0) =
      (Matrix.vecMulLinear (N.map WittVector.constantCoeff)) ∘ fun α l => (M α l).coeff 0 := by
    ext α l'
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, ← WittVector.constantCoeff_apply, map_sum]
  unfold IntegralDifferentialBasis at h ⊢
  rw [key] at h
  exact h.of_comp _

private theorem map_int_mul_eq_one {R' : Type} [Ring R'] {α β : Type} [Fintype α] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) :
    L.map (Int.cast : ℤ → R') * R.map (Int.cast : ℤ → R') = 1 := by
  have is_unit_of_matrix_base_change := Matrix.map_mul (L := L) (M := R) (f := Int.castRingHom R')
  rw [Int.coe_castRingHom] at is_unit_of_matrix_base_change
  rw [← is_unit_of_matrix_base_change, h]
  simp

private def valuation_model_of_spanning_family (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) :
    (α → ZMod q) →+ (β → ZMod q) :=
  (L.map (Int.cast : ℤ → ZMod q)).mulVecLin.toAddMonoidHom

private theorem surjective_of_matrix_right_inverse (q : ℕ) {α β : Type} [Fintype α] [Finite β] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) : Function.Surjective (valuation_model_of_spanning_family q L) := by
  have := Fintype.ofFinite β
  intro y
  refine ⟨(R.map (Int.cast : ℤ → ZMod q)).mulVec y, ?_⟩
  change (L.map (Int.cast : ℤ → ZMod q)).mulVec ((R.map (Int.cast : ℤ → ZMod q)).mulVec y) = y
  rw [Matrix.mulVec_mulVec, map_int_mul_eq_one h, Matrix.one_mulVec]

private theorem residue_series_coe (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ℤ) :
    valuation_model_of_spanning_family q L (fun a => (x a : ZMod q)) = fun b => (L.mulVec x b : ZMod q) := by
  ext b
  simp [valuation_model_of_spanning_family, Matrix.mulVec, dotProduct]

private theorem valuation_model_apply (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ZMod q)
    (b : β) : valuation_model_of_spanning_family q L x b = ∑ a, (L b a : ZMod q) * x a := by
  simp [valuation_model_of_spanning_family, Matrix.mulVec, dotProduct]

private theorem weight_compatible_matrix {A : MaskedCoefficientBounds} (P : A.IntegralFieldRealization) {𝒜 𝒜' σ : Type} [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → A.Pol_101} {w' : σ → 𝒜' → A.Pol_101} (h : weight_map_compatible φ w w')
    {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) :
    (Matrix.of fun α l' => P.2 (w' α l')) =
      (Matrix.of fun α l => P.2 (w α l)) * L.map (Int.cast : ℤ → witt_vector_ring P.1) := by
  ext α l'
  simp [Matrix.mul_apply, weight_eq_sum_mul_matrix h hL α l', map_sum]

theorem number_field_measure_bound : prime_arithmetic_hypothesis_1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_arg_12682, -, -, -, -, -, -, residue_pair_value_1, h_loc_24619, h_loc_18302, -, -, h_arg_5134,
    h_loc_15387, -, h_loc_13884, -, -, -, -⟩ := w_arith.E.residue_measure_theorem
  intro A n S P 𝒜 σ _ _ _ _ Z w a y e p hP hR
  obtain ⟨hF, hR⟩ := hR
  have hc := S.cont P hP
  have h_loc_10644 : ∀ (g : configuration_permutation_subgroup) (x : A.M.F), A.map_105 P (g • x) = g • A.map_105 P x :=
    fun g x => MaskedCoefficientBounds.residue_map_permute P g x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y' e' p' he hp'
    refine ⟨hF, fun E hE => ?_⟩
    have h1 := hR E (h_loc_13884 _ Z E p' p hE hp')
    have h2 : dist (A.map_105 P y') (A.map_105 P y) ≤ dist y' y := by
      simpa using (MaskedCoefficientBounds.dist_map_to_residue_field_le P).dist_le_mul y' y
    linarith [dist_triangle (A.map_105 P y') (A.map_105 P y) (S.field_range_le_of_ratios_generate w a P E)]
  · intro x
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.map_105 P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    change dist (A.map_105 P (x • y)) (S.ξ P.1 E _ (x • a)) ≤ x * e
    rw [MaskedCoefficientBounds.map_to_residue_field_smul_2, hc.exists_nonsingular_derivative_matrix.smul _ _ _ _ hE.1 hF, MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left h1 x.coe_nonneg
  · intro b y' e' t hb ht
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.map_105 P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    have h2 : dist (A.map_105 P y') (S.ξ P.1 E _ b) ≤ e' := hb.2 E hE
    change dist (A.map_105 P (y ⊞₂ y')) (S.ξ P.1 E _ (a + b)) ≤ e + e' + t
    rw [hc.exists_nonsingular_derivative_matrix.add _ _ _ _ hE.1 hF]
    set u := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
    set v := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) b
    have h3 := dist_translate_scaled_sum (A.map_105 P y) (A.map_105 P y') u v
    linarith [dist_triangle (A.map_105 P (y ⊞₂ y')) (A.map_105 P y ⊞₂ A.map_105 P y') (u ⊞₂ v)]
  · intro 𝒜' _ _ Z' φ w' g p' int_109 hoff positive_matrix_family_data
    obtain ⟨L, R, h_loc_16342, hL⟩ := exists_right_inverse_matrix positive_matrix_family_data.1
    have hW := weight_compatible_matrix P positive_matrix_family_data hL
    have hF' : projective_direction_relation P w' := by
      refine lifted_basis_of_mul_left _ (R.map (Int.cast : ℤ → witt_vector_ring P.1)) ?_
      rw [hW, Matrix.mul_assoc, map_int_mul_eq_one h_loc_16342, Matrix.mul_one]
      exact hF
    refine ⟨hF', fun E' hle_121 => ?_⟩
    have hq : ∀ ω, valuation_model_of_spanning_family _ L (fun l => (Z' l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (cont_diff_at_complex_linear_apply φ Z' β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [residue_series_coe]
      ext β
      simp [cont_diff_at_complex_linear_apply, hL]
    have h1 := h_loc_18302 _ Z' E' (p - p') (cont_diff_at_complex_linear_apply φ Z') (valuation_model_of_spanning_family _ L) hle_121 (surjective_of_matrix_right_inverse _ h_loc_16342) hq
    have h2 := residue_pair_value_1 _ _ _ _ _ _ h1 (h_loc_15387 _ _ _ hoff)
    rw [sub_add_cancel] at h2
    have h3 := h_loc_24619 _ _ _ _ h2 (fun α => (int_109 α).prime_power_lift_condition_reindex g) g⁻¹
    have h_loc_13196 : permute_configuration g⁻¹ (permute_configuration g Z) = Z := by
      rw [← h_arg_12682, inv_mul_cancel]
      rfl
    rw [h_loc_13196] at h3
    have h4 : dist (A.map_105 P y) (S.ξ P.1 _ (Matrix.of fun α l => P.2 (w α l)) a) ≤ e := hR _ h3
    have hΦ : (fun α ω => valuation_model_of_spanning_family _ L (fun l => E' l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      funext α ω
      exact valuation_model_apply _ L _ α
    have hlo_120 : (fun α => PrimeLocalAnalysis.prime_power_lift_condition_reindex g (PrimeLocalAnalysis.prime_power_lift_condition_reindex g⁻¹
        (fun ω => valuation_model_of_spanning_family ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α))) =
        fun α ω => valuation_model_of_spanning_family _ L (fun l => E' l ω) α := by
      funext α
      exact funext fun ω => congrArg (fun ω => valuation_model_of_spanning_family ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α)
        (g.1.apply_symm_apply ω)
    have hU : PrimeLocalAnalysis.siegel_uniformization_1 fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      simpa only [valuation_model_apply] using h1.1
    change dist (A.map_105 P (g • y)) (S.ξ P.1 E' _ a) ≤ e
    rw [hW, ← hc.exists_nonsingular_derivative_matrix.pull E' L _ a hle_121.1 hU hF, ← hΦ, ← hlo_120, ← hc.exists_nonsingular_derivative_matrix.modular_action_equivariance _ _ a g h3.1 hF,
      h_loc_10644, _root_.dist_smul]
    exact h4
  · intro 𝒜' _ _ Z' φ w' g p' p'' int_109 ⟨E₀, h_loc_16118⟩ hoff positive_matrix_family_data hs
    obtain ⟨L, R, h_loc_16342, hL⟩ := exists_right_inverse_matrix positive_matrix_family_data.1
    have hW := weight_compatible_matrix P positive_matrix_family_data hL
    have hF' : projective_direction_relation P w' := lifted_basis_of_mul_left _ (L.map (Int.cast : ℤ → witt_vector_ring P.1)) (hW ▸ hF)
    refine ⟨hF', fun E' hle_121 => ?_⟩
    have hq : ∀ ω, valuation_model_of_spanning_family _ L (fun l => (Z l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (cont_diff_at_complex_linear_apply φ Z β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [residue_series_coe]
      ext β
      simp [cont_diff_at_complex_linear_apply, hL]
    have h1 := h_loc_18302 _ Z E₀ p (cont_diff_at_complex_linear_apply φ Z) (valuation_model_of_spanning_family _ L) h_loc_16118 (surjective_of_matrix_right_inverse _ h_loc_16342) hq
    have h2 := h_loc_24619 _ _ _ _ h1 (fun β => (PrimeLocalAnalysis.Loc.wei_100 int_109).comp fun v => φ v β) g
    have h3 := residue_pair_value_1 _ _ _ _ _ _ h2 hoff
    have hΦ : (fun α ω => valuation_model_of_spanning_family _ L (fun l => E₀ l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      funext α ω
      exact valuation_model_apply _ L _ α
    have hU : PrimeLocalAnalysis.siegel_uniformization_1 fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      simpa only [valuation_model_apply] using h1.1
    have h_loc_15793 : dist (A.map_105 P (g • y))
        (S.ξ P.1 (fun α => PrimeLocalAnalysis.prime_power_lift_condition_reindex g fun ω => valuation_model_of_spanning_family _ L (fun l => E₀ l ω) α)
          (Matrix.of fun α l => P.2 (w' α l)) a) ≤ e := by
      rw [← hc.exists_nonsingular_derivative_matrix.modular_action_equivariance _ _ a g h1.1 hF', hΦ, hc.exists_nonsingular_derivative_matrix.pull E₀ L _ a h_loc_16118.1 hU hF', ← hW, h_loc_10644,
        _root_.dist_smul]
      exact hR E₀ h_loc_16118
    have orbit_height := hc.mod _ _ (Matrix.of fun α l => P.2 (w' α l)) a h3.1 hle_121.1 hF'
    have hp : 0 ≤ p + p' := le_trans MeasureTheory.measureReal_nonneg h3.2
    have hp'' : 0 ≤ p'' := le_trans MeasureTheory.measureReal_nonneg hle_121.2
    have exh_100 : Real.log (((P.1 : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.residue_polynomial_1 := by
      rw [Nat.cast_pow, Real.log_pow]
      exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
    have hH : ∀ α, √(PrimeLocalAnalysis.H fun ω =>
        PrimeLocalAnalysis.prime_power_lift_condition_reindex g (fun ω => valuation_model_of_spanning_family _ L (fun l => E₀ l ω) α) ω - E' α ω) ≤
        √(Real.binEntropy (p + p' + p'') + (p + p' + p'') * (n * S.residue_polynomial_1)) := by
      intro α
      refine Real.sqrt_le_sqrt ?_
      have h5 := h_arg_5134 _ Z' _ E' (p + p') p'' h3 hle_121 hs α
      have abv_100 := mul_le_mul_of_nonneg_left exh_100 (add_nonneg hp hp'')
      linarith
    have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hH α
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hpos : 0 ≤ 4 * ((S.lam : ℝ) * n * ∑ x, (a x : ℝ)) := by positivity
    have h_loc_13279 := orbit_height.trans (mul_le_mul_of_nonneg_left hsum hpos)
    change dist (A.map_105 P (g • y)) (S.ξ P.1 E' _ a) ≤ _
    calc _ ≤ _ := dist_triangle _ _ _
      _ ≤ _ := add_le_add h_loc_15793 h_loc_13279
      _ = _ := by
        rw [SubobjectIntervalQuotient.exists_uniform_approximation_exponent]
        ring

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

end

end
