module
public import P.ExistsDerivationOnTranscendenceBasis_M98637
public import P.LogHeightLeSumLogHeight_M61191
public import P.ResidueCongrMul_M43385

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.place_normalization_condition
open NumberField Height MvPolynomial AbcStatement_1 w_arith.V AdmissibleAbsValues

theorem map_inv_of_mem {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {y : K} (hy : y ∈ z.A) (hi : y⁻¹ ∈ z.A)
    (h0 : y ≠ 0) : z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h := z.residue_congr_mul hy hi
  rw [mul_inv_cancel₀ h0, z.val_100] at h
  exact ⟨left_ne_zero_of_mul_eq_one h.symm, eq_inv_of_mul_eq_one_right h.symm⟩

theorem rat_cast_mem_and_val {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] (z : FieldValuedPoint K F) (a : ℚ)
    (ha : (a : K) ∈ z.A) : z.val (a : K) = a := by
  have h1 : (a.den : K) * (a : K) = (a.num : K) := by exact_mod_cast Rat.den_mul_eq_num a
  have h2 := z.residue_congr_mul (natCast_mem z.A a.den) ha
  rw [h1, z.val_int_cast, z.val_nat_cast] at h2
  have hd : (a.den : F) ≠ 0 := Nat.cast_ne_zero.2 a.den_nz
  rw [show (a : F) = a.num / a.den from Rat.cast_def a, h2, mul_div_cancel_left₀ _ hd]

theorem residue_aeval_3 {K F σ : Type} [Field K] [CharZero K] [Field F] [CharZero F] (z : FieldValuedPoint K F)
    (hq : ∀ a : ℚ, (a : K) ∈ z.A) (x : σ → K) (hx : ∀ i, x i ∈ z.A) (Q : MvPolynomial σ ℚ) :
    aeval x Q ∈ z.A ∧ z.val (aeval x Q) = aeval (fun i => z.val (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, eq_ratCast (algebraMap ℚ K) a, eq_ratCast (algebraMap ℚ F) a]
    exact ⟨hq a, rat_cast_mem_and_val z a (hq a)⟩
  | add p p' hp hp' =>
    rw [map_add, map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [z.has_value_at_add hp.1 hp'.1, hp.2, hp'.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨mul_mem hp.1 (hx i), by rw [z.residue_congr_mul hp.1 (hx i), hp.2]⟩

theorem is_algebraic_over_adjoin_independent (P : Pair) {ρ : Fin P.n → P.K} (hρ : AlgebraicIndependent ℚ ρ)
    (y : P.K) : IsAlgebraic (Algebra.adjoin ℚ (Set.range ρ)) y := by
  by_contra h
  have h' : AlgebraicIndependent ℚ (fun o : Option (Fin P.n) => o.elim y ρ) :=
    AlgebraicIndependent.option_iff.2 ⟨hρ, h⟩
  exact PolynomialFieldExtensions.not_algebraic_independent_of_derivation_rank P.aev_100 _
    (h'.comp (finSuccEquiv P.n) (finSuccEquiv P.n).injective)

theorem derivation_bound_of_integral_basis {K : Type} [Field K] [CharZero K] {n : ℕ} (ρ : Fin n → K) {y : K}
    (hy : IsAlgebraic (Algebra.adjoin ℚ (Set.range ρ)) y) :
    ∃ (L : ℕ) (Q : Fin (L + 1) → MvPolynomial (Fin n) ℚ), aeval ρ (Q (Fin.last L)) ≠ 0 ∧
      ∑ l, aeval ρ (Q l) * y ^ (l : ℕ) = 0 := by
  obtain ⟨p, hp0, hp⟩ := hy
  have hQ : ∀ l, ∃ Q : MvPolynomial (Fin n) ℚ, aeval ρ Q = (p.coeff l : K) := fun l => by
    have h : (p.coeff l : K) ∈ (aeval (R := ℚ) ρ).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff l).2
    exact (AlgHom.mem_range _).1 h
  choose Q hQ using hQ
  refine ⟨p.natDegree, fun l => Q l, ?_, ?_⟩
  · rw [hQ, Fin.val_last, Polynomial.coeff_natDegree]
    exact fun h => Polynomial.leadingCoeff_ne_zero.2 hp0 (Subtype.ext h)
  · simp only [hQ]
    rw [Polynomial.aeval_eq_sum_range] at hp
    rw [Fin.sum_univ_eq_sum_range (fun l => (p.coeff l : K) * y ^ l)]
    simpa [Algebra.smul_def] using hp

theorem exists_uniform_point_bound (P : Pair) {ρ : Fin P.n → P.K} (hρ : AlgebraicIndependent ℚ ρ)
    (F : Type) [Field F] [NumberField F] :
    ∃ (G : Finset P.K) (E C : ℝ), 0 ≤ E ∧ ∀ z : FieldValuedPoint P.K F, (∀ g ∈ G, g ∈ z.A) →
      (∀ a : ℚ, (a : P.K) ∈ z.A) → (∀ i, ρ i ∈ z.A) →
        logHeight (fun b => z.val (P.x b)) ≤
          E * logHeight (Fin.cons 1 (fun i => z.val (ρ i)) : Fin (P.n + 1) → F) + C := by
  classical
  have hrel := fun b => derivation_bound_of_integral_basis ρ (is_algebraic_over_adjoin_independent P hρ (P.x b))
  choose L Q hlead hsum using hrel
  have h_loc_19600 := fun b => PolynomialFieldExtensions.exists_log_height_aeval_le_affine (K := F) (Q b)
  choose e C hC using h_loc_19600
  refine ⟨Finset.univ.image (fun b => P.x b) ∪
      Finset.univ.image (fun b => (aeval ρ (Q b (Fin.last (L b))))⁻¹), ∑ b, (e b : ℝ),
    ∑ b, (Multiset.card (archAbsVal (K := F)) * Real.log (L b + 1) + C b),
    Finset.sum_nonneg fun b _ => Nat.cast_nonneg _, fun z hG hq h_loc_24495 => ?_⟩
  set w : Fin P.n → F := fun i => z.val (ρ i)
  have hx : ∀ b, P.x b ∈ z.A := fun b => hG _ (by simp)
  have h_loc_18077 := fun b l => residue_aeval_3 z hq ρ h_loc_24495 (Q b l)
  have scaled_root_bound : ∀ b, logHeight₁ (z.val (P.x b)) ≤
      Multiset.card (archAbsVal (K := F)) * Real.log (L b + 1) +
        (e b * logHeight (Fin.cons 1 w : Fin (P.n + 1) → F) + C b) := fun b => by
    have hinv := hG (aeval ρ (Q b (Fin.last (L b))))⁻¹ (by simp)
    have hlv : aeval w (Q b (Fin.last (L b))) ≠ 0 := by
      rw [← (h_loc_18077 b _).2]
      exact (map_inv_of_mem z (h_loc_18077 b _).1 hinv (hlead b)).1
    have hrel : ∑ l, aeval w (Q b l) * z.val (P.x b) ^ (l : ℕ) = 0 := by
      have h := congrArg z.val (hsum b)
      have hs := Corollaries_1.GeneratedCotangent_1.EffectiveForm_1.pointed_polynomial_specialization_condition.place_val_linear_combination z Finset.univ (fun l => aeval ρ (Q b l) * P.x b ^ (l : ℕ))
        fun l => mul_mem (h_loc_18077 b l).1 (pow_mem (hx b) _)
      rw [z.place_val_zero, hs.2] at h
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [z.residue_congr_mul (h_loc_18077 b l).1 (pow_mem (hx b) _), z.valuation_bound_of_curve_expansion (hx b), (h_loc_18077 b l).2]
    have h1 := PolynomialFieldExtensions.log_height_root_le (fun l => aeval w (Q b l)) hlv _ hrel
    have h2 := hC b w
    linarith
  calc logHeight (fun b => z.val (P.x b)) ≤ ∑ b, logHeight₁ (z.val (P.x b)) :=
        PolynomialFieldExtensions.log_height_le_sum_log_height _
    _ ≤ ∑ b, (Multiset.card (archAbsVal (K := F)) * Real.log (L b + 1) +
          (e b * logHeight (Fin.cons 1 w : Fin (P.n + 1) → F) + C b)) :=
        Finset.sum_le_sum fun b _ => scaled_root_bound b
    _ = (∑ b, (e b : ℝ)) * logHeight (Fin.cons 1 w : Fin (P.n + 1) → F) +
          ∑ b, (Multiset.card (archAbsVal (K := F)) * Real.log (L b + 1) + C b) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring

end Corollaries_1.LogCotangent_1.place_normalization_condition
