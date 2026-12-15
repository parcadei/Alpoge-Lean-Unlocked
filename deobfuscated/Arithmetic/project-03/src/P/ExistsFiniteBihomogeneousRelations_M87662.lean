module
public import P.ProjectiveImageCriterion_M90199

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11.PolynomialLocalization_1
open MvPolynomial w_arith.number_field_absolute_value_condition_33

def ring_submonoid (A : Type*) [CommRing A] : Submonoid A := (nonZeroDivisors ℤ).map (Int.castRingHom A)

theorem map_universal_polynomial {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    (ring_submonoid A).map f = ring_submonoid B := by
  ext x
  simp only [ring_submonoid, Submonoid.mem_map]
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨n, hn, by simp⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, ⟨n, hn, rfl⟩, by simp⟩

theorem localization_of_integer_denominators {A T : Type*} [CommRing A] [CommRing T] [Algebra A T]
    (hinj : Function.Injective (algebraMap A T)) (hunit : ∀ n : ℤ, n ≠ 0 → IsUnit (n : T))
    (hsurj : ∀ x : T, ∃ (p : A) (n : ℤ), n ≠ 0 ∧ x * n = algebraMap A T p) :
    IsLocalization (ring_submonoid A) T := by
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, hn, rfl⟩
    simpa using hunit n (nonZeroDivisors.ne_zero hn)
  · intro x
    obtain ⟨p, n, hn, h⟩ := hsurj x
    exact ⟨(p, ⟨(n : A), n, mem_nonZeroDivisors_of_ne_zero hn, by simp⟩), by simpa using h⟩
  · intro x y h
    exact ⟨1, by simpa using hinj h⟩

theorem integer_polynomial_hom_ext_1 {ι T : Type*} [CommRing T] {f f' : MvPolynomial ι ℤ →+* T}
    (h : ∀ i, f (X i) = f' (X i)) : f = f' :=
  MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n) h

theorem map_aeval_int {ι T T' : Type*} [CommRing T] [CommRing T'] (f : T →+* T') (x : ι → T)
    (p : MvPolynomial ι ℤ) : f (aeval x p) = aeval (fun i => f (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

section
variable {K σ ι : Type} [Field K]

theorem aeval_mem_of_integral_coeffs {S : Type} [SetLike S K] [SubringClass S K] (T : S) {v : σ → K} (h : ∀ s, v s ∈ T)
    (p : MvPolynomial σ ℤ) : aeval v p ∈ T := by
  induction p using MvPolynomial.induction_on with
  | C n =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p s hp => rw [map_mul, aeval_X]; exact mul_mem hp (h s)

theorem exists_integer_denominator_of_mem_adjoin [CharZero K] (w : ι → K) {q : K} (hq : q ∈ rat_adjoin_range w) :
    ∃ (p : MvPolynomial ι ℤ) (n : ℤ), n ≠ 0 ∧ q * n = aeval w p := by
  induction hq using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨X i, 1, one_ne_zero, by simp⟩
  | algebraMap r =>
    refine ⟨C r.num, r.den, by exact_mod_cast r.den_ne_zero, ?_⟩
    rw [aeval_C, algebraMap_int_eq, eq_intCast, eq_ratCast]
    push_cast
    rw [Rat.cast_def]
    field_simp
  | add x y _ _ hx hy =>
    obtain ⟨p, n, hn, h⟩ := hx
    obtain ⟨p', n', hn', h'⟩ := hy
    refine ⟨p * C n' + p' * C n, n * n', mul_ne_zero hn hn', ?_⟩
    simp only [map_add, map_mul, eq_intCast, map_intCast, ← h, ← h']
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨p, n, hn, h⟩ := hx
    obtain ⟨p', n', hn', h'⟩ := hy
    refine ⟨p * p', n * n', mul_ne_zero hn hn', ?_⟩
    rw [map_mul, ← h, ← h']
    push_cast
    ring

theorem inv_int_mem_generated_subring (w : ι → K) (a : ℤ) : (a : K)⁻¹ ∈ generated_subring_at_level a.natAbs w := by
  have h1 : ((a.natAbs : ℕ) : K)⁻¹ ∈ generated_subring_at_level a.natAbs w := Subring.subset_closure (Set.mem_insert _ _)
  rcases Int.natAbs_eq a with h | h
  · have : (a : K) = ((a.natAbs : ℕ) : K) := by rw [h]; simp
    rw [this]
    exact h1
  · have : (a : K) = -((a.natAbs : ℕ) : K) := by rw [h]; simp
    rw [this, inv_neg]
    exact neg_mem h1

theorem exists_power_clear_denominator (w : ι → K) (a : ℤ) {r : K} (hr : r ∈ generated_subring_at_level a.natAbs w) :
    ∃ (p : MvPolynomial ι ℤ) (k : ℕ), r * (a : K) ^ k = aeval w p := by
  induction hr using Subring.closure_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨i, rfl⟩
    · refine ⟨C (a.natAbs : ℤ), 2, ?_⟩
      have hsq : (a : K) ^ 2 = ((a.natAbs : ℕ) : K) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.cast_pow, ← Int.cast_pow, Int.natAbs_sq]
      rw [aeval_C, algebraMap_int_eq, eq_intCast, hsq, Int.cast_natCast]
      by_cases h0 : ((a.natAbs : ℕ) : K) = 0
      · simp [h0]
      · field_simp
    · exact ⟨X i, 0, by simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨1, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * C (a ^ k') + p' * C (a ^ k), k + k', ?_⟩
    simp only [map_add, map_mul, map_pow, eq_intCast, map_intCast, ← h, ← h']
    ring
  | neg x _ hx =>
    obtain ⟨p, k, h⟩ := hx
    exact ⟨-p, k, by rw [map_neg, ← h]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * p', k + k', ?_⟩
    rw [map_mul, ← h, ← h']
    ring

theorem generated_level_subset_rat_adjoin [CharZero K] (w : ι → K) (n : ℕ) : generated_subring_at_level n w ≤ (rat_adjoin_range w).toSubring := by
  refine Subring.closure_le.2 ?_
  rintro x (rfl | ⟨i, rfl⟩)
  · have : ((n : K))⁻¹ = algebraMap ℚ K ((n : ℚ)⁻¹) := by simp
    rw [this]
    exact (rat_adjoin_range w).algebraMap_mem _
  · exact Algebra.subset_adjoin ⟨i, rfl⟩

end

section SmoothHomogeneousPresentation
variable {K σ ι : Type} [Field K] (v : σ → K) (e : ι → σ)

abbrev exists_finite_bihomogeneous_relations (t : MvPolynomial σ ℤ) : Option σ → K := fun o => o.elim (aeval v t)⁻¹ v

abbrev polynomial_value_algebra (t : MvPolynomial σ ℤ) (n : ℕ) : Subalgebra (generated_subring_at_level n (v ∘ e)) K :=
  Algebra.adjoin (generated_subring_at_level n (v ∘ e)) (Set.range (exists_finite_bihomogeneous_relations v t))

variable (t : MvPolynomial σ ℤ)

theorem variable_mem_polynomial_value_algebra (n : ℕ) (s : σ) : v s ∈ polynomial_value_algebra v e t n :=
  Algebra.subset_adjoin ⟨some s, rfl⟩

theorem aeval_mem_polynomial_value_algebra (n : ℕ) (p : MvPolynomial σ ℤ) : aeval v p ∈ polynomial_value_algebra v e t n :=
  aeval_mem_of_integral_coeffs _ (variable_mem_polynomial_value_algebra v e t n) p

theorem generated_subring_le_value_algebra (n : ℕ) {r : K} (hr : r ∈ generated_subring_at_level n (v ∘ e)) : r ∈ polynomial_value_algebra v e t n :=
  (polynomial_value_algebra v e t n).algebraMap_mem (⟨r, hr⟩ : generated_subring_at_level n (v ∘ e))

theorem exists_pow_mul_eq_aeval (a : ℤ) (hu : aeval v t ≠ 0) {b : K} (hb : b ∈ polynomial_value_algebra v e t a.natAbs) :
    ∃ (p : MvPolynomial σ ℤ) (k : ℕ), b * ((a : K) * aeval v t) ^ k = aeval v p := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨o, rfl⟩ := hx
    cases o with
    | none =>
      refine ⟨C a, 1, ?_⟩
      simp only [exists_finite_bihomogeneous_relations, Option.elim_none, pow_one, eq_intCast, map_intCast]
      field_simp
    | some s => exact ⟨X s, 0, by simp⟩
  | algebraMap r =>
    obtain ⟨q, k, h⟩ := exists_power_clear_denominator (v ∘ e) a r.2
    refine ⟨rename e q * t ^ k, k, ?_⟩
    change (r : K) * _ = _
    rw [map_mul, map_pow, aeval_rename, ← h, mul_pow]
    ring
  | add x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * (C a * t) ^ k' + p' * (C a * t) ^ k, k + k', ?_⟩
    simp only [map_add, map_mul, map_pow, eq_intCast, map_intCast, ← h, ← h']
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * p', k + k', ?_⟩
    rw [map_mul, ← h, ← h']
    ring

variable (I : Ideal (MvPolynomial σ ℤ)) (hI : ∀ p, p ∈ I ↔ aeval v p = 0)

def quotient_eval_hom : MvPolynomial σ ℤ ⧸ I →+* K :=
  Ideal.Quotient.lift I (aeval v).toRingHom fun p hp => (hI p).1 hp

theorem quotient_eval_mk (p : MvPolynomial σ ℤ) : quotient_eval_hom v I hI (Ideal.Quotient.mk I p) = aeval v p := by
  simp [quotient_eval_hom]

theorem evaluation_embedding_injective : Function.Injective (quotient_eval_hom v I hI) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotient_eval_mk] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.2 ((hI p).2 hx)

include hI in
theorem exists_continuous_linear_equiv_uniformization [CharZero K] (a : ℤ) (ha : a ≠ 0) (hu : aeval v t ≠ 0) :
    ∃ φ : Localization.Away (Ideal.Quotient.mk I (C a * t)) ≃+* polynomial_value_algebra v e t a.natAbs,
      ∀ p, (φ (algebraMap _ _ (Ideal.Quotient.mk I p)) : K) = aeval v p := by
  have hmem : ∀ x, quotient_eval_hom v I hI x ∈ polynomial_value_algebra v e t a.natAbs := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [quotient_eval_mk]
    exact aeval_mem_polynomial_value_algebra v e t _ p
  let ψ : MvPolynomial σ ℤ ⧸ I →+* polynomial_value_algebra v e t a.natAbs := (quotient_eval_hom v I hI).codRestrict _ hmem
  have hψ : ∀ p, (ψ (Ideal.Quotient.mk I p) : K) = aeval v p := fun p => quotient_eval_mk v I hI p
  let _ : Algebra (MvPolynomial σ ℤ ⧸ I) (polynomial_value_algebra v e t a.natAbs) := ψ.toAlgebra
  have ha' : (a : K) ≠ 0 := Int.cast_ne_zero.2 ha
  have hloc : IsLocalization (Submonoid.powers (Ideal.Quotient.mk I (C a * t))) (polynomial_value_algebra v e t a.natAbs) := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      change IsUnit (ψ (_ ^ k))
      rw [map_pow]
      refine IsUnit.pow k (isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹ * (aeval v t)⁻¹, mul_mem
        (generated_subring_le_value_algebra v e t _ (inv_int_mem_generated_subring _ a)) (Algebra.subset_adjoin ⟨none, rfl⟩)⟩,
        Subtype.ext ?_⟩)
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one, hψ, map_mul, eq_intCast, map_intCast]
      push_cast
      field_simp
    · intro x
      obtain ⟨p, k, h⟩ := exists_pow_mul_eq_aeval v e t a hu x.2
      refine ⟨(Ideal.Quotient.mk I p, ⟨Ideal.Quotient.mk I (C a * t) ^ k, k, rfl⟩), Subtype.ext ?_⟩
      change (x : K) * (ψ (Ideal.Quotient.mk I (C a * t) ^ k) : K) = ψ (Ideal.Quotient.mk I p)
      rw [map_pow, Subalgebra.coe_pow, hψ, hψ, ← h]
      simp
    · intro x y h
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      exact evaluation_embedding_injective v I hI (congrArg Subtype.val h)
  refine ⟨(IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk I (C a * t)))
    (Localization.Away (Ideal.Quotient.mk I (C a * t))) (polynomial_value_algebra v e t a.natAbs)).toRingEquiv, fun p => ?_⟩
  rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
  exact hψ p

def polynomial_value_hom (n : ℕ) : MvPolynomial ι ℤ →+* polynomial_value_algebra v e t n :=
  (aeval fun i => (⟨v (e i), variable_mem_polynomial_value_algebra v e t n (e i)⟩ : polynomial_value_algebra v e t n)).toRingHom

theorem cast_polynomial_value_eq_aeval (n : ℕ) (p : MvPolynomial ι ℤ) : (polynomial_value_hom v e t n p : K) = aeval (v ∘ e) p :=
  map_aeval_int (polynomial_value_algebra v e t n).val.toRingHom _ p

include hI in
theorem localized_quotient_coordinate_map [CharZero K] (a : ℤ) (ha : a ≠ 0) (hu : aeval v t ≠ 0) :
    (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I) (Localization.Away (Ideal.Quotient.mk I (C a * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom.Etale ↔
      (polynomial_value_hom v e t a.natAbs).Etale := by
  obtain ⟨φ, hφ⟩ := exists_continuous_linear_equiv_uniformization v e t I hI a ha hu
  set Φ := (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I) (Localization.Away (Ideal.Quotient.mk I (C a * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom with hΦ
  have h : φ.toRingHom.comp Φ = polynomial_value_hom v e t a.natAbs := by
    refine integer_polynomial_hom_ext_1 fun i => Subtype.ext ?_
    rw [cast_polynomial_value_eq_aeval]
    simp [Φ, hφ]
  constructor
  · intro hE
    rw [← h]
    exact RingHom.Etale.respectsIso.1 Φ φ hE
  · intro hE
    have h' : Φ = φ.symm.toRingHom.comp (φ.toRingHom.comp Φ) := RingHom.ext fun x => by simp
    rw [h', h]
    exact RingHom.Etale.respectsIso.1 _ φ.symm hE

theorem injective_aeval_of_etale (n : ℕ) (hE : (polynomial_value_hom v e t n).Etale) :
    Function.Injective (aeval (v ∘ e) : MvPolynomial ι ℤ →ₐ[ℤ] K) := by
  let _ : Algebra (MvPolynomial ι ℤ) (polynomial_value_algebra v e t n) := (polynomial_value_hom v e t n).toAlgebra
  have : Algebra.Etale (MvPolynomial ι ℤ) (polynomial_value_algebra v e t n) := RingHom.etale_algebraMap.1 hE
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra eva_108
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := polynomial_value_algebra v e t n)
    (mem_nonZeroDivisors_of_ne_zero eva_108)
  have h1 : p • (1 : polynomial_value_algebra v e t n) = p • (0 : polynomial_value_algebra v e t n) := by
    rw [smul_zero, Algebra.smul_def, mul_one]
    apply Subtype.ext
    change (polynomial_value_hom v e t n p : K) = 0
    rw [cast_polynomial_value_eq_aeval]
    exact hp
  exact one_ne_zero (hreg h1)

def generated_subring_evaluation (n : ℕ) : MvPolynomial ι ℤ →+* generated_subring_at_level n (v ∘ e) :=
  (aeval fun i => (⟨v (e i), Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩ :
    generated_subring_at_level n (v ∘ e))).toRingHom

theorem cast_eval_eq_aeval_comp (n : ℕ) (p : MvPolynomial ι ℤ) : (generated_subring_evaluation v e n p : K) = aeval (v ∘ e) p :=
  map_aeval_int (generated_subring_at_level n (v ∘ e)).subtype _ p

theorem etale_of_injective_aeval [CharZero K] (a : ℤ) (ha : a ≠ 0)
    (hinj : Function.Injective (aeval (v ∘ e) : MvPolynomial ι ℤ →ₐ[ℤ] K)) :
    (generated_subring_evaluation v e a.natAbs).Etale := by
  let _ : Algebra (MvPolynomial ι ℤ) (generated_subring_at_level a.natAbs (v ∘ e)) := (generated_subring_evaluation v e a.natAbs).toAlgebra
  have ha' : (a : K) ≠ 0 := Int.cast_ne_zero.2 ha
  have : IsLocalization.Away (C a : MvPolynomial ι ℤ) (generated_subring_at_level a.natAbs (v ∘ e)) := by
    rw [IsLocalization.Away, isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      change IsUnit (generated_subring_evaluation v e a.natAbs (_ ^ k))
      rw [map_pow]
      refine IsUnit.pow k (isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹, inv_int_mem_generated_subring _ a⟩, Subtype.ext ?_⟩)
      change (generated_subring_evaluation v e a.natAbs (C a) : K) * (a : K)⁻¹ = 1
      rw [cast_eval_eq_aeval_comp, aeval_C, algebraMap_int_eq, eq_intCast]
      field_simp
    · intro x
      obtain ⟨p, k, h⟩ := exists_power_clear_denominator (v ∘ e) a x.2
      refine ⟨(p, ⟨C a ^ k, k, rfl⟩), Subtype.ext ?_⟩
      change (x : K) * (generated_subring_evaluation v e a.natAbs (C a ^ k) : K) = generated_subring_evaluation v e a.natAbs p
      rw [cast_eval_eq_aeval_comp, cast_eval_eq_aeval_comp, map_pow, aeval_C, algebraMap_int_eq, eq_intCast, h]
    · intro x y h
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      apply hinj
      have h' := congrArg Subtype.val h
      change (generated_subring_evaluation v e a.natAbs x : K) = generated_subring_evaluation v e a.natAbs y at h'
      rwa [cast_eval_eq_aeval_comp, cast_eval_eq_aeval_comp] at h'
  exact RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (C a))

end SmoothHomogeneousPresentation

section Rational
variable {K σ ι : Type} [Field K] [CharZero K] (v : σ → K) (e : ι → σ) (t : MvPolynomial σ ℤ)

abbrev induced_coefficient_subalgebra : Subalgebra (rat_adjoin_range (v ∘ e)) K := Algebra.adjoin (rat_adjoin_range (v ∘ e)) (Set.range (exists_finite_bihomogeneous_relations v t))

theorem value_algebra_le_coefficient_subalgebra (n : ℕ) {x : K} (hx : x ∈ polynomial_value_algebra v e t n) : x ∈ induced_coefficient_subalgebra v e t := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r => exact (induced_coefficient_subalgebra v e t).algebraMap_mem (⟨r, generated_level_subset_rat_adjoin _ n r.2⟩ : rat_adjoin_range (v ∘ e))
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem exists_integer_clear_denominator (n : ℕ) {b : K} (hb : b ∈ induced_coefficient_subalgebra v e t) :
    ∃ c ∈ polynomial_value_algebra v e t n, ∃ m : ℤ, m ≠ 0 ∧ b * m = c := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact ⟨x, Algebra.subset_adjoin hx, 1, one_ne_zero, by simp⟩
  | algebraMap q =>
    obtain ⟨p, m, hm, h⟩ := exists_integer_denominator_of_mem_adjoin (v ∘ e) q.2
    exact ⟨aeval (v ∘ e) p, aeval_mem_of_integral_coeffs _ (fun i => variable_mem_polynomial_value_algebra v e t n (e i)) p, m, hm, h⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, m, hm, h⟩ := hx
    obtain ⟨c', hc', m', hm', h'⟩ := hy
    refine ⟨c * m' + c' * m, add_mem (mul_mem hc (intCast_mem _ _)) (mul_mem hc' (intCast_mem _ _)), m * m',
      mul_ne_zero hm hm', ?_⟩
    rw [← h, ← h']
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, m, hm, h⟩ := hx
    obtain ⟨c', hc', m', hm', h'⟩ := hy
    refine ⟨c * c', mul_mem hc hc', m * m', mul_ne_zero hm hm', ?_⟩
    rw [← h, ← h']
    push_cast
    ring

theorem int_cast_is_unit {S : Type} [SetLike S K] [SubringClass S K] (T : S) (h : ∀ n : ℤ, (n : K)⁻¹ ∈ T)
    (n : ℤ) (hn : n ≠ 0) : IsUnit (n : T) :=
  isUnit_iff_exists_inv.2 ⟨⟨(n : K)⁻¹, h n⟩, Subtype.ext (by
    push_cast
    exact mul_inv_cancel₀ (Int.cast_ne_zero.2 hn))⟩

theorem inv_int_mem_rat_adjoin (n : ℤ) : (n : K)⁻¹ ∈ rat_adjoin_range (v ∘ e) := by
  have : (n : K)⁻¹ = algebraMap ℚ K ((n : ℚ)⁻¹) := by simp
  rw [this]
  exact (rat_adjoin_range (v ∘ e)).algebraMap_mem _

theorem inv_int_mem_coefficient_algebra (n : ℤ) : (n : K)⁻¹ ∈ induced_coefficient_subalgebra v e t :=
  (induced_coefficient_subalgebra v e t).algebraMap_mem (⟨_, inv_int_mem_rat_adjoin v e n⟩ : rat_adjoin_range (v ∘ e))

def adjoin_eval_hom : MvPolynomial ι ℤ →+* rat_adjoin_range (v ∘ e) :=
  (aeval fun i => (⟨v (e i), Algebra.subset_adjoin ⟨i, rfl⟩⟩ : rat_adjoin_range (v ∘ e))).toRingHom

theorem coe_polynomial_value_eq_aeval (p : MvPolynomial ι ℤ) : (adjoin_eval_hom v e p : K) = aeval (v ∘ e) p :=
  map_aeval_int (rat_adjoin_range (v ∘ e)).val.toRingHom _ p

def polynomial_value_algebra_hom (n : ℕ) : polynomial_value_algebra v e t n →+* induced_coefficient_subalgebra v e t :=
  (polynomial_value_algebra v e t n).val.toRingHom.codRestrict (induced_coefficient_subalgebra v e t) fun x => value_algebra_le_coefficient_subalgebra v e t n x.2

def level_to_adjoin (n : ℕ) : generated_subring_at_level n (v ∘ e) →+* rat_adjoin_range (v ∘ e) :=
  (generated_subring_at_level n (v ∘ e)).subtype.codRestrict (rat_adjoin_range (v ∘ e)) fun x => generated_level_subset_rat_adjoin _ n x.2

theorem coe_polynomial_value_embedding (n : ℕ) (x : polynomial_value_algebra v e t n) : (polynomial_value_algebra_hom v e t n x : K) = x := by
  rw [polynomial_value_algebra_hom, RingHom.codRestrict_apply]
  rfl

theorem coe_generated_level_map (n : ℕ) (x : generated_subring_at_level n (v ∘ e)) : (level_to_adjoin v e n x : K) = x := by
  rw [level_to_adjoin, RingHom.codRestrict_apply]
  rfl

theorem coe_rat_cast_coefficient_algebra (q : rat_adjoin_range (v ∘ e)) :
    ((algebraMap (rat_adjoin_range (v ∘ e)) (induced_coefficient_subalgebra v e t) q : induced_coefficient_subalgebra v e t) : K) = q := by
  rw [Subalgebra.coe_algebraMap]
  rfl

omit [CharZero K] in
theorem coe_value_algebra_map (n : ℕ) (r : generated_subring_at_level n (v ∘ e)) :
    ((algebraMap (generated_subring_at_level n (v ∘ e)) (polynomial_value_algebra v e t n) r : polynomial_value_algebra v e t n) : K) = r := by
  rw [Subalgebra.coe_algebraMap]
  rfl

@[instance_reducible] def polynomial_algebra_1 (n : ℕ) : Algebra (MvPolynomial ι ℤ) (polynomial_value_algebra v e t n) :=
  (polynomial_value_hom v e t n).toAlgebra
@[instance_reducible] def polynomial_algebra_rat_adjoin : Algebra (MvPolynomial ι ℤ) (rat_adjoin_range (v ∘ e)) := (adjoin_eval_hom v e).toAlgebra
@[instance_reducible] def coefficient_subalgebra_algebra (n : ℕ) : Algebra (polynomial_value_algebra v e t n) (induced_coefficient_subalgebra v e t) :=
  (polynomial_value_algebra_hom v e t n).toAlgebra
@[instance_reducible] def polynomial_algebra_coefficients : Algebra (MvPolynomial ι ℤ) (induced_coefficient_subalgebra v e t) :=
  ((algebraMap (rat_adjoin_range (v ∘ e)) (induced_coefficient_subalgebra v e t)).comp (adjoin_eval_hom v e)).toAlgebra

@[instance_reducible] def generated_subring_algebra_rat_adjoin (n : ℕ) : Algebra (generated_subring_at_level n (v ∘ e)) (rat_adjoin_range (v ∘ e)) :=
  (level_to_adjoin v e n).toAlgebra
@[instance_reducible] def generated_subring_algebra_coefficients (n : ℕ) : Algebra (generated_subring_at_level n (v ∘ e)) (induced_coefficient_subalgebra v e t) :=
  ((algebraMap (rat_adjoin_range (v ∘ e)) (induced_coefficient_subalgebra v e t)).comp (level_to_adjoin v e n)).toAlgebra

theorem algebra_map_value_algebra_apply (n : ℕ) (x : generated_subring_at_level n (v ∘ e)) :
    @algebraMap _ _ _ _ (generated_subring_algebra_rat_adjoin v e n) x = level_to_adjoin v e n x := rfl
theorem coefficient_algebra_map_compat (n : ℕ) (x : generated_subring_at_level n (v ∘ e)) :
    @algebraMap _ _ _ _ (generated_subring_algebra_coefficients v e t n) x =
      algebraMap (rat_adjoin_range (v ∘ e)) (induced_coefficient_subalgebra v e t) (level_to_adjoin v e n x) :=
  rfl
omit [CharZero K] in
theorem polynomial_algebra_map_eq (n : ℕ) (p : MvPolynomial ι ℤ) :
    @algebraMap _ _ _ _ (polynomial_algebra_1 v e t n) p = polynomial_value_hom v e t n p := rfl
theorem algebra_map_polynomial_apply (p : MvPolynomial ι ℤ) : @algebraMap _ _ _ _ (polynomial_algebra_rat_adjoin v e) p = adjoin_eval_hom v e p := rfl
theorem polynomial_value_algebra_map_eq_embedding (n : ℕ) (x : polynomial_value_algebra v e t n) :
    @algebraMap _ _ _ _ (coefficient_subalgebra_algebra v e t n) x = polynomial_value_algebra_hom v e t n x := rfl
theorem polynomial_coefficient_map_compat (p : MvPolynomial ι ℤ) :
    @algebraMap _ _ _ _ (polynomial_algebra_coefficients v e t) p = algebraMap (rat_adjoin_range (v ∘ e)) (induced_coefficient_subalgebra v e t) (adjoin_eval_hom v e p) := rfl

theorem formally_etale_coefficient_subalgebra (n : ℕ) (hE : (polynomial_value_hom v e t n).Etale)
    (hinj : Function.Injective (aeval (v ∘ e) : MvPolynomial ι ℤ →ₐ[ℤ] K)) :
    Algebra.FormallyEtale (rat_adjoin_range (v ∘ e)) (induced_coefficient_subalgebra v e t) := by
  let _ := polynomial_algebra_1 v e t n
  let _ := polynomial_algebra_rat_adjoin v e
  let _ := coefficient_subalgebra_algebra v e t n
  let _ := polynomial_algebra_coefficients v e t
  have : IsScalarTower (MvPolynomial ι ℤ) (rat_adjoin_range (v ∘ e)) (induced_coefficient_subalgebra v e t) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (MvPolynomial ι ℤ) (polynomial_value_algebra v e t n) (induced_coefficient_subalgebra v e t) :=
    IsScalarTower.of_algebraMap_eq fun p => by
      rw [polynomial_coefficient_map_compat, polynomial_algebra_map_eq, polynomial_value_algebra_map_eq_embedding]
      apply Subtype.ext
      rw [coe_rat_cast_coefficient_algebra, coe_polynomial_value_embedding, cast_polynomial_value_eq_aeval, coe_polynomial_value_eq_aeval]
  have : Algebra.Etale (MvPolynomial ι ℤ) (polynomial_value_algebra v e t n) := RingHom.etale_algebraMap.1 hE
  have : IsLocalization (ring_submonoid (MvPolynomial ι ℤ)) (rat_adjoin_range (v ∘ e)) := by
    refine localization_of_integer_denominators (fun p q h => hinj ?_) (int_cast_is_unit _ (inv_int_mem_rat_adjoin v e)) fun x => ?_
    · rw [algebra_map_polynomial_apply, algebra_map_polynomial_apply] at h
      have h' := congrArg Subtype.val h
      rwa [coe_polynomial_value_eq_aeval, coe_polynomial_value_eq_aeval] at h'
    · obtain ⟨p, m, hm, h⟩ := exists_integer_denominator_of_mem_adjoin (v ∘ e) x.2
      refine ⟨p, m, hm, ?_⟩
      rw [algebra_map_polynomial_apply]
      apply Subtype.ext
      rw [coe_polynomial_value_eq_aeval, ← h]
      push_cast
      rfl
  have : IsLocalization ((ring_submonoid (MvPolynomial ι ℤ)).map (algebraMap (MvPolynomial ι ℤ) (polynomial_value_algebra v e t n)))
      (induced_coefficient_subalgebra v e t) := by
    rw [map_universal_polynomial]
    refine localization_of_integer_denominators (fun x y h => ?_) (int_cast_is_unit _ (inv_int_mem_coefficient_algebra v e t)) fun x => ?_
    · rw [polynomial_value_algebra_map_eq_embedding, polynomial_value_algebra_map_eq_embedding] at h
      have h' := congrArg Subtype.val h
      rw [coe_polynomial_value_embedding, coe_polynomial_value_embedding] at h'
      exact Subtype.ext h'
    · obtain ⟨c, hc, m, hm, h⟩ := exists_integer_clear_denominator v e t n x.2
      refine ⟨⟨c, hc⟩, m, hm, ?_⟩
      rw [polynomial_value_algebra_map_eq_embedding]
      apply Subtype.ext
      rw [coe_polynomial_value_embedding]
      push_cast
      exact h
  exact Algebra.FormallyEtale.localization_map (S := polynomial_value_algebra v e t n) (ring_submonoid (MvPolynomial ι ℤ))

theorem formally_unramified_polynomial_value_algebra (n : ℕ)
    [Algebra.FormallySmooth (generated_subring_at_level n (v ∘ e)) (polynomial_value_algebra v e t n)]
    [Algebra.FormallyUnramified (rat_adjoin_range (v ∘ e)) (induced_coefficient_subalgebra v e t)] :
    Algebra.FormallyUnramified (generated_subring_at_level n (v ∘ e)) (polynomial_value_algebra v e t n) := by
  let _ := generated_subring_algebra_rat_adjoin v e n
  let _ := coefficient_subalgebra_algebra v e t n
  let _ := generated_subring_algebra_coefficients v e t n
  have : IsScalarTower (generated_subring_at_level n (v ∘ e)) (rat_adjoin_range (v ∘ e)) (induced_coefficient_subalgebra v e t) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (generated_subring_at_level n (v ∘ e)) (polynomial_value_algebra v e t n) (induced_coefficient_subalgebra v e t) :=
    IsScalarTower.of_algebraMap_eq fun p => by
      rw [coefficient_algebra_map_compat, polynomial_value_algebra_map_eq_embedding]
      apply Subtype.ext
      rw [coe_rat_cast_coefficient_algebra, coe_polynomial_value_embedding, coe_generated_level_map, coe_value_algebra_map]
  have : IsLocalization (ring_submonoid (generated_subring_at_level n (v ∘ e))) (rat_adjoin_range (v ∘ e)) := by
    refine localization_of_integer_denominators (fun x y h => ?_) (int_cast_is_unit _ (inv_int_mem_rat_adjoin v e)) fun x => ?_
    · rw [algebra_map_value_algebra_apply, algebra_map_value_algebra_apply] at h
      have h' := congrArg Subtype.val h
      rw [coe_generated_level_map, coe_generated_level_map] at h'
      exact Subtype.ext h'
    obtain ⟨p, m, hm, h⟩ := exists_integer_denominator_of_mem_adjoin (v ∘ e) x.2
    refine ⟨(⟨aeval (v ∘ e) p, aeval_mem_of_integral_coeffs (generated_subring_at_level n (v ∘ e))
      (fun i => Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) p⟩ : generated_subring_at_level n (v ∘ e)),
      m, hm, ?_⟩
    rw [algebra_map_value_algebra_apply]
    apply Subtype.ext
    rw [coe_generated_level_map]
    push_cast
    exact h
  have : IsLocalization (Algebra.algebraMapSubmonoid (polynomial_value_algebra v e t n) (ring_submonoid (generated_subring_at_level n (v ∘ e))))
      (induced_coefficient_subalgebra v e t) := by
    change IsLocalization ((ring_submonoid (generated_subring_at_level n (v ∘ e))).map (algebraMap (generated_subring_at_level n (v ∘ e)) (polynomial_value_algebra v e t n)))
      (induced_coefficient_subalgebra v e t)
    rw [map_universal_polynomial]
    refine localization_of_integer_denominators (fun x y h => ?_) (int_cast_is_unit _ (inv_int_mem_coefficient_algebra v e t)) fun x => ?_
    · rw [polynomial_value_algebra_map_eq_embedding, polynomial_value_algebra_map_eq_embedding] at h
      have h' := congrArg Subtype.val h
      rw [coe_polynomial_value_embedding, coe_polynomial_value_embedding] at h'
      exact Subtype.ext h'
    obtain ⟨c, hc, m, hm, h⟩ := exists_integer_clear_denominator v e t n x.2
    refine ⟨⟨c, hc⟩, m, hm, ?_⟩
    rw [polynomial_value_algebra_map_eq_embedding]
    apply Subtype.ext
    rw [coe_polynomial_value_embedding]
    push_cast
    exact h
  have hloc : IsLocalizedModule (ring_submonoid (generated_subring_at_level n (v ∘ e)))
      ((KaehlerDifferential.map (generated_subring_at_level n (v ∘ e)) (rat_adjoin_range (v ∘ e)) (polynomial_value_algebra v e t n)
        (induced_coefficient_subalgebra v e t)).restrictScalars (generated_subring_at_level n (v ∘ e))) := inferInstance
  suffices h : ∀ x : Ω[polynomial_value_algebra v e t n⁄generated_subring_at_level n (v ∘ e)], x = 0 from
    ⟨⟨fun x y => (h x).trans (h y).symm⟩⟩
  intro x
  obtain ⟨c, hc⟩ := hloc.exists_of_eq (x₁ := x) (x₂ := 0)
    (@Subsingleton.elim _ Algebra.FormallyUnramified.subsingleton_kaehlerDifferential _ _)
  obtain ⟨_, m, hm, rfl⟩ := c
  have hm0 : m ≠ 0 := nonZeroDivisors.ne_zero hm
  have hz : m • x = 0 := by
    rw [smul_zero] at hc
    have hc' : (Int.castRingHom (generated_subring_at_level n (v ∘ e)) m) • x = 0 := hc
    rwa [eq_intCast, Int.cast_smul_eq_zsmul] at hc'
  have hS : ((m : polynomial_value_algebra v e t n)) ∈ nonZeroDivisors (polynomial_value_algebra v e t n) := by
    refine mem_nonZeroDivisors_of_ne_zero fun h => hm0 ?_
    have := congrArg Subtype.val h
    push_cast at this
    exact_mod_cast this
  refine Module.Flat.isSMulRegular_of_nonZeroDivisors hS ?_
  change (m : polynomial_value_algebra v e t n) • x = (m : polynomial_value_algebra v e t n) • 0
  rw [smul_zero, Int.cast_smul_eq_zsmul]
  exact hz

end Rational


end w_arith.AbelianHeights_1.PolynomialRelations_11.PolynomialLocalization_1
