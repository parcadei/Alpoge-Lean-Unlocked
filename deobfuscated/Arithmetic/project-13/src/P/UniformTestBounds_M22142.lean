import P.DistLeOfRareResidueError_M31223

noncomputable section
namespace w_arith.AllDegreesForm_1.number_field_prime_condition_33
open NumberField Module

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K]

def integral_multiplication_matrix_1 (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (c : 𝓞 𝔽) :
    Matrix (Fin (finrank ℚ 𝔽)) (Fin (finrank ℚ 𝔽)) K :=
  (Algebra.leftMulMatrix ω c).map (Int.cast : ℤ → K)

def integral_basis_matrix (P : ℕ) (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (τ : 𝓞 𝔽 →+* K) (f : ℕ) :
    Matrix (Fin f) (Fin (finrank ℚ 𝔽)) K :=
  Matrix.of fun i j => τ (ω j) ^ P ^ (i : ℕ)

variable (P : ℕ) [Fact P.Prime] [CharP K P]

include P in
private theorem integer_ring_ker_ne_bot (τ : 𝓞 𝔽 →+* K) : RingHom.ker τ ≠ ⊥ := by
  intro h
  have hP : ((P : ℕ) : 𝓞 𝔽) ∈ RingHom.ker τ := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  rw [h, Ideal.mem_bot] at hP
  exact (Fact.out : P.Prime).ne_zero (by exact_mod_cast hP)

private theorem ker_is_maximal_of_ne_bot {τ : 𝓞 𝔽 →+* K} (hτ : RingHom.ker τ ≠ ⊥) :
    (RingHom.ker τ).IsMaximal :=
  have := RingHom.ker_isPrime τ
  Ring.HasFiniteQuotients.maximalOfPrime hτ

private theorem finite_quotient_ker_of_ne_bot {τ : 𝓞 𝔽 →+* K} (hτ : RingHom.ker τ ≠ ⊥) :
    Finite (𝓞 𝔽 ⧸ RingHom.ker τ) :=
  Ring.HasFiniteQuotients.finiteQuotient hτ

omit [NumberField 𝔽] [Fact P.Prime] in
private theorem char_p_quotient_ker (τ : 𝓞 𝔽 →+* K) : CharP (𝓞 𝔽 ⧸ RingHom.ker τ) P where
  cast_eq_zero_iff x := by
    rw [← map_eq_zero_iff _ (RingHom.kerLift_injective τ), map_natCast, CharP.cast_eq_zero_iff K P]

theorem exists_card_quotient_eq_prime_pow (τ : 𝓞 𝔽 →+* K) : ∃ f : ℕ, 0 < f ∧ Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) =
    P ^ f := by
  have := ker_is_maximal_of_ne_bot (integer_ring_ker_ne_bot P τ)
  let := Ideal.Quotient.field (RingHom.ker τ)
  have := finite_quotient_ker_of_ne_bot (integer_ring_ker_ne_bot P τ)
  have := char_p_quotient_ker P τ
  let := Fintype.ofFinite (𝓞 𝔽 ⧸ RingHom.ker τ)
  obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 𝔽 ⧸ RingHom.ker τ) P
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hn]⟩

theorem exists_distinguishing_frobenius_element (τ : 𝓞 𝔽 →+* K) {f : ℕ} (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f)
    {i j : ℕ}
    (hi : i < f) (hj : j < f) (hij : i ≠ j) : ∃ c, τ c ^ P ^ i ≠ τ c ^ P ^ j := by
  by_contra! h
  wlog hlt : i < j generalizing i j
  · exact this hj hi hij.symm (fun c => (h c).symm) (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have := ker_is_maximal_of_ne_bot (integer_ring_ker_ne_bot P τ)
  let := Ideal.Quotient.field (RingHom.ker τ)
  have := finite_quotient_ker_of_ne_bot (integer_ring_ker_ne_bot P τ)
  have := char_p_quotient_ker P τ
  have : ExpChar (𝓞 𝔽 ⧸ RingHom.ker τ) P := ExpChar.prime Fact.out
  let := Fintype.ofFinite (𝓞 𝔽 ⧸ RingHom.ker τ)
  have hR : ∀ x : 𝓞 𝔽 ⧸ RingHom.ker τ, x ^ P ^ (j - i) = x := by
    intro x
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply (iterateFrobenius (𝓞 𝔽 ⧸ RingHom.ker τ) P i).injective
    apply RingHom.kerLift_injective τ
    rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le,
      map_pow, map_pow, RingHom.kerLift_mk]
    exact (h c).symm
  have hP : 1 < P := (Fact.out : P.Prime).one_lt
  have eva_108 := FiniteField.X_pow_card_pow_sub_X_ne_zero (𝓞 𝔽 ⧸ RingHom.ker τ)
      (Nat.sub_ne_zero_of_lt hlt) hP
  have hle := Polynomial.card_le_degree_of_subset_roots (Z := Finset.univ)
    (p := (Polynomial.X ^ P ^ (j - i) - Polynomial.X : Polynomial (𝓞 𝔽 ⧸ RingHom.ker τ)))
    (fun x _ => (Polynomial.mem_roots eva_108).2 (by simp [hR x]))
  rw [FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ (Nat.sub_ne_zero_of_lt hlt) hP,
      Finset.card_univ,
    ← Nat.card_eq_fintype_card, hf] at hle
  exact absurd hle (not_le.mpr (Nat.pow_lt_pow_right hP (by omega)))

end w_arith.AllDegreesForm_1.number_field_prime_condition_33

end

namespace w_arith.AllDegreesForm_1.number_field_prime_condition_33
open NumberField Module

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K] (P : ℕ) [Fact P.Prime]
  [CharP K P]

private theorem prime_not_dvd_abs_norm {J : Ideal (𝓞 𝔽)} (h_loc_16021 : J ≠ ⊥)
    (blo_104 : J ⊔ Ideal.span {(P : 𝓞 𝔽)} = ⊤) : ¬ P ∣ Ideal.absNorm J := by
  intro hdvd
  have eva_108 : Nat.card (𝓞 𝔽 ⧸ J) ≠ 0 := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact fun h => h_loc_16021 (Ideal.absNorm_eq_zero_iff.mp h)
  have : Finite (𝓞 𝔽 ⧸ J) := Nat.finite_of_card_ne_zero eva_108
  let : Fintype (𝓞 𝔽 ⧸ J) := Fintype.ofFinite _
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card P hdvd
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h_loc_15097 : (P : 𝓞 𝔽) * y ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast, ← nsmul_eq_mul, ← hx,
        addOrderOf_nsmul_eq_zero]
  have h1 : (1 : 𝓞 𝔽) ∈ J ⊔ Ideal.span {(P : 𝓞 𝔽)} := blo_104 ▸ Submodule.mem_top
  obtain ⟨j, hj, z, hz, h_loc_6635⟩ := Submodule.mem_sup.mp h1
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have hy : y ∈ J := by
    have : y = y * j + (P * y) * w := by
      calc y = y * (j + w * P) := by rw [h_loc_6635, mul_one]
        _ = y * j + (P * y) * w := by ring
    rw [this]
    exact J.add_mem (J.mul_mem_left y hj) (J.mul_mem_right w h_loc_15097)
  have h0 : Ideal.Quotient.mk J y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
  rw [h0, addOrderOf_zero] at hx
  exact (Fact.out : P.Prime).one_lt.ne hx

omit [Fact P.Prime] in
private theorem ideal_norm_eq_pow_finrank :
    Ideal.absNorm (Ideal.span {(P : 𝓞 𝔽)}) = P ^ finrank ℚ 𝔽 := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]

private theorem prime_span_nontrivial :
    Ideal.span {(P : 𝓞 𝔽)} ≠ ⊥ ∧ Ideal.span {(P : 𝓞 𝔽)} ≠ ⊤ := by
  have hd : 0 < finrank ℚ 𝔽 := finrank_pos
  have hP1 := (Fact.out : P.Prime).one_lt
  constructor
  · intro h
    have := ideal_norm_eq_pow_finrank (𝔽 := 𝔽) P
    rw [h, Ideal.absNorm_bot] at this
    exact (pow_ne_zero _ (by omega : P ≠ 0)) this.symm
  · intro h
    have := ideal_norm_eq_pow_finrank (𝔽 := 𝔽) P
    rw [h, Ideal.absNorm_top] at this
    exact (Nat.one_lt_pow hd.ne' hP1).ne this

private theorem exists_element_matching_norm_valuation {I : Ideal (𝓞 𝔽)} (hI : I ≠ ⊥) :
    ∃ x ∈ I, x ≠ 0 ∧
      padicValNat P (Ideal.absNorm (Ideal.span {x})) = padicValNat P (Ideal.absNorm I) := by
  obtain ⟨hPb, h_loc_11712⟩ := prime_span_nontrivial (𝔽 := 𝔽) P
  have hIP : I * Ideal.span {(P : 𝓞 𝔽)} ≠ 0 := mul_ne_zero hI hPb
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_sup_span_eq Ideal.mul_le_left hIP
  have hxI : Ideal.span {x} ≤ I := hx ▸ le_sup_right
  obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hxI
  have hcop : Ideal.span {(P : 𝓞 𝔽)} ⊔ L = ⊤ := by
    apply mul_left_cancel₀ hI
    rw [Ideal.mul_sup, ← hL, hx, Ideal.mul_top]
  have hx0 : x ≠ 0 := by
    rintro rfl
    have h_lt_325 : L = ⊥ := by
      rw [Set.singleton_zero, Ideal.span_zero] at hL
      exact (mul_eq_zero.mp hL.symm).resolve_left hI
    rw [h_lt_325, sup_bot_eq] at hcop
    exact h_loc_11712 hcop
  have h_lt_325 : L ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hL
    exact hx0 hL
  refine ⟨x, hxI (Ideal.mem_span_singleton_self x), hx0, ?_⟩
  have hnI : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have four_mul_sq_le_size : Ideal.absNorm L ≠ 0 := fun h => h_lt_325 (Ideal.absNorm_eq_zero_iff.mp h)
  have hnd : ¬ P ∣ Ideal.absNorm L :=
    prime_not_dvd_abs_norm P h_lt_325 (by rw [sup_comm]; exact hcop)
  rw [hL, map_mul, padicValNat.mul hnI four_mul_sq_le_size, padicValNat.eq_zero_of_not_dvd hnd, add_zero]

theorem exists_nonzero_pair_bounded_norm_valuation (τ : 𝓞 𝔽 →+* K) {f : ℕ} (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f)
    (hP : (P : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2) :
    ∃ a b : 𝓞 𝔽, a ≠ 0 ∧ b ≠ 0 ∧ τ a = 0 ∧ padicValInt P (Algebra.norm ℤ a) ≤ f ∧
      padicValInt P (Algebra.norm ℤ b) + f ≤ finrank ℚ 𝔽 ∧
      ∀ c ∈ RingHom.ker τ, b * c ∈ Ideal.span {(P : 𝓞 𝔽)} := by
  obtain ⟨hPb, -⟩ := prime_span_nontrivial (𝔽 := 𝔽) P
  have h_loc_5735 : (P : 𝓞 𝔽) ∈ RingHom.ker τ := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  have hle : Ideal.span {(P : 𝓞 𝔽)} ≤ RingHom.ker τ := (Ideal.span_singleton_le_iff_mem _).mpr h_loc_5735
  have h_ne_156 : RingHom.ker τ ≠ ⊥ := fun h => hPb (le_bot_iff.mp (h ▸ hle))
  have hnorm : Ideal.absNorm (RingHom.ker τ) = P ^ f := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, hf]
  have wed_100 : ∀ x : 𝓞 𝔽, padicValInt P (Algebra.norm ℤ x) =
      padicValNat P (Ideal.absNorm (Ideal.span {x})) := by
    intro x
    rw [Ideal.absNorm_span_singleton]
    rfl
  obtain ⟨a, ha, ha0, hav⟩ := exists_element_matching_norm_valuation P h_ne_156
  obtain ⟨J, blo_104⟩ := Ideal.dvd_iff_le.mpr hle
  have h_loc_16021 : J ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot] at blo_104
    exact hPb blo_104
  obtain ⟨b, hb, analytic_polynomial_condition_of_special_linear, hbv⟩ := exists_element_matching_norm_valuation P h_loc_16021
  refine ⟨a, b, ha0, analytic_polynomial_condition_of_special_linear, (RingHom.mem_ker).mp ha, ?_, ?_, ?_⟩
  · rw [wed_100, hav, hnorm, padicValNat.prime_pow]
  · have h_mem_733 : Ideal.absNorm J ≠ 0 := fun h => h_loc_16021 (Ideal.absNorm_eq_zero_iff.mp h)
    have h_le_3987 := congrArg (padicValNat P) (ideal_norm_eq_pow_finrank (𝔽 := 𝔽) P)
    rw [blo_104, map_mul, hnorm, padicValNat.mul (pow_ne_zero _ (Fact.out : P.Prime).ne_zero) h_mem_733,
      padicValNat.prime_pow, padicValNat.prime_pow] at h_le_3987
    rw [wed_100, hbv]
    omega
  · intro c hc
    rw [blo_104, mul_comm b c]
    exact Ideal.mul_mem_mul hc hb

end w_arith.AllDegreesForm_1.number_field_prime_condition_33

namespace w_arith.AllDegreesForm_1.number_field_prime_condition_33
open NumberField Module

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K] (P : ℕ) [Fact P.Prime]
  [CharP K P]

theorem exists_matrix_of_kernel_annihilator (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (τ : 𝓞 𝔽 →+* K) {f : ℕ}
    (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f) {b : 𝓞 𝔽}
    (hb : ∀ c ∈ RingHom.ker τ, b * c ∈ Ideal.span {(P : 𝓞 𝔽)}) :
    ∃ C : Matrix (Fin (finrank ℚ 𝔽)) (Fin f) K, integral_multiplication_matrix_1 ω b = C * integral_basis_matrix P ω τ f := by
  classical
  let I : Ideal (𝓞 𝔽) := RingHom.ker τ
  let theta_sign_exponent : 𝓞 𝔽 ⧸ I →+* K := RingHom.kerLift τ
  have h_loc_21296 : Function.Injective theta_sign_exponent := RingHom.kerLift_injective τ
  have : CharP (𝓞 𝔽 ⧸ I) P := ⟨fun x => by
    rw [← map_eq_zero_iff theta_sign_exponent h_loc_21296, map_natCast, CharP.cast_eq_zero_iff K P]⟩
  have hP : 1 < P := (Fact.out : P.Prime).one_lt
  have : Finite (𝓞 𝔽 ⧸ I) := Nat.finite_of_card_ne_zero (by rw [hf]; positivity)
  let : Fintype (𝓞 𝔽 ⧸ I) := Fintype.ofFinite _
  let : Algebra (ZMod P) (𝓞 𝔽 ⧸ I) := ZMod.algebra _ P
  let : Algebra (ZMod P) K := ZMod.algebra _ P
  have hdim : Module.finrank (ZMod P) (𝓞 𝔽 ⧸ I) = f := by
    have h := Module.card_eq_pow_finrank (K := ZMod P) (V := 𝓞 𝔽 ⧸ I)
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hf] at h
    exact (Nat.pow_right_injective hP h).symm
  let e := (Module.finBasis (ZMod P) (𝓞 𝔽 ⧸ I)).constr K (M' := K)
  have : FiniteDimensional K ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) := LinearEquiv.finiteDimensional e
  have hrank : Module.finrank K ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) = f := by
    rw [← e.finrank_eq, Module.finrank_fin_fun, hdim]
  let ψ : Fin f → (𝓞 𝔽 ⧸ I →+* K) := fun k => (iterateFrobenius K P k).comp theta_sign_exponent
  let χ : Fin f → ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) := fun k => (ψ k).toAddMonoidHom.toZModLinearMap P
  have hψ : ∀ k (c : 𝓞 𝔽), ψ k (Ideal.Quotient.mk I c) = τ c ^ P ^ (k : ℕ) := fun k c => by
    simp only [ψ, RingHom.comp_apply, iterateFrobenius_def]
    rfl
  have hinj : Function.Injective fun k => ((ψ k : 𝓞 𝔽 ⧸ I →+* K) : 𝓞 𝔽 ⧸ I →* K) := by
    intro i j hij
    by_contra eva_108
    obtain ⟨c, hc⟩ := exists_distinguishing_frobenius_element P τ hf i.isLt j.isLt (fun h => eva_108 (Fin.ext h))
    have := DFunLike.congr_fun hij (Ideal.Quotient.mk I c)
    change ψ i (Ideal.Quotient.mk I c) = ψ j (Ideal.Quotient.mk I c) at this
    rw [hψ, hψ] at this
    exact hc this
  have hind : LinearIndependent K χ := by
    have h1 := (linearIndependent_monoidHom (𝓞 𝔽 ⧸ I) K).comp _ hinj
    refine LinearIndependent.of_comp (LinearMap.ltoFun (ZMod P) (𝓞 𝔽 ⧸ I) K K) ?_
    convert h1 using 1
    ext k x
    rfl
  have htop := hind.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hrank])
  let g : Fin (finrank ℚ 𝔽) → (𝓞 𝔽 →ₗ[ℤ] K) := fun i =>
    ((Int.castAddHom K).comp ((Finsupp.applyAddHom i).comp
      (ω.repr.toAddMonoidHom.comp (AddMonoidHom.mulLeft b)))).toIntLinearMap
  have hg : ∀ i c, g i c = ((ω.repr (b * c) i : ℤ) : K) := fun i c => rfl
  have exists_det_difference_representation : ∀ i, I.restrictScalars ℤ ≤ LinearMap.ker (g i) := by
    intro i c hc
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hb c hc)
    rw [LinearMap.mem_ker, hg, ← ha, mul_comm, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply,
      nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]
  let row : Fin (finrank ℚ 𝔽) → ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) := fun i =>
    (((I.restrictScalars ℤ).liftQ (g i) (exists_det_difference_representation i)).comp
      (Submodule.Quotient.restrictScalarsEquiv ℤ
          I).symm.toLinearMap).toAddMonoidHom.toZModLinearMap P
  have height_bihomogeneous_le : ∀ i c, row i (Ideal.Quotient.mk I c) = ((ω.repr (b * c) i : ℤ) : K) := fun i c => rfl
  have hmem : ∀ i, ∃ C : Fin f → K, ∑ k, C k • χ k = row i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun K).mp (htop ▸ Submodule.mem_top)
  choose C hC using hmem
  refine ⟨Matrix.of C, ?_⟩
  ext i j
  have h := LinearMap.congr_fun (hC i) (Ideal.Quotient.mk I (ω j))
  rw [height_bihomogeneous_le, LinearMap.sum_apply] at h
  simp only [integral_multiplication_matrix_1, integral_basis_matrix, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
      Matrix.mul_apply,
    Matrix.of_apply, ← h, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hψ]
  rfl

end w_arith.AllDegreesForm_1.number_field_prime_condition_33

section

open scoped Kronecker
noncomputable section
namespace w_arith.AllDegreesForm_1.number_field_prime_condition_33
open Ari_102 Matrix

variable {K : Type} [Field K] {M : Fin_101.{0} K} {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq ι]

def basis_image_matrix (ι : Type) [DecidableEq ι] (v : n → K) : Matrix ι (ι × n) K :=
  Matrix.of fun k i => if k = i.1 then v i.2 else 0

def UniformTestBounds (X : M.Sub (ι × n)) (T : Matrix n n K) : Prop :=
  X.map ((1 : Matrix ι ι K) ⊗ₖ T) ≤ X

theorem map_add_le_sup {κ μ : Type} [Fintype κ] [Fintype μ] (t t' : Matrix κ μ K) (X : M.Sub μ) :
    X.map (t + t') ≤ X.map t ⊔ X.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  rw [witt_action_add]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

theorem map_smul_le {κ μ : Type} [Fintype κ] [Fintype μ] (s : K) (t : Matrix κ μ K) (X : M.Sub μ) :
    X.map (s • t) ≤ X.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_action_smul]
  exact Submodule.smul_mem _ s ⟨x, hx, rfl⟩

theorem uniform_test_bounds_one [DecidableEq n] (X : M.Sub (ι × n)) : UniformTestBounds X 1 := by
  rw [UniformTestBounds, one_kronecker_one, int_102.Sub.map_one_1]

theorem UniformTestBounds.add {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : UniformTestBounds X T) (h' : UniformTestBounds X T') :
    UniformTestBounds X (T + T') := by
  rw [UniformTestBounds, kronecker_add]
  exact (map_add_le_sup _ _ X).trans (sup_le h h')

theorem UniformTestBounds.smul {X : M.Sub (ι × n)} {T : Matrix n n K} (h : UniformTestBounds X T) (s : K) :
    UniformTestBounds X (s • T) := by
  rw [UniformTestBounds, kronecker_smul]
  exact (map_smul_le s _ X).trans h

theorem kronecker_one_mul {a b c : Type} [Fintype b] (T : Matrix a b K) (T' : Matrix b c K) :
    (1 : Matrix ι ι K) ⊗ₖ (T * T') = ((1 : Matrix ι ι K) ⊗ₖ T) * ((1 : Matrix ι ι K) ⊗ₖ T') := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem UniformTestBounds.mul {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : UniformTestBounds X T) (h' : UniformTestBounds X T') :
    UniformTestBounds X (T * T') := by
  rw [UniformTestBounds, kronecker_one_mul, ← int_102.Sub.ring_map_comp_compatible]
  exact (int_102.Sub.map_monomial_1 _ h').trans h

section eigenspace_rank_and_decomposition_laws
variable {f : ℕ} (V : Matrix (Fin f) n K)

theorem intertwines_identity [DecidableEq n] : V * (1 : Matrix n n K) =
    diagonal (fun _ : Fin f => (1 : K)) * V := by
  rw [Matrix.mul_one, diagonal_one, Matrix.one_mul]

theorem intertwines_diagonal_mul {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A * B) = diagonal (fun k => a k * b k) * V := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, diagonal_mul_diagonal]

theorem intertwines_diagonal_add {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A + B) = diagonal (fun k => a k + b k) * V := by
  rw [Matrix.mul_add, hA, hB, ← Matrix.add_mul, diagonal_add]

theorem diagonal_intertwine_smul (s : K) {A : Matrix n n K} {a : Fin f → K} (hA : V * A = diagonal a * V) :
    V * (s • A) = diagonal (fun k => s * a k) * V := by
  rw [Matrix.mul_smul, hA, ← Matrix.smul_mul]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

end eigenspace_rank_and_decomposition_laws

variable {R : Type} (ρ : R → Matrix n n K) {f : ℕ} (V : Matrix (Fin f) n K) (χ : Fin f → R → K)
  (c : Fin f → Fin f → R)

theorem exists_bounded_separating_integer [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, UniformTestBounds X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V)
    (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j))
    (i : Fin f) : ∃ D, UniformTestBounds X D ∧ V * D = diagonal (Pi.single i (1 : K)) * V := by
  classical
  let g : Fin f → Fin f → K := fun j k =>
      (χ i (c i j) - χ j (c i j))⁻¹ * (χ k (c i j) + -χ j (c i j) * 1)
  have key : ∀ s : Finset (Fin f), ∃ D, UniformTestBounds X D ∧ V * D =
      diagonal (fun k => ∏ j ∈ s, g j k) * V := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, uniform_test_bounds_one X, by simp⟩
    | insert j s hj ih =>
      obtain ⟨D, hD, h_loc_10553⟩ := ih
      have h1 := intertwines_diagonal_add V (hχ (c i j)) (diagonal_intertwine_smul V (-χ j (c i j)) (intertwines_identity V))
      have h2 := intertwines_diagonal_mul V (diagonal_intertwine_smul V (χ i (c i j) - χ j (c i j))⁻¹ h1) h_loc_10553
      refine ⟨_, (((hX _).add ((uniform_test_bounds_one X).smul _)).smul _).mul hD, h2.trans ?_⟩
      congr 2
      funext k
      rw [Finset.prod_insert hj]
  obtain ⟨D, hD, h_loc_10553⟩ := key (Finset.univ.erase i)
  refine ⟨D, hD, h_loc_10553.trans ?_⟩
  congr 2
  funext k
  by_cases hk : k = i
  · subst hk
    rw [Pi.single_eq_same]
    refine Finset.prod_eq_one fun j hj => ?_
    have eva_108 := sub_ne_zero.2 (hc k j (Finset.ne_of_mem_erase hj).symm)
    simp only [g, mul_one, ← sub_eq_add_neg]
    exact inv_mul_cancel₀ eva_108
  · rw [Pi.single_eq_of_ne hk]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩) (by simp [g])

theorem kronecker_identity_action_apply (x : ι × n → M.W) (k : ι) (i : Fin f) :
    arithmeticAction_1 M.W ((1 : Matrix ι ι K) ⊗ₖ V) x (k, i) = arithmeticAction_1 M.W (basis_image_matrix ι (V i)) x k := by
  simp only [binary_map_apply_eq_sum, kroneckerMap_apply, basis_image_matrix, of_apply, one_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

omit [Fintype ι] [Fintype n] in
theorem basis_image_matrix_smul (s : K) (v : n → K) : basis_image_matrix ι (fun l => s * v l) = s • basis_image_matrix ι v := by
  ext k p
  simp only [basis_image_matrix, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem map_kronecker_identity_eq_weighted_product [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, UniformTestBounds X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V)
    (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    X.map ((1 : Matrix ι ι K) ⊗ₖ V) = int_102.Sub.wei_100 fun i => X.map (basis_image_matrix ι (V i)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine int_102.Sub.mem_weighted_product_iff.2 fun i => ⟨x, hx, ?_⟩
    funext k
    exact (kronecker_identity_action_apply V x k i).symm
  · intro z hz
    have hz' := fun i => int_102.Sub.mem_weighted_product_iff.1 hz i
    choose y hy hyz using hz'
    choose D hD h_loc_10553 using exists_bounded_separating_integer ρ V χ c X hX hχ hc
    refine ⟨∑ i, arithmeticAction_1 M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i),
      Submodule.sum_mem _ fun i _ => hD i ⟨y i, hy i, rfl⟩, ?_⟩
    funext ⟨k, j⟩
    rw [map_sum, Finset.sum_apply]
    have e : ∀ i, arithmeticAction_1 M.W ((1 : Matrix ι ι K) ⊗ₖ V) (arithmeticAction_1 M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i))
        (k, j) =
        (Pi.single i (1 : K) : Fin f → K) j • arithmeticAction_1 M.W (basis_image_matrix ι (V j)) (y i) k := by
      intro i
      have row : (diagonal (Pi.single i (1 : K)) * V) j = fun l =>
          (Pi.single i (1 : K) : Fin f → K) j * V j l :=
        funext fun l => diagonal_mul _ _ _ _
      rw [← matrix_mul_action_eq_comp_apply, ← kronecker_one_mul, h_loc_10553 i, kronecker_identity_action_apply, row, basis_image_matrix_smul, matrix_action_smul,
          Pi.smul_apply]
    simp only [e]
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne' hi, zero_smul]) (by simp),
      Pi.single_eq_same, one_smul, hyz j]

theorem rank_kronecker_map_eq_sum [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, UniformTestBounds X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V)
    (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    Fin_101.eta_100 (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) = ∑ i, Fin_101.eta_100 (X.map (basis_image_matrix ι (V i))) := by
  rw [map_kronecker_identity_eq_weighted_product ρ V χ c X hX hχ hc, Fin_101.product_dimension_eq_sum]

theorem rank_kronecker_map_le (X : M.Sub (ι × n)) {A : Matrix n n K} (hA : V * A = 0)
    (h_le_5470 : UniformTestBounds X A) :
    Fin_101.eta_100 (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) + Fin_101.eta_100 (X.map ((1 : Matrix ι ι K) ⊗ₖ A)) ≤
        Fin_101.eta_100 X := by
  have h := Fin_101.weight_eq_map_add_inf_ker ((1 : Matrix ι ι K) ⊗ₖ V) X
  have hle : X.map ((1 : Matrix ι ι K) ⊗ₖ A) ≤ X ⊓ int_102.Sub.exi_108 ((1 : Matrix ι ι K) ⊗ₖ V) ⊥ := by
    refine le_inf h_le_5470 (int_102.Sub.map_le_iff_le_comap_2.1 ?_)
    rw [int_102.Sub.ring_map_comp_compatible, ← kronecker_one_mul, hA, kronecker_zero, int_102.Sub.map_zero_matrix]
  linarith [Fin_101.subspace_measure_strict_mono.monotone hle]

theorem rank_kronecker_map_mono {κ : Type} [Fintype κ] (X : M.Sub (ι × n)) {B : Matrix n n K}
    (C : Matrix n κ K)
    (W : Matrix κ n K) (hB : B = C * W) :
    Fin_101.eta_100 (X.map ((1 : Matrix ι ι K) ⊗ₖ B)) ≤ Fin_101.eta_100 (X.map ((1 : Matrix ι ι K) ⊗ₖ W)) := by
  rw [hB, kronecker_one_mul, ← int_102.Sub.ring_map_comp_compatible]
  exact Fin_101.map_size_le _ _

end w_arith.AllDegreesForm_1.number_field_prime_condition_33

end

end
