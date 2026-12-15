import P.WeightedIrreducibilityBounds_M83150
import P.AevalPreservesCongruence_M40479
import P.FactorialMemPrimeOfLogNormBound_M72858
import P.WedgeDerivativePullbackSmul_M76441
import P.MemValuationSubringOfIsIntegral_M63615
import P.ExistsIntegralTupleNonvanishing_M09199

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.X
open Matrix finite_scale_index.L finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations
open integral_matrix_polynomial_bound (WeightedPullbackData Eqv pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses)
open InvariantOrthogonalityConditions (NumberFieldGenerationBounds parabolic_lie_automorphism_map)
variable {n m r : ℕ} {L : IntegralLieBracket n} {O : Subring ℂ}

theorem zpow_mul_mem_padic_int_iff {ι κ R : Type} {A B : Matrix ι κ R} (h : A = B) (i j) : A i j = B i j := h ▸ rfl
theorem complex_coordinates_of_rat (x : complex_coordinate_condition n ℚ) : block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) = Rat.castHom ℂ ∘ x := funext fun _ => Complex.ofReal_ratCast _
theorem aeval_preserves_congruence {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix (Fin m) (Fin n) R) (x : complex_coordinate_condition n R) :
    A.map f *ᵥ (f ∘ x) = f ∘ (A *ᵥ x) := funext fun i => (f.map_mulVec A x i).symm
theorem valuation_bound_of_canonical_data {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : complex_coordinate_condition n R) : ad L S (f ∘ x) = (ad L R x).map f :=
  Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
theorem log_height_map_eq_scaled_finrank {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {L' : IntegralLieBracket m} {A : Matrix (Fin m) (Fin n) R}
    (h : ∀ x, A * ad L R x = ad L' R (A *ᵥ x) * A) (x) : A.map f * ad L S x = ad L' S (A.map f *ᵥ x) * A.map f := by
  rw [pi_eq_sum_univ' x]
  simp only [ad_sum_1, ad_smul_of_comm_ring, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [show Pi.single i 1 = f ∘ Pi.single i 1 from funext fun j => by simp [Pi.single_apply], aeval_preserves_congruence, valuation_bound_of_canonical_data, valuation_bound_of_canonical_data, ← Matrix.map_mul, h, Matrix.map_mul]
theorem commute_cast_adjoint {R : Type} [CommRing R] {z : transform_compatible n ℤ} (h : ∀ x, z * ad L ℤ x = ad L ℤ x * z) (x) : Commute (z.map (Int.cast : ℤ → R)) (ad L R x) :=
  .sum_right _ _ _ fun i _ => (Commute.map (show z * L.c i = L.c i * z by simpa [ad, Pi.single_apply, show (Int.cast : ℤ → ℤ) = id from rfl] using h (Pi.single i 1))
    (Int.castRingHom R).mapMatrix).smul_right _
theorem ad_mem_matrix_of_entries_mem {x : complex_coordinate_condition n ℂ} (h : ∀ i, x i ∈ O) : ad L ℂ x ∈ O.matrix := sum_mem fun i _ => cont_diff_at_smul_fderiv_apply (h i) fun _ _ => intCast_mem O _
theorem matrix_mul_entry_mem_1 {ι κ μ : Type} [Fintype κ] {A : Matrix ι κ ℂ} {B : Matrix κ μ ℂ} (h : ∀ i j, A i j ∈ O) (k : ∀ i j, B i j ∈ O) (i j) :
    (A * B) i j ∈ O := mul_apply (M := A) ▸ sum_mem fun _ _ => mul_mem (h _ _) (k _ _)
theorem co {ι : Type} (e : Module.Basis ι ℂ (complex_coordinate_condition n ℂ)) {A : transform_compatible n ℂ} {l : ι → ℂ} (h : ∀ i, A *ᵥ e i = l i • e i) {v k} (q : A *ᵥ v = k • v)
    {i} (z : l i ≠ k) : e.repr v i = 0 := by
  classical
  have : e.repr (A *ᵥ v) i = l i * e.repr v i := DFunLike.congr_fun (e.ext (f₁ := e.coord i ∘ₗ A.mulVecLin) (f₂ := l i • e.coord i)
    fun j => by by_cases c : j = i <;> simp [h, c, Finsupp.single_apply]) v
  rw [q, map_smul] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left z.symm
theorem exists_uniform_valuation_bound_of_is_algebraic {A : Type} [Ring A] [Algebra ℚ A] {x w : A} (h : IsIntegral ℤ x) {d : ℕ} (z : 0 < d) (c : Commute w ((1 + 3 * x) ^ d)) :
    Commute w (1 + 3 * x) := by
  obtain ⟨p, q, e⟩ := h
  haveI := (AdjoinRoot.powerBasis' (q.map (algebraMap ℤ ℚ))).finite
  let φ : AdjoinRoot (p.map (algebraMap ℤ ℚ)) →ₐ[ℚ] A := Ideal.Quotient.liftₐ _ (Polynomial.aeval x) fun f k => by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.1 k
    rw [map_mul, Polynomial.aeval_map_algebraMap, show Polynomial.aeval x p = 0 from e, zero_mul]
  have k : φ (1 + 3 * .root _) = 1 + 3 * x := by
    rw [map_add, map_mul, map_one, map_ofNat, show φ (.root _) = x from Polynomial.aeval_X (R := ℚ) x]
  have := Subalgebra.mem_map.2 ⟨_, analytic_matrix_data.IntegralPolynomial_3.adjugate_entry_mem d z _ ⟨p, q, (Polynomial.aeval_map_algebraMap ℚ _ p).symm.trans
    ((AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self)⟩ (fun s => by rw [AdjoinRoot.adjoinRoot_eq_top]; trivial) _, k⟩
  rw [AlgHom.map_adjoin, Set.image_singleton, map_pow, k] at this
  exact Algebra.commute_of_mem_adjoin_singleton_of_commute this c
theorem den {ι : Type} [Fintype ι] {x : ι → ℂ} (h : ∀ i, x i ∈ Alg_100) : ∃ (K : BoundedLieFiltration) (N : ℕ), FiniteDimensional ℚ K ∧ 0 < N ∧
    ∀ i, x i ∈ K ∧ IsIntegral ℤ (N * x i) := by
  classical
  haveI := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := .range x) (by rintro _ ⟨i, rfl⟩; exact h i)
  have m := fun i => IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self (f := x) i)
  obtain ⟨y, z, k⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image fun i => (⟨_, m i⟩ : IntermediateField.adjoin ℚ (.range x)))
  refine ⟨_, y.natAbs ^ 2, this, pow_pos (Int.natAbs_pos.2 z) 2, fun i => ⟨m i, ?_⟩⟩
  rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, sq, Int.cast_mul, mul_assoc]
  exact (isIntegral_intCast y).mul (by simpa using map_isIntegral_int (IntermediateField.val _) (k _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
theorem gram_bound_iff_conjugate_norm_bound (z : r ≠ 0) {x : ℂ} : x ∈ NumberFieldGenerationBounds ℂ r ↔ ∀ V : ValuationSubring ℂ, (r : ℂ)⁻¹ ∈ V → x ∈ V := by
  have z' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine ⟨fun ⟨k, h⟩ V i => by simpa [z] using mul_mem (pow_mem i k) (InvariantOrthogonalityConditions.exists_monic_of_mem_valuation_subrings V h), fun h => ?_⟩
  letI := (IsLocalization.Away.lift (S := Localization.Away (r : ℤ)) (r : ℤ) (g := algebraMap ℤ ℂ) (by simpa using z)).toAlgebra
  haveI := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := Localization.Away (r : ℤ)) (A := ℂ) (RingHom.ext_int _ _)
  obtain ⟨⟨_, k, rfl⟩, q⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (.powers (r : ℤ)) x
    (dist_le_of_observable_family_close.T.is_integral_of_mem_all_valuation_subrings_1 (R := Localization.Away (r : ℤ)) fun V i => h V (by
      have := congrArg (algebraMap _ ℂ) (IsLocalization.Away.mul_invSelf (S := Localization.Away (r : ℤ)) (r : ℤ))
      rw [map_mul, map_one, eq_intCast, map_intCast, Int.cast_natCast] at this
      exact eq_inv_of_mul_eq_one_right this ▸ i _))
  exact ⟨k, by simpa [Submonoid.smul_def] using q⟩
theorem coordinate_mem_generation_bounds {D : IsHypersurfacePresentation} {j α} (h : WeightedPullbackData D D (r ^ j) α) (i k) : intermediate_field_of_polynomial_hypotheses α i k ∈ NumberFieldGenerationBounds ℂ r := let ⟨_, _, _, _, q⟩ := h.2.2; ⟨j, by
  convert isIntegral_intCast (B := ℂ) (((r ^ j : ℕ) * α i k).num) using 1
  rw [← Rat.cast_intCast, Rat.coe_int_num_of_den_eq_one (q i k).1]; simp⟩
theorem exists_common_valuation_multiplier (V : ValuationSubring ℂ) {N : ℕ} {a b c d : ℂ} (e : a * d - b * c = 1) (h : ∀ i j, N ^ 2 * fin_100 a b c d i j ∈ V) :
    N * a ∈ V ∧ N * b ∈ V ∧ N * c ∈ V ∧ N * d ∈ V ∧ (a ≠ 0 ∧ N / a ∈ V ∨ c ≠ 0 ∧ N / c ∈ V) := by
  have s : ∀ x : ℂ, N ^ 2 * x ^ 2 ∈ V → N * x ∈ V := fun x q => (V.valuation_le_one_iff _).1 ((pow_le_one_iff_of_nonneg zero_le' two_ne_zero).1
    (by rwa [← map_pow, mul_pow, V.valuation_le_one_iff]))
  have p := s b (by simpa [fin_100] using h 0 2)
  have q := s d (h 2 2)
  refine ⟨s a (h 0 0), p, s c (by simpa [fin_100] using h 2 0), q, (le_total (V.valuation c) (V.valuation a)).imp (fun l => ?_) fun l => ?_⟩ <;>
    obtain ⟨t, rfl⟩ := (V.valuation_le_iff _ _).1 l
  · have z : a ≠ 0 := fun z => by simp [z] at e
    exact ⟨z, by convert sub_mem q (mul_mem p t.2) using 1; field_simp; linear_combination -N * e⟩
  · have z : c ≠ 0 := fun z => by simp [z] at e
    exact ⟨z, by convert sub_mem (mul_mem q t.2) p using 1; field_simp; linear_combination -N * e⟩

variable {D : IsHypersurfacePresentation} {𝔱 : RootCorootAxioms D.n} (ρ : ArithmeticProjectorData D 𝔱)
abbrev exists_bounded_analytic_order : transform_compatible D.n ℂ := ρ.ω.map Int.cast
structure LocalConjugateCompatibility where
  P : Fin ρ.r → Matrix (Fin D.n) (Fin 3) ℂ
  Q : Fin ρ.r → Matrix (Fin 3) (Fin D.n) ℂ
  alg : ∀ σ i j, P σ i j ∈ Alg_100 ∧ Q σ j i ∈ Alg_100
  exists_coordinate_slice_degree_lt_three : ∑ σ, P σ * Q σ = 1
  qp : ∀ σ τ, Q σ * P τ = if σ = τ then 1 else 0
  exists_integral_commutator_expansion : ∀ σ τ x, ad D.L ℂ (P σ *ᵥ x) * P τ = if σ = τ then P τ * le_sub_inv_mul_of_margin x else 0
  om : ∀ σ, exists_bounded_analytic_order ρ * P σ = ρ.a σ • P σ
  tor : ∀ σ, (P σ).col 1 ∈ exists_uniform_bound_of_small_sq_integral 𝔱
theorem exists_rational_coordinate_family : Nonempty (LocalConjugateCompatibility ρ) := by
  have o := ρ.exists_common_valuation_denominator.2.2
  have c : ∀ x j, exists_bounded_analytic_order ρ *ᵥ ad D.L ℂ x *ᵥ ρ.e j = ρ.a j.1 • ad D.L ℂ x *ᵥ ρ.e j := fun x j => by
    rw [mulVec_mulVec, (commute_cast_adjoint ρ.exists_common_valuation_denominator.2.1 x).eq, ← mulVec_mulVec, o, mulVec_smul]
  have c0 : ∀ i j, i.1 ≠ j.1 → ad D.L ℂ (ρ.e i) *ᵥ ρ.e j = 0 := fun i j z => by
    have := c (ρ.e j) i
    rw [ad_mul_vec_eq_neg_swap, mulVec_neg, smul_neg, neg_inj, c, ← sub_eq_zero, ← sub_smul] at this
    exact (smul_eq_zero.1 this).resolve_left fun q => z (ρ.exists_common_valuation_denominator.1 (sub_eq_zero.1 q)).symm
  have wei_121 : ∀ σ, ad D.L ℂ (ρ.e (σ, 1)) *ᵥ ρ.e (σ, 0) = ρ.e (σ, 0) := fun σ => by simp [ρ.wt]
  have twm_100 : ∀ σ, ad D.L ℂ (ρ.e (σ, 1)) *ᵥ ρ.e (σ, 2) = -ρ.e (σ, 2) := fun σ => by simp [ρ.wt]; module
  have al : ∀ i j, ρ.e i j ∈ Alg_100 := fun i j => mem_algebraicClosure_iff.2 (ρ.alg i j)
  choose μ μ1 mu_ne_zero μ2 using fun σ => show ∃ μ ∈ Alg_100, μ ≠ 0 ∧ ad D.L ℂ (ρ.e (σ, 0)) *ᵥ ρ.e (σ, 2) = μ • ρ.e (σ, 1) by
    obtain ⟨μ, q⟩ : ∃ μ : ℂ, ad D.L ℂ (ρ.e (σ, 0)) *ᵥ ρ.e (σ, 2) = μ • ρ.e (σ, 1) := ⟨ρ.e.repr _ (σ, 1), ρ.e.ext_elem fun ⟨τ, i⟩ => by
      obtain rfl | z := eq_or_ne τ σ
      · obtain rfl | z := eq_or_ne i 1
        · simp; rfl
        rw [co ρ.e (ρ.wt τ) (k := 0) (by rw [exists_section_derivative_matrix, wei_121, twm_100, mulVec_neg, add_neg_cancel, zero_smul]) (by
          fin_cases i <;> simp at z ⊢; norm_num)]
        simp [z]
      · rw [co ρ.e o (c _ _) (ρ.exists_common_valuation_denominator.1.ne z)]; simp [z]⟩
    obtain ⟨k, z⟩ := Function.ne_iff.1 (ρ.e.ne_zero (σ, 1))
    refine ⟨μ, (eq_div_iff z).2 (congrFun q k).symm ▸ div_mem (sum_mem (t := .univ) fun j _ => Alg_100.mul_mem (ad_mem_matrix_of_entries_mem (L := D.L) (O := Alg_100.toSubring)
      (al (σ, 0)) k j) (al (σ, 2) j))
      (al _ k), fun m => ρ.e.ne_zero (σ, 0) (eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem) (dotProduct_eq_zero _ fun y => ?_)), q⟩
    rw [dotProduct_comm, scaled_pairing_comm, ← ρ.e.sum_repr y, mulVec_sum, dotProduct_sum]
    refine Finset.sum_eq_zero fun ⟨τ, i⟩ _ => ?_
    rw [mulVec_smul, dotProduct_smul, ← wei_121, ad_mul_vec_eq_neg_swap, neg_dotProduct, ad_skew_adjoint, neg_neg]
    obtain rfl | z := eq_or_ne σ τ
    · fin_cases i
      · simp [ad_mul_vec_self_1]
      · simp [ad_mul_vec_eq_neg_swap (ρ.e (σ, 0)), mulVec_neg, ← ad_skew_adjoint, ad_mul_vec_self_1, -neg_eq_zero, -mulVec_mulVec]
      · simp [q, m]
    · simp [c0 (σ, 0) (τ, i) z]
  obtain ⟨e, s, he, s0, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ : ∃ (e : Module.Basis (Fin ρ.r × Fin 3) ℂ _) (s : _ → ℂ), (∀ i, e i = s i • ρ.e i) ∧ (∀ σ, s (σ, 0) = 1) ∧
      (∀ σ, s (σ, 1) = 1) ∧ (∀ σ, s (σ, 2) * μ σ = 2) ∧ ∀ i, s i ∈ Alg_100 := ⟨_, fun i => if i.2 = 2 then 2 / μ i.1 else 1,
    Module.Basis.isUnitSMul_apply fun i => by split_ifs <;> simp [mu_ne_zero], by simp, by simp, by simp [mu_ne_zero], fun i => by
      dsimp only; split_ifs; exacts [div_mem (ofNat_mem _ 2) (μ1 _), one_mem _]⟩
  have b := (Pi.basisFun ℂ _).toMatrix_mul_toMatrix_flip e
  have b' := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have hb : ∀ i j, (Pi.basisFun ℂ _).toMatrix e i j = e j i := fun _ _ => rfl
  generalize (Pi.basisFun ℂ _).toMatrix e = B, e.toMatrix (Pi.basisFun ℂ _) = C at b b' hb
  have normalized_inverse_data_of_eval : ∀ i j, B i j ∈ Alg_100 := fun i j => by rw [hb, he]; exact mul_mem (mul_vec_eq_zero_of_det_ne_zero _) (al _ _)
  obtain ⟨π, p⟩ := (Algebra.linearMap Alg_100 ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have : B * C.map (fun x => (π x).1) = 1 := Matrix.ext fun i j => by
    have := congrArg (fun x => (π x).1) (show ∑ k, (⟨_, normalized_inverse_data_of_eval i k⟩ : Alg_100) • C k j = algebraMap Alg_100 ℂ ((1 : transform_compatible _ Alg_100) i j) from
      (zpow_mul_mem_padic_int_iff b i j).trans (by simp [one_apply, apply_ite]))
    simp only [show ∀ x : Alg_100, π (algebraMap Alg_100 ℂ x) = x from LinearMap.congr_fun p] at this
    simpa [mul_apply, one_apply, apply_ite Subtype.val] using this
  replace this : C = C.map fun x => (π x).1 := by simpa [← Matrix.mul_assoc, b'] using congrArg (C * ·) this.symm
  have v : ∀ σ x, B.submatrix id (σ, ·) *ᵥ x = ∑ j, x j • e (σ, j) := fun σ x => funext fun i => by
    simp [mulVec, dotProduct, hb, mul_comm]
  refine ⟨fun σ => B.submatrix id (σ, ·), fun σ => C.submatrix (σ, ·) id, fun σ i j => ⟨normalized_inverse_data_of_eval _ _, Set.mem_of_eq_of_mem (zpow_mul_mem_padic_int_iff this _ _) (π _).2⟩,
    Matrix.ext fun i j => ?_, fun σ τ => Matrix.ext fun i j => (zpow_mul_mem_padic_int_iff b' (σ, i) (τ, j)).trans ?_, fun σ τ x => mulVec_injective
      (funext fun y => ?_), fun σ => mulVec_injective (funext fun y => ?_), fun σ => ?_⟩
  · simp [← b, Matrix.sum_apply, mul_apply, Fintype.sum_prod_type]
  · split_ifs with q <;> simp [q, one_apply]
  · rw [← mulVec_mulVec, v, v]
    split_ifs with q
    · subst q
      simp only [← mulVec_mulVec, v, alternating_matrix_mul_vec, Fin.sum_univ_three, he, s0, s1, one_smul, ad_add_3, ad_smul_of_comm_ring, add_mulVec, mulVec_add, smul_mulVec,
        mulVec_smul, ad_mul_vec_self_1, ad_mul_vec_eq_neg_swap (ρ.e (σ, 0)) (ρ.e (σ, 1)), ad_mul_vec_eq_neg_swap (ρ.e (σ, 2)) (ρ.e (σ, 1)), ad_mul_vec_eq_neg_swap (ρ.e (σ, 2)) (ρ.e (σ, 0)), wei_121, twm_100, μ2]
      simp only [cons_val, cons_val_zero, cons_val_one, ← s2 σ]
      module
    · simp [ad_sum_1, ad_smul_of_comm_ring, he, sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul, c0 (σ, _) (τ, _) q]
  · rw [← mulVec_mulVec]; simp [v, smul_mulVec, mulVec_sum, mulVec_smul, he, o, Finset.smul_sum, smul_comm (ρ.a σ)]
  · convert ρ.tor σ using 1
    exact funext fun i => by simp [hb, he, s1]

namespace LocalConjugateCompatibility
variable {ρ} (t : LocalConjugateCompatibility ρ) {z : transform_compatible D.n ℂ}
theorem ext {ι : Type} {A B : Matrix ι (Fin D.n) ℂ} (h : ∀ σ, A * t.P σ = B * t.P σ) : A = B := by
  rw [← A.mul_one, ← B.mul_one, ← t.exists_coordinate_slice_degree_lt_three]; simp only [Matrix.mul_sum, ← Matrix.mul_assoc, h]
theorem bracket_quadratic_form_le (σ) : t.Q σ * t.P σ = 1 := (t.qp σ σ).trans (if_pos rfl)
theorem eval_sum_elim_eq_algebra_map_mul (h : Commute (exists_bounded_analytic_order ρ) z) (σ) : z * t.P σ = t.P σ * (t.Q σ * z * t.P σ) := by
  rw [← (z * t.P σ).one_mul, ← t.exists_coordinate_slice_degree_lt_three, Matrix.sum_mul, Finset.sum_eq_single σ (fun τ _ q => ?_) (by simp)]
  · simp only [Matrix.mul_assoc]
  have : t.Q τ * exists_bounded_analytic_order ρ = ρ.a τ • t.Q τ := t.ext fun υ => by
    rw [Matrix.mul_assoc, t.om, Matrix.mul_smul, Matrix.smul_mul, t.qp]; split_ifs with c <;> simp [c]
  have : (ρ.a τ - ρ.a σ) • (t.Q τ * (z * t.P σ)) = 0 := by
    rw [sub_smul, ← Matrix.smul_mul, ← this, Matrix.mul_assoc, ← Matrix.mul_assoc _ z, h.eq, Matrix.mul_assoc z, t.om]; simp
  rw [Matrix.mul_assoc, (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (ρ.exists_common_valuation_denominator.1.ne q)), Matrix.mul_zero]
theorem inj {σ} {ι : Type} {A B : Matrix (Fin 3) ι ℂ} (h : t.P σ * A = t.P σ * B) : A = B := by
  simpa [← Matrix.mul_assoc, t.bracket_quadratic_form_le] using congrArg (t.Q σ * ·) h
theorem exists_common_valuation_denominator (h : ∀ x, Commute z (ad D.L ℂ x)) (σ) : ∃ l : ℂ, z * t.P σ = l • t.P σ := by
  have c : Commute (exists_bounded_analytic_order ρ) z := analytic_matrix_data.MatrixNorms.ind_102.commute_local_parameter_pow (fun x => (commute_cast_adjoint ρ.exists_common_valuation_denominator.2.1 x).symm) fun x => (h x).symm
  have b := t.eval_sum_elim_eq_algebra_map_mul c σ
  generalize t.Q σ * z * t.P σ = M at b
  have q := fun k => zpow_mul_mem_padic_int_iff (show M * le_sub_inv_mul_of_margin (Pi.single k 1) = le_sub_inv_mul_of_margin (Pi.single k 1) * M from t.inj (σ := σ) (by
    simp only [← Matrix.mul_assoc, ← b, ← (t.exists_integral_commutator_expansion σ σ _).trans (if_pos rfl)]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← (t.exists_integral_commutator_expansion σ σ _).trans (if_pos rfl), ← Matrix.mul_assoc, (h _).eq, Matrix.mul_assoc]))
  have a := And.intro (q 1) (q 0)
  simp [le_sub_inv_mul_of_margin, mul_apply, Fin.sum_univ_three, Fin.forall_fin_succ, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at a
  refine ⟨M 0 0, b.trans ((congrArg _ (?_ : M = M 0 0 • 1)).trans (by simp))⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> grind
include t in
theorem adjoint_commutator_estimate (p : r.Prime) (q : r ≠ 3) {d α} (h : WeightedPullbackData D D d α) (e : Eqv r 3 α 1) : Commute (exists_bounded_analytic_order ρ) (intermediate_field_of_polynomial_hypotheses α) := by
  obtain ⟨-, a, β, -, b, b', -⟩ := h
  obtain ⟨u, hu⟩ : ∃ u : (transform_compatible D.n ℂ)ˣ, u = intermediate_field_of_polynomial_hypotheses α := ⟨Units.map (Rat.castHom ℂ).mapMatrix.toMonoidHom ⟨α, β, b', b⟩, rfl⟩
  have a : ∀ k : ℕ, SurjectiveParabolicLieEndomorphism D.L (u ^ k).1 := fun k => Nat.rec (fun x => by simp) (fun k i => pow_succ u k ▸ i.mul (hu ▸ parabolic_lie_automorphism_map (Rat.castHom ℂ) a.1)) k
  obtain ⟨i, j, l, c⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => (u ^ k).1 * exists_bounded_analytic_order ρ * (u ^ k)⁻¹.1) (fun k => by
    intro σ
    obtain ⟨l, c⟩ := t.exists_common_valuation_denominator (z := (u ^ k).1 * exists_bounded_analytic_order ρ * (u ^ k)⁻¹.1) (fun x => by
      have := (a k).adjoint_matrix_eq (u ^ k).mul_inv ((u ^ k)⁻¹.1 *ᵥ x)
      rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
      rw [this]
      exact (commute_cast_adjoint ρ.exists_common_valuation_denominator.2.1 _).map (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct (u ^ k)))) σ
    refine ⟨l, Module.End.hasEigenvalue_of_hasEigenvector (x := ((u ^ k)⁻¹.1 * t.P σ) *ᵥ 1) ⟨Module.End.mem_eigenspace_iff.2 ?_, fun z => ?_⟩, c.symm⟩
    · rw [toLin'_apply, mulVec_mulVec, ← smul_mulVec, ← Matrix.mul_smul, ← c]; simp only [← Matrix.mul_assoc, Units.inv_mul, one_mul]
    · have := congrArg ((t.Q σ * (u ^ k).1) *ᵥ ·) z
      simp only [mulVec_mulVec, ← Matrix.mul_assoc, mulVec_zero] at this
      rw [Matrix.mul_assoc _ (u ^ k).1, Units.mul_inv, Matrix.mul_one, t.bracket_quadratic_form_le, one_mulVec] at this
      exact one_ne_zero this)
    ((Set.Finite.pi' fun σ => (Module.End.finite_hasEigenvalue (toLin' (exists_bounded_analytic_order ρ))).image (· • t.P σ)).preimage
      (f := fun (z : transform_compatible D.n ℂ) σ => z * t.P σ) fun _ _ _ _ q => t.ext (congrFun q))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt l
  replace c : Commute (exists_bounded_analytic_order ρ) (u ^ (j + 1)).1 := show _ = _ by
    have := congrArg (fun M => (u ^ i)⁻¹.1 * M * (u ^ (i + j + 1)).1) c
    simpa only [mul_assoc, add_assoc, pow_add u i, Units.val_mul, Units.inv_mul_cancel_left, _root_.mul_inv_rev, Units.inv_mul, mul_one] using this
  obtain ⟨k, A, e⟩ := e
  obtain ⟨s, w⟩ : (3 : ℤ) ∣ (r ^ 2) ^ k - 1 ^ k := .trans (by
    have := mt (Nat.prime_dvd_prime_iff_eq Nat.prime_three p).1 q.symm
    obtain ⟨s, w | w⟩ : ∃ s : ℤ, r = 3 * s + 1 ∨ r = 3 * s + 2 := ⟨r / 3, by omega⟩
    exacts [⟨3 * s ^ 2 + 2 * s, by rw [w]; ring⟩, ⟨3 * s ^ 2 + 4 * s + 1, by rw [w]; ring⟩]) (sub_dvd_pow_sub_pow _ 1 k)
  have : 1 + 3 * (Int.castRingHom ℂ).mapMatrix (s • 1 + r ^ k • A) = ((r : ℂ) ^ 2) ^ k • intermediate_field_of_polynomial_hypotheses α := Matrix.ext fun i j => by
    have e := congrArg (Rat.cast : ℚ → ℂ) (zpow_mul_mem_padic_int_iff e i j)
    have w := congrArg (Int.cast : ℤ → ℂ) w
    rw [show ∀ B : transform_compatible D.n ℂ, 3 * B = (3 : ℕ) • B from fun B => by simp]
    simp only [RingHom.mapMatrix_apply, map_apply, Matrix.add_apply, Matrix.smul_apply]
    by_cases c : i = j <;> simp [c, one_apply] at e w ⊢
    exacts [by linear_combination -w - r ^ k * e, by linear_combination -r ^ k * e]
  have c := exists_uniform_valuation_bound_of_is_algebraic (w := exists_bounded_analytic_order ρ) (map_isIntegral_int ((Int.castRingHom ℂ).mapMatrix (m := Fin D.n)) (Matrix.isIntegral (s • 1 + r ^ k • A))) j.succ_pos (by
    rw [this, smul_pow, ← hu]; exact c.smul_right _)
  rw [this] at c
  exact (Commute.smul_right_iff₀ (by simp [p.ne_zero])).1 c
theorem height_estimate_of_quartic_duplication (c : Commute (exists_bounded_analytic_order ρ) z) (h : SurjectiveParabolicLieEndomorphism D.L z) (u : IsUnit z) (σ) : ∃ a b c d, a * d - b * c = 1 ∧ z * t.P σ = t.P σ * fin_100 a b c d := by
  have b := t.eval_sum_elim_eq_algebra_map_mul c σ
  generalize t.Q σ * z * t.P σ = M at b
  obtain ⟨a, b', c, d, e, rfl⟩ := exists_det_one_parameters (M := M) (fun x => t.inj (σ := σ) (by
    simp only [← Matrix.mul_assoc, ← b, ← (t.exists_integral_commutator_expansion σ σ _).trans (if_pos rfl)]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← (t.exists_integral_commutator_expansion σ σ _).trans (if_pos rfl), ← Matrix.mul_assoc, h, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc, b])) fun q => by
    have := congrArg (fun A => (t.Q σ * (z⁻¹ * A)) *ᵥ Pi.single 0 1) b
    simp only [nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det z).1 u), t.bracket_quadratic_form_le] at this
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mulVec_mulVec, mulVec_single_one M, q] at this
    simpa using congrFun this 0
  exact ⟨a, b', c, d, e, b⟩
end LocalConjugateCompatibility

section
variable {c : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {D₁ : IsHypersurfacePresentation} {h_arg_2064 : RootCorootAxioms D₁.n} {φ z} (f : IntegralMatrixWitness c 𝔱 U D₁ h_arg_2064 φ z)
include f
theorem exists_simple_lie_retract (x) : φ.map (Int.cast : ℤ → ℂ) * ad D₁.L ℂ x = ad D.L ℂ (φ.map (Int.cast : ℤ → ℂ) *ᵥ x) * φ.map (Int.cast : ℤ → ℂ) := by
  convert log_height_map_eq_scaled_finrank (Rat.castHom ℂ) f.affine_lie_morphism_of_torsion_fixed.1.lie x <;> simp [Function.comp_def]
theorem mem_adjoin_iff_exists_preimage : exists_uniform_bound_of_small_sq_integral U = LinearMap.range (φ.map (Int.cast : ℤ → ℂ)).mulVecLin := by
  have e : ∀ x, block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (φ *ᵥ x))) = φ.map (Int.cast : ℤ → ℂ) *ᵥ (Int.castRingHom ℂ ∘ x) := fun x =>
    (funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]).trans (aeval_preserves_congruence (Int.castRingHom ℂ) φ x).symm
  refine le_antisymm (Submodule.span_le.2 ?_) ((range_mulVecLin _).trans_le (Submodule.span_le.2 ?_))
  · rintro _ ⟨x, h, rfl⟩
    obtain ⟨d, A, -, p, q, -⟩ := fib_100.exists_common_denominator_pair x x
    obtain ⟨y, rfl⟩ := (f.affine_lie_morphism_of_torsion_fixed.2.2 A).1 (q ▸ U.smul_mem _ h)
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 p.ne' : (d : ℂ) ≠ 0)).1 ⟨_, (e y).symm.trans (funext fun i => by simp [q, block_mem_lie_algebra_iff, cartier_operator_of_perfect_field])⟩
  · rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨_, (f.affine_lie_morphism_of_torsion_fixed.2.2 _).2 ⟨Pi.single i 1, rfl⟩, funext fun j => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]⟩
theorem complexified_witness_commutes (transformed_chart_value : analytic_regularity_1) (matrix_transform_bound_mono_1 : intermediate_field_valuation_bounds_1) (p : r.Prime) (q : r ≠ 3) : ∃ (K : BoundedLieFiltration) (d : ℕ), FiniteDimensional ℚ K ∧ 0 < d ∧ ∀ α, bounded_hypersurface_transform D₁ r 3 α →
    ∃ g ∈ BoundedCentralizerWitness D.L (exists_uniform_bound_of_small_sq_integral U), g * φ.map (Int.cast : ℤ → ℂ) = φ.map (Int.cast : ℤ → ℂ) * intermediate_field_of_polynomial_hypotheses α ∧ has_normalized_inverse_data K.toSubring 1 g ∧ has_normalized_inverse_data (NumberFieldGenerationBounds ℂ r) d g := by
  obtain ⟨ρ⟩ := transformed_chart_value _ _ f.one.1
  obtain ⟨t⟩ := exists_rational_coordinate_family ρ
  obtain ⟨K, N, fd, is_compatible_lie_extension, k⟩ := den (x := fun i : Bool × _ × _ × _ => cond i.1 (t.P i.2.1 i.2.2.1 i.2.2.2) (t.Q i.2.1 i.2.2.2 i.2.2.1))
    (by rintro ⟨_ | _, i⟩; exacts [(t.alg _ _ _).2, (t.alg _ _ _).1])
  obtain ⟨F, h_finite_64, s⟩ := matrix_transform_bound_mono_1 K (N * r) fd (mul_pos is_compatible_lie_extension p.pos)
  have le : K ≤ F := fun x m => s x (pow_mem m 2) fun _ _ => ⟨x, m, rfl⟩
  refine ⟨F, ((D.n.factorial * (N ^ 3) ^ D.n) ^ 4) ^ (Finset.univ : Finset (Fin ρ.r)).card, h_finite_64, by positivity, fun α ⟨⟨j, h⟩, e⟩ => ?_⟩
  choose a b c d e w using t.height_estimate_of_quartic_duplication (t.adjoint_commutator_estimate p q h e) (parabolic_lie_automorphism_map (Rat.castHom ℂ) h.2.1.1) (let ⟨β, _, b, b', _⟩ := h.2.2
    (Units.isUnit ⟨α, β, b', b⟩).map (Rat.castHom ℂ).mapMatrix)
  obtain ⟨g, g1, g2, lift_compatibility_of_intertwining⟩ := determinant_one_coordinate_estimate (L := D.L) (W := exists_uniform_bound_of_small_sq_integral U) (P := fun σ => φ.map (Int.cast : ℤ → ℂ) * t.P σ) (fun σ τ x => by
    rw [← mulVec_mulVec, ← Matrix.mul_assoc, ← exists_simple_lie_retract f, Matrix.mul_assoc, t.exists_integral_commutator_expansion]; split_ifs <;> simp [Matrix.mul_assoc])
    (fun σ x => mem_adjoin_iff_exists_preimage f ▸ ⟨_, mulVec_mulVec x _ (t.P σ)⟩) e .univ
  have x : ∀ (O : Subring ℂ) (N : ℕ), (∀ σ i j, N * t.P σ i j ∈ O ∧ N * t.Q σ j i ∈ O) → (∀ i j, intermediate_field_of_polynomial_hypotheses α i j ∈ O) → ∀ σ,
      (∀ i, (N : ℂ) • ad D.L ℂ ((φ.map (Int.cast : ℤ → ℂ) * t.P σ).col i) ∈ O.matrix) ∧ ∀ i j, N ^ 2 * fin_100 (a σ) (b σ) (c σ) (d σ) i j ∈ O :=
    fun O N u v σ => ⟨fun i => ad_smul_of_comm_ring (N : ℂ) _ ▸ ad_mem_matrix_of_entries_mem fun j => by
      simpa using matrix_mul_entry_mem_1 (A := φ.map Int.cast) (B := (N : ℂ) • t.P σ) (fun _ _ => intCast_mem _ _) (fun i j => (u σ i j).1) j i, fun i j => by
      simpa [w, ← Matrix.mul_assoc (t.Q σ) (t.P σ), t.bracket_quadratic_form_le, ← mul_assoc, ← sq] using matrix_mul_entry_mem_1 (A := (N : ℂ) • t.Q σ) (fun i j => (u σ j i).2)
        (matrix_mul_entry_mem_1 (B := (N : ℂ) • t.P σ) v fun i j => (u σ i j).1) i j⟩
  have y := fun (V : ValuationSubring ℂ) i σ => (x V.toSubring N (fun σ i j => ⟨InvariantOrthogonalityConditions.exists_monic_of_mem_valuation_subrings V (k (true, σ, i, j)).2, InvariantOrthogonalityConditions.exists_monic_of_mem_valuation_subrings V (k (false, σ, i, j)).2⟩)
    (fun a b => (gram_bound_iff_conjugate_norm_bound p.ne_zero).1 (coordinate_mem_generation_bounds h a b) V i) σ).imp_right (exists_common_valuation_multiplier V (e σ))
  have u := lift_compatibility_of_intertwining F.toSubring 1 fun σ => by
    obtain ⟨x, m⟩ := x K.toSubring 1 (fun σ i j => by simpa using And.intro (k (true, σ, i, j)).1 (k (false, σ, i, j)).1)
      (fun _ _ => SubfieldClass.ratCast_mem K _) σ
    replace m : ∀ (s t : ℚ) i j, s * fin_100 (a σ) (b σ) (c σ) (d σ) i j + t ∈ K := fun s t i j =>
      add_mem (mul_mem (SubfieldClass.ratCast_mem K s) (by simpa using m i j)) (SubfieldClass.ratCast_mem K t)
    have s : ∀ x, x ^ 2 ∈ K → x * a σ ∈ K → x * c σ ∈ K → (1 : ℕ) * x ∈ F.toSubring := fun x x0 x1 deformed_anticommutator => mul_mem (natCast_mem _ _) (s x x0 fun V v => by
      have l := fun n : ℕ => (V.valuation_le_one_iff n).2 (natCast_mem V n)
      obtain ⟨v, v'⟩ := SiegelGeometry.ArithmeticMatrixTheory.valuation_eq_one_of_mul _ (l N) (l r) (Nat.cast_mul (α := ℂ) N r ▸ v)
      have o : ∀ a : ℂ, N * a ∈ V → a ≠ 0 ∧ N / a ∈ V → V.valuation x = V.valuation (x * a) := fun a i j => by
        simp only [← V.valuation_le_one_iff, map_mul, map_div₀, v, one_mul] at i j
        rw [map_mul, i.antisymm ((div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 j.1))).1 j.2), mul_one]
      obtain ⟨-, frame_residual, -, mixed_anticommutator_eq_scaled_delta, -, y | y⟩ := y V ((V.valuation_le_one_iff _).1 (by rw [map_inv₀, v', inv_one])) σ
      exacts [⟨_, x1, o _ frame_residual y⟩, ⟨_, deformed_anticommutator, o _ mixed_anticommutator_eq_scaled_delta y⟩])
    have e := e σ
    have a1 := s (a σ) (by simpa [fin_100] using m 1 0 0 0) (by simpa [fin_100, sq] using m 1 0 0 0) (by convert m (-2⁻¹) 0 1 0 using 1; simp [fin_100]; ring)
    have c1 := s (c σ) (by simpa [fin_100] using m 1 0 2 0) (by convert m (-2⁻¹) 0 1 0 using 1; simp [fin_100]; ring) (by simpa [fin_100, sq] using m 1 0 2 0)
    refine ⟨fun i j l => le (x i j l), a1,
      s _ (by simpa [fin_100] using m 1 0 0 2) (by simpa [fin_100, mul_comm] using m 1 0 0 1)
        (by convert m 2⁻¹ (-2⁻¹) 1 1 using 1; simp [fin_100]; linear_combination -2⁻¹ * e), c1,
      s _ (by simpa [fin_100] using m 1 0 2 2) (by convert m 2⁻¹ 2⁻¹ 1 1 using 1; simp [fin_100]; linear_combination 2⁻¹ * e)
        (by simpa [fin_100, mul_comm] using m 1 0 2 1), (ne_or_eq (a σ) 0).imp (⟨·, by simpa using a1⟩) fun z => ⟨fun z' => ?_, by simpa using c1⟩⟩
    simp [z, z'] at e
  have v : ∀ (A : transform_compatible D.n ℂ) (d : ℕ), 0 < d → (d : ℂ) • A ∈ F.toSubring.matrix → ((1 : ℕ) : ℂ) • A ∈ F.toSubring.matrix := fun A d z m => by
    simpa [smul_smul, z.ne'] using cont_diff_at_smul_fderiv_apply (F.inv_mem (natCast_mem F d)) m
  exact ⟨g, g1, t.ext fun σ => by simpa [Matrix.mul_assoc, w] using g2 σ, u.imp (v _ _ (by positivity)) (v _ _ (by positivity)),
    fun a b => (gram_bound_iff_conjugate_norm_bound p.ne_zero).2 fun V i => (lift_compatibility_of_intertwining _ N (y V i)).1 a b, fun a b => (gram_bound_iff_conjugate_norm_bound p.ne_zero).2 fun V i => (lift_compatibility_of_intertwining _ N (y V i)).2 a b⟩
end
theorem ad_mem_of_subspace_bound {U V : RootCorootAxioms n} {W : Submodule ℂ (complex_coordinate_condition n ℂ)} (h : ∀ v ∈ V, ∀ x ∈ U, block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (ad L ℚ x *ᵥ v)) ∈ W) :
    ∀ v ∈ exists_uniform_bound_of_small_sq_integral V, ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, ad L ℂ x *ᵥ v ∈ W := fun v a x b => (Submodule.span_le (p := W.comap (ad L ℂ x).mulVecLin)).2 (by
  rintro _ ⟨v, a, rfl⟩
  refine Set.mem_of_eq_of_mem (s := W) (ad_mul_vec_eq_neg_swap (L := L) x (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field v))) (W.neg_mem ((Submodule.span_le (p := W.comap (ad L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field v))).mulVecLin)).2 ?_ b))
  rintro _ ⟨x, b, rfl⟩
  change ad L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field v)) *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) ∈ W
  rw [ad_mul_vec_eq_neg_swap, complex_coordinates_of_rat, complex_coordinates_of_rat, valuation_bound_of_canonical_data, aeval_preserves_congruence, ← complex_coordinates_of_rat]; exact neg_mem (h v a x b)) a
theorem fixes_vectors_of_stabilizer {U : RootCorootAxioms D.n} {g} (h : g ∈ BoundedCentralizerWitness D.L (exists_uniform_bound_of_small_sq_integral U)) : ∀ a ∈ exists_uniform_bound_of_small_sq_integral (D.exists_common_valuation_denominator U), g *ᵥ a = a := fun a m => sub_eq_zero.1
  (sub_mem_of_ad_mem (W' := ⊥) h (by simp) a (ad_mem_of_subspace_bound (fun v a x b => by rw [mem_matrix_centralizer_iff.1 a x b]; exact funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field]) a m))
theorem exists_derivative_preimage_of_closed (transformed_chart_value : analytic_regularity_1) (matrix_transform_bound_mono_1 : intermediate_field_valuation_bounds_1) : embedded_height_eq_normalized_log_height := by
  intro D c 𝔱 U D₁ h_arg_2064 φ z r f p q
  obtain ⟨K, d, fd, d0, h⟩ := complexified_witness_commutes f transformed_chart_value matrix_transform_bound_mono_1 p q
  refine ⟨K, d, fd, d0, fun α a => ?_⟩
  obtain ⟨g, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ := h α a
  refine ⟨g, (exists_centralizer_in_adjoin g1).2.2.2, (exists_centralizer_in_adjoin g1).1, (exists_centralizer_in_adjoin g1).2.1.ne_zero, fixes_vectors_of_stabilizer g1, g2, fun i j => ⟨by simpa using lift_compatibility_of_intertwining.1 i j, ?_⟩⟩
  obtain ⟨k, a⟩ := level_subgroup_of_matrix_and_polynomial i j
  obtain ⟨l, b⟩ := polynomial_bound_of_joint_filtration i j
  exact ⟨k + l, by rw [mul_assoc]; exact InvariantOrthogonalityConditions.integral_pow_mul_of_le a le_self_add, by rw [mul_assoc]; exact InvariantOrthogonalityConditions.integral_pow_mul_of_le b le_add_self⟩

end finite_scale_index.ValuationLinearAlgebra.X
