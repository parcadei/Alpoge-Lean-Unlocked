import P.ModelLiftingPrinciples_M83199
import P.FgAdjoinAndIsTranscendenceBasis_M13634

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.global_abs_value_bound.MvPolynomialIntegrality_1

open Genus_1 Genus_1.OppositeUnipotentFactorization MultivariatePolynomialCoefficients

variable {R : Type} [CommRing R]

private theorem laurent_series_condition_pow {a : ℕ} {y : R⸨X⸩} (hy : laurent_series_condition a y) (p : ℕ) : laurent_series_condition (p * a) (y ^ p) := by
  induction p with
  | zero =>
    refine ⟨by simp [HahnSeries.coeff_one], fun n hn => ?_⟩
    rw [pow_zero, HahnSeries.coeff_one]
    split_ifs <;> first | rfl | omega
  | succ p ih =>
    rw [pow_succ, show (p + 1) * a = p * a + a by ring]
    exact FinsuppSpan_2.laurent_series_condition_mul ih hy

private theorem exists_coprime_linear_combination_1 {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) {n : ℕ} (hn : a * b ≤ n) :
    ∃ i k, k < a ∧ i * a + k * b = n := by
  have : NeZero a := ⟨by omega⟩
  set k := ((n : ZMod a) * ((ZMod.unitOfCoprime b hab.symm)⁻¹ : (ZMod a)ˣ)).val with hk
  have hka : k < a := ZMod.val_lt _
  have orbit_height : ((k * b : ℕ) : ZMod a) = (n : ZMod a) := by
    rw [Nat.cast_mul, hk, ZMod.natCast_zmod_val, mul_assoc]
    have : (((ZMod.unitOfCoprime b hab.symm)⁻¹ : (ZMod a)ˣ) : ZMod a) * (b : ZMod a) = 1 := by
      rw [show (b : ZMod a) = ((ZMod.unitOfCoprime b hab.symm : (ZMod a)ˣ) : ZMod a) from rfl]
      exact Units.inv_mul _
    rw [this, mul_one]
  have residue_matrix_finset_property : k * b ≤ n := by
    have : k * b ≤ (a - 1) * b := Nat.mul_le_mul_right _ (by omega)
    have : (a - 1) * b ≤ a * b := Nat.mul_le_mul_right _ (by omega)
    omega
  have hdvd : a ∣ n - k * b := (Nat.modEq_iff_dvd' residue_matrix_finset_property).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 orbit_height)
  obtain ⟨i, hi⟩ := hdvd
  exact ⟨i, k, hka, by rw [mul_comm i a, ← hi]; omega⟩

private theorem exists_integral_series_approximation {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) {y z : R⸨X⸩}
    (hy : laurent_series_condition a y) (hz : laurent_series_condition b z) (x : R⸨X⸩) :
    ∃ q : Fin a → Polynomial R, is_prime_integral_series (a * b) (x - ∑ k : Fin a, Polynomial.aeval y (q k) * z ^ (k : ℕ)) := by
  obtain ⟨p, hp⟩ := exists_prime_integral_series x
  induction p generalizing x with
  | zero => exact ⟨0, by simpa using hp.mono (Nat.zero_le _)⟩
  | succ p ih =>
    by_cases hle : p + 1 ≤ a * b
    · exact ⟨0, by simpa using hp.mono hle⟩
    obtain ⟨i, k, hk, hik⟩ := exists_coprime_linear_combination_1 ha hab (n := p + 1) (by omega)
    have hm : laurent_series_condition (p + 1) (y ^ i * z ^ k) := by
      rw [← hik]; exact FinsuppSpan_2.laurent_series_condition_mul (laurent_series_condition_pow hy i) (laurent_series_condition_pow hz k)
    set c := x.coeff (-((p + 1 : ℕ) : ℤ))
    have h_loc_23654 : is_prime_integral_series p (x - c • (y ^ i * z ^ k)) := by
      intro n hn
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
      rcases lt_or_eq_of_le (show n ≤ -((p + 1 : ℕ) : ℤ) by push_cast; omega) with hlt | heq
      · rw [hp n hlt, hm.2 n hlt, mul_zero, sub_zero]
      · rw [heq, hm.1, mul_one, sub_self]
    obtain ⟨q, hq⟩ := ih _ h_loc_23654
    refine ⟨q + Pi.single (⟨k, hk⟩ : Fin a) (Polynomial.C c * Polynomial.X ^ i), ?_⟩
    have hs : ∑ j : Fin a, Polynomial.aeval y ((q + Pi.single (⟨k, hk⟩ : Fin a)
        (Polynomial.C c * Polynomial.X ^ i) : Fin a → Polynomial R) j) * z ^ (j : ℕ) =
        ∑ j : Fin a, Polynomial.aeval y (q j) * z ^ (j : ℕ) +
          Polynomial.aeval y (Polynomial.C c * Polynomial.X ^ i) * z ^ k := by
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin a)
        (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero, zero_mul]) (by simp), Pi.single_eq_same]
    rw [hs, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
    convert hq using 1
    rw [laurent_series_smul_eq_mul]
    ring

variable {g : ℕ} {D : FixedPairDecomposition R g}

private theorem aeval_mem_of_integral_coeffs (S : Subalgebra R R⸨X⸩) {y : R⸨X⸩} (hy : y ∈ S) (p : Polynomial R) :
    Polynomial.aeval y p ∈ S := by
  have h := Polynomial.aeval_algHom_apply S.val (⟨y, hy⟩ : S) p
  rw [show S.val ⟨y, hy⟩ = y from rfl] at h
  rw [h]
  exact Subtype.prop _

private theorem interpolation_of_codimension (hD : D.theta_value_entry_nonvanishing) {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) {y z : R⸨X⸩}
    (hy : y ∈ D.ring) (hz : z ∈ D.ring) (h_loc_22616 : laurent_series_condition a y) (h_le_1494 : laurent_series_condition b z) {x : R⸨X⸩}
    (hx : x ∈ D.ring) : ∃ (q : Fin a → Polynomial R) (c : Fin (a * b + 1) → R),
      x = ∑ k : Fin a, Polynomial.aeval y (q k) * z ^ (k : ℕ) + ∑ m : Fin (a * b + 1), c m • D.f m := by
  obtain ⟨q, hq⟩ := exists_integral_series_approximation ha hab h_loc_22616 h_le_1494 x
  have hw : ∑ k : Fin a, Polynomial.aeval y (q k) * z ^ (k : ℕ) ∈ D.ring :=
    D.ring.sum_mem fun k _ => D.ring.mul_mem (aeval_mem_of_integral_coeffs D.ring hy _) (D.ring.pow_mem hz _)
  have h := laurent_basis_expansion hD (D.ring.sub_mem hx hw) hq
  rw [Finset.sum_range (fun m => (x - ∑ k : Fin a, Polynomial.aeval y (q k) * z ^ (k : ℕ)).coeff
    (-(m : ℤ)) • D.f m)] at h
  exact ⟨q, fun m => (x - ∑ k : Fin a, Polynomial.aeval y (q k) * z ^ (k : ℕ)).coeff (-(m : ℕ) : ℤ),
    by rw [← h]; ring⟩

private theorem exists_monic_integral_multiplier (hD : D.theta_value_entry_nonvanishing) {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) {y z : R⸨X⸩}
    (hy : y ∈ D.ring) (hz : z ∈ D.ring) (h_loc_22616 : laurent_series_condition a y) (h_le_1494 : laurent_series_condition b z) :
    ∃ h : Polynomial R, h.Monic ∧ ∀ x ∈ D.ring, Polynomial.aeval y h * x ∈ Algebra.adjoin R {y, z} := by
  classical
  set A := Algebra.adjoin R ({y, z} : Set R⸨X⸩)
  have hyA : y ∈ A := Algebra.subset_adjoin (by simp)
  have h_analytic_18 : z ∈ A := Algebra.subset_adjoin (by simp)
  have h_lt_62 : ∀ q : Fin a → Polynomial R, ∑ k : Fin a, Polynomial.aeval y (q k) * z ^ (k : ℕ) ∈ A :=
    fun q => A.sum_mem fun k _ => A.mul_mem (aeval_mem_of_integral_coeffs A hyA _) (A.pow_mem h_analytic_18 _)
  choose q c hqc using fun m : Fin (a * b + 1) => interpolation_of_codimension hD ha hab hy hz h_loc_22616 h_le_1494
    (D.ring.mul_mem hy (Algebra.subset_adjoin ⟨(m : ℕ), rfl⟩))
  set M : Matrix (Fin (a * b + 1)) (Fin (a * b + 1)) R := Matrix.of fun m m' => c m m'
  set ψ : Polynomial R →+* R⸨X⸩ := (Polynomial.aeval y).toRingHom
  set K := (Matrix.charmatrix M).map ψ
  set v : Fin (a * b + 1) → R⸨X⸩ := fun m => D.f m
  have polynomial_height_condition_holds_8 : ∀ m m', K m m' = (if m = m' then y else 0) - algebraMap R R⸨X⸩ (c m m') := by
    intro m m'
    simp [K, ψ, M, Matrix.charmatrix_apply, Matrix.diagonal_apply, apply_ite]
  have h_loc_7200 : ∀ m, (K.mulVec v) m = ∑ k : Fin a, Polynomial.aeval y (q m k) * z ^ (k : ℕ) := by
    intro m
    simp only [Matrix.mulVec, dotProduct, polynomial_height_condition_holds_8, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, v]
    rw [hqc m]
    simp only [laurent_series_smul_eq_mul]
    ring
  have dif_105 : ψ (Matrix.charpoly M) = K.det := by
    rw [Matrix.charpoly, RingHom.map_det]
    rfl
  have hadj : ∀ m m', K.adjugate m m' ∈ A := by
    intro m m'
    rw [show K.adjugate = ψ.mapMatrix (Matrix.charmatrix M).adjugate from
      (RingHom.map_adjugate ψ _).symm]
    exact aeval_mem_of_integral_coeffs A hyA _
  have hfm : ∀ m : Fin (a * b + 1), ψ (Matrix.charpoly M) * D.f (m : ℕ) ∈ A := by
    intro m
    have h1 : K.det • v = K.adjugate.mulVec (K.mulVec v) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congr_fun h1 m
    rw [Pi.smul_apply, smul_eq_mul] at h2
    rw [dif_105, show D.f (m : ℕ) = v m from rfl, h2]
    simp only [Matrix.mulVec, dotProduct]
    exact A.sum_mem fun m' _ => A.mul_mem (hadj m m') (by
      have := h_loc_7200 m'
      simp only [Matrix.mulVec, dotProduct] at this
      rw [this]; exact h_lt_62 _)
  refine ⟨Matrix.charpoly M, Matrix.charpoly_monic M, fun x hx => ?_⟩
  obtain ⟨q', c', hx'⟩ := interpolation_of_codimension hD ha hab hy hz h_loc_22616 h_le_1494 hx
  change ψ (Matrix.charpoly M) * x ∈ A
  rw [hx', mul_add]
  refine A.add_mem (A.mul_mem (aeval_mem_of_integral_coeffs A hyA _) (h_lt_62 _)) ?_
  rw [Finset.mul_sum]
  refine A.sum_mem fun m _ => ?_
  rw [laurent_series_smul_eq_mul, mul_left_comm]
  exact A.mul_mem (A.algebraMap_mem _) (hfm m)

private def exists_homogeneous_dot_product : MvPolynomial (Fin 2) R →ₐ[R] Polynomial (Polynomial R) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

private def exists_homogeneous_word_expansion : Polynomial (Polynomial R) →+* MvPolynomial (Fin 2) R :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private theorem iterated_polynomial_roundtrip (G : Polynomial (Polynomial R)) : exists_homogeneous_dot_product (exists_homogeneous_word_expansion G) = G := by
  have h : (exists_homogeneous_dot_product : MvPolynomial (Fin 2) R →ₐ[R] _).toRingHom.comp exists_homogeneous_word_expansion = RingHom.id _ := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
    · ext r; simp [exists_homogeneous_word_expansion, exists_homogeneous_dot_product]
    · simp [exists_homogeneous_word_expansion, exists_homogeneous_dot_product]
    · simp [exists_homogeneous_word_expansion, exists_homogeneous_dot_product]
  exact congrArg (fun φ => φ G) h

private theorem derivative_specialize_eq (G : MvPolynomial (Fin 2) R) :
    Polynomial.derivative (exists_homogeneous_dot_product G) = exists_homogeneous_dot_product (MvPolynomial.pderiv 1 G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [exists_homogeneous_dot_product]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add,
      map_mul, map_mul]
    fin_cases i <;> simp [exists_homogeneous_dot_product, MvPolynomial.pderiv_X] <;> ring

private theorem monic_of_matrix_local_bound {a b : ℕ} (ha : 0 < a) {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R}
    (hF : matrix_local_bound a b y z F) : (exists_homogeneous_dot_product F).Monic := by
  classical
  set G := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b
  have hFG : exists_homogeneous_dot_product F = Polynomial.X ^ a + (exists_homogeneous_dot_product G - Polynomial.C (Polynomial.X ^ b)) := by
    have : F = G + MvPolynomial.X 1 ^ a - MvPolynomial.X 0 ^ b := by simp only [G]; ring
    rw [this]
    simp [exists_homogeneous_dot_product]
    ring
  rw [hFG]
  refine Polynomial.monic_X_pow_add ?_
  have hG : (exists_homogeneous_dot_product G).degree < a := by
    rw [G.as_sum, map_sum]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe a)).2 ?_)
    intro m hm
    have hm1 : m 1 < a := by
      have := hF.2 m hm
      have h2 : m 1 * b < a * b := by nlinarith
      exact Nat.lt_of_mul_lt_mul_right h2
    rw [exists_homogeneous_dot_product, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine lt_of_le_of_lt ?_ (WithBot.coe_lt_coe.2 hm1)
    rw [Polynomial.algebraMap_apply, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
    exact Polynomial.degree_C_mul_X_pow_le _ _
  refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hG ?_)
  exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast ha)

private theorem rational_eval_of_projective_valuation [IsDomain R] {a : ℕ} (ha : 0 < a) {y : R⸨X⸩} (hy : laurent_series_condition a y) {p : Polynomial R}
    (hp : p ≠ 0) : Polynomial.aeval y p ≠ 0 := by
  intro h0
  set n : ℤ := -((p.natDegree * a : ℕ) : ℤ)
  have h2 : (Polynomial.aeval y p).coeff n =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (y ^ i).coeff n := by
    rw [Polynomial.aeval_eq_sum_range, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Algebra.smul_def]
    rw [HahnSeries.algebraMap_apply']
    simp
  rw [h0, HahnSeries.coeff_zero, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
    (laurent_series_condition_pow hy _).1, mul_one] at h2
  · exact (Polynomial.leadingCoeff_ne_zero.2 hp) h2.symm
  · intro i hi
    have hlt : i * a < p.natDegree * a := Nat.mul_lt_mul_of_pos_right (Finset.mem_range.1 hi) ha
    rw [(laurent_series_condition_pow hy i).2 _ (Int.neg_lt_neg (show ((i * a : ℕ) : ℤ) < ((p.natDegree * a : ℕ) : ℤ) by
      exact_mod_cast hlt)), mul_zero]

private theorem pair_eq_range_vector (y z : R⸨X⸩) : ({y, z} : Set R⸨X⸩) = Set.range ![y, z] := by
  ext w
  simp [eq_comm, or_comm]

set_option maxHeartbeats 800000 in
theorem separable_extension_lemma (hS : BoundedPolynomialPresentation) [IsDomain R] [IsIntegrallyClosed R] (hD : D.theta_value_entry_nonvanishing) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) {y z : R⸨X⸩} (hy : y ∈ D.ring) (hz : z ∈ D.ring)
    (h_loc_22616 : laurent_series_condition a y) (h_le_1494 : laurent_series_condition b z) {F : MvPolynomial (Fin 2) R} (hF : matrix_local_bound a b y z F) {x : R⸨X⸩}
    (hx : x ∈ D.ring) :
    MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 F) * x ∈ Algebra.adjoin R {y, z} := by
  classical
  obtain ⟨h, h_monic_17, hh⟩ := exists_monic_integral_multiplier hD ha hab hy hz h_loc_22616 h_le_1494
  have hdvd := fun G hG => (hS.relation R a b y z ha hb hab h_loc_22616 h_le_1494).2.2.1 F G hF hG
  have hrange : ∀ w ∈ Algebra.adjoin R ({y, z} : Set R⸨X⸩), ∃ G : MvPolynomial (Fin 2) R,
      MvPolynomial.aeval ![y, z] G = w := by
    intro w hw
    rw [pair_eq_range_vector, ← MvPolynomial.aeval_range] at hw
    exact hw
  have h_iff_13 : ∀ G : MvPolynomial (Fin 2) R, MvPolynomial.aeval ![y, z] G ∈ Algebra.adjoin R ({y, z} : Set R⸨X⸩) := by
    intro G
    rw [pair_eq_range_vector, ← MvPolynomial.aeval_range]
    exact ⟨G, rfl⟩
  let B := D.ring
  let _ : Algebra (Polynomial R) B := (Polynomial.aeval (⟨y, hy⟩ : B)).toRingHom.toAlgebra
  have hcoe : ∀ p : Polynomial R, ((algebraMap (Polynomial R) B p : B) : R⸨X⸩) = Polynomial.aeval y p :=
    fun p => Polynomial.aeval_subalgebra_coe p B ⟨y, hy⟩
  have : IsScalarTower R (Polynomial R) B := IsScalarTower.of_algebraMap_eq fun r => by
    apply Subtype.ext
    rw [hcoe, Polynomial.algebraMap_eq, Polynomial.aeval_C]
    rfl
  have exi_115 : ∀ G : MvPolynomial (Fin 2) R,
      ((Polynomial.aeval (⟨z, hz⟩ : B) (exists_homogeneous_dot_product G) : B) : R⸨X⸩) = MvPolynomial.aeval ![y, z] G := by
    intro G
    have : (B.val.comp ((Polynomial.aeval (⟨z, hz⟩ : B)).restrictScalars R)).comp exists_homogeneous_dot_product =
        MvPolynomial.aeval ![y, z] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [exists_homogeneous_dot_product, AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.restrictScalars_apply]
        simp only [Fin.zero_eta, Matrix.cons_val_zero, Polynomial.aeval_C, Subalgebra.coe_val, hcoe,
          Polynomial.aeval_X]
      · simp only [exists_homogeneous_dot_product, AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.restrictScalars_apply]
        simp
    exact DFunLike.congr_fun this G
  have h_loc_119 : ∀ G₀ : Polynomial (Polynomial R), Polynomial.aeval (⟨z, hz⟩ : B) G₀ = 0 → exists_homogeneous_dot_product F ∣ G₀ := by
    intro G₀ h0
    have h1 : MvPolynomial.aeval ![y, z] (exists_homogeneous_word_expansion G₀) = 0 := by
      rw [← exi_115, iterated_polynomial_roundtrip, h0]
      rfl
    have h2 := map_dvd exists_homogeneous_dot_product (hdvd _ h1)
    rwa [iterated_polynomial_roundtrip] at h2
  have eva_108 : ∀ p : Polynomial R, p ≠ 0 → algebraMap (Polynomial R) B p ≠ 0 := fun p hp h0 =>
    rational_eval_of_projective_valuation ha h_loc_22616 hp (by rw [← hcoe, h0]; rfl)
  have hfin : Module.Finite (Polynomial R) B := by
    refine ⟨⟨(Finset.univ.image fun k : Fin a => (⟨z ^ (k : ℕ), D.ring.pow_mem hz _⟩ : B)) ∪
      (Finset.univ.image fun m : Fin (a * b + 1) => (⟨D.f m, Algebra.subset_adjoin ⟨_, rfl⟩⟩ : B)), ?_⟩⟩
    rw [eq_top_iff]
    rintro ⟨w, hw⟩ -
    obtain ⟨q, c, hwe⟩ := interpolation_of_codimension hD ha hab hy hz h_loc_22616 h_le_1494 hw
    have eval2_smul_of_is_homogeneous : ∀ (p : Polynomial R) (u : B), ((p • u : B) : R⸨X⸩) = Polynomial.aeval y p * u := by
      intro p u
      rw [Algebra.smul_def, Subalgebra.coe_mul, hcoe]
    have heq : (⟨w, hw⟩ : B) = ∑ k : Fin a, q k • (⟨z ^ (k : ℕ), D.ring.pow_mem hz _⟩ : B) +
        ∑ m : Fin (a * b + 1), Polynomial.C (c m) • (⟨D.f m, Algebra.subset_adjoin ⟨_, rfl⟩⟩ : B) := by
      apply Subtype.ext
      show w = _
      rw [hwe]
      simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_add, eval2_smul_of_is_homogeneous, Polynomial.aeval_C,
        laurent_series_smul_eq_mul]
    rw [heq]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.subset_span ?_)) (Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    · simp
    · simp
  let K := FractionRing (Polynomial R)
  let M : Submonoid B := Algebra.algebraMapSubmonoid B (nonZeroDivisors (Polynomial R))
  let local_basis_condition := Localization M
  have h_le_5587 : M ≤ nonZeroDivisors B := by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (eva_108 p (nonZeroDivisors.ne_zero hp))
  have hinj : Function.Injective (algebraMap B local_basis_condition) := IsLocalization.injective local_basis_condition h_le_5587
  have h_loc_12461 : ∀ p : nonZeroDivisors (Polynomial R), IsUnit (algebraMap (Polynomial R) local_basis_condition p) := by
    rintro ⟨p, hp⟩
    rw [IsScalarTower.algebraMap_apply (Polynomial R) B local_basis_condition]
    exact IsLocalization.map_units local_basis_condition (⟨algebraMap (Polynomial R) B p, ⟨p, hp, rfl⟩⟩ : M)
  let σ : K →+* local_basis_condition := IsLocalization.lift h_loc_12461
  let _ : Algebra K local_basis_condition := σ.toAlgebra
  have : IsScalarTower (Polynomial R) K local_basis_condition :=
    IsScalarTower.of_algebraMap_eq fun p => (IsLocalization.lift_eq h_loc_12461 p).symm
  let φ : Polynomial K →ₐ[Polynomial R] local_basis_condition :=
    (Polynomial.aeval (algebraMap B local_basis_condition ⟨z, hz⟩)).restrictScalars (Polynomial R)
  have h_loc_229 : ∀ G₀ : Polynomial (Polynomial R), φ (G₀.map (algebraMap (Polynomial R) K)) =
      algebraMap B local_basis_condition (Polynomial.aeval (⟨z, hz⟩ : B) G₀) := by
    intro G₀
    simp only [φ, AlgHom.restrictScalars_apply]
    rw [Polynomial.aeval_map_algebraMap]
    exact Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom (Polynomial R) B local_basis_condition) _ G₀
  have h_loc_18825 : ∀ k : K, φ (Polynomial.C k) = σ k := fun k => by
    simp only [φ, AlgHom.restrictScalars_apply, Polynomial.aeval_C]
    rfl
  have hσ : ∀ p : Polynomial R, σ (algebraMap (Polynomial R) K p) =
      algebraMap B local_basis_condition (algebraMap (Polynomial R) B p) := fun p => by
    rw [IsLocalization.lift_eq, IsScalarTower.algebraMap_apply (Polynomial R) B local_basis_condition]
  have hsurj : Function.Surjective φ := by
    intro w
    obtain ⟨⟨u, ⟨_, p, hp, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M w
    obtain ⟨G, hG⟩ := hrange _ (hh u u.2)
    have h_loc_4681 : h * p ∈ nonZeroDivisors (Polynomial R) :=
      mul_mem (mem_nonZeroDivisors_of_ne_zero h_monic_17.ne_zero) hp
    have matrix_comparison_of_local_data : algebraMap (Polynomial R) K (h * p) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors h_loc_4681
    refine ⟨(exists_homogeneous_dot_product G).map (algebraMap (Polynomial R) K) *
      Polynomial.C (algebraMap (Polynomial R) K (h * p))⁻¹, ?_⟩
    have h_loc_17460 : Polynomial.aeval (⟨z, hz⟩ : B) (exists_homogeneous_dot_product G) = algebraMap (Polynomial R) B h * u := by
      apply Subtype.ext
      rw [exi_115, hG, Subalgebra.coe_mul, hcoe]
    have hinv : σ (algebraMap (Polynomial R) K (h * p))⁻¹ * (algebraMap B local_basis_condition (algebraMap (Polynomial R) B h) *
        algebraMap B local_basis_condition (algebraMap (Polynomial R) B p)) = 1 := by
      rw [← map_mul, ← map_mul, ← hσ, ← map_mul, inv_mul_cancel₀ matrix_comparison_of_local_data, map_one]
    rw [map_mul, h_loc_229, h_loc_18825, h_loc_17460, eq_comm, IsLocalization.mk'_eq_iff_eq_mul, map_mul]
    linear_combination (-(algebraMap B local_basis_condition u)) * hinv
  set f := (exists_homogeneous_dot_product F).map (algebraMap (Polynomial R) K)
  have hF0 : Polynomial.aeval (⟨z, hz⟩ : B) (exists_homogeneous_dot_product F) = 0 := by
    apply Subtype.ext
    rw [exi_115, hF.1]
    rfl
  have exists_det_difference_representation : RingHom.ker φ.toRingHom = Ideal.span {f} := by
    apply le_antisymm
    · intro G hG
      rw [RingHom.mem_ker] at hG
      obtain ⟨c, hc, combine_polynomial_atlases⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial R)) G
      set G₀ := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial R)) G
      have h0 : Polynomial.aeval (⟨z, hz⟩ : B) G₀ = 0 := by
        apply hinj
        rw [← h_loc_229, combine_polynomial_atlases, map_smul]
        rw [show φ G = 0 from hG, smul_zero, map_zero]
      obtain ⟨Q, hQ⟩ := h_loc_119 G₀ h0
      have hcu : IsUnit (Polynomial.C (algebraMap (Polynomial R) K c)) :=
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc).isUnit.map Polynomial.C
      rw [Ideal.mem_span_singleton, ← hcu.dvd_mul_left]
      refine ⟨Q.map (algebraMap (Polynomial R) K), ?_⟩
      rw [← Polynomial.algebraMap_apply, ← Algebra.smul_def, ← combine_polynomial_atlases, hQ, Polynomial.map_mul]
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
      change φ f = 0
      rw [h_loc_229, hF0, map_zero]
  have h_monic_47 : f.Monic := (monic_of_matrix_local_bound ha hF).map _
  have hf' : ∀ i, IsIntegral (Polynomial R) (f.coeff i) := fun i => by
    rw [Polynomial.coeff_map]
    exact isIntegral_algebraMap
  have hxi : IsIntegral (Polynomial R) (algebraMap B local_basis_condition ⟨x, hx⟩) :=
    (Algebra.IsIntegral.isIntegral (R := Polynomial R) (⟨x, hx⟩ : B)).map
      (IsScalarTower.toAlgHom (Polynomial R) B local_basis_condition)
  obtain ⟨g', hg', hgi⟩ := exists_derivative_mul_eq_and_isIntegral_coeff hsurj h_monic_47 hf' exists_det_difference_representation hxi
  obtain ⟨G₁, hG₁⟩ : ∃ G₁ : Polynomial (Polynomial R), G₁.map (algebraMap (Polynomial R) K) = g' :=
    (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun n =>
      IsIntegrallyClosed.isIntegral_iff.1 (hgi n))
  rw [← hG₁, h_loc_229, Polynomial.derivative_map, h_loc_229, derivative_specialize_eq, ← map_mul] at hg'
  have h3 := congrArg Subtype.val (hinj hg')
  rw [Subalgebra.coe_mul, exi_115] at h3
  rw [show x = ((⟨x, hx⟩ : B) : R⸨X⸩) from rfl, h3, ← iterated_polynomial_roundtrip G₁, exi_115]
  exact h_iff_13 _

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.global_abs_value_bound.MvPolynomialIntegrality_1
