module
public import P.ProjectiveImageCriterion_M60333

@[expose] public section

noncomputable section
namespace w_arith.V.AffineRatioCover
open AbcStatement_1 MvPolynomial

theorem derivation_number_field_eq_zero {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L]
    (D : Derivation ℚ L L) (ι : K →+* L) (c : K) : D (ι c) = 0 := by
  have hint : IsIntegral ℚ (ι c) := (Algebra.IsIntegral.isIntegral (R := ℚ) c).map ι.toRatAlgHom
  have h0 : Polynomial.aeval (ι c) (minpoly ℚ (ι c)) = 0 := minpoly.aeval ℚ (ι c)
  have hsep : (minpoly ℚ (ι c)).Separable := (minpoly.irreducible hint).separable
  have hd := D.map_aeval (minpoly ℚ (ι c)) (ι c)
  rw [h0, map_zero] at hd
  exact (smul_eq_zero.mp hd.symm).resolve_left (hsep.aeval_derivative_ne_zero h0)

theorem derivation_eval_eq_sum_pderiv {K L σ : Type} [CommRing K] [Field L] [CharZero L] [Fintype σ] [DecidableEq σ]
    (D : Derivation ℚ L L) (ι : K →+* L) (hι : ∀ c, D (ι c) = 0) (z : σ → L) (p : MvPolynomial σ K) :
    D (eval₂ ι z p) = ∑ l, eval₂ ι z (pderiv l p) * D (z l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [hι]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
    rw [add_comm]
    congr 1
    simp [apply_ite (eval₂ ι z)]

theorem eval_homogeneous_scale_1 {K L σ : Type} [CommRing K] [CommRing L] [Fintype σ]
    {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) (ι : K →+* L) (c : L) (w : σ → L) :
    eval₂ ι (fun l => c * w l) p = c ^ d * eval₂ ι w p := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : ∑ i, s i = d := by
    have := hp (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs']
  ring

theorem det_minor_expansion {R : Type} [CommRing R] {n : ℕ} (k : Fin (n + 1)) (c : R)
    (exists_complementary_rank_minor : Fin n → Fin (n + 1) → R) :
    (Matrix.of (Fin.cons (Pi.single k c) exists_complementary_rank_minor : Fin (n + 1) → Fin (n + 1) → R)).det =
      (-1) ^ (k : ℕ) * c * (Matrix.of fun r l => exists_complementary_rank_minor r (k.succAbove l)).det := by
  rw [Matrix.det_succ_row _ 0, Finset.sum_eq_single k]
  · simp [Matrix.submatrix]
  · intro l _ hl
    simp [Pi.single_apply, hl]
  · simp

theorem det_eq_signed_minor {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i : Fin (n + 1)) (h0 : M 0 i = 1) (hs : ∀ a : Fin n, M a.succ i = 0) :
    M.det = (-1) ^ (i : ℕ) * (M.submatrix Fin.succ i.succAbove).det := by
  rw [Matrix.det_succ_column _ i, Fin.sum_univ_succ]
  simp [h0, hs]

theorem det_cons_single {R : Type} [CommRing R] {n : ℕ} (exists_complementary_rank_minor : Fin n → Fin (n + 1) → R)
    (v : Fin (n + 1) → R) (wed_100 : ∀ r, ∑ l, exists_complementary_rank_minor r l * v l = 0) (k k' : Fin (n + 1)) :
    (Matrix.of (Fin.cons (Pi.single k' 1) exists_complementary_rank_minor : Fin (n + 1) → Fin (n + 1) → R)).det * v k =
      (Matrix.of (Fin.cons (Pi.single k 1) exists_complementary_rank_minor : Fin (n + 1) → Fin (n + 1) → R)).det * v k' := by
  set A := Matrix.of (Fin.cons (Pi.single k' 1) exists_complementary_rank_minor : Fin (n + 1) → Fin (n + 1) → R) with hA
  have hAv : A.mulVec v = Pi.single 0 (v k') := by
    funext r
    refine Fin.cases ?_ (fun r => ?_) r
    · simp [hA, Matrix.mulVec, dotProduct, Pi.single_apply]
    · simp [hA, Matrix.mulVec, dotProduct, wed_100 r, Pi.single_apply, Fin.succ_ne_zero]
  have h := congrArg (fun u => (A.adjugate.mulVec u) k) hAv
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  have h_loc_12675 : A.updateRow 0 (Pi.single k 1) =
      Matrix.of (Fin.cons (Pi.single k 1) exists_complementary_rank_minor : Fin (n + 1) → Fin (n + 1) → R) := by
    ext r l
    refine Fin.cases ?_ (fun r => ?_) r
    · simp
    · simp [hA, Matrix.updateRow_ne (Fin.succ_ne_zero r)]
  rw [← h_loc_12675, ← Matrix.adjugate_apply]
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm] using h

theorem det_of_delta_rows {R : Type} [CommRing R] {n : ℕ} (z : Fin (n + 2) → R)
    (ReductionBounds : Fin n → Fin (n + 2) → R) (h0 : z 0 = 1) (hD0 : ∀ a, ReductionBounds a 0 = 0)
    (hD : ∀ a c : Fin n, ReductionBounds a c.succ.castSucc = if c = a then 1 else 0) :
    (Matrix.of (Fin.cons (Pi.single (Fin.last _) 1) (Fin.cons z ReductionBounds) : Fin (n + 2) → Fin (n + 2) → R)).det =
      (-1) ^ (n + 1) := by
  rw [det_minor_expansion, det_eq_signed_minor _ 0]
  · have h1 : ((Matrix.of fun r l => (Fin.cons z ReductionBounds : Fin (n + 1) → Fin (n + 2) → R) r
        ((Fin.last _).succAbove l)).submatrix Fin.succ (0 : Fin (n + 1)).succAbove) = 1 := by
      ext a c
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ, Fin.succAbove_last, Fin.succAbove_zero,
        hD, Matrix.one_apply]
      by_cases h : a = c
      · simp [h]
      · simp [h, Ne.symm h]
    rw [h1]
    simp
  · simp [h0]
  · intro a
    simp [hD0]

theorem weight_eq_sum_mul_matrix {R : Type} [CommRing R] {n : ℕ} (y z w : Fin (n + 2) → R) (ReductionBounds canonical_transform : Fin n → Fin (n + 2) → R)
    (c : R) (d : Fin n → R) (hz : ∀ l, z l = c * w l) (hD : ∀ a l, ReductionBounds a l = d a * w l + c * canonical_transform a l) :
    (Matrix.of (Fin.cons y (Fin.cons z ReductionBounds) : Fin (n + 2) → Fin (n + 2) → R)) =
      Matrix.of (Fin.cons (Pi.single 0 1) (Fin.cons (c • Pi.single 1 1)
        fun a => d a • Pi.single 1 1 + c • Pi.single a.succ.succ 1) : Fin (n + 2) → Fin (n + 2) → R) *
      Matrix.of (Fin.cons y (Fin.cons w canonical_transform) : Fin (n + 2) → Fin (n + 2) → R) := by
  ext r l
  rw [Matrix.mul_apply]
  refine Fin.cases ?_ (fun r => ?_) r
  · simp [Pi.single_apply]
  · refine Fin.cases ?_ (fun a => ?_) r
    · simp [Pi.single_apply, hz]
    · simp [Pi.single_apply, add_mul, Finset.sum_add_distrib, hD]

theorem det_elementary_shear {R : Type} [CommRing R] {n : ℕ} (c : R) (d : Fin n → R) :
    (Matrix.of (Fin.cons (Pi.single 0 1) (Fin.cons (c • Pi.single 1 1)
      fun a => d a • Pi.single 1 1 + c • Pi.single a.succ.succ 1) : Fin (n + 2) → Fin (n + 2) → R)).det =
      c ^ (n + 1) := by
  have bounded_field_representation_one : ∀ l : Fin (n + 1), Fin.succ l = 1 ↔ l = 0 := fun l => by
    rw [← Fin.succ_zero_eq_one, Fin.succ_inj]
  have e1 : (Matrix.of fun r l => (Fin.cons (c • Pi.single 1 1)
      fun a => d a • Pi.single 1 1 + c • Pi.single a.succ.succ 1 : Fin (n + 1) → Fin (n + 2) → R) r
        ((0 : Fin (n + 2)).succAbove l)) =
      Matrix.of (Fin.cons (Pi.single 0 c) (fun a => d a • Pi.single 0 1 + c • Pi.single a.succ 1) :
        Fin (n + 1) → Fin (n + 1) → R) := by
    ext r l
    refine Fin.cases ?_ (fun a => ?_) r
    · simp [Pi.single_apply, bounded_field_representation_one]
    · simp [Pi.single_apply, bounded_field_representation_one, Fin.succ_inj]
  have e2 : (Matrix.of fun (a : Fin n) (l : Fin n) =>
      (d a • Pi.single 0 1 + c • Pi.single a.succ 1 : Fin (n + 1) → R) ((0 : Fin (n + 1)).succAbove l)) =
      c • (1 : Matrix (Fin n) (Fin n) R) := by
    ext a l
    simp [Pi.single_apply, Matrix.one_apply, Fin.succ_ne_zero, eq_comm]
  rw [det_minor_expansion, e1, det_minor_expansion, e2, Matrix.det_smul, Matrix.det_one]
  simp only [Fin.val_zero, pow_zero, one_mul, Fintype.card_fin, mul_one]
  ring

theorem exists_algebraic_closure_specialization {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℚ R]
    [Algebra.FiniteType ℚ R] (ιR : K →+* R) (p : Ideal R) [hp : p.IsPrime] :
    ∃ ψ : R →+* AlgebraicClosure K, ψ.comp ιR = algebraMap K (AlgebraicClosure K) ∧ ∀ r ∈ p, ψ r = 0 := by
  obtain ⟨m, hm, projection_intertwines_matrix⟩ := Ideal.exists_le_maximal p hp.ne_top
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FiniteType ℚ (R ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ m) (Ideal.Quotient.mkₐ_surjective ℚ m)
  haveI : Module.Finite ℚ (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (R ⧸ m)
  letI : Algebra K (R ⧸ m) := ((Ideal.Quotient.mk m).comp ιR).toAlgebra
  haveI : IsScalarTower ℚ K (R ⧸ m) := IsScalarTower.of_algebraMap_eq fun x =>
    RingHom.congr_fun (RingHom.ext_rat _ ((algebraMap K (R ⧸ m)).comp (algebraMap ℚ K))) x
  haveI : Algebra.IsAlgebraic K (R ⧸ m) := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let φ : (R ⧸ m) →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk m), ?_, fun r hr => ?_⟩
  · ext c
    exact φ.commutes c
  · simp [Ideal.Quotient.eq_zero_iff_mem.mpr (projection_intertwines_matrix hr)]

theorem regular_differential_of_partial_deriv_condition : number_field_polynomial_hypothesis := by
  intro K _ _ P N F X hN hF hsmooth i b q
  classical
  obtain ⟨k, rfl⟩ : ∃ k, N = P.n + 3 + k := ⟨N - (P.n + 3), by omega⟩
  have h_ne_zero_259 : ∀ l, X.z l ≠ 0 := by
    intro l
    obtain ⟨c, hc⟩ := X.exists_theta_mem_mul_with_smul_identity l
    have h := P.x_ne c
    rw [X.coordinate_inl_eq_ratio, hc] at h
    exact right_ne_zero_of_mul h
  have hγ_ne : ∀ c, X.ι (X.γ c) ≠ 0 := fun c => left_ne_zero_of_mul (X.coordinate_inl_eq_ratio c ▸ P.x_ne c)
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = X.z (X.e b) := ⟨_, rfl⟩
  have h_ne_zero_1002 : c0 ≠ 0 := hc0 ▸ h_ne_zero_259 _
  obtain ⟨w, hw⟩ : ∃ w : Fin (P.n + 2) → P.K, ∀ l, w l = X.z l / c0 := ⟨_, fun _ => rfl⟩
  have hzw : ∀ l, X.z l = c0 * w l := fun l => by rw [hw]; field_simp
  have h_loc_12471 : X.z = fun l => c0 * w l := funext hzw
  have h_loc_11356 : w (X.e b) = 1 := by rw [hw, ← hc0]; exact div_self h_ne_zero_1002
  have hw0 : w 0 = c0⁻¹ := by rw [hw, X.z_zero, one_div]
  have h_mem_2114 : ∀ l, w l ∈ P.exists_chart_for_parameter_fiber b := by
    intro l
    obtain ⟨c, hc⟩ := X.exists_theta_mem_mul_with_smul_identity l
    have h1 : P.x c / P.x b ∈ P.exists_chart_for_parameter_fiber b := Algebra.subset_adjoin ⟨c, rfl⟩
    have h2 : X.ι (X.γ b / X.γ c) ∈ P.exists_chart_for_parameter_fiber b := X.algebra_map_mem_of_abs_le_one b _
    have : w l = P.x c / P.x b * X.ι (X.γ b / X.γ c) := by
      rw [hw, X.coordinate_inl_eq_ratio, X.coordinate_inl_eq_ratio, hc, map_div₀, hc0]
      field_simp [hγ_ne b, hγ_ne c, h_ne_zero_259 l, h_ne_zero_259 (X.e b)]
    rw [this]
    exact Subalgebra.mul_mem _ h1 h2
  haveI : Algebra.FiniteType ℚ (P.exists_chart_for_parameter_fiber b) :=
    (Subalgebra.fg_iff_finiteType _).mp ⟨Finset.univ.image (fun i => P.x i / P.x b), by simp [Pair.exists_chart_for_parameter_fiber]⟩
  let ιR : K →+* P.exists_chart_for_parameter_fiber b := X.ι.codRestrict (P.exists_chart_for_parameter_fiber b) (X.algebra_map_mem_of_abs_le_one b)
  let h_loc_24325 : Fin (P.n + 2) → P.exists_chart_for_parameter_fiber b := fun l => ⟨w l, h_mem_2114 l⟩
  have com_102 : ∀ p : MvPolynomial (Fin (P.n + 2)) K, ((eval₂ ιR h_loc_24325 p : P.exists_chart_for_parameter_fiber b) : P.K) = eval₂ X.ι w p := by
    intro p
    have h1 : ((P.exists_chart_for_parameter_fiber b).val.toRingHom).comp ιR = X.ι := RingHom.ext fun _ => rfl
    have h2 : (P.exists_chart_for_parameter_fiber b).val.toRingHom ∘ h_loc_24325 = w := rfl
    have := MvPolynomial.eval₂_comp_left ((P.exists_chart_for_parameter_fiber b).val.toRingHom) ιR h_loc_24325 p
    rw [h1, h2] at this
    exact this
  have h_loc_11357 : h_loc_24325 (X.e b) = 1 := Subtype.ext (by simp [h_loc_24325, h_loc_11356])
  have h_loc_4150 : eval₂ X.ι X.z F = 0 := (X.tangent_finrank_eq_trdeg_of_adjoin_eq_top _ F hF).mpr dvd_rfl
  have h_loc_4252 : eval₂ X.ι w F = 0 := by
    have h := eval_homogeneous_scale_1 hF X.ι c0 w
    rw [← h_loc_12471, h_loc_4150] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ h_ne_zero_1002)
  have h_loc_23398 : ∑ l, h_loc_24325 l * eval₂ ιR h_loc_24325 (pderiv l F) = 0 := by
    have h := congrArg (eval₂Hom ιR h_loc_24325) hF.sum_X_mul_pderiv
    simp only [map_sum, map_mul, map_nsmul, coe_eval₂Hom, eval₂_X] at h
    refine h.trans ?_
    have : eval₂ ιR h_loc_24325 F = 0 := Subtype.ext (by rw [com_102]; exact h_loc_4252)
    rw [this, smul_zero]
  obtain ⟨j, hj, h_mem_1544⟩ : ∃ j, j ≠ X.e b ∧ eval₂ ιR h_loc_24325 (pderiv j F) ∉ q.asIdeal := by
    by_contra hcon
    push_neg at hcon
    have szp_100 : ∀ l, eval₂ ιR h_loc_24325 (pderiv l F) ∈ q.asIdeal := by
      intro l
      rcases eq_or_ne l (X.e b) with rfl | hl
      · have hsum := h_loc_23398
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (X.e b)), h_loc_11357, one_mul] at hsum
        rw [eq_neg_of_add_eq_zero_left hsum]
        exact q.asIdeal.neg_mem_iff.mpr (q.asIdeal.sum_mem fun l' hl' =>
          q.asIdeal.mul_mem_left _ (hcon l' (Finset.ne_of_mem_erase hl')))
      · exact hcon l hl
    obtain ⟨ψ, h_loc_19634, h_loc_5539⟩ := exists_algebraic_closure_specialization ιR q.asIdeal
    have exists_ad_nilpotent_eigenvector_of_row_pairings := hsmooth (fun l => ψ (h_loc_24325 l)) (fun l => by
      rw [aeval_def, ← h_loc_19634]
      exact (MvPolynomial.eval₂_comp_left ψ ιR h_loc_24325 (pderiv l F)).symm.trans (h_loc_5539 _ (szp_100 l)))
    have := congrFun exists_ad_nilpotent_eigenvector_of_row_pairings (X.e b)
    simp only [h_loc_11357, map_one, Pi.zero_apply] at this
    exact one_ne_zero this
  obtain ⟨h_arg_10373, h_loc_1735⟩ := Fin.exists_succAbove_eq hj.symm
  have h_ne_zero_770 : eval₂ X.ι w (pderiv j F) ≠ 0 := by
    intro h0
    apply h_mem_1544
    have : eval₂ ιR h_loc_24325 (pderiv j F) = 0 := Subtype.ext (by rw [com_102]; exact h0)
    rw [this]
    exact q.asIdeal.zero_mem
  have tangent_size_one_of_height_axioms : (1 : P.exists_chart_for_parameter_fiber b) ∉ q.asIdeal := (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top
  let σ : Fin P.n → Fin (P.n + 2) := fun c => j.succAbove (h_arg_10373.succAbove c)
  let h_loc_23708 : Fin P.n → P.exists_chart_for_parameter_fiber b := fun c => if h_loc_24325 (σ c) ∈ q.asIdeal then h_loc_24325 (σ c) + 1 else h_loc_24325 (σ c)
  have h_loc_10601 : ∀ c, h_loc_23708 c ∉ q.asIdeal := by
    intro c
    by_cases h : h_loc_24325 (σ c) ∈ q.asIdeal
    · simp only [h_loc_23708, if_pos h]
      intro h'
      exact tangent_size_one_of_height_axioms (by simpa using q.asIdeal.sub_mem h' h)
    · simpa [h_loc_23708, if_neg h] using h
  let U : Fin P.n → P.K := fun c => (h_loc_23708 c : P.K)
  have h_ne_zero_747 : ∀ c, U c ≠ 0 := fun c h => h_loc_10601 c (by
    have : h_loc_23708 c = 0 := Subtype.ext h
    rw [this]
    exact q.asIdeal.zero_mem)
  have h_loc_16229 : ∀ a c, P.aev_100 a (U c) = P.aev_100 a (w (σ c)) := by
    intro a c
    by_cases h : h_loc_24325 (σ c) ∈ q.asIdeal <;> simp [U, h_loc_23708, h, h_loc_24325, Derivation.map_one_eq_zero]
  have h_loc_22390 : ∀ a c, P.aev_100 a (X.ι c) = 0 := fun a c => derivation_number_field_eq_zero _ _ _
  have h_loc_344 : ∀ r, ∑ l, (Fin.cons X.z (fun a l => P.aev_100 a (X.z l)) : Fin (P.n + 1) → Fin (P.n + 2) → P.K) r l *
      eval₂ X.ι X.z (pderiv l F) = 0 := by
    intro r
    refine Fin.cases ?_ (fun a => ?_) r
    · have h := congrArg (eval₂Hom X.ι X.z) hF.sum_X_mul_pderiv
      simp only [map_sum, map_mul, map_nsmul, coe_eval₂Hom, eval₂_X] at h
      simpa [h_loc_4150] using h
    · have h := derivation_eval_eq_sum_pderiv (P.aev_100 a) X.ι (h_loc_22390 a) X.z F
      rw [h_loc_4150, map_zero] at h
      simpa [mul_comm] using h.symm
  have hadj := det_cons_single (Fin.cons X.z (fun a l => P.aev_100 a (X.z l)))
    (fun l => eval₂ X.ι X.z (pderiv l F)) h_loc_344 j (Fin.last _)
  have h_ne_zero_1139 := det_of_delta_rows X.z (fun a l => P.aev_100 a (X.z l)) X.z_zero
    (fun a => by rw [X.z_zero]; exact Derivation.map_one_eq_zero _) (fun a c => X.dual c a)
  have h_loc_4295 := weight_eq_sum_mul_matrix (Pi.single j 1) X.z w (fun a l => P.aev_100 a (X.z l)) (fun a l => P.aev_100 a (w l)) c0
    (fun a => P.aev_100 a c0) hzw (fun a l => by rw [hzw l, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring)
  have h_loc_11530 := det_elementary_shear c0 (fun a => P.aev_100 a c0)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (Matrix.of fun a c => P.aev_100 a (w (σ c))).det := ⟨_, rfl⟩
  have h_loc_24057 : (Matrix.of (Fin.cons (Pi.single j 1) (Fin.cons w fun a l => P.aev_100 a (w l)) :
      Fin (P.n + 2) → Fin (P.n + 2) → P.K)).det = (-1) ^ (j : ℕ) * ((-1) ^ (h_arg_10373 : ℕ) * Δ) := by
    rw [det_minor_expansion, det_eq_signed_minor _ h_arg_10373, hΔ, mul_one]
    · congr 3
    · simp [h_loc_1735, h_loc_11356]
    · intro a
      simp [h_loc_1735, h_loc_11356, Derivation.map_one_eq_zero]
  have h_loc_1625 : P.der_117 U = (∏ c, U c)⁻¹ * Δ := by
    rw [hΔ, ← Matrix.det_transpose, ← Finset.prod_inv_distrib, ← Matrix.det_mul_column]
    unfold Pair.der_117
    congr 1
    ext c a
    simp [h_loc_16229, div_eq_inv_mul]
  have h_loc_9170 : eval₂ X.ι X.z (pderiv j F) = c0 ^ (P.n + 2 + k) * eval₂ X.ι w (pderiv j F) := by
    have h := eval_homogeneous_scale_1 (hF.pderiv (i := j)) X.ι c0 w
    rw [← h_loc_12471, show P.n + 3 + k - 1 = P.n + 2 + k by omega] at h
    exact h
  have hlo_102 : (-1 : P.K) ^ (P.n + 1) * eval₂ X.ι X.z (pderiv j F) =
      c0 ^ (P.n + 1) * ((-1) ^ (j : ℕ) * ((-1) ^ (h_arg_10373 : ℕ) * Δ)) * eval₂ X.ι X.z (pderiv (Fin.last _) F) := by
    have h := hadj
    rw [h_ne_zero_1139, h_loc_4295, Matrix.det_mul, h_loc_11530, h_loc_24057] at h
    linear_combination h
  have h_ne_zero_17 : eval₂ X.ι X.z (pderiv (Fin.last _) F) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, h_loc_9170] at hlo_102
    have : c0 ^ (P.n + 2 + k) * eval₂ X.ι w (pderiv j F) = 0 := by simpa using hlo_102
    exact mul_ne_zero (pow_ne_zero _ h_ne_zero_1002) h_ne_zero_770 this
  have hsq : ∀ m : ℕ, ((-1 : P.K) ^ m) * (-1) ^ m = 1 := fun m => by rw [← mul_pow]; norm_num
  obtain ⟨ε, hε⟩ : ∃ ε : P.K, ε = (-1) ^ (P.n + 1) * (-1) ^ (j : ℕ) * (-1) ^ (h_arg_10373 : ℕ) := ⟨_, rfl⟩
  have h_loc_6186 : ε * ε = 1 := by
    rw [hε]
    linear_combination ((-1 : P.K) ^ (j : ℕ) * (-1) ^ (j : ℕ) * (-1) ^ (h_arg_10373 : ℕ) * (-1) ^ (h_arg_10373 : ℕ)) * hsq (P.n + 1) +
      ((-1 : P.K) ^ (h_arg_10373 : ℕ) * (-1) ^ (h_arg_10373 : ℕ)) * hsq j + hsq h_arg_10373
  have hε_ne : ε ≠ 0 := fun h => by simp [h] at h_loc_6186
  have h_loc_8300 : Δ * eval₂ X.ι X.z (pderiv (Fin.last _) F) = ε * c0 ^ (k + 1) * eval₂ X.ι w (pderiv j F) := by
    apply mul_left_cancel₀ (pow_ne_zero (P.n + 1) h_ne_zero_1002)
    rw [hε]
    linear_combination (-((-1 : P.K) ^ (j : ℕ) * (-1) ^ (h_arg_10373 : ℕ))) * hlo_102 +
      ((-1 : P.K) ^ (P.n + 1) * (-1) ^ (j : ℕ) * (-1) ^ (h_arg_10373 : ℕ)) * h_loc_9170 -
      (c0 ^ (P.n + 1) * Δ * eval₂ X.ι X.z (pderiv (Fin.last _) F)) * hsq j -
      (c0 ^ (P.n + 1) * Δ * eval₂ X.ι X.z (pderiv (Fin.last _) F) * ((-1 : P.K) ^ (j : ℕ)) ^ 2) * hsq h_arg_10373
  have hneg : ∀ m : ℕ, ((-1 : P.K) ^ m) ∈ P.exists_chart_for_parameter_fiber b := fun m =>
    Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) m
  have h_loc_12483 : ∀ c, (h_loc_23708 c : P.K) * (U c)⁻¹ = 1 := fun c => mul_inv_cancel₀ (h_ne_zero_747 c)
  have hP : (∏ c, U c) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ => h_ne_zero_747 c
  refine ⟨1, fun _ => w i * w 0 ^ k * (∏ c, U c) / (ε * eval₂ X.ι w (pderiv j F)), fun _ _ => U, ?_, ?_, ?_⟩
  · intro _
    unfold Pair.chart_fiber_condition
    refine ⟨eval₂ ιR h_loc_24325 (pderiv j F), h_mem_1544, ?_⟩
    rw [com_102]
    have : eval₂ X.ι w (pderiv j F) * (w i * w 0 ^ k * (∏ c, U c) / (ε * eval₂ X.ι w (pderiv j F))) =
        w i * w 0 ^ k * (∏ c, U c) * ε := by
      rw [div_eq_mul_inv, mul_inv, inv_eq_of_mul_eq_one_right h_loc_6186]
      field_simp <;> ring
    rw [this]
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (h_mem_2114 i)
      (Subalgebra.pow_mem _ (h_mem_2114 0) _)) (Subalgebra.prod_mem _ fun c _ => (h_loc_23708 c).2)) ?_
    rw [hε]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hneg _) (hneg _)) (hneg _)
  · intro _ _ c
    show P.chart_height_condition b q (U c)
    unfold Pair.chart_height_condition Pair.chart_fiber_condition
    refine ⟨h_ne_zero_747 c, fun j' => ⟨0, ⟨1, tangent_size_one_of_height_axioms, ?_⟩, ⟨h_loc_23708 c, h_loc_10601 c, ?_⟩⟩⟩
    · rw [pow_zero, one_mul]
      exact Subalgebra.mul_mem _ (1 : P.exists_chart_for_parameter_fiber b).2 (h_loc_23708 c).2
    · simp only [pow_zero, one_mul, h_loc_12483]
      exact Subalgebra.one_mem _
  · simp only [pow_zero, div_one, Finset.univ_unique, Finset.sum_singleton, Finset.prod_singleton]
    rw [h_loc_1625, hzw i, hw0, div_eq_iff h_ne_zero_17]
    have e1 : c0⁻¹ ^ k * c0 ^ (k + 1) = c0 := by
      rw [inv_pow, pow_succ, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h_ne_zero_1002), one_mul]
    have e2 : (∏ c, U c) * (∏ c, U c)⁻¹ = 1 := mul_inv_cancel₀ hP
    have spe_100 : (ε * eval₂ X.ι w (pderiv j F))⁻¹ * (ε * eval₂ X.ι w (pderiv j F)) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero hε_ne h_ne_zero_770)
    calc c0 * w i = w i * (c0⁻¹ ^ k * c0 ^ (k + 1)) * ((∏ c, U c) * (∏ c, U c)⁻¹) *
          ((ε * eval₂ X.ι w (pderiv j F))⁻¹ * (ε * eval₂ X.ι w (pderiv j F))) := by
            rw [e1, e2, spe_100]; ring
      _ = w i * c0⁻¹ ^ k * (∏ c, U c) / (ε * eval₂ X.ι w (pderiv j F)) * (∏ c, U c)⁻¹ *
          (ε * c0 ^ (k + 1) * eval₂ X.ι w (pderiv j F)) := by rw [div_eq_mul_inv]; ring
      _ = _ := by rw [← h_loc_8300]; ring

end w_arith.V.AffineRatioCover
