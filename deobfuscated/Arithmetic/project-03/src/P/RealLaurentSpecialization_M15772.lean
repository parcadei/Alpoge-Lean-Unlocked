import P.LaurentMonomialAdd_M42016
import P.EventuallyZeroOfNonvanishingFactor_M82547
import P.LaurentMinimumCriticalPointConditionHo_M65905
import P.PolynomialMatrixBound_M50046

noncomputable section

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial

private lemma abs_skolem_sum_le {s : ℕ} (D : ℕ) {x : Fin s → ℂ} (hx : all_coordinates_norm_one x) :
    |complex_vector_weight D x| ≤ 2 * s := by
  unfold complex_vector_weight
  calc |∑ j, (x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re|
      ≤ ∑ j, |(x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin s, (2 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc |(x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re|
            ≤ ‖x j ^ (D : ℤ) + x j ^ (-(D : ℤ))‖ := Complex.abs_re_le_norm _
          _ ≤ ‖x j ^ (D : ℤ)‖ + ‖x j ^ (-(D : ℤ))‖ := norm_add_le _ _
          _ = 2 := by rw [norm_zpow, norm_zpow, hx j]; norm_num
    _ = 2 * s := by simp [mul_comm]

private lemma compact_positivity_locus (s : ℕ) : IsCompact {x : Fin s → ℂ | all_coordinates_norm_one x} := by
  have h : {x : Fin s → ℂ | all_coordinates_norm_one x} = Set.pi Set.univ (fun _ => Metric.sphere (0 : ℂ) 1) := by
    ext x
    simp [all_coordinates_norm_one]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_sphere 0 1

private lemma eval_matrix_charpoly {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ[X])
    (y u : ℂ) : ((polynomial_matrix_charpoly A).map (evalRingHom y)).eval u =
      (Matrix.of fun a b => (if a = b then y else 0) - (A a b).eval u).det := by
  have hC : (evalRingHom y).comp (C : ℂ →+* ℂ[X]) = RingHom.id ℂ := RingHom.ext fun z => by simp
  have h := RingHom.map_det ((evalRingHom u).comp (mapRingHom (evalRingHom y)))
    (Matrix.of fun a b => (if a = b then C X else 0) - (A a b).map (C : ℂ →+* ℂ[X]))
  unfold polynomial_matrix_charpoly
  simp only [RingHom.coe_comp, Function.comp_apply, coe_evalRingHom, coe_mapRingHom] at h
  rw [h]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, RingHom.coe_comp,
    Function.comp_apply, coe_evalRingHom, coe_mapRingHom]
  split_ifs <;> simp [Polynomial.map_map, hC]

private lemma polynomial_matrix_charpoly_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {ι : Type}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R[X]) :
    polynomial_matrix_charpoly (A.map (Polynomial.map f)) = (polynomial_matrix_charpoly A).map (mapRingHom f) := by
  have hC : (mapRingHom f).comp (C : R →+* R[X]) = (C : S →+* S[X]).comp f :=
    RingHom.ext fun z => by simp
  have h := RingHom.map_det (mapRingHom (mapRingHom f))
    (Matrix.of fun a b => (if a = b then C X else 0) - (A a b).map (C : R →+* R[X]))
  rw [coe_mapRingHom] at h
  unfold polynomial_matrix_charpoly
  rw [h]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp [Polynomial.map_map, hC]

private lemma polynomial_matrix_charpoly_ne_zero {R : Type} [CommRing R] [Nontrivial R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R[X]) : polynomial_matrix_charpoly A ≠ 0 := by
  have h1 : (polynomial_matrix_charpoly A).coeff 0 = (Matrix.of fun a b => (A a b).coeff 0).charpoly := by
    unfold polynomial_matrix_charpoly
    rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, RingHom.map_det]
    unfold Matrix.charpoly
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.charmatrix_apply, Matrix.diagonal_apply]
    split_ifs <;> simp [eval_map, eval₂_at_zero]
  intro h0
  have h2 := (Matrix.charpoly_monic (Matrix.of fun a b => (A a b).coeff 0)).ne_zero
  rw [← h1, h0, coeff_zero] at h2
  exact h2 rfl

private lemma charpoly_vanishes_of_eigenvector {s D : ℕ} (hD : 0 < D)
    (A : Matrix (Fin s → Fin (2 * D)) (Fin s → Fin (2 * D)) ℂ[X]) (u y : ℂ) (x : Fin s → ℂ)
    (hrel : ∀ a, ∑ b, (A a b).eval u * laurent_monomial x (exponent_of_fin D b) =
      y * laurent_monomial x (exponent_of_fin D a)) :
    ((polynomial_matrix_charpoly A).map (evalRingHom y)).eval u = 0 := by
  rw [eval_matrix_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨fun b => laurent_monomial x (exponent_of_fin D b), fun wed_100 => ?_, ?_⟩
  · have h := congrFun wed_100 (fun _ => ⟨D, by omega⟩)
    simp [exponent_of_fin, laurent_monomial] at h
  · ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply, hrel a,
      sub_self]


theorem real_laurent_specialization {R : Type} [CommRing R] {s m : ℕ} (D₀ : ℕ)
    (c : Fin m → R) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀) (σ : R →+* ℂ)
    (h_loc_17422 : ∀ x, all_coordinates_norm_one x → (laurent_polynomial_eval (fun i => σ (c i)) e x).im = 0)
    {xs : Fin s → ℂ} (hxs : all_coordinates_norm_one xs)
    (stable_subspace_of_commuting_span : ∀ x, all_coordinates_norm_one x → (laurent_polynomial_eval (fun i => σ (c i)) e xs).re ≤
      (laurent_polynomial_eval (fun i => σ (c i)) e x).re) :
    (polynomial_matrix_charpoly ((exponent_polynomial_matrix D₀ c e).map (Polynomial.map σ))).leadingCoeff.eval
      ((laurent_polynomial_eval (fun i => σ (c i)) e xs).re : ℂ) = 0 := by
  set A := exponent_polynomial_matrix D₀ c e with hA
  have hlt_101 : 0 < positivity_threshold s D₀ := by simp [positivity_threshold]
  have key : ∀ t : ℝ, 0 < t → ∃ x : Fin s → ℂ,
      (laurent_polynomial_eval (fun i => σ (c i)) e xs).re ≤ (laurent_polynomial_eval (fun i => σ (c i)) e x).re ∧
      (laurent_polynomial_eval (fun i => σ (c i)) e x).re ≤
        (laurent_polynomial_eval (fun i => σ (c i)) e xs).re + 4 * s * t ∧
      (laurent_polynomial_eval (fun i => σ (c i)) e x).im = 0 ∧
      ((polynomial_matrix_charpoly (A.map (Polynomial.map σ))).map
        (evalRingHom (laurent_polynomial_eval (fun i => σ (c i)) e x))).eval
          (1 / ((t : ℂ) * (positivity_threshold s D₀ : ℂ))) = 0 := by
    intro t ht
    obtain ⟨x, hx, h_loc_18216, h_mem_1106⟩ :=
      laurent_minimum_critical_point_condition_holds s m (fun i => σ (c i)) e h_loc_17422 (positivity_threshold s D₀) t ht
    refine ⟨x, stable_subspace_of_commuting_span x hx, ?_, h_loc_17422 x hx, ?_⟩
    · have h1 := h_loc_18216 xs hxs
      have h2 := abs_le.mp (abs_skolem_sum_le (positivity_threshold s D₀) hx)
      have h3 := abs_le.mp (abs_skolem_sum_le (positivity_threshold s D₀) hxs)
      have h4 : complex_vector_weight (positivity_threshold s D₀) xs - complex_vector_weight (positivity_threshold s D₀) x ≤ 4 * s := by
        linarith [h2.1, h3.2]
      nlinarith [mul_le_mul_of_nonneg_left h4 ht.le]
    · refine charpoly_vanishes_of_eigenvector hlt_101 _ _ _ x fun a => ?_
      have hx0 : ∀ j, x j ≠ 0 := fun j h0 => by
        have h1 := hx j
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      simpa only [Matrix.map_apply, eval_map] using
        laurent_power_relation D₀ c e he σ _ x hx0 (fun j => h_mem_1106 j) a
  exact polynomial_matrix_bound (Fin s → Fin (2 * positivity_threshold s D₀)) (A.map (Polynomial.map σ))
    ((laurent_polynomial_eval (fun i => σ (c i)) e xs).re : ℂ) fun ε hε U => by
      obtain ⟨V, hV⟩ : ∃ V : ℝ, V = |U| + 4 * s / ε + 1 := ⟨_, rfl⟩
      have h_lt_887 : 0 < V := by rw [hV]; positivity
      have h_loc_9630 : (1 : ℝ) ≤ (positivity_threshold s D₀ : ℝ) := by exact_mod_cast hlt_101
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / ((positivity_threshold s D₀ : ℝ) * V) := ⟨_, rfl⟩
      have h_lt_269 : 0 < t := by rw [ht]; positivity
      have h_loc_2115 : t * ((positivity_threshold s D₀ : ℝ) * V) = 1 := by
        rw [ht]
        field_simp
      obtain ⟨x, h1, h2, h3, h4⟩ := key t h_lt_269
      refine ⟨1 / ((t : ℂ) * (positivity_threshold s D₀ : ℂ)), laurent_polynomial_eval (fun i => σ (c i)) e x, ?_, ?_,
        h4⟩
      · have hu : 1 / ((t : ℂ) * (positivity_threshold s D₀ : ℂ)) = ((V : ℝ) : ℂ) := by
          have hV' : V = 1 / (t * (positivity_threshold s D₀ : ℝ)) := by
            field_simp
            linarith
          rw [hV']
          push_cast
          rfl
        rw [hu, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_lt_887, hV]
        have : 0 ≤ 4 * (s : ℝ) / ε := by positivity
        linarith [le_abs_self U]
      · have hfx : laurent_polynomial_eval (fun i => σ (c i)) e x =
            ((laurent_polynomial_eval (fun i => σ (c i)) e x).re : ℂ) := by
          apply Complex.ext <;> simp [h3]
        rw [hfx, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
        have h_loc_8476 : ε * (4 * s / ε) = 4 * s := by field_simp
        have h_mem_244 : 4 * (s : ℝ) < ε * V := by
          rw [hV]
          nlinarith [abs_nonneg U, mul_nonneg hε.le (abs_nonneg U)]
        have htV : t * V ≤ 1 := by
          nlinarith [mul_le_mul_of_nonneg_left h_loc_9630 (mul_pos h_lt_269 h_lt_887).le]
        nlinarith [mul_lt_mul_of_pos_right h_mem_244 h_lt_269, mul_le_mul_of_nonneg_left htV hε.le]

def exponent_sum_polynomial {S : Type} [CommRing S] {s m : ℕ} (D₀ : ℕ) (c : Fin m → S[X])
    (e : Fin m → Fin s → ℤ) : S[X] :=
  (polynomial_matrix_charpoly (exponent_polynomial_matrix D₀ c e)).leadingCoeff.trailingCoeff

theorem laurent_eliminant_ne_zero {S : Type} [CommRing S] [Nontrivial S] {s m : ℕ} (D₀ : ℕ)
    (c : Fin m → S[X]) (e : Fin m → Fin s → ℤ) : exponent_sum_polynomial D₀ c e ≠ 0 :=
  trailingCoeff_nonzero_iff_nonzero.2 (leadingCoeff_ne_zero.2 (polynomial_matrix_charpoly_ne_zero _))

private lemma continuous_laurent_eval_re {S : Type} [CommRing S] {s m : ℕ} (σ : S →+* ℂ)
    (c : Fin m → S[X]) (e : Fin m → Fin s → ℤ) :
    Continuous fun q : ℝ × {z : Fin s → ℂ // all_coordinates_norm_one z} =>
      (laurent_polynomial_eval (fun i => (c i).eval₂ σ (q.1 : ℂ)) e q.2.1).re := by
  have eva_108 : ∀ (z : {z : Fin s → ℂ // all_coordinates_norm_one z}) (j : Fin s), z.1 j ≠ 0 := fun z j h0 => by
    have h1 := z.2 j
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  unfold laurent_polynomial_eval laurent_monomial
  refine Complex.continuous_re.comp (continuous_finset_sum _ fun i _ => ?_)
  refine Continuous.mul ?_ (continuous_finset_prod _ fun j _ => ?_)
  · have h : (fun q : ℝ × {z : Fin s → ℂ // all_coordinates_norm_one z} => (c i).eval₂ σ (q.1 : ℂ)) =
        fun q => ((c i).map σ).eval (q.1 : ℂ) := by
      funext q
      rw [eval_map]
    rw [h]
    exact ((c i).map σ).continuous.comp (Complex.continuous_ofReal.comp continuous_fst)
  · exact Continuous.zpow₀ ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
      _ fun q => Or.inl (eva_108 q.2 j)

theorem real_laurent_family_estimate {S : Type} [CommRing S] [Nontrivial S] {s m : ℕ}
    (D₀ : ℕ) (c : Fin m → S[X]) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (σ : S →+* ℂ) {X₀ : ℝ}
    (h_loc_17422 : ∀ (x : ℝ) (z : Fin s → ℂ), all_coordinates_norm_one z →
      (laurent_polynomial_eval (fun i => (c i).eval₂ σ (x : ℂ)) e z).im = 0)
    (hX : ∀ x : ℝ, X₀ < x → (exponent_sum_polynomial D₀ c e).eval₂ σ (x : ℂ) ≠ 0)
    (exi_115 : ∀ᶠ x : ℝ in Filter.atTop, ∀ z : Fin s → ℂ, all_coordinates_norm_one z →
      0 ≤ (laurent_polynomial_eval (fun i => (c i).eval₂ σ (x : ℂ)) e z).re)
    {x : ℝ} (hx : X₀ < x) {z : Fin s → ℂ} (hz : all_coordinates_norm_one z) :
    0 ≤ (laurent_polynomial_eval (fun i => (c i).eval₂ σ (x : ℂ)) e z).re := by
  classical
  set F : ℝ → {z : Fin s → ℂ // all_coordinates_norm_one z} → ℝ :=
    fun x z => (laurent_polynomial_eval (fun i => (c i).eval₂ σ (x : ℂ)) e z.1).re with hF
  have hFc : Continuous (Function.uncurry F) := continuous_laurent_eval_re σ c e
  haveI : CompactSpace {z : Fin s → ℂ // all_coordinates_norm_one z} :=
    isCompact_iff_compactSpace.1 (compact_positivity_locus s)
  have eva_108 : (Set.univ : Set {z : Fin s → ℂ // all_coordinates_norm_one z}).Nonempty :=
    ⟨⟨fun _ => 1, fun _ => by simp⟩, trivial⟩
  set μ : ℝ → ℝ := fun x => sInf (F x '' Set.univ) with hμ
  have h_loc_2581 : Continuous μ := isCompact_univ.continuous_sInf hFc
  have stable_subspace_of_commuting_span : ∀ x, ∃ z₀ : {z : Fin s → ℂ // all_coordinates_norm_one z}, F x z₀ = μ x ∧ ∀ z, μ x ≤ F x z := by
    intro x
    have hK : IsCompact (F x '' Set.univ) :=
      isCompact_univ.image (hFc.comp (Continuous.prodMk_right x))
    obtain ⟨z₀, -, hz₀⟩ := hK.sInf_mem (eva_108.image _)
    exact ⟨z₀, hz₀, fun z => csInf_le hK.bddBelow ⟨z, trivial, rfl⟩⟩
  set p := (polynomial_matrix_charpoly (exponent_polynomial_matrix D₀ c e)).leadingCoeff with hp
  obtain ⟨p₁, hp₁⟩ : X ^ p.natTrailingDegree ∣ p :=
    X_pow_dvd_iff.2 fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd
  have h_loc_12824 : p₁.coeff 0 = exponent_sum_polynomial D₀ c e := by
    have h := congrArg (fun q => q.coeff p.natTrailingDegree) hp₁
    simp only [coeff_X_pow_mul', le_refl, if_true, Nat.sub_self] at h
    rw [← h]
    rfl
  set P : ℝ → ℝ → ℂ := fun x y => (p₁.map (eval₂RingHom σ (x : ℂ))).eval (y : ℂ) with h_loc_20177
  have hPc : Continuous (Function.uncurry P) := by
    have hPe : Function.uncurry P = fun q : ℝ × ℝ => ∑ k ∈ Finset.range (p₁.natDegree + 1),
        ((p₁.coeff k).map σ).eval (q.1 : ℂ) * (q.2 : ℂ) ^ k := by
      funext q
      simp only [Function.uncurry, h_loc_20177]
      rw [eval_eq_sum_range' (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))]
      simp [coeff_map, eval_map]
    rw [hPe]
    exact continuous_finset_sum _ fun k _ =>
      (((p₁.coeff k).map σ).continuous.comp (Complex.continuous_ofReal.comp continuous_fst)).mul
        ((Complex.continuous_ofReal.comp continuous_snd).pow k)
  have hP0 : ∀ x, X₀ < x → P x 0 ≠ 0 := by
    intro x hx
    simp only [h_loc_20177, Complex.ofReal_zero, ← coeff_zero_eq_eval_zero, coeff_map, h_loc_12824,
      coe_eval₂RingHom]
    exact hX x hx
  have scaled_root_bound : ∀ x, X₀ < x → μ x = 0 ∨ P x (μ x) = 0 := by
    intro x hx
    obtain ⟨z₀, hz₀, h_arg_2505⟩ := stable_subspace_of_commuting_span x
    have h := real_laurent_specialization D₀ c e he (eval₂RingHom σ (x : ℂ))
      (fun z hz => h_loc_17422 x z hz) z₀.2 (fun z hz => by
        have h1 := h_arg_2505 ⟨z, hz⟩
        rw [← hz₀] at h1
        exact h1)
    have is_unit_of_matrix_base_change : p.map (eval₂RingHom σ (x : ℂ)) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q => q.coeff p.natTrailingDegree) h0
      simp only [coeff_map, coeff_zero] at h1
      exact hX x hx h1
    rw [polynomial_matrix_charpoly_map, leadingCoeff_map_of_leadingCoeff_ne_zero _ (by
      rw [coe_mapRingHom]
      exact is_unit_of_matrix_base_change)] at h
    rw [coe_mapRingHom, ← hp, hp₁, Polynomial.map_mul, Polynomial.map_pow, map_X, eval_mul,
      eval_pow, eval_X] at h
    have hF0 : (laurent_polynomial_eval (fun i => (eval₂RingHom σ (x : ℂ)) (c i)) e z₀.1).re = μ x := hz₀
    rw [hF0] at h
    rcases mul_eq_zero.1 h with h2 | h2
    · exact Or.inl (by exact_mod_cast pow_eq_zero_iff'.1 h2 |>.1)
    · exact Or.inr h2
  have h_loc_15145 : ∀ᶠ x in Filter.atTop, 0 ≤ μ x := by
    filter_upwards [exi_115] with x hx'
    obtain ⟨z₀, hz₀, -⟩ := stable_subspace_of_commuting_span x
    rw [← hz₀]
    exact hx' _ z₀.2
  have h := eventual_root_bound h_loc_2581.continuousOn
    (fun x _ => hPc.continuousAt) hP0 scaled_root_bound h_loc_15145 hx
  obtain ⟨-, -, h_loc_17180⟩ := stable_subspace_of_commuting_span x
  exact h.trans (h_loc_17180 ⟨z, hz⟩)

theorem specialized_charpoly_leading_coeff {S : Type} [CommRing S] {s m : ℕ} (D₀ : ℕ) (c : Fin m → S[X])
    (e : Fin m → Fin s → ℤ) (j : S) :
    (exponent_sum_polynomial D₀ c e).eval j =
      ((polynomial_matrix_charpoly (exponent_polynomial_matrix D₀ (fun i => (c i).eval j) e)).coeff
        (polynomial_matrix_charpoly (exponent_polynomial_matrix D₀ c e)).natDegree).coeff
          (polynomial_matrix_charpoly (exponent_polynomial_matrix D₀ c e)).leadingCoeff.natTrailingDegree := by
  have h := map_exponent_polynomial_matrix (evalRingHom j) D₀ c e
  simp only [coe_evalRingHom] at h
  rw [← h, polynomial_matrix_charpoly_map, coeff_map, coe_mapRingHom, coeff_map, coe_evalRingHom]
  rfl

end w_arith.Roth_1.Positivity_1
