module
public import P.ArithmeticIntegralityProperty_M26121

@[expose] public section

namespace w_arith.Roth_1.Subspace_1
open NumberField Polynomial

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

private lemma continuous_at_laurent_eval_re {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ)
    {x : Fin s → ℂ} (hx : ∀ j, x j ≠ 0) :
    ContinuousAt (fun y => (laurent_polynomial_eval c e y).re) x := by
  unfold laurent_polynomial_eval laurent_monomial
  refine Complex.continuous_re.continuousAt.comp ?_
  refine tendsto_finsetSum _ fun i _ => ?_
  refine continuousAt_const.mul ?_
  refine tendsto_finsetProd _ fun j _ => ?_
  exact (continuous_apply j).continuousAt.zpow₀ _ (Or.inl (hx j))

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

theorem continuous_intermediate_field_property : field_basis_bound_condition := by
  intro h_loc_4370 h_loc_11661 h_loc_17401 h_loc_11122 hRoot _ K _ _ σ s m D₀ h c e he hc h_loc_17422
  have eva_108 : ({x : Fin s → ℂ | all_coordinates_norm_one x}).Nonempty := ⟨fun _ => 1, fun _ => by simp⟩
  have hcont : ContinuousOn (fun x => (laurent_polynomial_eval (fun i => σ (c i)) e x).re)
      {x | all_coordinates_norm_one x} :=
    continuousOn_of_forall_continuousAt fun x hx =>
      continuous_at_laurent_eval_re _ e fun j h0 => by
        have h1 := hx j
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
  obtain ⟨xs, hxs, stable_subspace_of_commuting_span⟩ := (compact_positivity_locus s).exists_isMinOn eva_108 hcont
  rw [isMinOn_iff] at stable_subspace_of_commuting_span
  by_cases hpos : 0 ≤ (laurent_polynomial_eval (fun i => σ (c i)) e xs).re
  · exact Or.inl fun x hx => hpos.trans (stable_subspace_of_commuting_span x hx)
  right
  push Not at hpos
  refine ⟨xs, hxs, ?_⟩
  obtain ⟨A, h_mem_1346, h_le_7142, h_arg_1300⟩ := h_loc_11661 K σ s m D₀ h c e he hc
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
    obtain ⟨x, hx, h_loc_18216, h_mem_1106⟩ := h_loc_4370 s m (fun i => σ (c i)) e h_loc_17422 (positivity_threshold s D₀) t ht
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
      exact h_arg_1300 _ x hx0 (fun j => h_mem_1106 j) a
  have h_loc_23776 := h_loc_17401 (Fin s → Fin (2 * positivity_threshold s D₀)) (A.map (Polynomial.map σ))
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
  rw [polynomial_matrix_charpoly_map σ A, leadingCoeff_map_of_injective (map_injective σ σ.injective),
    coe_mapRingHom] at h_loc_23776
  obtain ⟨hH, exists_weighted_homogeneous_monic_relation⟩ := h_loc_11122 K (Fin s → Fin (2 * positivity_threshold s D₀)) (positivity_cutoff s D₀)
    (skolem_positivity_bound s m D₀ h) A h_mem_1346 h_le_7142
  have hcard : Fintype.card (Fin s → Fin (2 * positivity_threshold s D₀)) = (2 * positivity_threshold s D₀) ^ s := by simp
  rw [hcard] at hH exists_weighted_homogeneous_monic_relation
  have hp : (polynomial_matrix_charpoly A).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (polynomial_matrix_charpoly_ne_zero A)
  have uniform_points_of_torsion_orbit_sum : ((laurent_polynomial_eval (fun i => σ (c i)) e xs).re : ℂ) ≠ 0 := by exact_mod_cast hpos.ne
  have hR := hRoot K σ (polynomial_matrix_charpoly A).leadingCoeff _ hp (fun l => hH _ l) _ uniform_points_of_torsion_orbit_sum h_loc_23776
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hpos] at hR
  have hG : ((polynomial_matrix_charpoly A).leadingCoeff.natDegree + 1 : ℝ) * 3 ^ (2 * Module.finrank ℚ K *
      positivity_height_bound ((2 * positivity_threshold s D₀) ^ s) (positivity_cutoff s D₀) (skolem_positivity_bound s m D₀ h)) ≤
      (positivity_index_bound (Module.finrank ℚ K) s m D₀ h : ℝ) := by
    unfold positivity_index_bound
    push_cast
    gcongr
    exact_mod_cast exists_weighted_homogeneous_monic_relation _
  have hlo_121 : 0 < ((polynomial_matrix_charpoly A).leadingCoeff.natDegree + 1 : ℝ) * 3 ^ (2 * Module.finrank ℚ K *
      positivity_height_bound ((2 * positivity_threshold s D₀) ^ s) (positivity_cutoff s D₀) (skolem_positivity_bound s m D₀ h)) := by
    positivity
  have h1 := one_div_le_one_div_of_le hlo_121 hG
  rw [neg_div]
  linarith

end w_arith.Roth_1.Subspace_1
