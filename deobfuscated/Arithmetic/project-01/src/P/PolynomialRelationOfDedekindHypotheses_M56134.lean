import P.NumberFieldHeightBoundCondition_M45419
import P.EvalEqNestedEval_M41531
import P.ExistsGeometricBoundOfGenerators_M94485
import P.ExistsIndependentSubfamilySpanEq_M41558

noncomputable section

open MvPolynomial

namespace w_arith.Hyperbolic_1.IntermediateFieldCoordinates

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ} {ξ : Fin n → K}
  {t : K} {Δ : MvPolynomial (Fin n) k} {Z : SeparatingFormFamily n}

omit [Field K] [Algebra k K] in
theorem nat_degree_complexify_polynomial (P : Polynomial (MvPolynomial (Fin n) k)) :
    (complexify_polynomial P).natDegree = P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective
    (MvPolynomial.map_injective _ (algebraMap k ℂ).injective) P

theorem section_eq_zero_of_small_degree (int_109 : invariant_specialization_condition ξ t Δ Z) {Q : Polynomial (MvPolynomial (Fin n) k)}
    (hQ : Q.natDegree < Z.eqn.natDegree) (h0 : eval_section_at_point ξ t Q = 0) : Q = 0 := by
  obtain ⟨-, ⟨P, hP, -, hdvd⟩, -⟩ := int_109
  rw [hP, nat_degree_complexify_polynomial] at hQ
  exact Polynomial.eq_zero_of_dvd_of_natDegree_lt ((hdvd Q).1 h0) hQ

theorem aeval_discriminant_ne_zero (int_109 : invariant_specialization_condition ξ t Δ Z) : aeval ξ Δ ≠ 0 := by
  intro h
  have hC : Polynomial.C Δ = 0 :=
    section_eq_zero_of_small_degree int_109 (by rw [Polynomial.natDegree_C]; exact Z.degree_pos)
      (by rw [eval_const_1]; exact h)
  apply Z.period_discriminant_ne_zero
  rw [int_109.1, Polynomial.C_eq_zero.1 hC, map_zero]

omit [Algebra k ℂ] in
theorem dominates_cancel_factor {κ : Type} {g : κ → K} {f D : K} (hD : D ≠ 0)
    (h : Dominates_1 k (fun l => D * g l) (f * D)) : Dominates_1 k g f := by
  intro O hO
  obtain ⟨l, hl⟩ := h O hO
  refine ⟨l, ?_⟩
  simp only [map_mul] at hl
  have wed_100 : O.valuation D ≠ 0 := by simpa using hD
  rw [mul_comm (O.valuation D)] at hl
  exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 wed_100)).1 hl

omit [Algebra k ℂ] [Field K] [Algebra k K] in
theorem norm_power_le_coordinate_sum (y : Space_1 n) (j : ℕ) :
    (1 + exists_bounded_radical_certificate y) ^ j ≤ ((n : ℝ) + 1) ^ j * ∑ l, (‖(Fin.cons 1 y : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j := by
  set a : Fin (n + 1) → ℝ := fun l => ‖(Fin.cons 1 y : Fin (n + 1) → ℂ) l‖ ^ 2 with ha
  have hsum : 1 + exists_bounded_radical_certificate y = ∑ l, a l := by
    simp [ha, Fin.sum_univ_succ, exists_bounded_radical_certificate]
  obtain ⟨l₀, -, hl₀⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have h1 : ∑ l, a l ≤ ((n : ℝ) + 1) * a l₀ := by
    have := Finset.sum_le_card_nsmul Finset.univ a (a l₀) fun l _ => hl₀ l (Finset.mem_univ l)
    simpa [nsmul_eq_mul] using this
  have h0 : 0 ≤ ∑ l, a l := Finset.sum_nonneg fun l _ => by positivity
  have h2 : a l₀ ^ j ≤ ∑ l, a l ^ j :=
    Finset.single_le_sum (f := fun l => a l ^ j) (fun l _ => by positivity) (Finset.mem_univ l₀)
  rw [hsum]
  calc (∑ l, a l) ^ j ≤ (((n : ℝ) + 1) * a l₀) ^ j := pow_le_pow_left₀ h0 h1 j
    _ = ((n : ℝ) + 1) ^ j * a l₀ ^ j := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

def polynomial_coordinates_1 : Fin (n + 1) → MvPolynomial (Fin n) k := Fin.cons 1 MvPolynomial.X

omit [Algebra k ℂ] in
theorem aeval_chart_coordinate (ξ : Fin n → K) (l : Fin (n + 1)) :
    aeval ξ (polynomial_coordinates_1 (k := k) l) = (Fin.cons 1 ξ : Fin (n + 1) → K) l := by
  refine Fin.cases ?_ (fun i => ?_) l <;> simp [polynomial_coordinates_1]

omit [Field K] [Algebra k K] in
theorem eval_mapped_chart_coordinate (y : Space_1 n) (l : Fin (n + 1)) :
    eval y (map (algebraMap k ℂ) (polynomial_coordinates_1 (k := k) l)) =
      (Fin.cons 1 y : Fin (n + 1) → ℂ) l := by
  refine Fin.cases ?_ (fun i => ?_) l <;> simp [polynomial_coordinates_1]

omit [Field K] [Algebra k K] in
theorem eval_complex_linear_combination {m : ℕ} (c : Fin m → ℂ) (F : Fin m → Polynomial (MvPolynomial (Fin n) k))
    (p : Space_1 n × ℂ) :
    eval_nested_mv_polynomial (∑ a, Polynomial.C (MvPolynomial.C (c a)) * complexify_polynomial (F a)) p =
      ∑ a, c a * eval_at_generic_point p (F a) := by
  simp [eval_nested_mv_polynomial, Polynomial.eval₂_finsetSum, eval_eq_nested_eval_1]

theorem cone_relation_of_linear_independent_coefficients {M : ℕ} {x : Fin (M + 1) → K} {C : Cone (M + 1) n} {u : ConePolynomialData C Z}
    (h_loc_16078 : weighted_frame_bombieri_lang_conjecture) (hL : cone_specialization_condition x ξ t Δ u) {m : ℕ} (c : Fin m → ℂ)
    (hc : LinearIndependent k c)
    (F : Fin m → Polynomial (MvPolynomial (Fin n) k)) (E j : ℕ) (B : ℝ)
    (hb : ∀ p ∈ Z.homogeneous_system_of_integral_extension,
      ‖∑ a, c a * eval_at_generic_point p (F a)‖ ^ 2 * exists_bounded_radical_certificate (u.exi_109 p) ^ E ≤ B * (1 + exists_bounded_radical_certificate p.1) ^ j)
    (a : Fin m) : Wei_100 k x ξ E j (eval_section_at_point ξ t (F a)) := by
  obtain ⟨int_109, he, hX⟩ := hL
  choose X h_arg_13191 h_loc_23846 using hX
  intro b
  have h_loc_2838 := h_loc_16078 k K (Fin (n + 1)) (Fin m) n ξ t Δ Z c (fun a => F a * X b ^ E)
    (fun l => Polynomial.C (Δ ^ E * polynomial_coordinates_1 l ^ j)) (B * ((n : ℝ) + 1) ^ j) int_109 hc ?_ a
  · refine dominates_cancel_factor (pow_ne_zero E (aeval_discriminant_ne_zero int_109)) ?_
    have hg : (fun l => eval_section_at_point ξ t (Polynomial.C (Δ ^ E * polynomial_coordinates_1 l ^ j))) =
        fun l => aeval ξ Δ ^ E * (Fin.cons 1 ξ : Fin (n + 1) → K) l ^ j := by
      funext l
      rw [eval_const_1, map_mul, map_pow, map_pow, aeval_chart_coordinate]
    have hf : eval_section_at_point ξ t (F a * X b ^ E) = eval_section_at_point ξ t (F a) * x b ^ E * aeval ξ Δ ^ E := by
      rw [← polynomial_eval_eq_metric_eval, map_mul, map_pow, polynomial_eval_eq_metric_eval, polynomial_eval_eq_metric_eval, h_loc_23846 b]
      ring
    rw [hg, hf] at h_loc_2838
    exact h_loc_2838
  · intro p hp
    set D := eval p.1 Z.scaled_ball_mean_le_integral
    have hD : D ≠ 0 := hp.2
    have h_le_8709 : eval_at_generic_point p (X b) = u.exi_109 p b * D := by
      rw [eval_eq_nested_eval_1, ← h_arg_13191 b]
      simp only [ConePolynomialData.exi_109, SeparatingFormFamily.tangent_minor_cross_identity, he, pow_one, D]
      exact (div_mul_cancel₀ _ hD).symm
    have hsum : ∑ a, c a * eval_nested_mv_polynomial (complexify_polynomial (F a * X b ^ E)) p =
        (∑ a, c a * eval_at_generic_point p (F a)) * (u.exi_109 p b * D) ^ E := by
      simp only [← eval_eq_nested_eval_1, map_mul, map_pow, h_le_8709, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have hG : (fun l => eval_nested_mv_polynomial (complexify_polynomial (Polynomial.C (Δ ^ E * polynomial_coordinates_1 l ^ j))) p) =
        fun l => D ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l ^ j := by
      funext l
      rw [← eval_eq_nested_eval_1, eval_at_generic_point_C, map_mul, map_pow, map_pow, ← int_109.1, map_mul, map_pow,
        map_pow,
        eval_mapped_chart_coordinate]
    rw [hsum, hG]
    set σ := ∑ a, c a * eval_at_generic_point p (F a)
    set Y := u.exi_109 p
    have hn : exists_bounded_radical_certificate (fun l => D ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l ^ j) =
        (‖D‖ ^ 2) ^ E * ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j := by
      simp only [exists_bounded_radical_certificate, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [norm_mul, norm_pow, norm_pow]
      ring
    have hl : ‖σ * (Y b * D) ^ E‖ ^ 2 = ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E * (‖D‖ ^ 2) ^ E := by
      rw [norm_mul, norm_pow, norm_mul]
      ring
    rw [hn, hl]
    have h_le_854 : ‖Y b‖ ^ 2 ≤ exists_bounded_radical_certificate Y :=
      Finset.single_le_sum (f := fun i => ‖Y i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)
    have polynomial_estimate_of_embedding_weights := hb p hp
    have hpos : 0 < (1 + exists_bounded_radical_certificate p.1) ^ j := by
      have : 0 ≤ exists_bounded_radical_certificate p.1 := Finset.sum_nonneg fun _ _ => by positivity
      positivity
    have hB : 0 ≤ B := by
      by_contra hneg
      have : B * (1 + exists_bounded_radical_certificate p.1) ^ j < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hpos
      have : 0 ≤ ‖σ‖ ^ 2 * exists_bounded_radical_certificate Y ^ E := by
        have : 0 ≤ exists_bounded_radical_certificate Y := Finset.sum_nonneg fun _ _ => by positivity
        positivity
      linarith
    have h1 : ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E ≤ B * (((n : ℝ) + 1) ^ j *
        ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j) :=
      calc ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E ≤ ‖σ‖ ^ 2 * exists_bounded_radical_certificate Y ^ E :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h_le_854 E) (by positivity)
        _ ≤ B * (1 + exists_bounded_radical_certificate p.1) ^ j := polynomial_estimate_of_embedding_weights
        _ ≤ _ := mul_le_mul_of_nonneg_left (norm_power_le_coordinate_sum p.1 j) hB
    calc ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E * (‖D‖ ^ 2) ^ E
        ≤ B * (((n : ℝ) + 1) ^ j * ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j) *
            (‖D‖ ^ 2) ^ E :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring

end w_arith.Hyperbolic_1.IntermediateFieldCoordinates

namespace w_arith.Hyperbolic_1

open IntermediateFieldCoordinates in
theorem polynomial_relation_of_dedekind_hypotheses : number_field_height_bound_condition := by
  intro h_loc_16078 k K _ _ _ _ n M x C ξ t Δ Z u E j r S hL hS hbound
  obtain ⟨m, c, F, hc, h_mem_130, hFc⟩ := exists_linear_independent_coeff_expansion k S
  have int_109 := hL.1
  set d := Z.eqn.natDegree
  have exists_weighted_homogeneous_monic_relation : ∀ i a, F i a ∈ Polynomial.degreeLT (MvPolynomial (Fin n) k) d := by
    intro i a
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro N hN
    exact hFc i a N (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hbound i).1 hN))
  let A : Set (Polynomial (MvPolynomial (Fin n) k)) :=
    Set.range fun ia : Fin r × Fin m => F ia.1 ia.2
  have hinj : ∀ Q ∈ Submodule.span k A, eval_section_at_point ξ t Q = 0 → Q = 0 := by
    intro Q hQ h0
    have hQ' : Q ∈ (Polynomial.degreeLT (MvPolynomial (Fin n) k) d).restrictScalars k := by
      refine Submodule.span_le.2 ?_ hQ
      rintro _ ⟨⟨i, a⟩, rfl⟩
      exact exists_weighted_homogeneous_monic_relation i a
    by_contra eva_108
    have hlt : Q.natDegree < d :=
      (Polynomial.natDegree_lt_iff_degree_lt eva_108).2 (Polynomial.mem_degreeLT.1 hQ')
    exact eva_108 (section_eq_zero_of_small_degree int_109 hlt h0)
  have hlo_136 : ∀ i, S i ∈ Submodule.span ℂ (complexify_polynomial '' A) := by
    intro i
    rw [h_mem_130 i]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [constant_mul_eq_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F i a, ⟨(i, a), rfl⟩, rfl⟩)
  obtain ⟨s, hs, hsA⟩ := exists_independent_subfamily_span_eq ξ t A (Set.finite_range _) hinj S hS hlo_136
  refine ⟨s, hs, fun a => ?_⟩
  obtain ⟨_, ⟨⟨i, a'⟩, rfl⟩, hsa⟩ := hsA a
  rw [hsa]
  obtain ⟨-, B, hB⟩ := hbound i
  refine cone_relation_of_linear_independent_coefficients h_loc_16078 hL c hc (F i) E j B (fun p hp => ?_) a'
  have := hB p hp
  rwa [h_mem_130 i, eval_complex_linear_combination] at this

end w_arith.Hyperbolic_1
