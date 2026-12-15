import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

namespace tangent_minor_extension_condition

open MvPolynomial w_arith.V.SchemeSetting_1

section Analysis

variable {N : ℕ}

def deriv_eval_eq_sum_linear_coeff_mul_deriv (P : MvPolynomial (Fin N) ℂ) (y : Fin N → ℂ) : (Fin N → ℂ) →L[ℂ] ℂ :=
  ∑ l, eval y (pderiv l P) • ContinuousLinearMap.proj l

theorem directional_derivative_eq_sum_1 (P : MvPolynomial (Fin N) ℂ) (y v : Fin N → ℂ) :
    deriv_eval_eq_sum_linear_coeff_mul_deriv P y v = ∑ l, eval y (pderiv l P) * v l := by
  simp [deriv_eval_eq_sum_linear_coeff_mul_deriv]

theorem fderiv_polynomial_eval_1 (P : MvPolynomial (Fin N) ℂ) (y : Fin N → ℂ) :
    HasFDerivAt (fun y => eval y P) (deriv_eval_eq_sum_linear_coeff_mul_deriv P y) y := by
  induction P using MvPolynomial.induction_on
  next a =>
    have : deriv_eval_eq_sum_linear_coeff_mul_deriv (C a) y = 0 := ContinuousLinearMap.ext fun v => by simp [directional_derivative_eq_sum_1]
    simpa [this] using hasFDerivAt_const a y
  next p q hp hq =>
    have : deriv_eval_eq_sum_linear_coeff_mul_deriv (p + q) y = deriv_eval_eq_sum_linear_coeff_mul_deriv p y + deriv_eval_eq_sum_linear_coeff_mul_deriv q y := ContinuousLinearMap.ext fun v => by
      simp [directional_derivative_eq_sum_1, Finset.sum_add_distrib, add_mul]
    rw [this]
    exact (hp.add hq).congr_of_eventuallyEq (.of_forall fun x => by simp)
  next p k hp =>
    have : deriv_eval_eq_sum_linear_coeff_mul_deriv (p * X k) y = eval y p • ContinuousLinearMap.proj k + y k • deriv_eval_eq_sum_linear_coeff_mul_deriv p y :=
      ContinuousLinearMap.ext fun v => by
        have e : ∀ l, eval y (pderiv l (p * X k)) =
            (if k = l then eval y p else 0) + y k * eval y (pderiv l p) := by
          intro l
          rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
          split_ifs <;> simp
        simp only [directional_derivative_eq_sum_1, e, add_apply, smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, ite_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]
    rw [this]
    exact (hp.mul (hasFDerivAt_apply k y)).congr_of_eventuallyEq (.of_forall fun x => by simp)

theorem cont_diff_polynomial_eval_2 (P : MvPolynomial (Fin N) ℂ) :
    ContDiff ℂ 1 fun y : Fin N → ℂ => eval y P := by
  induction P using MvPolynomial.induction_on
  next a => simpa using contDiff_const
  next p q hp hq => simpa using hp.add hq
  next p k hp => simpa using hp.mul (contDiff_apply ℂ ℂ k)

theorem derivative_eval_pair {m : ℕ} {Φ : (Fin N → ℂ) → Fin m → ℂ} {x : Fin N → ℂ}
    (h : DifferentiableAt ℂ Φ x) (v : Fin N → ℂ) (k : Fin m) :
    fderiv ℂ Φ x v k = fderiv ℂ (fun x => Φ x k) x v := by
  have := ((hasFDerivAt_apply k (Φ x)).comp x h.hasFDerivAt).fderiv
  change _ = fderiv ℂ ((fun f : Fin m → ℂ => f k) ∘ Φ) x v
  rw [this]
  rfl

theorem surjective_of_linear_independent_rows {m : ℕ} (f : (Fin N → ℂ) →L[ℂ] (Fin m → ℂ))
    (h : LinearIndependent ℂ fun k l => f (Pi.single l 1) k) : Function.Surjective f := by
  let A := LinearMap.toMatrix' (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ))
  have hA : A.rank = m := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card, Fintype.card_fin]
    convert h using 1
    ext k l
    simp [A, LinearMap.toMatrix'_apply]
  have : LinearMap.range (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have e : (LinearMap.toMatrix' (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ))).mulVecLin =
        (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ)) := by
      rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    have hA' := hA
    simp only [A, Matrix.rank] at hA'
    rw [e] at hA'
    rw [Module.finrank_fin_fun]
    exact hA'
  exact LinearMap.range_eq_top.1 this

end Analysis

section Values

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def tangent_minor_cross_identity (X : ProjectiveImageCriterion L K) (b : Fin (X.M + 1)) (l : Fin (X.M + 1)) : K := X.x l / X.x b

theorem aeval_scaled_algebra_map_of_homogeneous {m e : ℕ} {P : MvPolynomial (Fin m) L} (hP : P.IsHomogeneous e)
    (c : K) (f : Fin m → K) : aeval (fun l => c * f l) P = c ^ e * aeval f P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have he := hP.degree_eq_sum_deg_support hd
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← he]
  ring

theorem derivation_aeval_option {m : ℕ} (D : Derivation L K K) (f : Fin m → K) (P : MvPolynomial (Fin m) L) :
    D (aeval f P) = ∑ l, aeval f (pderiv l P) * D (f l) := by
  induction P using MvPolynomial.induction_on
  next a => simp [Derivation.map_algebraMap]
  next p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  next p k hp =>
    have e : ∀ l, aeval f (pderiv l (p * X k)) =
        (if k = l then aeval f p else 0) + f k * aeval f (pderiv l p) := by
      intro l
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [e, smul_eq_mul, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]

variable {X : ProjectiveImageCriterion L K} {b : Fin (X.M + 1)} {y : Fin (X.M + 1) → L} {q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)}
  {ev : exists_column_choice_for_det_product q →ₐ[L] L}

theorem has_value_at_const (c : L) : has_value_at X (algebraMap L K c) y c :=
  ⟨C c, 1, 0, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp, by simp⟩

theorem has_value_at_tangent_coordinate (hb : y b = 1) (l : Fin (X.M + 1)) : has_value_at X (tangent_minor_cross_identity X b l) y (y l) :=
  ⟨MvPolynomial.X l, MvPolynomial.X b, 1, isHomogeneous_X _ _, isHomogeneous_X _ _, by simp [hb],
    by simp [tangent_minor_cross_identity], by simp [hb]⟩

section IntegralMatrixHypotheses

variable (exi_115 : ∀ r v, has_value_at X r y v ↔ ∃ h : r ∈ exists_column_choice_for_det_product q, ev ⟨r, h⟩ = v)
include exi_115

theorem has_value_at_unique_1 {r : K} {v v' : L} (h1 : has_value_at X r y v) (h2 : has_value_at X r y v') : v = v' := by
  obtain ⟨_, e1⟩ := (exi_115 r v).1 h1
  obtain ⟨_, e2⟩ := (exi_115 r v').1 h2
  exact e1.symm.trans e2

theorem has_value_at_add_1 {r s : K} {a c : L} (h1 : has_value_at X r y a) (h2 : has_value_at X s y c) :
    has_value_at X (r + s) y (a + c) := by
  obtain ⟨m1, e1⟩ := (exi_115 r a).1 h1
  obtain ⟨dot_product_singleton_words, e2⟩ := (exi_115 s c).1 h2
  exact (exi_115 _ _).2 ⟨add_mem m1 dot_product_singleton_words, by rw [← e1, ← e2, ← map_add]; rfl⟩

theorem matrix_limit_mul_vec {r s : K} {a c : L} (h1 : has_value_at X r y a) (h2 : has_value_at X s y c) :
    has_value_at X (r * s) y (a * c) := by
  obtain ⟨m1, e1⟩ := (exi_115 r a).1 h1
  obtain ⟨dot_product_singleton_words, e2⟩ := (exi_115 s c).1 h2
  exact (exi_115 _ _).2 ⟨mul_mem m1 dot_product_singleton_words, by rw [← e1, ← e2, ← map_mul]; rfl⟩

theorem has_value_at_sum {ι : Type} (s : Finset ι) (f : ι → K) (g : ι → L)
    (h : ∀ i ∈ s, has_value_at X (f i) y (g i)) : has_value_at X (∑ i ∈ s, f i) y (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using has_value_at_const (X := X) (y := y) (0 : L)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact has_value_at_add_1 exi_115 (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem has_value_at_aeval (hb : y b = 1) (P : MvPolynomial (Fin (X.M + 1)) L) :
    has_value_at X (aeval (tangent_minor_cross_identity X b) P) y (eval y P) := by
  induction P using MvPolynomial.induction_on
  next a => simpa using has_value_at_const (X := X) (y := y) a
  next p q hp hq => simpa using has_value_at_add_1 exi_115 hp hq
  next p k hp => simpa using matrix_limit_mul_vec exi_115 hp (has_value_at_tangent_coordinate hb k)

end IntegralMatrixHypotheses

end Values

end tangent_minor_extension_condition

theorem tangent_minor_extension_condition : valuation_extension_of_tangent_integrality := by
  intro equations implicit dual_integrality_2 multivariate_polynomial_condition_48 K _ _ X n b y D z T trace_bound_of_entry_bounds h_loc_1637 hy hyb h_loc_16134 hz hne_103 hT
  obtain ⟨s, r, G, hdim, hhom, h_mem_1423, hloc⟩ := equations K X n trace_bound_of_entry_bounds h_loc_1637
  obtain ⟨μ, hind, h, hh, hlo_136⟩ := hloc y hy
  simp only [has_value_at] at hz hne_103 hT
  choose mem_zero_locus_iff local_subgroup_bound BoundedAlgebraicInteger specialize_integer_variables h_loc_3456 h_loc_9833 h_arg_6603 hzeq h_loc_12225 using hz
  choose residue_vector_pair polynomial_pair_relation HD lie_derivation_defects h_loc_9608 h_loc_9541 h_arg_971 h_loc_10294 h_loc_22464 using hne_103
  choose h_loc_13373 GT weighted_degree_sequence_condition eT h_loc_5913 hHT h_arg_12753 h_loc_24518 h_loc_17048 using hT
  let eventually_zero_of_wronskian_eq_zero : Set (Fin (X.M + 1) → ℂ) := {y' | MvPolynomial.eval y' h ≠ 0 ∧
    (∀ i, MvPolynomial.eval y' (BoundedAlgebraicInteger i) ≠ 0) ∧ (∀ i l, MvPolynomial.eval y' (HD i l) ≠ 0) ∧
    ∀ t : T, MvPolynomial.eval y' (weighted_degree_sequence_condition t.1 t.2) ≠ 0}
  have h_ne_zero_699 : IsOpen eventually_zero_of_wronskian_eq_zero := by
    have c := fun P : MvPolynomial (Fin (X.M + 1)) ℂ => MvPolynomial.continuous_eval P
    simp only [eventually_zero_of_wronskian_eq_zero, Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_ne_fun (c h) continuous_const).inter
      ((isOpen_iInter_of_finite fun i => isOpen_ne_fun (c _) continuous_const).inter
      ((isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun l =>
        isOpen_ne_fun (c _) continuous_const).inter
      (isOpen_iInter_of_finite fun t => isOpen_ne_fun (c _) continuous_const)))
  have h_mem_1285 : y ∈ eventually_zero_of_wronskian_eq_zero := ⟨hh, h_arg_6603, h_arg_971, fun t => h_arg_12753 t.1 t.2⟩
  let Φ : Fin (r + 1) → (Fin (X.M + 1) → ℂ) → ℂ :=
    Fin.cons (fun y' => y' b - 1) fun a y' => MvPolynomial.eval y' (G (μ a))
  let F : (Fin (X.M + 1) → ℂ) → Fin (r + 1) → ℂ := fun y' k => Φ k y'
  let ζ : (Fin (X.M + 1) → ℂ) → Fin n → ℂ :=
    fun y' j => MvPolynomial.eval y' (local_subgroup_bound j) / MvPolynomial.eval y' (BoundedAlgebraicInteger j)
  have hΦ : ∀ k y', HasFDerivAt (Φ k) ((Fin.cons (ContinuousLinearMap.proj b)
      (fun a => tangent_minor_extension_condition.deriv_eval_eq_sum_linear_coeff_mul_deriv (G (μ a)) y') :
        Fin (r + 1) → ((Fin (X.M + 1) → ℂ) →L[ℂ] ℂ)) k) y' := by
    intro k y'
    refine Fin.cases ?_ (fun a => ?_) k
    · simpa [Φ] using (hasFDerivAt_apply b y').sub_const 1
    · simpa [Φ] using tangent_minor_extension_condition.fderiv_polynomial_eval_1 (G (μ a)) y'
  have h_loc_21438 : ContDiff ℂ 1 F := by
    refine contDiff_pi.2 fun k => ?_
    refine Fin.cases ?_ (fun a => ?_) k
    · simpa [F, Φ] using (contDiff_apply ℂ ℂ b).sub contDiff_const
    · simpa [F, Φ] using tangent_minor_extension_condition.cont_diff_polynomial_eval_2 (G (μ a))
  have h_loc_1170 : ContDiffOn ℂ 1 ζ eventually_zero_of_wronskian_eq_zero := contDiffOn_pi.2 fun j =>
    (tangent_minor_extension_condition.cont_diff_polynomial_eval_2 (local_subgroup_bound j)).contDiffOn.div
      (tangent_minor_extension_condition.cont_diff_polynomial_eval_2 (BoundedAlgebraicInteger j)).contDiffOn fun y' hy' => hy'.2.1 j
  have hF0 : ∀ y', F y' = 0 ↔ y' b = 1 ∧ ∀ a, MvPolynomial.eval y' (G (μ a)) = 0 := by
    intro y'
    simp [F, Φ, funext_iff, Fin.forall_fin_succ, sub_eq_zero]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ y' ∈ eventually_zero_of_wronskian_eq_zero, F y' = 0 → point_character_compatible X y' := by
    intro y' hy' hF
    obtain ⟨hb', hG⟩ := (hF0 y').1 hF
    refine (h_mem_1423 y').2 ⟨fun h0 => by simp [h0] at hb', fun j => ?_⟩
    have hle : Ideal.span (Set.range fun a => G (μ a)) ≤ RingHom.ker (MvPolynomial.eval y') :=
      Ideal.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hG a)
    have := (RingHom.mem_ker).1 (hle (hlo_136 j))
    rw [MvPolynomial.eval_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hy'.1
  have key : ∀ y' ∈ eventually_zero_of_wronskian_eq_zero, point_character_compatible X y' → y' b = 1 → ∀ i, ∃ v : Fin (X.M + 1) → ℂ,
      fderiv ℂ F y' v = 0 ∧ fderiv ℂ ζ y' v = Pi.single i 1 ∧
        ∀ l, has_value_at X (D i (X.x l / X.x b)) y' (v l) := by
    intro y' hy' h_loc_14615 hb' i
    obtain ⟨q, ev, -, exi_115⟩ := dual_integrality_2 ℂ K X y' b h_loc_14615 (by rw [hb']; exact one_ne_zero)
    have hx : X.x = fun l => X.x b * tangent_minor_extension_condition.tangent_minor_cross_identity X b l :=
      funext fun l => (mul_div_cancel₀ _ (X.x_ne b)).symm
    have eval_weighted_homogeneous_smul_1 : ∀ (P : MvPolynomial (Fin (X.M + 1)) ℂ) e, P.IsHomogeneous e →
        MvPolynomial.aeval X.x P =
          X.x b ^ e * MvPolynomial.aeval (tangent_minor_extension_condition.tangent_minor_cross_identity X b) P := by
      intro P e hP
      conv_lhs => rw [hx]
      exact tangent_minor_extension_condition.aeval_scaled_algebra_map_of_homogeneous hP _ _
    let v : Fin (X.M + 1) → ℂ := fun l =>
      MvPolynomial.eval y' (polynomial_pair_relation i l) / MvPolynomial.eval y' (HD i l)
    have wed_100 : ∀ l, has_value_at X (D i (tangent_minor_extension_condition.tangent_minor_cross_identity X b l)) y' (v l) := fun l =>
      ⟨polynomial_pair_relation i l, HD i l, lie_derivation_defects i l, h_loc_9608 i l, h_loc_9541 i l, by simpa using hy'.2.2.1 i l, h_loc_10294 i l,
        by simp [v]⟩
    have exists_mvpolynomial_of_bivariate := tangent_minor_extension_condition.has_value_at_aeval exi_115 hb'
    have hchain : ∀ P, has_value_at X (D i (MvPolynomial.aeval (tangent_minor_extension_condition.tangent_minor_cross_identity X b) P)) y'
        (∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l P) * v l) := fun P => by
      rw [tangent_minor_extension_condition.derivation_aeval_option]
      exact tangent_minor_extension_condition.has_value_at_sum exi_115 _ _ _ fun l _ =>
        tangent_minor_extension_condition.matrix_limit_mul_vec exi_115 (exists_mvpolynomial_of_bivariate _) (wed_100 l)
    have house_zero_2 : has_value_at X (0 : K) y' 0 := by
      simpa using tangent_minor_extension_condition.has_value_at_const (X := X) (y := y') (0 : ℂ)
    have ha : ∀ a, ∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l (G (μ a))) * v l = 0 := by
      intro a
      obtain ⟨e, he⟩ := hhom (μ a)
      have h0 : MvPolynomial.aeval X.x (G (μ a)) = 0 :=
        (multivariate_polynomial_condition_48 K X).1 _ e he fun y'' h_loc_10606 => by
        simpa using ((h_mem_1423 y'').1 h_loc_10606).2 (μ a)
      have h1 : MvPolynomial.aeval (tangent_minor_extension_condition.tangent_minor_cross_identity X b) (G (μ a)) = 0 := by
        rw [eval_weighted_homogeneous_smul_1 _ e he] at h0
        exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (X.x_ne b))
      have := hchain (G (μ a))
      rw [h1, map_zero] at this
      exact tangent_minor_extension_condition.has_value_at_unique_1 exi_115 this house_zero_2
    have hvb : v b = 0 := by
      have : tangent_minor_extension_condition.tangent_minor_cross_identity X b b = 1 := div_self (X.x_ne b)
      have h2 := wed_100 b
      rw [this, Derivation.map_one_eq_zero] at h2
      exact tangent_minor_extension_condition.has_value_at_unique_1 exi_115 h2 house_zero_2
    have hc : ∀ j, (if i = j then 1 else 0) * MvPolynomial.eval y' (BoundedAlgebraicInteger j) +
        ζ y' j * ∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l (BoundedAlgebraicInteger j)) * v l =
          ∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l (local_subgroup_bound j)) * v l := by
      intro j
      have bounded_specialize_integer_variables : has_value_at X (z j) y' (ζ y' j) :=
        ⟨local_subgroup_bound j, BoundedAlgebraicInteger j, specialize_integer_variables j, h_loc_3456 j, h_loc_9833 j, by simpa using hy'.2.1 j, hzeq j, by simp [ζ]⟩
      have h_ne_zero_784 : MvPolynomial.aeval (tangent_minor_extension_condition.tangent_minor_cross_identity X b) (BoundedAlgebraicInteger j) ≠ 0 := fun h0 =>
        hy'.2.1 j (tangent_minor_extension_condition.has_value_at_unique_1 exi_115 (exists_mvpolynomial_of_bivariate (BoundedAlgebraicInteger j)) (h0 ▸ house_zero_2))
      have heq : z j * MvPolynomial.aeval (tangent_minor_extension_condition.tangent_minor_cross_identity X b) (BoundedAlgebraicInteger j) =
          MvPolynomial.aeval (tangent_minor_extension_condition.tangent_minor_cross_identity X b) (local_subgroup_bound j) := by
        rw [hzeq j, eval_weighted_homogeneous_smul_1 _ _ (h_loc_3456 j), eval_weighted_homogeneous_smul_1 _ _ (h_loc_9833 j),
          mul_div_mul_left _ _ (pow_ne_zero _ (X.x_ne b)), div_mul_cancel₀ _ h_ne_zero_784]
      have hδ : has_value_at X (D i (z j)) y' (if i = j then 1 else 0) := by
        rw [h_loc_16134.1 i j]
        split_ifs
        · simpa using tangent_minor_extension_condition.has_value_at_const (X := X) (y := y') (1 : ℂ)
        · exact house_zero_2
      have hL := tangent_minor_extension_condition.has_value_at_add_1 exi_115 (tangent_minor_extension_condition.matrix_limit_mul_vec exi_115 bounded_specialize_integer_variables (hchain (BoundedAlgebraicInteger j)))
        (tangent_minor_extension_condition.matrix_limit_mul_vec exi_115 (exists_mvpolynomial_of_bivariate (BoundedAlgebraicInteger j)) hδ)
      have hD := congrArg (D i) heq
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hD
      rw [hD] at hL
      have := tangent_minor_extension_condition.has_value_at_unique_1 exi_115 hL (hchain (local_subgroup_bound j))
      linear_combination this
    refine ⟨v, ?_, ?_, wed_100⟩
    · have h_loc_3607 : DifferentiableAt ℂ F y' := h_loc_21438.differentiable one_ne_zero y'
      funext k
      rw [tangent_minor_extension_condition.derivative_eval_pair h_loc_3607]
      refine Fin.cases ?_ (fun a => ?_) k
      · show fderiv ℂ (Φ 0) y' v = 0
        rw [(hΦ 0 y').fderiv]
        simpa using hvb
      · show fderiv ℂ (Φ a.succ) y' v = 0
        rw [(hΦ _ y').fderiv]
        simpa [tangent_minor_extension_condition.directional_derivative_eq_sum_1] using ha a
    · have h_diff_4 : DifferentiableAt ℂ ζ y' :=
        (h_loc_1170.differentiableOn one_ne_zero).differentiableAt (h_ne_zero_699.mem_nhds hy')
      funext j
      rw [tangent_minor_extension_condition.derivative_eval_pair h_diff_4]
      have hd : HasFDerivAt (fun x => ζ x j) (fderiv ℂ (fun x => ζ x j) y') y' :=
        (differentiableAt_pi.1 h_diff_4 j).hasFDerivAt
      have h1 := hd.mul (tangent_minor_extension_condition.fderiv_polynomial_eval_1 (BoundedAlgebraicInteger j) y')
      have h2 : HasFDerivAt (fun x => MvPolynomial.eval x (local_subgroup_bound j))
          (ζ y' j • tangent_minor_extension_condition.deriv_eval_eq_sum_linear_coeff_mul_deriv (BoundedAlgebraicInteger j) y' +
            MvPolynomial.eval y' (BoundedAlgebraicInteger j) • fderiv ℂ (fun x => ζ x j) y') y' := by
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [h_ne_zero_699.mem_nhds hy'] with x hx
        exact (div_mul_cancel₀ _ (hx.2.1 j)).symm
      have h3 := congrArg (· v) (h2.unique (tangent_minor_extension_condition.fderiv_polynomial_eval_1 (local_subgroup_bound j) y'))
      simp only [add_apply, smul_apply, smul_eq_mul,
        tangent_minor_extension_condition.directional_derivative_eq_sum_1] at h3
      have h4 := hc j
      have hH := hy'.2.1 j
      have h5 : MvPolynomial.eval y' (BoundedAlgebraicInteger j) *
          (fderiv ℂ (fun x => ζ x j) y' v - if i = j then 1 else 0) = 0 := by
        linear_combination h3 - h4
      rcases mul_eq_zero.1 h5 with h0 | h0
      · exact absurd h0 hH
      rw [sub_eq_zero] at h0
      rw [h0, Pi.single_apply]
      simp [eq_comm]
  have hsurj : Function.Surjective (fderiv ℂ F y) := by
    apply tangent_minor_extension_condition.surjective_of_linear_independent_rows
    have hrows : (fun k l => fderiv ℂ F y (Pi.single l 1) k) =
        Fin.cons (fun l => (Pi.single l (1 : ℂ) : Fin (X.M + 1) → ℂ) b)
          (fun a l => MvPolynomial.eval y (MvPolynomial.pderiv l (G (μ a)))) := by
      funext k l
      rw [tangent_minor_extension_condition.derivative_eval_pair (h_loc_21438.differentiable one_ne_zero y)]
      refine Fin.cases ?_ (fun a => ?_) k
      · show fderiv ℂ (Φ 0) y _ = _
        rw [(hΦ 0 y).fderiv]
        simp
      · show fderiv ℂ (Φ a.succ) y _ = _
        rw [(hΦ _ y).fderiv]
        simp [tangent_minor_extension_condition.directional_derivative_eq_sum_1, Pi.single_apply]
    rw [hrows, linearIndependent_finCons]
    refine ⟨hind, fun hmem => ?_⟩
    have hE : ∀ u ∈ Submodule.span ℂ
        (Set.range fun a l => MvPolynomial.eval y (MvPolynomial.pderiv l (G (μ a)))),
        ∑ l, u l * y l = 0 := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨a, rfl⟩ := hu
        obtain ⟨e, he⟩ := hhom (μ a)
        have := congrArg (MvPolynomial.eval y) he.sum_X_mul_pderiv
        simpa [map_sum, mul_comm, ((h_mem_1423 y).1 hy).2 (μ a)] using this
      | zero => simp
      | add u w _ _ hu hw => simp [add_mul, Finset.sum_add_distrib, hu, hw]
      | smul c u _ hu => simp [mul_assoc, ← Finset.mul_sum, hu]
    have := hE _ hmem
    simp [Pi.single_apply, hyb] at this
  obtain ⟨U, W, ψ, hU, hW, h_loc_1835, h_arg_12238, hψ, h_loc_462, h_loc_758⟩ :=
    implicit (X.M + 1) (r + 1) n F ζ y eventually_zero_of_wronskian_eq_zero (by omega) h_ne_zero_699 h_mem_1285 h_loc_21438.contDiffOn h_loc_1170 hsurj
      (fun i => let ⟨v, h1, h2, _⟩ := key y h_mem_1285 hy hyb i; ⟨v, h1, h2⟩)
  have point : ∀ w ∈ U, point_character_compatible X (ψ w) ∧ ψ w b = 1 ∧ ψ w ∈ W := fun w hw =>
    ⟨exists_ad_nilpotent_eigenvector_of_row_pairings _ (h_arg_12238 (h_loc_758 w hw).1) (h_loc_758 w hw).2.1, ((hF0 _).1 (h_loc_758 w hw).2.1).1, (h_loc_758 w hw).1⟩
  refine ⟨U, W, ψ, ⟨h_loc_16134, ⟨hU, hW⟩, hψ, point, ?_, ?_, ?_, ?_⟩, h_loc_1835, ?_⟩
  · intro y' h_arg_2813 h_loc_14615 hb'
    exact h_loc_462 y' h_arg_2813 ((hF0 y').2 ⟨hb', fun a => ((h_mem_1423 y').1 h_loc_14615).2 _⟩)
  · intro C h_loc_18551 hC
    have h_loc_4613 : {w ∈ U | ψ w ∈ C} = ζ '' (C ∩ {y' | F y' = 0}) := by
      ext w
      constructor
      · rintro ⟨h_mem_1579, h_loc_23529⟩
        exact ⟨ψ w, ⟨h_loc_23529, (h_loc_758 w h_mem_1579).2.1⟩, (h_loc_758 w h_mem_1579).2.2.1⟩
      · rintro ⟨y', ⟨h_mem_1200, hF⟩, rfl⟩
        obtain ⟨w, hw, rfl⟩ := h_loc_462 y' (h_loc_18551 h_mem_1200) hF
        rw [(h_loc_758 w hw).2.2.1]
        exact ⟨hw, h_mem_1200⟩
    rw [h_loc_4613]
    exact (hC.inter_right (isClosed_eq h_loc_21438.continuous continuous_const)).image_of_continuousOn
      (h_loc_1170.continuousOn.mono fun y' hy' => h_arg_12238 (h_loc_18551 hy'.1))
  · intro w hw i
    have h1 := congrFun (h_loc_758 w hw).2.2.1 i
    exact ⟨local_subgroup_bound i, BoundedAlgebraicInteger i, specialize_integer_variables i, h_loc_3456 i, h_loc_9833 i, by simpa using (h_arg_12238 (h_loc_758 w hw).1).2.1 i, hzeq i,
      by rw [← h1]; simp [ζ]⟩
  · intro w hw i l
    obtain ⟨v, h_loc_15202, h_loc_16783, wed_100⟩ := key (ψ w) (h_arg_12238 (h_loc_758 w hw).1) (point w hw).1 (point w hw).2.1 i
    rw [(h_loc_758 w hw).2.2.2 (Pi.single i 1) v h_loc_15202 h_loc_16783]
    exact wed_100 l
  · intro t ht w hw
    exact ⟨_, GT t ht, weighted_degree_sequence_condition t ht, eT t ht, h_loc_5913 t ht, hHT t ht,
      by simpa using (h_arg_12238 (h_loc_758 w hw).1).2.2.2 ⟨t, ht⟩, h_loc_24518 t ht, rfl⟩

end w_arith.uniform_bombieri_lang
