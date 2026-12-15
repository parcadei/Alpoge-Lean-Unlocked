import P.AnalyticAtMatrixOf_M60607
import P.ExplicitInequalities_M86570
import P.HomogeneousRelationOfDenseMultiples_M55648

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K is_dependent_over_set Matrix Eff_100 CategoryTheory AlgebraicGeometry ComplexTorusAction

namespace number_field_ideal_factorization_condition

variable {K : Equ_100} {A : Abe_100 K} {e : Alg_100 →+* ℂ} {m g k : ℕ} {c : AffineRatioCover A.X (Fin m)}
  {u : (Fin g → ℂ) →+ WittCoordinateLift A (e.comp (algebraMap K Alg_100))} (Z : PeriodCoverData c u k)

def exists_geometric_bound_of_generators (c : AffineRatioCover A.X (Fin m)) : is_dependent_over_set.SmoothCoordinateFrame A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

theorem exists_form_ne_zero (a : V (Fin g)) : ∃ i, Z.form i a ≠ 0 := by
  obtain ⟨j, -, hj, -⟩ := Z.exists_derivation_test_family a
  exact ⟨j, hj.ne_zero⟩

theorem translated_frame_forms_proportional {σ : RingAut ℂ} {x x' : V (Fin g)} (h : Z.TranslatedFrame σ x x') :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ i, σ (Z.form i x) = w * Z.form i x' := by
  have hx : (exists_geometric_bound_of_generators c).EtaleSolution (specMap_1 (σ : ℂ →+* ℂ) ≫ (Z.cover x).derivation_compatibility_of_realizations) fun i => σ (Z.form i x) :=
    is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.map (exists_geometric_bound_of_generators c) (σ : ℂ →+* ℂ) (Z.exists_derivation_test_family x)
  rw [← h] at hx
  obtain ⟨w, hw⟩ := (is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.smul (exists_geometric_bound_of_generators c) (Z.exists_derivation_test_family x')).1 hx
  exact ⟨w, w.ne_zero, fun i => congrFun hw i⟩

theorem translated_frame_of_proportional_forms {σ : Eff_100.bou_100 (e '' K)} {x x' : V (Fin g)} {w : ℂ} (w₀ : w ≠ 0)
    (h : ∀ i, σ.1 (Z.form i x) = w * Z.form i x') : Z.TranslatedFrame σ.1 x x' := by
  have fix : (σ.1 : ℂ →+* ℂ).comp (e.comp (algebraMap K Alg_100)) = e.comp (algebraMap K Alg_100) :=
    RingHom.ext fun z => σ.2 _ ⟨_, z.2, rfl⟩
  set Q := WittCoordinateLift.map A (σ.1 : ℂ →+* ℂ) fix (Z.cover x)
  have hQ : Q.derivation_compatibility_of_realizations = specMap_1 (σ.1 : ℂ →+* ℂ) ≫ (Z.cover x).derivation_compatibility_of_realizations := rfl
  have h₁ : (exists_geometric_bound_of_generators c).EtaleSolution Q.derivation_compatibility_of_realizations fun i => σ.1 (Z.form i x) :=
    hQ ▸ is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.map (exists_geometric_bound_of_generators c) (σ.1 : ℂ →+* ℂ) (Z.exists_derivation_test_family x)
  have h₂ : (exists_geometric_bound_of_generators c).EtaleSolution Q.derivation_compatibility_of_realizations (Z.form · x') :=
    (is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.smul (exists_geometric_bound_of_generators c) h₁).2 ⟨(Units.mk0 w w₀)⁻¹, funext fun i => by
      simp [h i, Units.smul_def, w₀]⟩
  have e₁ : Q.hom = (Z.cover x').hom := is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.ext (exists_geometric_bound_of_generators c) h₂ (Z.exists_derivation_test_family x')
  show (Z.cover x').derivation_compatibility_of_realizations = _
  rw [← hQ]
  exact (congrArg (fun P => P.left) e₁).symm

theorem ex_four_mul (s : ℝ) : ex ((((2 ^ 2 : ℕ) : ℝ) : ℂ) * (s : ℂ)) = ex (s : ℂ) ^ 4 := by
  simp only [ex, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem differentiable_point_germ_mul_1 {Ω : Matrix (Fin g) (Fin g) ℂ} {d d' : ℝ} {F G : V (Fin g) → ℂ} (hF : DifferentiablePointGerm Ω d F) (hG : DifferentiablePointGerm Ω d' G) :
    DifferentiablePointGerm Ω (d + d') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e']
  simp only [ex, Complex.ofReal_add, add_mul, mul_add, Complex.exp_add]
  ring

theorem differentiable_point_germ_neg {Ω : Matrix (Fin g) (Fin g) ℂ} {d : ℝ} {F : V (Fin g) → ℂ} (hF : DifferentiablePointGerm Ω d F) :
    DifferentiablePointGerm Ω d fun a => F (-a) := by
  obtain ⟨f, hf, e⟩ := hF
  have hc (x : Fin g → ℝ) : complex_of_rooted_direction_system (-x) = -complex_of_rooted_direction_system x := funext fun i => by simp [complex_of_rooted_direction_system]
  have hp (a : V (Fin g)) : eve_101 Ω (-a) = -eve_101 Ω a := by simp [eve_101, hc, mulVec_neg]; abel
  refine ⟨fun z => f (-z), hf.comp differentiable_id.neg, fun a => ?_⟩
  show F (-a) = _
  rw [e, hp, Prod.fst_neg, hc, neg_dotProduct, dotProduct_neg, neg_neg]

theorem coordinate_comparison_differentiable_germ (i : Fin 4 → Fin m) : DifferentiablePointGerm Z.Ω ((2 ^ 2 : ℕ) : ℝ) (Z.embedding_comparison_of_local_bounds i) := by
  have h := differentiable_point_germ_mul_1 (differentiable_point_germ_mul_1 (Z.analytic_ball_subalgebra (i 0)) (differentiable_point_germ_neg (Z.analytic_ball_subalgebra (i 1))))
    (differentiable_point_germ_mul_1 (Z.analytic_ball_subalgebra (i 2)) (differentiable_point_germ_neg (Z.analytic_ball_subalgebra (i 3))))
  convert h using 1 <;> first | rfl | norm_num

theorem coordinate_comparison_invariant {b : V (Fin g)} (hb : Z.cover b = 0) (i : Fin 4 → Fin m) :
    trdeg_of_independent_coordinate_polynomials ((2 ^ 2 : ℕ) : ℝ) b (Z.embedding_comparison_of_local_bounds i) = Z.embedding_comparison_of_local_bounds i := by
  obtain ⟨χ, hχ⟩ := Z.periodic b hb
  obtain ⟨χ', hχ'⟩ := Z.periodic (-b) (by rw [map_neg, hb, neg_zero])
  have plus (j x) : ex ((sym b x : ℝ) : ℂ) * Z.form j (x + b) = χ * Z.form j x := by
    simpa [trdeg_of_independent_coordinate_polynomials] using congrFun (hχ j) x
  have minus (j x) : ex ((sym b x : ℝ) : ℂ) * Z.form j (-(x + b)) = χ' * Z.form j (-x) := by
    have := congrFun (hχ' j) (-x)
    simp only [trdeg_of_independent_coordinate_polynomials, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul] at this
    rw [show sym (-b) (-x) = sym b x by simp [sym], show -x + -b = -(x + b) by abel] at this
    exact this
  have one : χ * χ' = 1 := by
    obtain ⟨j, hj⟩ := exists_form_ne_zero Z 0
    have h₁ := plus j (-b)
    have h₂ := congrFun (hχ' j) 0
    simp only [trdeg_of_independent_coordinate_polynomials, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul, zero_add, neg_add_cancel] at h₁ h₂
    have s₀ : sym b (-b) = 0 := by simp [sym, dotProduct_comm]
    have s₁ : sym (-b) 0 = 0 := by simp [sym]
    rw [s₀, Complex.ofReal_zero] at h₁
    rw [s₁, Complex.ofReal_zero] at h₂
    simp only [ex, mul_zero, Complex.exp_zero, one_mul] at h₁ h₂
    have : (χ * χ') * Z.form j 0 = 1 * Z.form j 0 := by rw [one_mul]; nth_rw 2 [h₁]; rw [h₂]; ring
    exact mul_right_cancel₀ hj this
  funext x
  simp only [trdeg_of_independent_coordinate_polynomials, PeriodCoverData.embedding_comparison_of_local_bounds]
  rw [ex_four_mul]
  have e₁ := plus (i 0) x
  have e₂ := minus (i 1) x
  have e₃ := plus (i 2) x
  have e₄ := minus (i 3) x
  calc ex ((sym b x : ℝ) : ℂ) ^ 4 * (Z.form (i 0) (x + b) * Z.form (i 1) (-(x + b)) *
        (Z.form (i 2) (x + b) * Z.form (i 3) (-(x + b))))
      = (ex ((sym b x : ℝ) : ℂ) * Z.form (i 0) (x + b)) * (ex ((sym b x : ℝ) : ℂ) * Z.form (i 1) (-(x + b))) *
        ((ex ((sym b x : ℝ) : ℂ) * Z.form (i 2) (x + b)) * (ex ((sym b x : ℝ) : ℂ) * Z.form (i 3) (-(x + b)))) := by
        ring
    _ = (χ * χ') ^ 2 * (Z.form (i 0) x * Z.form (i 1) (-x) * (Z.form (i 2) x * Z.form (i 3) (-x))) := by
        rw [e₁, e₂, e₃, e₄]; ring
    _ = _ := by rw [one, one_pow, one_mul]

theorem period_functions_of_compatible_projection {X : ComplexTorusAction g k (Eff_100.bou_100 (e '' K))} (hX : Z.RelativeSlopeMeasure X) (i : Fin 4 → Fin m) :
    period_function_condition_1 X.Ω X.lattice (2 ^ 2) (Z.embedding_comparison_of_local_bounds i) := by
  refine ⟨by rw [hX.period]; exact_mod_cast coordinate_comparison_differentiable_germ Z i, fun l hl => ?_⟩
  have : chain_of_injective_reindexing l ∈ X.period_subgroup_locus := (ComplexTorusAction.mem_period_lattice_iff (X := X)).2 ⟨l, hl, rfl⟩
  exact_mod_cast coordinate_comparison_invariant Z ((hX.periods _).1 this) i

theorem exists_embedding_coordinate_ne_zero_1 (a : V (Fin g)) : ∃ i, Z.embedding_comparison_of_local_bounds i a ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_form_ne_zero Z a
  obtain ⟨j', hj'⟩ := exists_form_ne_zero Z (-a)
  exact ⟨![j, j', j, j'], by simp [PeriodCoverData.embedding_comparison_of_local_bounds, hj, hj']⟩

theorem proportional_of_proportional_tensor_squares {ι : Type} {s t x y : ι → ℂ} {κ : ℂ} (infinite_place_bounds_1 : κ ≠ 0) (hx : ∃ i, x i ≠ 0)
    (hy : ∃ j, y j ≠ 0) (h : ∀ i j i' j', s i * t j * (s i' * t j') = κ * (x i * y j * (x i' * y j'))) :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ i, s i = w * x i := by
  obtain ⟨i₀, hi₀⟩ := hx
  obtain ⟨j₀, degree_budget⟩ := hy
  have st : s i₀ * t j₀ ≠ 0 := fun z => by
    have := h i₀ j₀ i₀ j₀
    rw [z, zero_mul, eq_comm] at this
    exact mul_ne_zero infinite_place_bounds_1 (mul_ne_zero (mul_ne_zero hi₀ degree_budget) (mul_ne_zero hi₀ degree_budget)) this
  have t₀ : t j₀ ≠ 0 := right_ne_zero_of_mul st
  have s₀ : s i₀ ≠ 0 := left_ne_zero_of_mul st
  refine ⟨κ * (x i₀ * y j₀ * y j₀) / (s i₀ * t j₀ * t j₀),
    div_ne_zero (mul_ne_zero infinite_place_bounds_1 (mul_ne_zero (mul_ne_zero hi₀ degree_budget) degree_budget)) (mul_ne_zero st t₀), fun i => ?_⟩
  have := h i j₀ i₀ j₀
  field_simp
  linear_combination this

theorem reindex_neg_1 (b : auxiliary_index_type (Fin g)) : chain_of_injective_reindexing (-b) = -chain_of_injective_reindexing b := by ext <;> simp [chain_of_injective_reindexing]

theorem reindexed_coordinates_proportional {X : ComplexTorusAction g k (Eff_100.bou_100 (e '' K))} (hX : Z.RelativeSlopeMeasure X) (σ : Eff_100.bou_100 (e '' K))
    {a a' : auxiliary_index_type (Fin g)} (h : X.action σ a = a') :
    ∃ w : ℂ, ∀ i, σ.1 (Z.embedding_comparison_of_local_bounds i (chain_of_injective_reindexing a)) = w * Z.embedding_comparison_of_local_bounds i (chain_of_injective_reindexing a') := by
  have h₁ := (hX.action σ a a').1 h
  have h₂ := (hX.action σ (-a) (-a')).1 (by rw [QuotientAddGroup.mk_neg, map_neg, h, QuotientAddGroup.mk_neg])
  rw [reindex_neg_1, reindex_neg_1] at h₂
  obtain ⟨w, -, hw⟩ := translated_frame_forms_proportional Z h₁
  obtain ⟨w', -, hw'⟩ := translated_frame_forms_proportional Z h₂
  refine ⟨w ^ 2 * w' ^ 2, fun i => ?_⟩
  simp only [PeriodCoverData.embedding_comparison_of_local_bounds, map_mul, hw, hw']
  ring

theorem weighted_frame_of_homogeneous_eval {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ} {q : ℕ} {F : V (Fin g) → ℂ}
    (h : period_function_condition_1 X.Ω X.lattice q F) : Wei_100 (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : auxiliary_index_type (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ NondegenerateAdjointRepresentation (Fin g) := ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • exists_kernel_vector_or_bounded_multiplier l = chain_of_injective_reindexing (2 • k • m) := by
    ext <;> simp [chain_of_injective_reindexing, exists_kernel_vector_or_bounded_multiplier, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

theorem the_104 {X : ComplexTorusAction g k (Eff_100.bou_100 (e '' K))} (hX : Z.RelativeSlopeMeasure X) (σ : Eff_100.bou_100 (e '' K)) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ i, galois_period_compatibility σ.1 (X.action σ) (Z.embedding_comparison_of_local_bounds i) (d • Z.embedding_comparison_of_local_bounds i) := by
  have key (i : Fin 4 → Fin m) : ∃ F', period_function_condition_1 X.Ω X.lattice (2 ^ 2) F' ∧
      galois_period_compatibility σ.1 (X.action σ) (Z.embedding_comparison_of_local_bounds i) F' :=
    exists_galois_period_transform σ two_ne_zero even_two (period_functions_of_compatible_projection Z hX i)
  choose P' hP' h_loc_6147 using key
  have cross (x : V (Fin g)) (hx : IsRat x) (i i' : Fin 4 → Fin m) :
      P' i x * Z.embedding_comparison_of_local_bounds i' x = P' i' x * Z.embedding_comparison_of_local_bounds i x := by
    obtain ⟨a', rfl⟩ := exists_preimage_of_nsmul_kernel hx
    obtain ⟨n, n₀, hn⟩ := X.exists_smul_mem_bounded_closure a'
    obtain ⟨a, ha, hd⟩ := exists_translated_frame_preserving_torsion (X := X) σ (n := 2 * n) (by positivity) a'
    have act : X.action σ a = a' := by
      simpa [TranslatedFrame] using ComplexTorusAction.TranslatedFrame.integral_condition_of_dvd (X := X) (by positivity) (one_dvd _) ha
    obtain ⟨w, hw⟩ := reindexed_coordinates_proportional Z hX σ act
    rw [← action_apply_reindexed (hP' i) (h_loc_6147 i) n₀ (hd n hn) ha, ← action_apply_reindexed (hP' i') (h_loc_6147 i') n₀ (hd n hn) ha,
      hw, hw]
    ring
  obtain ⟨d, hd⟩ := Wei_100.projective_torus_dependence X.exi_130 (mul_ne_zero two_ne_zero X.ne_zero)
    (fun i => weighted_frame_of_homogeneous_eval (period_functions_of_compatible_projection Z hX i)) (fun i => weighted_frame_of_homogeneous_eval (hP' i)) (exists_embedding_coordinate_ne_zero_1 Z) cross
  refine ⟨d, fun d₀ => ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := exists_embedding_coordinate_ne_zero_1 Z 0
    have z := period_vanishing_iff_of_action (hP' i) (h_loc_6147 i) (a := 0) (a' := 0) (by simp)
    rw [indexing_zero, hd, d₀, zero_smul] at z
    exact hi (z.1 rfl)
  · have := h_loc_6147 i
    rwa [hd, Pi.smul_apply] at this

theorem translated_frame_of_paired_label {X : ComplexTorusAction g k (Eff_100.bou_100 (e '' K))} (hX : Z.RelativeSlopeMeasure X) {σ : Eff_100.bou_100 (e '' K)}
    {a a' : V (Fin g)} (h : X.paired_label_condition σ a a') : Z.TranslatedFrame σ.1 a a' := by
  obtain ⟨d, d₀, hd⟩ := the_104 Z hX σ
  obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := h 2 two_ne_zero even_two
  have e₁ (i : Fin 4 → Fin m) : σ.1 (Z.embedding_comparison_of_local_bounds i a) = κ * d * Z.embedding_comparison_of_local_bounds i a' := by
    rw [hκ _ _ (period_functions_of_compatible_projection Z hX i)
      ((theta_function_space X.Ω X.lattice (2 ^ 2)).smul_mem d (period_functions_of_compatible_projection Z hX i)) (hd i), Pi.smul_apply,
      smul_eq_mul, mul_assoc]
  obtain ⟨w, w₀, hw⟩ := proportional_of_proportional_tensor_squares (s := fun j => σ.1 (Z.form j a)) (t := fun j => σ.1 (Z.form j (-a)))
    (x := (Z.form · a')) (y := (Z.form · (-a'))) (mul_ne_zero infinite_place_bounds_1 d₀) (exists_form_ne_zero Z a')
    (exists_form_ne_zero Z (-a')) fun i j i' j' => by
      simpa [PeriodCoverData.embedding_comparison_of_local_bounds, map_mul] using e₁ ![i, j, i', j']
  exact translated_frame_of_proportional_forms Z w₀ hw

end number_field_ideal_factorization_condition

open number_field_ideal_factorization_condition in
theorem geometric_matrix_of_submodule_data : lattice_span_and_projective_evaluation → ideal_class_condition → ideal_class_condition_4 → number_field_ideal_factorization_condition := by
  intro _ hex h_loc_23147 K _ A e m c U t u _ k Z X hX
  refine ⟨⟨two_ne_zero, even_two, period_functions_of_compatible_projection Z hX, ⊤, by simp, fun σ _ => the_104 Z hX σ⟩,
    exists_embedding_coordinate_ne_zero_1 Z, fun σ a a' => ⟨translated_frame_of_paired_label Z hX, fun h => ?_⟩⟩
  obtain ⟨a'', h''⟩ := hex _ _ _ X σ a
  refine ((h_loc_23147 _ _ _ X σ).1 a a'' a a' h'' (by simp)).2 ?_
  rw [hX.periods, map_sub, sub_eq_zero]
  exact WittCoordinateLift.ext (h.trans (translated_frame_of_paired_label Z hX h'').symm)

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
