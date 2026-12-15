import P.PrimitiveRootExInvSq_M99682
import P.EvalSmulOfHomogeneousTernary_M55660
import P.CoeffMapAddHom_M41047

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix w_arith.AbelianHeights_1 MvPolynomial

variable {g M n : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {K : Type} [Field K]

private theorem four_divides_size (hM : polynomial_dimension_bound g ∣ M) : 4 ∣ M :=
  ((Dvd.intro (2 ^ (g + 2) * (g + 2).factorial) (by unfold matrix_dimension_bound_1; ring) : 4 ∣ matrix_dimension_bound_1 g).mul_right _).trans hM

private theorem mem_theta_kernel_iff (i : K →+* ℂ) (θ : (Fin g → ℂ) → Der_100 g M → ℂ)
    (G : MvPolynomial (Der_100 g M) K) :
    G ∈ RingHom.ker (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) fun c z => θ z c) ↔
      ∀ z, eval₂ i (θ z) G = 0 := by
  rw [RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => Eq.congr_left ?_
  exact eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) _ _ G

private theorem mem_period_relation_ideal_iff_1 (i : K →+* ℂ) (G : MvPolynomial (Der_100 g M) K) :
    G ∈ period_relation_ideal K i Ω M ↔ ∀ z, eval₂ i (the_102 M Ω z) G = 0 :=
  mem_theta_kernel_iff i _ G

private theorem etale_presentation_of_coordinates (M₀ : M ≠ 0) (h₄ : 4 ∣ M) (h : Adj_101 Ω) {i : K →+* ℂ}
    {y : Der_100 g M → K} (hy : embedded_coordinate_condition i (theta_value_at_level M Ω) y) :
    is_etale_polynomial_presentation i y (theta_value_at_level M Ω) := by
  obtain ⟨κ, hκ⟩ := hy
  refine ⟨κ, ?_, hκ⟩
  rintro rfl
  refine Adj_101.reduction_ne_zero_of_even h (even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)) M₀ 0 (funext fun b => ?_)
  have value : complex_relation_coefficient b * EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b) = 0 :=
    (theta_value_factorization h.1 b).symm.trans ((congrFun hκ b).trans (zero_mul _))
  have e : EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b) = 0 := (mul_eq_zero.1 value).resolve_left (Complex.exp_ne_zero _)
  rw [ComplexArithmetic.K.exi_110, trdeg_of_independent_coordinate_polynomials, smul_zero, zero_add, e, mul_zero, Pi.zero_apply]

private theorem exists_etale_theta_presentation (z : AlgebraicPeriodData g M K) (M₀ : M ≠ 0) :
    ∃ y : Der_100 g M → K, is_etale_polynomial_presentation z.i y (theta_value_at_level M z.Ω) := by
  obtain ⟨ζ, e⟩ := z.root
  obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := z.torsion_subgroup_reduction
  refine ⟨fun b => ζ ^ (∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)) * z.y b, κ, infinite_place_bounds_1, funext fun b => ?_⟩
  have phase : z.i (ζ ^ (∑ j, (b.1 j : ℕ) * (b.2 j : ℕ))) = complex_relation_coefficient b := by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, e, ← zpow_natCast, ← ex_int_mul, complex_relation_coefficient]
    congr 1
    simp only [dotProduct, complex_of_rooted_direction_system, field_range_le_of_ratios_generate]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have value : EvenAutomorphicFunctionConditions z.Ω (field_range_le_of_ratios_generate b) = κ * z.i (z.y b) := congrFun hκ b
  rw [theta_value_factorization z.exi_130.1, value, Pi.smul_apply, Function.comp_apply, map_mul, phase,
    smul_eq_mul, mul_left_comm]

private theorem map_homogeneous_component_4 {ι : Type} (i : K →+* ℂ) (k : ℕ) (G : MvPolynomial ι K) :
    map i (homogeneousComponent k G) = homogeneousComponent k (map i G) := by
  ext d
  simp only [coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

private theorem theta_vanishing_iff_components (hg : g ≠ 0) (M₀ : M ≠ 0) (h : Adj_101 Ω) (i : K →+* ℂ)
    (σ : Der_100 g M → Der_100 g M) (ε : Der_100 g M → ℂ)
    (G : MvPolynomial (Der_100 g M) K) :
    (∀ z, eval₂ i (fun c => ε c * the_102 M Ω z (σ c)) G = 0) ↔
      ∀ k z, eval₂ i (fun c => ε c * the_102 M Ω z (σ c)) (homogeneousComponent k G) = 0 := by
  refine ⟨fun hG k z => ?_, fun hG z => ?_⟩
  · rw [← eval_map, map_homogeneous_component_4]
    exact transformed_theta_components_vanish hg M₀ h σ ε (fun z => (eval_map _ _ _).trans (hG z)) k z
  · rw [← sum_homogeneousComponent G, eval₂_sum]
    exact Finset.sum_eq_zero fun k _ => hG k z

private theorem theta_coordinate_conjugation [NumberField K] {i s : K →+* ℂ} (M₀ : M ≠ 0) (hM : polynomial_dimension_bound g ∣ M)
    (hn : n.Coprime M) {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (hs : s ζ = ex (2 / M ^ 2) ^ n) (h : Adj_101 Ω) (h' : Adj_101 Ω')
    {y : Der_100 g M → K} (hy : is_etale_polynomial_presentation i y (theta_value_at_level M Ω))
    (hy' : is_etale_polynomial_presentation s y (twisted_theta_family M n Ω' 0)) (G : MvPolynomial (Der_100 g M) K) :
    (∀ z, eval₂ i (the_102 M Ω z) G = 0) ↔ ∀ z, eval₂ s (twisted_theta_family M n Ω' z) G = 0 := by
  rcases eq_or_ne g 0 with rfl | hg
  · have one (W : Matrix (Fin 0) (Fin 0) ℂ) (z) (j : K →+* ℂ) :
        eval₂ j (the_102 M W z) G = 0 ↔ eval 1 G = 0 := by
      rw [← map_eq_zero_iff j j.injective, ← coe_eval₂Hom, eval, map_eval₂Hom, RingHom.comp_id]
      simp only [Pi.one_apply, map_one, funext (theta_value_genus_zero W z)]
    have twist (z) : twisted_theta_family M n Ω' z = the_102 M Ω' z :=
      (funext fun c => congrArg (theta_lattice_term M Ω' z) (Subsingleton.elim _ _)).trans (twisted_theta_one h' z)
    simp only [twist, one]
  · obtain ⟨σ, ε, -, -, -, twist⟩ := theta_series_specialization (g := g) M₀ (four_divides_size hM) hn
    have e (z) : twisted_theta_family M n Ω' z = fun c => ε c * the_102 M Ω' z (σ c) := funext fun c => twist Ω' z c h'
    have left := theta_vanishing_iff_components hg M₀ h i id 1 G
    have right := theta_vanishing_iff_components hg M₀ h' s σ ε G
    simp only [Pi.one_apply, one_mul, id] at left
    simp only [← e] at right
    rw [left, right]
    exact forall_congr' fun k =>
      twisted_theta_presentation_transfer M₀ hM hi hs h h' hy hy' (homogeneousComponent_isHomogeneous k G)

private theorem theta_representation_degree_bound [NumberField K] {i : K →+* ℂ} (M₀ : M ≠ 0) (hM : polynomial_dimension_bound g ∣ M)
    {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (h : Adj_101 Ω) {y : Der_100 g M → K}
    (hy : is_etale_polynomial_presentation i y (theta_value_at_level M Ω)) {k : ℕ} (hk : k ≠ 0) {G : MvPolynomial (Der_100 g M) ℂ}
    (hG : G.IsHomogeneous k) (zero : ∀ z, eval (the_102 M Ω z) G = 0) :
    G ∈ Ideal.map (map i) (period_relation_ideal K i Ω M) := by
  obtain ⟨m, hm⟩ := exists_uniform_theta_extension
    (Nat.le_of_dvd (Nat.pos_of_ne_zero M₀) ((Dvd.intro _ rfl).trans hM)) (four_divides_size hM) hk
  obtain ⟨F, _, _, _, z, rfl, rfl, -⟩ := hm Ω h K i y (hy.imp fun _ e => e.2)
  obtain ⟨w, hw⟩ := exists_etale_theta_presentation z (mul_ne_zero M₀ hk)
  obtain ⟨ξ, hξ⟩ := z.root
  obtain ⟨x, hx⟩ := adjoint_orbit_of_coprime M₀ (four_divides_size hM) hk (ξ ^ 2) w
  have square : z.i (ξ ^ 2) = ex (2 / (M * k : ℕ) ^ 2) ^ 1 := by
    rw [map_pow, hξ, ← zpow_natCast, ← ex_int_mul, pow_one]
    congr 1
    push_cast
    ring
  have points := (hx z.i 1 z.Ω (Nat.coprime_one_left _) square h (by rw [twisted_theta_one h]; exact hw)).2
  simp only [twisted_theta_one h] at points
  have comap : period_relation_ideal K (z.i.comp (algebraMap K F)) z.Ω M =
      (period_relation_ideal ℂ (RingHom.id ℂ) z.Ω M).comap (map (z.i.comp (algebraMap K F))) := by
    ext P
    simp only [Ideal.mem_comap, mem_period_relation_ideal_iff_1, eval₂_id, eval_map]
  have := Module.Finite.of_restrictScalars_finite ℚ K F
  refine Submodule.span_induction ?_ (Ideal.zero_mem _) (fun _ _ _ _ => Ideal.add_mem _)
    (fun c P _ hP => smul_eq_C_mul P c ▸ Ideal.mul_mem_left _ _ hP)
    (mem_span_map_of_homogeneous_vanishing z.i x hG ((points G hG).1 zero))
  rintro _ ⟨H, ⟨hH, frobenius_lift_approximation⟩, rfl⟩
  rw [comap]
  refine mem_map_ideal_of_conjugates_mem z.i fun s hs => ?_
  have base := (points _ (hH.map z.i)).2 fun a => by
    rw [eval_map, ← eval₂_comp, frobenius_lift_approximation, map_zero]
  have conjugate := (twisted_theta_presentation_transfer (n := 1) (i := z.i) (s := s) (ζ := algebraMap K F ζ)
    (y := algebraMap K F ∘ y) M₀ hM hi (by rw [pow_one, ← hi, ← hs]; rfl) h h hy
    (by rw [twisted_theta_one h]; rw [← hs] at hy; exact hy) hH).1 fun v => (eval_map _ _ _).symm.trans (base v)
  simpa only [mem_period_relation_ideal_iff_1, eval₂_id, eval_map, twisted_theta_one h] using conjugate

private theorem map_period_relation_ideal [NumberField K] {i : K →+* ℂ} (M₀ : M ≠ 0) (hM : polynomial_dimension_bound g ∣ M)
    {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (h : Adj_101 Ω) {y : Der_100 g M → K}
    (hy : is_etale_polynomial_presentation i y (theta_value_at_level M Ω)) :
    Ideal.map (map i) (period_relation_ideal K i Ω M) = period_relation_ideal ℂ (RingHom.id ℂ) Ω M := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun P hP => ?_) fun G hG => ?_
  · simpa only [Ideal.mem_comap, mem_period_relation_ideal_iff_1, eval₂_id, eval_map] using hP
  rw [mem_period_relation_ideal_iff_1] at hG
  rcases eq_or_ne g 0 with rfl | hg
  · have reduce (P : MvPolynomial (Der_100 0 M) ℂ) :
        P - C (eval 1 P) ∈ Ideal.map (map i) (period_relation_ideal K i Ω M) := by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa only [map_add, add_sub_add_comm] using add_mem hp hq
      | mul_X p c hp =>
        have generator : map i (X c - 1) ∈ Ideal.map (map i) (period_relation_ideal K i Ω M) :=
          Ideal.mem_map_of_mem _ ((mem_period_relation_ideal_iff_1 _ _).2 fun z => by simp [theta_value_genus_zero])
        convert add_mem (Ideal.mul_mem_left _ p generator) hp using 1
        simp only [map_mul, map_sub, map_X, map_one, eval_X, Pi.one_apply]
        ring
    have value : eval 1 G = 0 := by
      rw [← hG 0, funext (theta_value_genus_zero Ω 0)]
      rfl
    simpa [value] using reduce G
  · have parts := theta_vanishing_iff_components hg M₀ h (RingHom.id ℂ) id 1 G
    simp only [Pi.one_apply, one_mul, id] at parts
    rw [← sum_homogeneousComponent G]
    refine sum_mem fun k _ => ?_
    rcases eq_or_ne k 0 with rfl | hk
    · have constant := parts.1 hG 0 0
      rw [homogeneousComponent_zero, eval₂_C, RingHom.id_apply] at constant
      rw [homogeneousComponent_zero, constant, C_0]
      exact zero_mem _
    · exact theta_representation_degree_bound M₀ hM hi h hy hk (homogeneousComponent_isHomogeneous k G) (parts.1 hG k)

theorem ideal_condition_of_dimension_dvd (M₀ : M ≠ 0) (hM : polynomial_dimension_bound g ∣ M) : bombieri_lang_height_condition g M := by
  intro τ h L _ _ i y hy root
  have hy' := etale_presentation_of_coordinates M₀ (four_divides_size hM) h hy
  refine ⟨?_, fun s => ?_⟩
  · obtain ⟨ζ, -, -, hi, -⟩ := exists_valuation_balancing_exponent M₀ i i root
    exact map_period_relation_ideal M₀ hM hi h hy'
  obtain ⟨ζ, n, hn, hi, hs⟩ := exists_valuation_balancing_exponent M₀ i s root
  obtain ⟨W, hW, conjugate⟩ := exists_twisted_theta_presentation
    (Nat.le_of_dvd (Nat.pos_of_ne_zero M₀) ((Dvd.intro _ rfl).trans hM)) (four_divides_size hM) hi hs h hy'
  obtain ⟨σ, ε, unit, -, -, twist⟩ := theta_series_specialization (g := g) M₀ (four_divides_size hM) hn
  have e (z) : twisted_theta_family M n W z = fun c => ε c * the_102 M W z (σ c) := funext fun c => twist W z c hW
  obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := conjugate
  refine ⟨W, σ, ε, κ, hW, fun c => Complex.norm_eq_one_of_pow_eq_one (unit c) M₀, Ideal.ext fun G => ?_,
    (e 0).symm.trans hκ⟩
  rw [mem_period_relation_ideal_iff_1, theta_coordinate_conjugation M₀ hM hn hi hs h hW hy' ⟨κ, infinite_place_bounds_1, hκ⟩]
  simp only [e]
  exact (mem_theta_kernel_iff s (fun z c => ε c * the_102 M W z (σ c)) G).symm

end NumberFieldEmbeddings_1
