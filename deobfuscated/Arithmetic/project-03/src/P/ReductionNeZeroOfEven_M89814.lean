import P.DistLeOfRareResidueError_M44587
import P.ExAdd_M02708

namespace ComplexArithmetic.K

open Complex Matrix Topology

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

theorem dense_nonzero_locus_of_nonzero_germ (h : Adj_101 Ω) {k : ℝ} {F : V n → ℂ} (hF : DifferentiablePointGerm Ω k F) (hn : F ≠ 0) :
    Dense {x | F x ≠ 0} := by
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  obtain ⟨f, hf, e⟩ := hF
  have pair_eq_code_of_equality : f ≠ 0 := by
    rintro rfl
    exact hn (funext fun a => by simp [e])
  have := (dense_nonzero_of_differentiable hf pair_eq_code_of_equality).preimage P.toHomeomorph.isOpenMap
  convert this using 1
  ext x
  simp [e, ex_ne_zero_1, hP]

theorem is_open_norm_add_ne_zero (h : Adj_101 Ω) (a : V n) : IsOpen {x | EvenAutomorphicFunctionConditions Ω (a + x) ≠ 0} :=
  isOpen_ne_fun (h.integral_of_derivation_valuation_bounds.continuous_of_power_perturbation_bound.comp (by fun_prop)) continuous_const

theorem dense_translated_nonvanishing (h : Adj_101 Ω) (a : V n) : Dense {x | EvenAutomorphicFunctionConditions Ω (a + x) ≠ 0} :=
  (dense_nonzero_locus_of_nonzero_germ h h.integral_of_derivation_valuation_bounds h.automorphic_norm_ne_zero).preimage (Homeomorph.addLeft a).isOpenMap

theorem Adj_101.reduction_ne_zero_of_even (h : Adj_101 Ω) (hm : Even m) (h0 : m ≠ 0) (a : V n) : exi_110 m Ω a ≠ 0 := by
  intro wed_100
  set y := (m / 2 : ℝ) • a with hy
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := ((dense_translated_nonvanishing h y).inter_of_isOpen_left (dense_translated_nonvanishing h (-y))
    (is_open_norm_add_ne_zero h y)).nonempty
  obtain ⟨e, he⟩ := automorphic_product_scaled h hm h0 (a := u) (b := u) (c := -u) (d := -u) (by abel)
  have := he a
  rw [wed_100, ← hy] at this
  have triple_sub_one_mul_eq_zero : EvenAutomorphicFunctionConditions Ω (y + -u) ≠ 0 := by
    rw [← automorphic_norm_neg, show -(y + -u) = -y + u by abel]
    exact mem_subfield_of_algebraic_sequence
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero u1 u1) triple_sub_one_mul_eq_zero) triple_sub_one_mul_eq_zero this.symm

omit [Fintype n] in
theorem lattice_embedding_basis (i : n) : exists_kernel_vector_or_bounded_multiplier (Pi.single i 1, 0) = ((Pi.single i 1, 0) : V n) := by
  ext j
  · by_cases e : j = i
    · subst e; simp [exists_kernel_vector_or_bounded_multiplier]
    · simp [exists_kernel_vector_or_bounded_multiplier, e]
  · simp [exists_kernel_vector_or_bounded_multiplier]

omit [Fintype n] in
theorem embedding_single_eq (i : n) : exists_kernel_vector_or_bounded_multiplier (0, Pi.single i 1) = ((0, Pi.single i 1) : V n) := by
  ext j
  · simp [exists_kernel_vector_or_bounded_multiplier]
  · by_cases e : j = i
    · subst e; simp [exists_kernel_vector_or_bounded_multiplier]
    · simp [exists_kernel_vector_or_bounded_multiplier, e]

theorem lin_102 {N : V n →ₗ[ℝ] ℝ} (hN : ∀ l, N (exists_kernel_vector_or_bounded_multiplier l) = 0) : N = 0 := by
  apply LinearMap.prod_ext
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [lattice_embedding_basis] using hN (Pi.single i 1, 0)
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [embedding_single_eq] using hN (0, Pi.single i 1)

theorem norm_ex (r : ℝ) : ‖ex r‖ = 1 := by
  rw [ex, show (Real.pi : ℂ) * I * r = ((Real.pi * r : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem exists_int_of_ex_two_mul_eq_one {r : ℝ} (h : ex ((2 * r : ℝ) : ℂ) = 1) : ∃ k : ℤ, r = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨k, ?_⟩
  have p : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by simp) I_ne_zero
  have : (r : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ p
    push_cast at hk
    linear_combination hk / 2
  exact_mod_cast this

theorem automorphic_lattice_translate (h : Adj_101 Ω) (a w : V n) (l : (n → ℤ) × (n → ℤ)) :
    trdeg_of_independent_coordinate_polynomials 1 a (EvenAutomorphicFunctionConditions Ω) (w + exists_kernel_vector_or_bounded_multiplier l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(sym (exists_kernel_vector_or_bounded_multiplier l) w : ℝ)) *
      ex ((2 * sym a (exists_kernel_vector_or_bounded_multiplier l) : ℝ) : ℂ) * trdeg_of_independent_coordinate_polynomials 1 a (EvenAutomorphicFunctionConditions Ω) w := by
  simp only [trdeg_of_independent_coordinate_polynomials, add_right_comm w (exists_kernel_vector_or_bounded_multiplier l), automorphic_norm_formula h]
  have e : ex ((1 : ℝ) * sym a (w + exists_kernel_vector_or_bounded_multiplier l)) * ex (-(sym (exists_kernel_vector_or_bounded_multiplier l) (w + a) : ℝ)) =
      ex (-(sym (exists_kernel_vector_or_bounded_multiplier l) w : ℝ)) * ex ((2 * sym a (exists_kernel_vector_or_bounded_multiplier l) : ℝ) : ℂ) * ex ((1 : ℝ) * sym a w) := by
    rw [← ex_add_1, ← ex_add_1, ← ex_add_1]
    congr 1
    rw [sym_add_right, sym_add_right, sym_skew_1 (exists_kernel_vector_or_bounded_multiplier l) a]
    push_cast
    ring
  linear_combination ((-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * EvenAutomorphicFunctionConditions Ω (w + a)) * e

omit [DecidableEq n] in
theorem automorphic_norm_addition_identity (a : V n) {x y z w : V n} (hs : x + y + z + w = 0) :
    trdeg_of_independent_coordinate_polynomials 1 a (EvenAutomorphicFunctionConditions Ω) x * trdeg_of_independent_coordinate_polynomials 1 a (EvenAutomorphicFunctionConditions Ω) y * trdeg_of_independent_coordinate_polynomials 1 a (EvenAutomorphicFunctionConditions Ω) z * trdeg_of_independent_coordinate_polynomials 1 a (EvenAutomorphicFunctionConditions Ω) w =
      EvenAutomorphicFunctionConditions Ω (a + x) * EvenAutomorphicFunctionConditions Ω (a + y) * EvenAutomorphicFunctionConditions Ω (a + z) * EvenAutomorphicFunctionConditions Ω (a + w) := by
  have e : ex ((1 : ℝ) * sym a x) * ex ((1 : ℝ) * sym a y) * ex ((1 : ℝ) * sym a z) *
      ex ((1 : ℝ) * sym a w) = 1 := by
    simp only [ofReal_one, one_mul]
    rw [← ex_add_1, ← ex_add_1, ← ex_add_1, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← sym_add_right, ← sym_add_right, ← sym_add_right, hs, sym_zero_1]
    simp [ex_zero_1]
  simp only [trdeg_of_independent_coordinate_polynomials, add_comm _ a]
  linear_combination (EvenAutomorphicFunctionConditions Ω (a + x) * EvenAutomorphicFunctionConditions Ω (a + y) * EvenAutomorphicFunctionConditions Ω (a + z) * EvenAutomorphicFunctionConditions Ω (a + w)) * e

theorem Adj_101.has_lattice_difference_of_proportional (h : Adj_101 Ω) {a a' : V n} {c : ℂ} (k : exi_110 2 Ω a = c • exi_110 2 Ω a') :
    ∃ l, a = a' + exists_kernel_vector_or_bounded_multiplier l := by
  classical
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  have c0 : c ≠ 0 := by
    rintro rfl
    exact h.reduction_ne_zero_of_even even_two two_ne_zero a (by simpa using k)
  set F := trdeg_of_independent_coordinate_polynomials 1 a (EvenAutomorphicFunctionConditions Ω) with hF
  set G := trdeg_of_independent_coordinate_polynomials 1 a' (EvenAutomorphicFunctionConditions Ω) with hG
  set S : Set (V n) := {x | EvenAutomorphicFunctionConditions Ω (a + x) ≠ 0} ∩ {x | EvenAutomorphicFunctionConditions Ω (a' + x) ≠ 0} with hS
  have ho : IsOpen S := (is_open_norm_add_ne_zero h a).inter (is_open_norm_add_ne_zero h a')
  have hd : Dense S := (dense_translated_nonvanishing h a).inter_of_isOpen_left (dense_translated_nonvanishing h a')
    (is_open_norm_add_ne_zero h a)
  have fixed_subfield : ∀ x ∈ S, F x ≠ 0 := fun x hx =>
    mul_ne_zero (ex_ne_zero_1 _) (by rw [add_comm]; exact hx.1)
  have period_function_space : ∀ x ∈ S, G x ≠ 0 := fun x hx =>
    mul_ne_zero (ex_ne_zero_1 _) (by rw [add_comm]; exact hx.2)
  let r : V n → ℂˣ := fun x =>
    if hx : x ∈ S then Units.mk0 (F x / G x) (div_ne_zero (fixed_subfield x hx) (period_function_space x hx)) else 1
  have hr : ∀ x ∈ S, (r x : ℂ) = F x / G x := fun x hx => by simp only [r, dif_pos hx]; rfl
  obtain ⟨χ, C, hχ, hC⟩ := four_term_relation_extension ho hd (h := r) (s₀ := 0) (c := Units.mk0 c c0) (by
    intro x hx y hy z hz w hw hs
    apply Units.ext
    simp only [Units.val_mul, hr _ hx, hr _ hy, hr _ hz, hr _ hw, Units.val_mk0]
    obtain ⟨e, he⟩ := automorphic_product_scaled h even_two two_ne_zero hs
    have e1 := he a
    have e2 := he a'
    simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
      one_smul] at e1 e2
    rw [← automorphic_norm_addition_identity _ hs] at e1 e2
    have spe_100 : F x * F y * F z * F w = c * (G x * G y * G z * G w) := by
      rw [hF, hG, ← e1, ← e2, k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have := period_function_space x hx
    have := period_function_space y hy
    have := period_function_space z hz
    have := period_function_space w hw
    field_simp
    linear_combination spe_100)
  let X : V n → ℂ := fun x => χ x
  have first_variable_not_mem_ideal : ∀ x, X x ≠ 0 := fun x => (χ x).ne_zero
  have vector_action_mul_apply : ∀ x y, X (x + y) = X x * X y := fun x y => by simp only [X, hχ, Units.val_mul]
  have finite_scale_index : ∀ x ∈ S, X x = F x / G x / C := fun x hx => by
    rw [← hr x hx, hC x hx]
    simp [X]
  have exists_minor_with_bounded_coordinates_1 : X 0 = 1 := by
    have := vector_action_mul_apply 0 0
    rw [add_zero] at this
    exact (mul_right_eq_self₀.1 this.symm).resolve_right (first_variable_not_mem_ideal 0)
  obtain ⟨f, hf, lie_generators_eq_smul⟩ := h.integral_of_derivation_valuation_bounds.trdeg_of_independent_coordinate_polynomials h a
  obtain ⟨g, hg, eg⟩ := h.integral_of_derivation_valuation_bounds.trdeg_of_independent_coordinate_polynomials h a'
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ (fun z => X (P.symm z)) (P w) := by
    have symmetric_shear_conjugation : g (P w) ≠ 0 := by
      have := period_function_space w hw
      rw [hG, eg, ← hP] at this
      exact right_ne_zero_of_mul this
    have : DifferentiableAt ℂ (fun z => f z * (g z)⁻¹ * (C : ℂ)⁻¹) (P w) :=
      ((hf _).mul ((hg _).inv symmetric_shear_conjugation)).mul_const _
    apply this.congr_of_eventuallyEq
    have : ∀ᶠ z in 𝓝 (P w), P.symm z ∈ S :=
      P.symm.continuous.continuousAt.eventually (ho.mem_nhds (by simpa using hw))
    filter_upwards [this] with z hz
    rw [finite_scale_index _ hz, hF, hG, lie_generators_eq_smul, eg, mul_div_mul_left _ _ (ex_ne_zero_1 _), ← hP, P.apply_symm_apply,
      div_eq_mul_inv, div_eq_mul_inv]
  have D2 : Differentiable ℂ fun z => X (P.symm z) := by
    intro z₀
    have : (fun z => X (P.symm z)) =
        fun z => X (P.symm (z + (P w - z₀))) * X (P.symm (z₀ - P w)) := by
      funext z
      rw [← vector_action_mul_apply, ← map_add]
      congr 2
      abel
    rw [this]
    refine DifferentiableAt.mul_const ?_ _
    exact DifferentiableAt.comp (g := fun z => X (P.symm z)) z₀ (by simpa using D1) (by fun_prop)
  have h_cont_92 : Continuous X := by
    have := D2.continuous.comp P.continuous
    convert this using 1
    funext x
    simp
  have normalization_eq : ∀ l, X (exists_kernel_vector_or_bounded_multiplier l) = ex ((2 * sym (a - a') (exists_kernel_vector_or_bounded_multiplier l) : ℝ) : ℂ) := by
    intro l
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := (hd.inter_of_isOpen_left
      (hd.preimage (Homeomorph.addRight (exists_kernel_vector_or_bounded_multiplier l)).isOpenMap) ho).nonempty
    have e1 := finite_scale_index _ mem_subfield_of_algebraic_sequence
    simp only [Homeomorph.coe_addRight] at e1
    rw [vector_action_mul_apply, finite_scale_index _ u1, hF, hG, automorphic_lattice_translate h, automorphic_lattice_translate h, ← hF, ← hG] at e1
    have e2 : ex ((2 * sym a (exists_kernel_vector_or_bounded_multiplier l) : ℝ) : ℂ) =
        ex ((2 * sym (a - a') (exists_kernel_vector_or_bounded_multiplier l) : ℝ) : ℂ) * ex ((2 * sym a' (exists_kernel_vector_or_bounded_multiplier l) : ℝ) : ℂ) := by
      rw [← ex_add_1, ← ofReal_add, ← mul_add, ← sym_add_left, sub_add_cancel]
    rw [e2] at e1
    have := fixed_subfield u u1
    have := period_function_space u u1
    have := C.ne_zero
    have := ex_ne_zero_1 (-(sym (exists_kernel_vector_or_bounded_multiplier l) u : ℝ))
    have := ex_ne_zero_1 ((2 * sym a' (exists_kernel_vector_or_bounded_multiplier l) : ℝ) : ℂ)
    have : (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) ≠ 0 := zpow_ne_zero _ (by simp)
    field_simp at e1
    exact e1
  let N : V n →+ ℝ := AddMonoidHom.mk' (fun x => Real.log ‖X x‖) fun x y => by
    rw [vector_action_mul_apply, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (first_variable_not_mem_ideal x)) (norm_ne_zero_iff.2 (first_variable_not_mem_ideal y))]
  have UnitRatioConditions : Continuous N := h_cont_92.norm.log fun x => norm_ne_zero_iff.2 (first_variable_not_mem_ideal x)
  have is_compatible_lie_extension := lin_102 (N := (N.toRealLinearMap UnitRatioConditions : V n →ₗ[ℝ] ℝ)) fun l => by
    change Real.log ‖X (exists_kernel_vector_or_bounded_multiplier l)‖ = 0
    rw [normalization_eq, norm_ex, Real.log_one]
  have log_growth_profile : ∀ x, ‖X x‖ = 1 := fun x => by
    have : Real.log ‖X x‖ = 0 := LinearMap.congr_fun is_compatible_lie_extension x
    rw [← Real.exp_log (norm_pos_iff.2 (first_variable_not_mem_ideal x)), this, Real.exp_zero]
  have h_loc_5076 : ∀ x, X x = 1 := fun x => by
    have := D2.apply_eq_apply_of_bounded
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset (by
        rintro _ ⟨z, rfl⟩
        simp [log_growth_profile])) (P x) (P 0)
    simpa [exists_minor_with_bounded_coordinates_1] using this
  have I : ∀ l, ∃ k : ℤ, sym (a - a') (exists_kernel_vector_or_bounded_multiplier l) = k := fun l => exists_int_of_ex_two_mul_eq_one (by rw [← normalization_eq, h_loc_5076])
  choose κ hκ using I
  refine ⟨(fun i => κ (0, Pi.single i 1), fun i => -κ (Pi.single i 1, 0)), ?_⟩
  ext i
  · have := hκ (0, Pi.single i 1)
    rw [embedding_single_eq] at this
    simp [sym] at this
    simp only [exists_kernel_vector_or_bounded_multiplier, Prod.fst_add, Pi.add_apply]
    linarith
  · have := hκ (Pi.single i 1, 0)
    rw [lattice_embedding_basis] at this
    simp [sym] at this
    simp only [exists_kernel_vector_or_bounded_multiplier, Prod.snd_add, Pi.add_apply]
    push_cast
    linarith

omit [Fintype n] [DecidableEq n] in
theorem valuation_estimate_add (a b : n → ℝ) : complex_of_rooted_direction_system (a + b) = complex_of_rooted_direction_system a + complex_of_rooted_direction_system b := by
  funext i; simp [complex_of_rooted_direction_system]

theorem analytic_on_period_function (h : Adj_101 Ω) : AnalyticOnNhd ℂ (exists_aeval_compatible_specialization Ω) Set.univ :=
  differentiable_matrix_family (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h

theorem period_function_product_identity (h : Adj_101 Ω) {a b c d : n → ℂ} (hs : a + b + c + d = 0) :
    ∃ e : FiniteRelationWitnesses n 2 → ℂ, ∀ z, ∑ i, e i * weierstrass_root_parameters 2 Ω z i =
      exists_aeval_compatible_specialization Ω (z + a) * exists_aeval_compatible_specialization Ω (z + b) * exists_aeval_compatible_specialization Ω (z + c) * exists_aeval_compatible_specialization Ω (z + d) := by
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  obtain ⟨a, rfl⟩ := P.surjective a
  obtain ⟨b, rfl⟩ := P.surjective b
  obtain ⟨c, rfl⟩ := P.surjective c
  obtain ⟨d, rfl⟩ := P.surjective d
  have hs' : a + b + c + d = 0 := P.injective (by simpa using hs)
  obtain ⟨e, he⟩ := automorphic_product_scaled h even_two two_ne_zero hs'
  set K := ex (complex_of_rooted_direction_system a.1 ⬝ᵥ P a + complex_of_rooted_direction_system b.1 ⬝ᵥ P b + complex_of_rooted_direction_system c.1 ⬝ᵥ P c + complex_of_rooted_direction_system d.1 ⬝ᵥ P d) with hK
  have K0 : K ≠ 0 := ex_ne_zero_1 _
  refine ⟨fun i => K⁻¹ * e i, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := he x
  simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
    one_smul, h.four_tuple_congr, EvenAutomorphicFunctionConditions, ← hP, map_add, Pi.smul_apply, smul_eq_mul, Prod.fst_add,
    valuation_estimate_add] at e1
  have e2 : ex ((complex_of_rooted_direction_system x.1 + complex_of_rooted_direction_system a.1) ⬝ᵥ (P x + P a)) * ex ((complex_of_rooted_direction_system x.1 + complex_of_rooted_direction_system b.1) ⬝ᵥ (P x + P b)) *
      ex ((complex_of_rooted_direction_system x.1 + complex_of_rooted_direction_system c.1) ⬝ᵥ (P x + P c)) * ex ((complex_of_rooted_direction_system x.1 + complex_of_rooted_direction_system d.1) ⬝ᵥ (P x + P d)) =
      ex (2 ^ 2 * (complex_of_rooted_direction_system x.1 ⬝ᵥ P x)) * K := by
    rw [hK, ← ex_add_1, ← ex_add_1, ← ex_add_1, ← ex_add_1]
    congr 1
    have s1 : complex_of_rooted_direction_system x.1 ⬝ᵥ P a + complex_of_rooted_direction_system x.1 ⬝ᵥ P b + complex_of_rooted_direction_system x.1 ⬝ᵥ P c + complex_of_rooted_direction_system x.1 ⬝ᵥ P d = 0 := by
      rw [← dotProduct_add, ← dotProduct_add, ← dotProduct_add, hs, dotProduct_zero]
    have s2 : complex_of_rooted_direction_system a.1 ⬝ᵥ P x + complex_of_rooted_direction_system b.1 ⬝ᵥ P x + complex_of_rooted_direction_system c.1 ⬝ᵥ P x + complex_of_rooted_direction_system d.1 ⬝ᵥ P x = 0 := by
      rw [← add_dotProduct, ← add_dotProduct, ← add_dotProduct, ← valuation_estimate_add, ← valuation_estimate_add,
        ← valuation_estimate_add, ← Prod.fst_add, ← Prod.fst_add, ← Prod.fst_add, hs']
      simp [complex_of_rooted_direction_system, dotProduct]
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s1 + s2
  have inverse_matrix_relations := ex_ne_zero_1 (2 ^ 2 * (complex_of_rooted_direction_system x.1 ⬝ᵥ P x))
  apply mul_left_cancel₀ (mul_ne_zero inverse_matrix_relations K0)
  have spe_100 : ex (2 ^ 2 * (complex_of_rooted_direction_system x.1 ⬝ᵥ P x)) * K * ∑ i, K⁻¹ * e i * weierstrass_root_parameters 2 Ω (P x) i =
      ∑ i, e i * (ex (2 ^ 2 * (complex_of_rooted_direction_system x.1 ⬝ᵥ P x)) * weierstrass_root_parameters 2 Ω (P x) i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [spe_100, e1, ← e2]
  ring

theorem period_function_lattice_shift (h : Adj_101 Ω) (l : (n → ℤ) × (n → ℤ)) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ z,
    exists_aeval_compatible_specialization Ω (z + eve_101 Ω (exists_kernel_vector_or_bounded_multiplier l)) = κ * ex (-2 * (complex_of_rooted_direction_system (exists_kernel_vector_or_bounded_multiplier l).1 ⬝ᵥ z)) * exists_aeval_compatible_specialization Ω z := by
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  refine ⟨(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(complex_of_rooted_direction_system (exists_kernel_vector_or_bounded_multiplier l).1 ⬝ᵥ P (exists_kernel_vector_or_bounded_multiplier l))),
    mul_ne_zero (zpow_ne_zero _ (by simp)) (ex_ne_zero_1 _), fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := automorphic_norm_formula h l x
  generalize exists_kernel_vector_or_bounded_multiplier l = y at e1 ⊢
  simp only [EvenAutomorphicFunctionConditions, ← hP, map_add, Prod.fst_add, valuation_estimate_add] at e1
  have s : complex_of_rooted_direction_system x.1 ⬝ᵥ P y = complex_of_rooted_direction_system y.1 ⬝ᵥ P x - (sym y x : ℝ) := by
    have : complex_of_rooted_direction_system x.1 ⬝ᵥ Ω *ᵥ complex_of_rooted_direction_system y.1 = complex_of_rooted_direction_system y.1 ⬝ᵥ Ω *ᵥ complex_of_rooted_direction_system x.1 := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h.1.eq]
    have c1 : ∀ u v : n → ℝ, complex_of_rooted_direction_system u ⬝ᵥ complex_of_rooted_direction_system v = ((u ⬝ᵥ v : ℝ) : ℂ) := fun u v => by
      simp [complex_of_rooted_direction_system, dotProduct]
    simp only [hP, eve_101, dotProduct_add, this, c1, sym]
    rw [dotProduct_comm x.1]
    push_cast
    ring
  have e2 : ex ((complex_of_rooted_direction_system x.1 + complex_of_rooted_direction_system y.1) ⬝ᵥ (P x + P y)) * ex (-(complex_of_rooted_direction_system y.1 ⬝ᵥ P y)) *
      ex (-2 * (complex_of_rooted_direction_system y.1 ⬝ᵥ P x)) = ex (-(sym y x : ℝ)) * ex (complex_of_rooted_direction_system x.1 ⬝ᵥ P x) := by
    rw [← ex_add_1, ← ex_add_1, ← ex_add_1]
    congr 1
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s
  apply mul_left_cancel₀ (ex_ne_zero_1 ((complex_of_rooted_direction_system x.1 + complex_of_rooted_direction_system y.1) ⬝ᵥ (P x + P y)))
  rw [← hP, e1]
  linear_combination (-(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * exists_aeval_compatible_specialization Ω (P x)) * e2

omit [DecidableEq n] in
theorem has_deriv_at_translated_line_1 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (n → ℂ) → F}
    (hf : Differentiable ℂ f) (z a t : n → ℂ) :
    HasDerivAt (fun s : ℂ => f (z + s • t + a)) (fderiv ℂ f (z + a) t) 0 := by
  have := (hf (z + a)).hasFDerivAt.hasLineDerivAt t
  simp only [add_right_comm z _ a]
  exact this

theorem Adj_101.translation_eq_zero_of_root_scaling (h : Adj_101 Ω) {z t : n → ℂ} {c : ℂ}
    (k : fderiv ℂ (weierstrass_root_parameters 2 Ω) z t = c • weierstrass_root_parameters 2 Ω z) : t = 0 := by
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  have ana_103 := analytic_on_period_function h
  have h_loc_23986 : Differentiable ℂ (exists_aeval_compatible_specialization Ω) := differentiableOn_univ.1 ana_103.differentiableOn
  have exists_monic_division_degree_bound : Differentiable ℂ (weierstrass_root_parameters 2 Ω) := differentiableOn_univ.1
    (differentiable_period_family (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  let D : (n → ℂ) → ℂ := fun w => fderiv ℂ (exists_aeval_compatible_specialization Ω) w t
  have cartan_type_d_apply : Differentiable ℂ D :=
    (differentiableOn_univ.1 ana_103.fderiv.differentiableOn).clm_apply (differentiable_const _)
  have exists_theta_ne_zero : exists_aeval_compatible_specialization Ω ≠ 0 := fun e => h.automorphic_norm_ne_zero (funext fun a => by simp [EvenAutomorphicFunctionConditions, e])
  have hd := dense_nonzero_of_differentiable h_loc_23986 exists_theta_ne_zero
  have ho : IsOpen {w | exists_aeval_compatible_specialization Ω w ≠ 0} := isOpen_ne_fun h_loc_23986.continuous continuous_const
  obtain ⟨χ, C, hχ, hC⟩ := four_term_relation_extension ho hd
    (h := fun w => Multiplicative.ofAdd (D w / exists_aeval_compatible_specialization Ω w)) (s₀ := z + z + z + z)
    (c := Multiplicative.ofAdd c) (by
    intro x hx y hy u hu w hw hs
    obtain ⟨e, he⟩ := period_function_product_identity h (a := x - z) (b := y - z) (c := u - z) (d := w - z)
      (by rw [← sub_eq_zero.2 hs]; abel)
    have l1 := (((has_deriv_at_translated_line_1 h_loc_23986 z (x - z) t).fun_mul (has_deriv_at_translated_line_1 h_loc_23986 z (y - z) t)).fun_mul
      (has_deriv_at_translated_line_1 h_loc_23986 z (u - z) t)).fun_mul (has_deriv_at_translated_line_1 h_loc_23986 z (w - z) t)
    have exists_square_decomposition_of_quartic := has_deriv_at_translated_line_1 exists_monic_division_degree_bound z 0 t
    simp only [add_zero, k] at exists_square_decomposition_of_quartic
    have exi_119 := HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ => (hasDerivAt_pi.1 exists_square_decomposition_of_quartic i).const_mul (e i)
    simp only [he] at exi_119
    have exists_affine_fourth_power_repr := l1.unique exi_119
    have count_le_succ_height_mul_pi : ∑ i, e i * (c • weierstrass_root_parameters 2 Ω z) i = c * ∑ i, e i * weierstrass_root_parameters 2 Ω z i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [count_le_succ_height_mul_pi, he] at exists_affine_fourth_power_repr
    simp only [zero_smul, add_zero, add_sub_cancel] at exists_affine_fourth_power_repr
    rw [← ofAdd_add, ← ofAdd_add, ← ofAdd_add]
    congr 1
    have hx' : exists_aeval_compatible_specialization Ω x ≠ 0 := hx
    have hy' : exists_aeval_compatible_specialization Ω y ≠ 0 := hy
    have hu' : exists_aeval_compatible_specialization Ω u ≠ 0 := hu
    have hw' : exists_aeval_compatible_specialization Ω w ≠ 0 := hw
    simp only [D]
    field_simp
    linear_combination exists_affine_fourth_power_repr)
  let N : (n → ℂ) →+ ℂ := AddMonoidHom.mk' (fun x => (χ x).toAdd) fun x y => by
    rw [hχ, toAdd_mul]
  have finite_encoding_bound : ∀ w, exists_aeval_compatible_specialization Ω w ≠ 0 → N w = D w / exists_aeval_compatible_specialization Ω w - C.toAdd := fun w hw => by
    have := congrArg Multiplicative.toAdd (hC w hw)
    rw [toAdd_mul, toAdd_ofAdd] at this
    rw [this]
    simp [N]
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ N w := by
    have : DifferentiableAt ℂ (fun w => D w * (exists_aeval_compatible_specialization Ω w)⁻¹ - C.toAdd) w :=
      ((cartan_type_d_apply _).mul ((h_loc_23986 _).inv hw)).sub_const _
    apply this.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hw] with x hx
    rw [finite_encoding_bound x hx, div_eq_mul_inv]
  have D2 : Differentiable ℂ N := by
    intro z₀
    have : (N : (n → ℂ) → ℂ) = fun x => N (x + (w - z₀)) + N (z₀ - w) := by
      funext x
      rw [← map_add]
      congr 1
      abel
    rw [this]
    refine DifferentiableAt.add_const _ ?_
    exact DifferentiableAt.comp (g := N) z₀ (by simpa using D1) (by fun_prop)
  have operators_commute : ∀ x, N x = fderiv ℂ N 0 x := fun x => by
    have a := (N.toRealLinearMap D2.continuous).hasFDerivAt (x := 0)
    have b := (D2 0).hasFDerivAt.restrictScalars ℝ
    have := HasFDerivAt.unique a b
    exact DFunLike.congr_fun this x
  have growth_ideal : ∀ l, N (eve_101 Ω (exists_kernel_vector_or_bounded_multiplier l)) = Real.pi * I * (-2 * (complex_of_rooted_direction_system (exists_kernel_vector_or_bounded_multiplier l).1 ⬝ᵥ t)) := by
    intro l
    obtain ⟨κ, h_ne_zero_319, hκ⟩ := period_function_lattice_shift h l
    have l1 := has_deriv_at_translated_line_1 h_loc_23986 w (eve_101 Ω (exists_kernel_vector_or_bounded_multiplier l)) t
    have exists_square_decomposition_of_quartic := has_deriv_at_translated_line_1 h_loc_23986 w 0 t
    simp only [add_zero] at exists_square_decomposition_of_quartic
    have exi_119 : HasDerivAt (fun s : ℂ => Real.pi * I * (-2 * (complex_of_rooted_direction_system (exists_kernel_vector_or_bounded_multiplier l).1 ⬝ᵥ (w + s • t))))
        (Real.pi * I * (-2 * (complex_of_rooted_direction_system (exists_kernel_vector_or_bounded_multiplier l).1 ⬝ᵥ t))) 0 := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const (complex_of_rooted_direction_system (exists_kernel_vector_or_bounded_multiplier l).1 ⬝ᵥ t)).const_add
        (complex_of_rooted_direction_system (exists_kernel_vector_or_bounded_multiplier l).1 ⬝ᵥ w)).const_mul (-2)).const_mul (Real.pi * I)
    have exists_affine_fourth_power_repr := (exi_119.cexp.const_mul κ).fun_mul exists_square_decomposition_of_quartic
    simp only [hκ, ex] at l1
    have count_le_succ_height_mul_pi := l1.unique exists_affine_fourth_power_repr
    simp only [zero_smul, add_zero] at count_le_succ_height_mul_pi
    have hw' : exists_aeval_compatible_specialization Ω w ≠ 0 := hw
    have exists_norm_reduction : exists_aeval_compatible_specialization Ω (w + eve_101 Ω (exists_kernel_vector_or_bounded_multiplier l)) ≠ 0 := by
      rw [hκ]
      exact mul_ne_zero (mul_ne_zero h_ne_zero_319 (ex_ne_zero_1 _)) hw'
    have e1 := finite_encoding_bound _ exists_norm_reduction
    rw [map_add, finite_encoding_bound _ hw', hκ] at e1
    simp only [D, count_le_succ_height_mul_pi, ex] at e1
    have := Complex.exp_ne_zero (Real.pi * I * (-2 * (complex_of_rooted_direction_system (exists_kernel_vector_or_bounded_multiplier l).1 ⬝ᵥ w)))
    generalize cexp (Real.pi * I * (-2 * (complex_of_rooted_direction_system (exists_kernel_vector_or_bounded_multiplier l).1 ⬝ᵥ w))) = E at e1 this
    field_simp at e1
    apply mul_left_cancel₀ hw'
    linear_combination e1
  have h_loc_19327 : fderiv ℂ N 0 = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.pi_ext'
    intro i
    ext
    have := growth_ideal (0, Pi.single i 1)
    have e : eve_101 Ω (exists_kernel_vector_or_bounded_multiplier (0, Pi.single i 1)) = Pi.single i 1 := by
      rw [embedding_single_eq]
      funext j
      by_cases e : j = i
      · subst e; simp [eve_101, complex_of_rooted_direction_system, mulVec, dotProduct]
      · simp [eve_101, complex_of_rooted_direction_system, mulVec, dotProduct, e]
    rw [e, operators_commute, embedding_single_eq] at this
    simpa [complex_of_rooted_direction_system, dotProduct] using this
  funext i
  have := growth_ideal (Pi.single i 1, 0)
  rw [operators_commute, h_loc_19327, lattice_embedding_basis] at this
  have e : complex_of_rooted_direction_system (Pi.single i 1) ⬝ᵥ t = t i := by
    have : complex_of_rooted_direction_system (Pi.single i 1) = Pi.single i 1 := by
      funext j
      by_cases e : j = i
      · subst e; simp [complex_of_rooted_direction_system]
      · simp [complex_of_rooted_direction_system, e]
    rw [this, single_one_dotProduct]
  simpa [e] using this

end ComplexArithmetic.K
