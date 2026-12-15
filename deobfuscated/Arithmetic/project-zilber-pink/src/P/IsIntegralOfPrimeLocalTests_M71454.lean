import P.PowLeSpanBoundedMonomials_M70442

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.NumberFieldPrimes
open Matrix NumberField Finset ArithmeticRepresentations
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition)
open E (Equ_100)

theorem isi_100 (l : IntegralFieldRealization) {N : ℕ} (h : 0 < N) : ‖(N : ℚ_[l])‖ = ((l.1 : ℝ) ^ N.factorization l)⁻¹ := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 h.ne'), Padic.valuation_natCast, Nat.factorization_def _ l.2,
    _root_.zpow_neg, zpow_natCast]
theorem exists_quartic_decomposition (l : IntegralFieldRealization) : (1 : ℝ) < l.1 := Nat.one_lt_cast.2 l.2.one_lt
theorem normalized_inverse_mono {n : ℕ} {K : Type} [Field K] {v : Val K} {r s : ℝ} {g : GL (Fin n) K} (h : has_normalized_inverse_data v r g) (l : r ≤ s) : has_normalized_inverse_data v s g :=
  ⟨fun i j => (h.1 i j).trans l, fun i j => (h.2 i j).trans l⟩
theorem mem_centralizer_iff_forall_mul_comm {n : ℕ} {K : Type} [Field K] {S : Set (transform_compatible n K)} {g : GL (Fin n) K} : g ∈ smooth_mollifier_commutator_deriv_bound S ↔ ∀ a ∈ S, a * g.1 = g.1 * a :=
  ⟨fun h => h.1, fun h => ⟨h, fun a m => (Commute.units_inv_right (h a m)).eq⟩⟩
theorem ideal_point_of_level_dvd {n N N' : ℕ} {α : transform_compatible n ℚ} (h : polynomial_ideal_point_set_condition N α) (d : N ∣ N') (p : 0 < N') : polynomial_ideal_point_set_condition N' α := by
  obtain ⟨k, rfl⟩ := d
  obtain ⟨-, a, A, B, hA, hB⟩ := h
  have : ∀ (A : transform_compatible n ℤ) (β : transform_compatible n ℚ), multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A = (N : ℚ) • β → multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le (k • A) = ((N * k : ℕ) : ℚ) • β := fun A β e => by
    rw [Nat.cast_mul, mul_comm, mul_smul, ← e]; ext; simp only [multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le, map_apply, Matrix.smul_apply]; simp
  exact ⟨p, a, _, _, this A _ hA, this B _ hB⟩
theorem matrix_integrality_of_dvd {a b : Type} {q q' : ℕ} {A : Matrix a b ℂ} (h : inv_smul_labelled_row_array q A) (d : q ∣ q') : inv_smul_labelled_row_array q' A := by
  obtain ⟨k, rfl⟩ := d
  intro i j
  have := (h i j).nsmul k
  simpa [mul_comm, mul_left_comm, mul_assoc] using this
theorem definable_exists_3 (m : IntegralFieldRealization → ℕ) {N : ℕ} (p : 0 < N) (h : ∀ l, l.1 ^ m l ∣ N) : ∃ M, M ∣ N ∧ ∀ l : IntegralFieldRealization, M.factorization l = m l := by
  have k : ∀ a, (if h : a.Prime then m ⟨a, h⟩ else 0) ≤ N.factorization a := fun a => by
    split_ifs with e
    exacts [(e.pow_dvd_iff_le_factorization p.ne').1 (h ⟨a, e⟩), zero_le]
  let f : ℕ →₀ ℕ := Finsupp.onFinset N.factorization.support _ fun a e =>
    Finsupp.mem_support_iff.2 fun z => e (Nat.le_zero.1 (z ▸ k a))
  exact ⟨_, Nat.prod_pow_dvd_of_le_factorization (f := f) k, fun l => by
    rw [Nat.factorization_prod_pow_eq_self_of_le_factorization (f := f) k]; exact dif_pos l.2⟩
def mono {D D₁ : IsHypersurfacePresentation} {F : Equ_100} {ε : transform_compatible D.n ℂ} {q q' : ℕ} (b : Int_101 D D₁ F ε q) (d : q ∣ q') (p : 0 < q') : Int_101 D D₁ F ε q' :=
  { b with
    eval_eq_zero_of_aeval_eq_zero_of_indep := let ⟨a, _, ⟨c₁, c₂, c₃, c₄, h_loc_8047, c₆⟩, e, f⟩ := b.eval_eq_zero_of_aeval_eq_zero_of_indep
      ⟨a, p, ⟨c₁, c₂, c₃, c₄, h_loc_8047.trans (Nat.cast_le.2 (Nat.le_of_dvd p d)), c₆⟩, e.trans (Int.natCast_dvd_natCast.2 d), f⟩
    rat := ⟨b.rat.1, b.rat.2.1, matrix_integrality_of_dvd b.rat.2.2.1 d, matrix_integrality_of_dvd b.rat.2.2.2.1 d, b.rat.2.2.2.2⟩ }
theorem mul_vec_mem_of_span {n : ℕ} {U : RootCorootAxioms n} (σ : ℂ ≃+* ℂ) {a : complex_coordinate_condition n ℂ} (h : a ∈ exists_uniform_bound_of_small_sq_integral U) : σ ∘ a ∈ exists_uniform_bound_of_small_sq_integral U :=
  L.mem_cell_iff_scaled_bounds.2 fun φ => L.mem_cell_iff_scaled_bounds.1 h (φ ∘ₗ σ.toAddMonoidHom.toRatLinearMap)
variable {D D' : IsHypersurfacePresentation} {i : GeneratedFunctionAlgebra D D'} {c q : ℕ} {s : AbelianUniformizationData_1 i c q}
theorem uniform_bounds_of_certificates (τ : LocalModelCompatibility s) : ∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).DirectSumDecomposition ρ → characters_agree_on_domain i.F ρ (.refl ℂ) → characters_agree_on_domain s.L ρ (.refl ℂ) := by
  intro l m ρ bounded_polynomial_projection integral_projection_criterion z hz
  obtain ⟨a, a1, a0, -, a2, a3⟩ := (τ.pl l m).2.2.2.2.2.2.2.1
  have k := a3 ρ ((τ.v l).iso ρ bounded_polynomial_projection) (ext fun x y => integral_projection_criterion _ (s.fl.2.2.1 x y).2) (ext fun x y => integral_projection_criterion _ (s.fl.2.2.2.2.1 x y).2)
    fun x => ⟨fun h => by simpa [Function.comp_def] using mul_vec_mem_of_span ρ.symm h, mul_vec_mem_of_span ρ⟩
  obtain ⟨j, exists_theta_ne_zero⟩ := Function.ne_iff.1 a0
  obtain ⟨st, mem⟩ := s.definable_coordinate_bounds.1.transfer_invariant_valuation_predicate c a a1 a2
  replace st : star (a j) = -a j := congrFun st j
  replace k : ρ (a j) = a j := congrFun k j
  have analytic_action_of_algebraic_data : star z ∈ s.L := (s.definable_coordinate_bounds.1.pt.2.2.2.2 starRingAut z hz).1
  have h1 : ρ (z + star z) = z + star z := integral_projection_criterion _ (s.fl.2.1 _ (add_mem hz analytic_action_of_algebraic_data) (by rw [star_add, star_star, add_comm]))
  have h2 : ρ ((z - star z) * a j) = (z - star z) * a j := integral_projection_criterion _ (s.fl.2.1 _ (mul_mem (sub_mem hz analytic_action_of_algebraic_data) (mem j)) (by
    rw [star_mul', st, star_sub, star_star]; ring))
  rw [map_mul, k, mul_left_inj' exists_theta_ne_zero, map_sub] at h2
  rw [map_add] at h1
  show ρ z = z
  linear_combination (h1 + h2) / 2

set_option maxHeartbeats 800000 in
theorem modular_condition_of_integrality (number_field_condition_of_height_bound : scaled_presentation_condition) (analytic_pullback_of_unit_mul : polynomial_method_condition_1) (exists_uniform_fixed_space_bounds : period_lattice_pairing_1) (la : scalar_field_condition_1) (lb : local_subgroup_index_comparison_condition) (analytic_at_of_local_condition : valuation_power_relation_over_basis) (h_arg_2637 : polynomial_scalar_condition) (level_presentation_criterion : polynomial_coefficient_condition_5) (prime_matrix_integrality : integral_field_condition) : sized_field_height_bound := by
  intro D D' c f
  by_cases h_loc_14320 : W.valuative_differential_condition D
  swap
  · exact ⟨0, 0, fun _ _ => ⟨0, fun _ _ s => (h_loc_14320 s.hy.1).elim⟩⟩
  obtain ⟨valuation_det_le_of_span, number_field_condition_of_height_bound⟩ := number_field_condition_of_height_bound D h_loc_14320 f
  obtain ⟨c₁, hc⟩ : ∃ x, x = valuation_det_le_of_span + c + f + 2 := ⟨_, rfl⟩
  obtain ⟨hypersurface_complexity_bound_1, analytic_pullback_of_unit_mul⟩ := analytic_pullback_of_unit_mul c₁
  obtain ⟨Cb, exists_uniform_fixed_space_bounds⟩ := exists_uniform_fixed_space_bounds c₁
  obtain ⟨a₁, la⟩ := la c₁
  obtain ⟨a₂, lb⟩ := lb c₁
  obtain ⟨a₃, h_arg_2637⟩ := h_arg_2637 c₁
  refine ⟨c₁, a₁ + a₂ + a₃, fun C hC => ?_⟩
  obtain ⟨x₁, la⟩ := la C (by omega)
  obtain ⟨x₂, lb⟩ := lb C (by omega)
  obtain ⟨x₃, h_arg_2637⟩ := h_arg_2637 C (by omega)
  obtain ⟨e₁, h₁⟩ : ∃ x, x = 1 + (2 * c₁).factorial + valuation_det_le_of_span := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ x, x = x₁ + x₂ + 4 * C + 1 + (e₁ + (e₁ + 1 + 1) * Cb) * (hypersurface_complexity_bound_1 + Cb + 1) := ⟨_, rfl⟩
  refine ⟨C', fun i q s τ hf => ?_⟩
  obtain ⟨h_loc_20774, _, pri_104⟩ := s.fl.2.2.2.2.2.2
  obtain ⟨D₁, rational_matrix_bound_of_similitude, n1, hqb, ⟨b₀⟩⟩ := number_field_condition_of_height_bound i.F s.ε s.fl.1 hf (fun x y => (s.fl.2.2.2.1 x y).2) s.mul_ad_eq_zero_of_weights.1.fa.1 (fun z =>
    s.mul_ad_eq_zero_of_weights.1.mu.2.2.2.1 (by rw [← s.mul_ad_eq_zero_of_weights.1.fa.2.1, z, zero_mul, zero_mulVec])) s.mul_ad_eq_zero_of_weights.1.fa.2.2.1 s.mul_ad_eq_zero_of_weights.1.fa.2.2.2
  obtain ⟨q₀, hq₀⟩ : ∃ x, x = q * (2 * c₁).factorial * rational_matrix_bound_of_similitude := ⟨_, rfl⟩
  have q0 : 0 < q₀ := hq₀ ▸ mul_pos (mul_pos s.definable_coordinate_bounds.1.pt.2.1 (Nat.factorial_pos _)) b₀.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1
  have qq : q ∣ q₀ := hq₀ ▸ (dvd_mul_right _ _).mul_right _
  have b := mono b₀ (hq₀ ▸ dvd_mul_left _ _) q0
  obtain ⟨δ, w, t, δ₀, m, h_le_8259, distinguished_exponent_value, h_loc_20604, co, m0, hm, iterated_directional_deriv, etale_solution_of_mem_span_pow_mul, tb⟩ := exists_uniform_fixed_space_bounds D D' D₁ i c q q₀ s τ b qq (by omega) (by omega) (uniform_bounds_of_certificates τ)
  replace analytic_pullback_of_unit_mul := analytic_pullback_of_unit_mul D D' D₁ i c q q₀ s τ b δ w δ₀ (hq₀ ▸ mul_dvd_mul_left _ (Int.natAbs_dvd_natAbs.2 b₀.eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.1)) (by omega)
    distinguished_exponent_value h_loc_20604 co
  obtain ⟨q₁, hq₁⟩ : ∃ x, x = (q₀ * m) ^ (hypersurface_complexity_bound_1 + Cb + 1) := ⟨_, rfl⟩
  have bracket_quadratic_form_le : 0 < q₁ := by rw [hq₁]; positivity
  have dq : ∀ k, k ≤ hypersurface_complexity_bound_1 + Cb + 1 → q₀ ^ k ∣ q₁ := fun k h =>
    hq₁ ▸ (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _).trans (pow_dvd_pow _ h)
  have d1 : q₀ ∣ q₁ := pow_one q₀ ▸ dq 1 (by omega)
  have nb : ∀ l : IntegralFieldRealization, ‖((q₀ * m : ℕ) : ℚ_[l]) ^ Cb‖⁻¹ ≤ (l.1 : ℝ) ^ q₁.factorization l := fun l => by
    rw [← Nat.cast_pow, isi_100 l (by positivity), inv_inv]
    exact pow_le_pow_right₀ (exists_quartic_decomposition l).le ((Nat.factorization_le_iff_dvd (by positivity) bracket_quadratic_form_le.ne').2
      (hq₁ ▸ pow_dvd_pow _ (by omega)) l)
  have pd : ∀ (l : IntegralFieldRealization) x k, x ≤ k * q₁.factorization l → l.1 ^ x ∣ q₁ ^ k := fun l x k h => (pow_dvd_pow _ h).trans (by
    rw [pow_mul']; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) _)
  have om : ∀ l ∈ τ.𝓛, ¬ τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1 → τ.a l ≤ 2 * C * q₁.factorization l :=
    fun l m h => by_contra fun k => h (by
      obtain ⟨-, -, -, tendsto_inv_pow_at_top_zero, r1, -⟩ := τ.pl l m
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (exists_quartic_decomposition l).le (by omega : _ ≤ 2 * τ.a l - 2 + 1)) tendsto_inv_pow_at_top_zero.le).trans_lt ?_
      rw [pow_succ, ← mul_assoc]
      exact mul_lt_of_lt_one_left (one_pos.trans (exists_quartic_decomposition l)) r1)
  classical
  let τ' : LocalModelCompatibility s := { τ with
    𝓛 := τ.𝓛.filter fun l => τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1
    pl := fun l m => τ.pl l (mem_filter.1 m).1 }
  have maps_to_sup : ∀ l : IntegralFieldRealization, admissible_polynomial_family_estimate l t ∈ G D₁.L ℚ_[l] ⊓ smooth_mollifier_commutator_deriv_bound {(admissible_polynomial_family_estimate l δ).1, (admissible_polynomial_family_estimate l w).1} := fun l => ⟨((prime_matrix_integrality D₁).1 t etale_solution_of_mem_span_pow_mul.1.1).1 l, mem_centralizer_iff_forall_mul_comm.2 (by
    have k : ∀ a : growth_subalgebra D₁.n, a.1 ∈ ({δ.1, w.1} : Set _) → (admissible_polynomial_family_estimate l a).1 * (admissible_polynomial_family_estimate l t).1 = (admissible_polynomial_family_estimate l t).1 * (admissible_polynomial_family_estimate l a).1 := fun a h => by
      rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, show a * t = t * a from Units.ext (mem_centralizer_iff_forall_mul_comm.1 etale_solution_of_mem_span_pow_mul.2 _ h)]
    rintro _ (rfl | rfl)
    exacts [k δ (Or.inl rfl), k w (Or.inr rfl)])⟩
  have key : ∀ l : IntegralFieldRealization, ∃ (tendsto_coeff_sum_smul : rational_transform_condition_1 D₁.n l) (K' P : _) (e : _) (x I J : ℕ), Moc_103 D₁.L K' P (admissible_polynomial_family_estimate l δ) (admissible_polynomial_family_estimate l w) tendsto_coeff_sum_smul e x I J ∧
      l.1 ^ x ∣ q₁ ^ C' * τ'.N ^ 2 ∧ (l.1 ∣ i.p * i.p' → x = 0) ∧ (l.1 = 3 → 0 < x) ∧ (¬ τ.B → tendsto_coeff_sum_smul = admissible_polynomial_family_estimate l t) ∧
      (l ∈ τ'.𝓛 → ∃ d : LocalMatrixAlgebraData D₁.L l c₁ (τ.a l) (q₁.factorization l) τ.B (admissible_polynomial_family_estimate l δ) (admissible_polynomial_family_estimate l w) tendsto_coeff_sum_smul, 0 < x ∧ K' = d.K' ∧ P = d.P C ∧
        e = d.e ∧ I * l.1 ^ τ.a l ≤ l.1 ^ (C' * q₁.factorization l) * J ∧
        b.ProjectiveBoxChart (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x) ∧ (l ∉ τ'.𝓛 → (τ.B → tendsto_coeff_sum_smul = 1) ∧ K' = prime_level_subgroup_1 D₁.L l ∧
        P = bounded_linear_family D₁.L (exists_homogeneous_polynomial_over_algebra l) (l.1 ^ (3 * x))⁻¹ ∧ e = 0 ∧ I = 1 ∧ J = 1) := fun l => by
    by_cases scaled_det_eq_of_mem_span : l ∈ τ'.𝓛
    · have m' := (mem_filter.1 scaled_det_eq_of_mem_span).1
      have a0 := (τ.pl l m').2.1
      obtain ⟨-, t₀, d, -, transcendence_basis_specialization_step⟩ := analytic_pullback_of_unit_mul l m' (q₁.factorization l) (by
        simpa using (Nat.factorization_le_iff_dvd (by positivity) bracket_quadratic_form_le.ne').2 (dq hypersurface_complexity_bound_1 (by omega)) l)
      have exists_monic_division_degree_bound : ∀ x, x ≤ C' → l.1 ^ (2 * τ.a l + x * q₁.factorization l) ∣ q₁ ^ C' * τ'.N ^ 2 := fun x h => by
        rw [add_comm, pow_add, pow_mul' _ 2]
        exact mul_dvd_mul (pd l _ _ (Nat.mul_le_mul_right _ h)) (pow_dvd_pow_of_dvd (dvd_prod_of_mem _ scaled_det_eq_of_mem_span) 2)
      have up : ∀ x J, x ≤ C' → l.1 ^ (x * q₁.factorization l) * J ≤ l.1 ^ (C' * q₁.factorization l) * J := fun x J h =>
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right l.2.pos (Nat.mul_le_mul_right _ h))
      by_cases hB : τ.B
      · obtain ⟨I, J, lo, matrix_reduction_of_auxiliary_bounds⟩ := lb _ _ _ _ _ _ _ _ _ d hB
        exact ⟨_, _, _, _, _, I, J, lo, exists_monic_division_degree_bound _ (by omega), fun h => ((τ.pl l m').1 h).elim, fun _ => by omega, fun h => (h hB).elim,
          fun _ => ⟨d, by omega, rfl, rfl, rfl, matrix_reduction_of_auxiliary_bounds.trans (up _ _ (by omega)), transcendence_basis_specialization_step⟩, fun h => (h scaled_det_eq_of_mem_span).elim⟩
      · let d' : LocalMatrixAlgebraData D₁.L l c₁ (τ.a l) (q₁.factorization l) τ.B (admissible_polynomial_family_estimate l δ) (admissible_polynomial_family_estimate l w) (admissible_polynomial_family_estimate l t) := { d with
          norm_sq_mul_pow_le_sum_of_squares := ⟨d.norm_sq_mul_pow_le_sum_of_squares.1, d.norm_sq_mul_pow_le_sum_of_squares.2.1, d.norm_sq_mul_pow_le_sum_of_squares.2.2.1, normalized_inverse_mono (((tb l).2.2 m').2 _ _ d transcendence_basis_specialization_step) (nb l)⟩
          tt := ⟨maps_to_sup l, fun h => (hB h).elim, d.tt.2.2⟩ }
        obtain ⟨J, lo, matrix_reduction_of_auxiliary_bounds⟩ := la _ _ _ _ _ _ _ _ _ d' hB
        exact ⟨_, _, _, _, _, 1, J, lo, exists_monic_division_degree_bound _ (by omega), fun h => ((τ.pl l m').1 h).elim, fun _ => by omega, fun _ => rfl,
          fun _ => ⟨d', by omega, rfl, rfl, rfl, (one_mul _).trans_le (matrix_reduction_of_auxiliary_bounds.trans (up _ _ (by omega))), transcendence_basis_specialization_step⟩, fun h => (h scaled_det_eq_of_mem_span).elim⟩
    obtain ⟨x, x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two⟩ : ∃ x, x ≤ C' * q₁.factorization l ∧ (l.1 ∣ i.p * i.p' → x = 0) ∧ (l.1 = 3 → 0 < x) ∧
        has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) (l.1 ^ x) (admissible_polynomial_family_estimate l t) := by
      by_cases pp : l.1 ∣ i.p * i.p'
      · exact ⟨0, zero_le, fun _ => rfl, fun h => absurd (Nat.eq_one_of_dvd_coprimes s.hy.2.2.2.2.2.1 pp h.dvd) l.2.ne_one,
          (pow_zero (l.1 : ℝ)).symm ▸ (tb l).1 pp⟩
      refine ⟨_, le_rfl, fun h => (pp h).elim, fun h => mul_pos (by omega) (l.2.factorization_pos_of_dvd bracket_quadratic_form_le.ne' (Dvd.dvd.trans (by
        rw [h, hq₀]; exact ((Nat.dvd_factorial three_pos (by omega)).mul_left _).mul_right _) d1)), ?_⟩
      have := Nat.mul_le_mul_right (q₁.factorization l) (by omega : 4 * C + 1 ≤ C')
      by_cases m' : l ∈ τ.𝓛
      · have := om l m' fun h => scaled_det_eq_of_mem_span (mem_filter.2 ⟨m', h⟩)
        refine normalized_inverse_mono ((tb l).2.2 m').1 ((mul_le_mul_of_nonneg_right (nb l) (by positivity)).trans ?_)
        rw [← pow_add]
        exact pow_le_pow_right₀ (exists_quartic_decomposition l).le (by linarith)
      · exact normalized_inverse_mono ((tb l).2.1 m') ((nb l).trans (pow_le_pow_right₀ (exists_quartic_decomposition l).le (Nat.le_mul_of_pos_left _ (by omega))))
    by_cases hB : τ.B
    · exact ⟨1, _, _, 0, x, 1, 1, analytic_at_of_local_condition _ _ _ _ _ _ _ _ (one_mem _) (normalized_inverse_mono ⟨separating_identity, separating_identity⟩ (one_le_pow₀ (exists_quartic_decomposition l).le)) cubic_parameter_bound,
        (pd l _ _ x1).mul_right _, deformed_anticommutator, cubic_parameter_bound, fun h => (h hB).elim, fun h => (scaled_det_eq_of_mem_span h).elim, fun _ => ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨_, _, _, 0, x, 1, 1, analytic_at_of_local_condition _ _ _ _ _ _ _ _ (maps_to_sup l) delta_le_initial_mul_pow_two cubic_parameter_bound, (pd l _ _ x1).mul_right _, deformed_anticommutator, cubic_parameter_bound, fun _ => rfl,
        fun h => (scaled_det_eq_of_mem_span h).elim, fun _ => ⟨fun h => (hB h).elim, rfl, rfl, rfl, rfl, rfl⟩⟩
  choose tendsto_coeff_sum_smul K' P e x I J shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq connected_invariant_open_comparison card_orthogonal_set_le differential_generating_system_seven using key
  choose d card_orthogonal_set_le using card_orthogonal_set_le
  have is_compatible_lie_extension : 0 < q₁ ^ C' * τ'.N ^ 2 := mul_pos (pow_pos bracket_quadratic_form_le _) (pow_pos (prod_pos fun l _ => pow_pos l.2.pos _) _)
  obtain ⟨M, FreeGradedGenerators, M2⟩ := definable_exists_3 x is_compatible_lie_extension mul_106
  have M0 := Nat.pos_of_dvd_of_pos FreeGradedGenerators is_compatible_lie_extension
  have PadicComplexRealization : ∀ l : IntegralFieldRealization, l.1 ∣ M ↔ 0 < x l := fun l => by rw [l.2.dvd_iff_one_le_factorization M0.ne', M2]; rfl
  have rational_subspace_weight_condition : ∀ l : IntegralFieldRealization, l ∈ M.primeFactors.subtype Nat.Prime ↔ l.1 ∣ M := fun l =>
    mem_subtype.trans ((Nat.mem_primeFactors_of_ne_zero M0.ne').trans (and_iff_right l.2))
  refine ⟨τ', q₁, ?_, ?_, ⟨⟨D₁, mono b d1 bracket_quadratic_form_le, M, δ, w, ⟨K', P, tendsto_coeff_sum_smul, e, I, J, _, ⟨b.eval_eq_zero_of_aeval_eq_zero_of_indep.1, M0, (PadicComplexRealization ⟨3, Nat.prime_three⟩).2 (scaled_product_le_scaled_sq _ rfl), rational_subspace_weight_condition⟩,
    fun l => (M2 l).symm ▸ shifted_commutator_sandwich_eq_zero l, ?_⟩, d, ⟨qq.trans d1, by omega, by omega, Nat.coprime_of_dvd fun k exists_integral_regular_representation a b =>
      ((PadicComplexRealization ⟨k, exists_integral_regular_representation⟩).1 a).ne' (ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ b), FreeGradedGenerators⟩, ⟨h_le_8259, distinguished_exponent_value, fun a h => ⟨(iterated_directional_deriv a h).1, ideal_point_of_level_dvd (iterated_directional_deriv a h).2.1 (dq _ (by omega)) bracket_quadratic_form_le, (iterated_directional_deriv a h).2.2⟩⟩,
    fun l m => let ⟨a, b, c, d, e, f⟩ := card_orthogonal_set_le l m; ⟨(rational_subspace_weight_condition l).2 ((PadicComplexRealization l).2 a), b, c, d, e, (mem_filter.1 m).2, f.on, f.off⟩,
    fun l m => (M2 l).symm ▸ (differential_generating_system_seven l m).2⟩⟩⟩
  · have polynomial_differentiation_condition_1 : 2 ≤ q + 2 := by omega
    have h0 : q₀ ≤ (q + 2) ^ e₁     := by
      rw [hq₀, h₁, pow_add, pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by rw [pow_one]; omega) (truncated_cubic_coefficient_le polynomial_differentiation_condition_1 _)) (hqb.trans (Nat.pow_le_pow_left (by omega) _))
    refine hq₁ ▸ (pow_le_span_bounded_monomials (a :=     e₁ + (e₁ + 1 + 1) * Cb) ?_ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    rw [pow_add]
    exact Nat.mul_le_mul h0 (hm.trans (pow_le_span_bounded_monomials (add_le_pow_add_succ_1 polynomial_differentiation_condition_1 h0 (polynomial_differentiation_condition_1.trans_eq (pow_one _).symm)) _))
  · rw [LocalModelCompatibility.N, ← prod_filter_not_mul_prod_filter τ.𝓛 fun l => τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (pow_pos bracket_quadratic_form_le _) (prod_prime_pow_dvd _ _ fun l m => pd l _ _
      ((om l (mem_filter.1 m).1 (mem_filter.1 m).2).trans (Nat.mul_le_mul_right _ (by omega)))))
  · by_cases hB : τ.B
    · obtain ⟨a, a1, a2⟩ := level_presentation_criterion D₁ b.eval_eq_zero_of_aeval_eq_zero_of_indep.1 τ'.𝓛 tendsto_coeff_sum_smul M M0 (fun l m => (h_arg_2637 _ _ _ _ _ _ _ _ _ (d l m) hB).1) fun l m => (differential_generating_system_seven l m).1 hB
      exact ⟨a, a1, fun l => (shifted_commutator_sandwich_eq_zero l).norm_kronecker_eq_mul.2.2.1 (by rw [← M2, ← isi_100 l M0]; exact a2 l)⟩
    · exact ⟨t, etale_solution_of_mem_span_pow_mul.1, fun l => by rw [connected_invariant_open_comparison l hB, inv_mul_cancel]; exact one_mem _⟩

end finite_scale_index.finitary_prime_condition.NumberFieldPrimes
