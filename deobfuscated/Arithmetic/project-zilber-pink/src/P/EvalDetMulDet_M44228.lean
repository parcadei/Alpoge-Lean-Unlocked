import P.ExistsBoundedConjugateFields_M93495

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.complex_span_of_rational_vectors.I
open Matrix Complex is_admissible_matrix.galois_equivariant_correspondence_growth
open MatrixSubmoduleGeometry (exists_integral_adjoint_separator mixed_monomial_coordinate exists_fraction_of_adjoin_eq PeriodUniformization EvenAutomorphicFunctionConditions theta_transformation_law_3 mat_110)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ} {g r : ℕ}

theorem matrix_condition_of_sublevel_bound (a1 : MatrixSubmoduleGeometry.uniform_lie_comparison) (iterate_ack_le_higher_ack : MatrixSubmoduleGeometry.local_analytic_sublevel_bound_1) : number_field_galois_condition_1 := fun ι _ _ E J θ g T ⟨s, _, q⟩ P => by
  by_contra! h
  obtain ⟨b, hb⟩ := Function.ne_iff.1 T.ne
  have k : ∀ y, PeriodUniformization E y θ ≠ 0 := fun y e => hb (by simpa [PeriodUniformization, exists_exponent_sub_ne_zero] using congrFun e (b - y))
  refine (iterate_ack_le_higher_ack ι E J _ _ ((a1 ι E J).2.1 P θ T.integral_of_derivation_valuation_bounds) ((a1 ι E J).2.1 (-P) θ T.integral_of_derivation_valuation_bounds) fun x => ?_).elim (k _) (k _)
  have := q (x + P) (-(x + -P)) b (-b)
  rw [show (1 / 2 : ℝ) • (x + P + -(x + -P) + b + -b) = P by module, T.even, T.even] at this
  simp only [PeriodUniformization, h, mul_zero, zero_mul, Finset.sum_const_zero] at this
  rw [PeriodUniformization, PeriodUniformization, mul_mul_mul_comm, (mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
    (pow_ne_zero _ two_ne_zero))).resolve_right hb)).resolve_right hb, mul_zero]

theorem trace_ad_product_neg (T : EvenAutomorphicFunctionConditions E J θ) (y p : ι → ℝ) : PeriodUniformization E (-y) θ (-p) = PeriodUniformization E y θ p := by
  rw [PeriodUniformization, PeriodUniformization, ← neg_add, T.even, exists_integral_adjoint_separator, mulVec_neg, neg_dotProduct_neg, exists_integral_adjoint_separator]

def eva_110 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
    (x : (ι → ℝ) × (ι → ℝ) × (Fin r → ℂ)) : ℂ := PeriodUniformization E x.1 θ x.2.1 * exp (x.2.2 ⬝ᵥ S *ᵥ x.2.2)

theorem riemann_theta_addition (T : EvenAutomorphicFunctionConditions E J θ) (Q : theta_transformation_law_3 g E θ) (S : Matrix (Fin r) (Fin r) ℂ) : ∃ s : (ι → Fin 2) → ℂ,
    (∀ h, s h ^ 4 = 1) ∧ ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 →
      2 ^ g * (eva_110 E θ S a * eva_110 E θ S b * eva_110 E θ S c * eva_110 E θ S d) = ∑ h, s h * MatrixSubmoduleGeometry.eval_product_coeff_relation (exists_integral_adjoint_separator E (mat_110 h) y.1) *
        (eva_110 E θ S (a + y + (mat_110 h, 0)) * eva_110 E θ S (b + y + (mat_110 h, 0)) * eva_110 E θ S (c + y + (mat_110 h, 0)) *
          eva_110 E θ S (d + y + (mat_110 h, 0))) := by
  obtain ⟨s, s1, q⟩ := Q
  have : ∀ h, ∃ z : ℂ, z ^ 4 = 1 ∧ ∀ p, PeriodUniformization E (mat_110 h) θ (-p) = z * PeriodUniformization E (mat_110 h) θ p := fun h => by
    obtain ⟨z, map_zeta_ratio_inv_action, e⟩ := translated_fraction_normalization T two_pos (fun i => -((h i : ℕ) : ℤ)) fun i => ((h i : ℕ) : ℤ)
    rw [show exists_fraction_of_adjoin_eq 2 (fun i => -((h i : ℕ) : ℤ)) = -mat_110 h from funext fun i => by simp [exists_fraction_of_adjoin_eq, mat_110, neg_div],
      show exists_fraction_of_adjoin_eq 2 _ = mat_110 h from funext fun i => by simp [exists_fraction_of_adjoin_eq, mat_110]; ring] at e
    exact ⟨z, map_zeta_ratio_inv_action, fun p => by rw [← trace_ad_product_neg T, neg_neg, e]; rfl⟩
  choose z map_zeta_ratio_inv_action determinant_product_equations_of_fintype using this
  refine ⟨fun h => s h * z h ^ 3, fun h => by
    rw [mul_pow, pow_right_comm, map_zeta_ratio_inv_action]; obtain e | e := s1 h <;> norm_num [e], ?_⟩
  rintro ⟨fa, pa, map_tensor_action_1⟩ ⟨fb, pb, combine_algebra_blocks⟩ ⟨trace_mul_nilpotent_eq_zero, pc, com_124⟩ d ⟨exists_map_of_commuting_action, filtered_coefficient_height_estimate, my⟩ e
  obtain rfl : d = (-(fa + fb + trace_mul_nilpotent_eq_zero + exists_map_of_commuting_action + exists_map_of_commuting_action), -(pa + pb + pc + filtered_coefficient_height_estimate + filtered_coefficient_height_estimate), -(map_tensor_action_1 + combine_algebra_blocks + com_124 + my + my)) := by
    rw [two_zsmul, add_right_comm, ← add_assoc] at e
    exact eq_neg_of_add_eq_zero_right e
  clear e
  obtain ⟨fd, h1⟩ : ∃ x, x = -(fa + fb + trace_mul_nilpotent_eq_zero + exists_map_of_commuting_action + exists_map_of_commuting_action) := ⟨_, rfl⟩
  obtain ⟨pd, h2⟩ : ∃ x, x = -(pa + pb + pc + filtered_coefficient_height_estimate + filtered_coefficient_height_estimate) := ⟨_, rfl⟩
  have := q (pa + fa) (-(pb + fb)) (-(pc + trace_mul_nilpotent_eq_zero)) (-(pd + fd))
  rw [T.even, T.even, T.even,
    show (1 / 2 : ℝ) • (pa + fa + -(pb + fb) + -(pc + trace_mul_nilpotent_eq_zero) + -(pd + fd)) = pa + filtered_coefficient_height_estimate + (fa + exists_map_of_commuting_action) by rw [h1, h2]; module,
    show (1 / 2 : ℝ) • (pa + fa + -(pb + fb) - -(pc + trace_mul_nilpotent_eq_zero) - -(pd + fd)) = -(pb + filtered_coefficient_height_estimate + (fb + exists_map_of_commuting_action)) by rw [h1, h2]; module,
    show (1 / 2 : ℝ) • (pa + fa - -(pb + fb) + -(pc + trace_mul_nilpotent_eq_zero) - -(pd + fd)) = -(pc + filtered_coefficient_height_estimate + (trace_mul_nilpotent_eq_zero + exists_map_of_commuting_action)) by rw [h1, h2]; module,
    show (1 / 2 : ℝ) • (pa + fa - -(pb + fb) - -(pc + trace_mul_nilpotent_eq_zero) + -(pd + fd)) = -(pd + filtered_coefficient_height_estimate + (fd + exists_map_of_commuting_action)) by
      rw [h1, h2]; module] at this
  simp only [determinant_product_equations_of_fintype] at this
  simp only [eva_110, Prod.mk_add_mk, add_zero, ← h1, ← h2, PeriodUniformization, MatrixSubmoduleGeometry.eval_product_coeff_relation, add_assoc (_ + filtered_coefficient_height_estimate),
    show ∀ a b x : ℂ, exp a * x * exp b = exp (a + b) * x from fun a b x => by rw [exp_add]; ring] at this ⊢
  rw [show ∀ x a b c d a' b' c' d' : ℂ, x * (a * a' * (b * b') * (c * c') * (d * d')) =
    a * b * c * d * (x * (a' * b' * c' * d')) by intros; ring, this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [show ∀ x s z a b c d a' b' c' d' : ℂ, x * (s * (a * a' * (z * (b * b')) * (z * (c * c')) * (z * (d * d')))) =
    x * a * b * c * d * (s * z ^ 3 * (a' * b' * c' * d')) by intros; ring,
    show ∀ x s a b c d a' b' c' d' : ℂ, s * x * (a * a' * (b * b') * (c * c') * (d * d')) =
    x * a * b * c * d * (s * (a' * b' * c' * d')) by intros; ring]
  simp only [← exp_add, h1, h2, exists_integral_adjoint_separator, mulVec_add, mulVec_neg, dotProduct_add, add_dotProduct, dotProduct_neg,
    neg_dotProduct]
  congr 2
  push_cast
  ring

theorem bound_of_disjoint_prime_supports {Γ α : Type} [LinearOrderedCommGroupWithZero Γ] {ν : ℂ →*₀ Γ} {t b} (p : Pad_200 ν t) {f : α → ℂ}
    (h : ∀ i, ν (f i) ≤ b) (s : Finset α) : ν (∑ i ∈ s, f i) ≤ t ^ s.card * b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.card_cons, pow_succ', mul_assoc]
    exact (p.2 _ _).trans (mul_le_mul' le_rfl (max_le ((h i).trans (le_mul_of_one_le_left' (one_le_pow_of_one_le' p.1 _))) ih))

theorem auxiliary_polynomial_substitution_1 : approximate_orbit_set := fun ι _ _ E J θ g H n r v S c₀ T Q nz H0 n0 h0 Γ _ ν t p => by
  intro ψ
  obtain ⟨s, s1, q⟩ := riemann_theta_addition T Q S
  have is_compatible_lie_extension : 0 < 4 * H * n := by positivity
  have : Nonempty (ι → Fin (4 * H)) := ⟨c₀⟩
  let em : (ι → ℤ) × (Fin r → ℤ) →+ (ι → ℝ) × (ι → ℝ) × (Fin r → ℂ) := AddMonoidHom.mk'
    (fun a => (exists_fraction_of_adjoin_eq (4 * H * n) a.1, v *ᵥ mixed_monomial_coordinate a.2, fun j => (a.2 j : ℂ))) fun a b => Prod.ext (reduce_vector_add _ _ _) (Prod.ext
      ((congrArg (v *ᵥ ·) (funext fun j => Int.cast_add _ _)).trans (mulVec_add v (mixed_monomial_coordinate a.2) (mixed_monomial_coordinate b.2))) (funext fun j => Int.cast_add _ _))
  have derivation_coordinate_eq_sum : ∀ m, em ((n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m) = (exists_fraction_of_adjoin_eq (4 * H) m, 0) := fun m =>
    Prod.ext ((congrArg (exists_fraction_of_adjoin_eq · (n • m)) (mul_comm _ n)).trans (normalize_nsmul n0 _ m)) (Prod.ext ((congrArg (v *ᵥ ·) (funext fun j => by simp [mixed_monomial_coordinate])).trans
      (mulVec_zero _)) (funext fun j => by simp [em]))
  have deriv_eq_sub_base_value : ∀ h : ι → Fin 2, exists_fraction_of_adjoin_eq (4 * H) ((2 * H : ℤ) • fun i => ((h i : ℕ) : ℤ)) = mat_110 h := fun h => funext fun i => by
    have : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 H0.ne'
    simp only [exists_fraction_of_adjoin_eq, mat_110, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have tensor_valuation_bound : ∀ c : ι → Fin (4 * H), ((fun i => ((n * c i : ℕ) : ℤ), 0) : (ι → ℤ) × (Fin r → ℤ)) =
      (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) fun i => ((c i : ℕ) : ℤ) := fun c =>
    Prod.ext (funext fun i => by simp) (by simp)
  have u1 : ∀ a, common_quadratic_bound E θ (4 * H * n) v S a = eva_110 E θ S (em a) := fun _ => rfl
  have mem_subfield_of_algebraic_sequence : ∀ a m, ∃ c, ν (common_quadratic_bound E θ (4 * H * n) v S (a + (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m)) =
      ν (common_quadratic_bound E θ (4 * H * n) v S (a + (fun i => ((n * (c : ι → Fin (4 * H)) i : ℕ) : ℤ), 0))) := fun a m => by
    have FreeGradedGenerators : (0 : ℤ) < (4 * H : ℕ) := by positivity
    obtain ⟨z, map_zeta_ratio_inv_action, e⟩ := translated_fraction_normalization T is_compatible_lie_extension (a.1 + n • m) fun i => -(m i / (4 * H : ℕ))
    refine ⟨fun i => ⟨(m i % (4 * H : ℕ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ FreeGradedGenerators.ne')).2
      (Int.emod_lt_of_pos _ FreeGradedGenerators)⟩, ?_⟩
    simp only [common_quadratic_bound, AddMonoidHom.smul_apply, AddMonoidHom.inl_apply, Prod.smul_mk, smul_zero, Prod.fst_add,
      Prod.snd_add, e, Pi.smul_apply, smul_eq_mul, map_mul, map_root_of_unity_eq_one_1 ν (by positivity) map_zeta_ratio_inv_action, one_mul]
    congr 4
    ext i
    change a.1 i + n * m i + (4 * H * n : ℕ) * -(m i / (4 * H : ℕ)) = a.1 i + (n * (m i % (4 * H : ℕ)).toNat : ℕ)
    rw [Nat.cast_mul n, Int.toNat_of_nonneg (Int.emod_nonneg _ FreeGradedGenerators.ne'), Nat.cast_mul _ n, Int.emod_def]
    ring
  have triple_sub_one_mul_eq_zero : ∀ c : ι → Fin (4 * H), common_quadratic_bound E θ (4 * H * n) v S (0 + (fun i => ((n * c i : ℕ) : ℤ), 0)) =
      is_algebraic_of_mem_adjoin_1 E θ (4 * H) 0 c := fun c => by rw [zero_add, u1, tensor_valuation_bound, derivation_coordinate_eq_sum]; simp [eva_110, is_algebraic_of_mem_adjoin_1]
  have u4 : ∀ a, ∃ m, common_quadratic_bound E θ (4 * H * n) v S (a + (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) ((2 * H : ℤ) • m)) ≠ 0 :=
    fun a => (nz ((em a).2.1 + (em a).1)).elim fun h hh => ⟨_, by
      rw [u1, map_add, derivation_coordinate_eq_sum, deriv_eq_sub_base_value]
      simpa [eva_110, PeriodUniformization, exists_exponent_sub_ne_zero, add_assoc] using hh⟩
  have le : ∀ a m, ν (common_quadratic_bound E θ (4 * H * n) v S (a + (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m) /
      is_algebraic_of_mem_adjoin_1 E θ (4 * H) 0 c₀) ≤ ψ a := fun a m => by
    obtain ⟨c, e⟩ := mem_subfield_of_algebraic_sequence a m
    rw [map_div₀, e, ← map_div₀]
    exact valuation_le_factorial_exp_bound ν (fun c : ι → Fin (4 * H) => common_quadratic_bound E θ (4 * H * n) v S (a + (fun i => ((n * c i : ℕ) : ℤ), 0)) /
      is_algebraic_of_mem_adjoin_1 E θ (4 * H) 0 c₀) c
  refine ⟨⟨⟨one_le_mul_of_one_le_of_one_le (one_le_pow_of_one_le' p.1 _) (one_le_pow_of_one_le'
    ((map_one ν).ge.trans (valuation_le_factorial_exp_bound ν ![1, 1 / 2] 0)) _), le_trans (by simp [definable_coordinate_bounds, h0]) (valuation_le_factorial_exp_bound ν _ (c₀, c₀))⟩,
    fun a => by simp only [u1, map_neg, eva_110, Prod.fst_neg, Prod.snd_neg, trace_ad_product_neg T, mulVec_neg, neg_dotProduct_neg],
    fun a b c d y e => ?_, le, fun a => (exists_normalized_weight_coordinates_1 ν _ : ∃ c : ι → Fin (4 * H), ψ a = _).elim fun c e => ⟨_, by rw [← tensor_valuation_bound c]; exact e.symm⟩,
    factorial_exp_bound_le_log_sum fun c => triple_sub_one_mul_eq_zero c ▸ valuation_le_factorial_exp_bound ν (definable_coordinate_bounds _) (c, c₀), fun m => ?_⟩, fun a => (u4 a).elim fun m h =>
      ((zero_lt_iff.2 ((map_ne_zero ν).2 (div_ne_zero h h0))).trans_le (le a _)).ne'⟩
  · have := q (em a) (em b) (em c) (em d) (em y) (by simpa only [map_add, map_zsmul, map_zero] using congrArg em e)
    obtain ⟨h, -, hm⟩ := Finset.exists_max_image Finset.univ (fun h => ν (eva_110 E θ S (em a + em y + (mat_110 h, 0)) *
      eva_110 E θ S (em b + em y + (mat_110 h, 0)) * eva_110 E θ S (em c + em y + (mat_110 h, 0)) *
        eva_110 E θ S (em d + em y + (mat_110 h, 0)))) Finset.univ_nonempty
    refine ⟨fun i => ((h i : ℕ) : ℤ), ?_⟩
    simp only [← map_zsmul, u1, map_add, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, map_div₀, div_mul_div_comm, ← map_mul]
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ zero_le
    rw [(eq_inv_mul_iff_mul_eq₀ (pow_ne_zero g two_ne_zero)).2 this, map_mul, mul_right_comm, mul_comm, ← inv_pow,
      map_pow, ← one_div]
    refine mul_le_mul' ((bound_of_disjoint_prime_supports p (fun h => ?_) _).trans_eq (congrArg (t ^ · * _) (by simp)))
      (pow_le_pow_left' (valuation_le_factorial_exp_bound ν ![1, 1 / 2] 1) g)
    have r1 := MatrixSubmoduleGeometry.D.phase_pow_eq_one_2 E one_pos is_compatible_lie_extension (fun i => ((h i : ℕ) : ℤ)) y.1
    rw [show exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq 1 _) _ / 2 = exists_integral_adjoint_separator E (mat_110 h) (em y).1 by
      simp [exists_integral_adjoint_separator, exists_fraction_of_adjoin_eq, mat_110, dotProduct, Finset.sum_div, em, div_mul_eq_mul_div]] at r1
    rw [map_mul, map_mul, map_root_of_unity_eq_one_1 ν four_ne_zero (s1 h), map_root_of_unity_eq_one_1 ν (by positivity) r1, one_mul, one_mul]
    exact hm h (Finset.mem_univ _)
  · obtain ⟨m', h⟩ := u4 ((n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m)
    obtain ⟨c, e⟩ := mem_subfield_of_algebraic_sequence 0 (m + (2 : ℤ) • (H : ℤ) • m')
    rw [← map_add, mul_smul, ← map_ne_zero ν] at h
    rw [zero_add, triple_sub_one_mul_eq_zero] at e
    refine ⟨(H : ℤ) • m', le_trans ?_ (mul_le_mul' (valuation_le_factorial_exp_bound ν _ (c₀, c)) le_rfl)⟩
    rw [definable_coordinate_bounds, map_div₀, map_div₀, ← e, div_mul_div_cancel₀ h, div_self ((map_ne_zero ν).2 h0)]

end is_admissible_matrix.complex_span_of_rational_vectors.I
