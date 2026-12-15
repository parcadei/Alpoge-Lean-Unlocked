import P.DerivEvalEqSumLinearCoeffMulDeriv_M54552
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.analytic_slice_decomposition
open Matrix MvPowerSeries BoundedLieFiltration
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)

variable {n l p : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A : Type} [CommRing A]

theorem theta_matrix_intertwines_adjoint (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (x : complex_coordinate_condition n A) :
    ad H.L A (theta_relation_value p H μ A *ᵥ x) * theta_relation_value p H μ A = (p : A) • theta_relation_value p H μ A * ad H.L A x := by
  rw [theta_relation_value, ← diagonal_smul]
  refine (parabolic_conjugation_integrality (μ := μ) _ _ _ (fun q i j e => ?_) x).symm
  have := abs_le.1 (w i); have := abs_le.1 (w j); have := abs_le.1 (w q)
  rw [Pi.smul_apply, smul_eq_mul, ← pow_succ', ← pow_add]; congr 1; omega
theorem dual_theta_intertwines_adjoint (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (x : complex_coordinate_condition n A) :
    bounded_bilinear_relation_complexity p H μ A * ad H.L A (theta_relation_value p H μ A *ᵥ x) = (p : A) • ad H.L A x * bounded_bilinear_relation_complexity p H μ A := by
  ext i j
  simp only [bounded_bilinear_relation_complexity, theta_relation_value, mul_diagonal, diagonal_mul, ad_entry, mulVec_diagonal, Finset.mul_sum, Finset.sum_mul, Matrix.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases z : H.L.c q i j = 0
  · simp [z]
  have e : H.wt i ⬝ᵥ μ = H.wt q ⬝ᵥ μ + H.wt j ⬝ᵥ μ := by rw [H.transfer_invariant_valuation_predicate q j i z, add_dotProduct]
  have : (p : A) ^ (1 - H.wt i ⬝ᵥ μ).toNat * p ^ (1 + H.wt q ⬝ᵥ μ).toNat = p * p ^ (1 - H.wt j ⬝ᵥ μ).toNat := by
    have := abs_le.1 (w i); have := abs_le.1 (w j); have := abs_le.1 (w q)
    rw [← pow_succ', ← pow_add]; congr 1; omega
  linear_combination (x q * H.L.c q i j) * this
theorem derivation_diagonal_prime_pow (d : Derivation ℤ A A) (k : Fin n → ℕ) : (diagonal fun i => (p : A) ^ k i).map d = 0 := by
  ext i j
  rw [map_apply, diagonal_apply]
  split_ifs
  · rw [← Nat.cast_pow]; exact d.map_natCast _
  · exact map_zero d
theorem map_ex_eq_mul_ad (G : PairedRepresentationBounds H μ A) (d : Derivation ℤ A A) {Z : complex_coordinate_condition n A} (a : wit_100 H μ Λ Z) (b : wit_100 H μ Λ (d ∘ Z)) :
    (ex H Z).map d = ex H Z * ad H.L A (d ∘ Z) := by
  have h0 : d (Ring.inverse 2) = 0 := by
    have := congrArg d G.exists_rescaled_parameter_bounds
    rw [d.leibniz, d.map_one_eq_zero, show d 2 = 0 from d.map_natCast 2, smul_zero, zero_add, smul_eq_mul] at this
    rw [← one_mul (d _), ← G.exists_rescaled_parameter_bounds, mul_assoc, this, mul_zero]
  have h1 : (ex H Z).map d = (ad H.L A Z).map d + Ring.inverse (2 : A) • (ad H.L A Z * ad H.L A Z).map d := by
    ext i j
    simp [ex, sq, h0, one_apply, apply_ite d]
  have h2 := L.ad_mul_vec_eq_commutator (L := H.L) Z (d ∘ Z)
  rw [G.norm_bound_operator_action a b, L.ad_zero_2, eq_comm, sub_eq_zero] at h2
  rw [h1, derivation_map_matrix_mul, map_ad_derivation, ← h2, ← two_smul A, smul_smul, G.exists_rescaled_parameter_bounds, one_smul, ex, add_mul, add_mul, one_mul, smul_mul_assoc, sq,
    mul_assoc, G.exi_200 a a b, smul_zero, add_zero]
theorem derivative_constant_power_product (d : DualDerivationBasis A) (k : ℕ) {a b c f g : A} (h0 : d a = 0) (h1 : d f = c * b * g) : d (a ^ k * f) = b * a ^ k * c * g := by
  rw [scaled_complexity_mul_powers, derivation_pow, h0, h1]; ring
theorem mul_vec_apply_mem_subring {I : Ideal A} {v : complex_coordinate_condition n A} (M : transform_compatible n A) (i) (h : ∀ j, M i j ≠ 0 → v j ∈ I) : (M *ᵥ v) i ∈ I := by
  show ∑ j, M i j * v j ∈ I
  refine sum_mem fun j _ => ?_
  by_cases z : M i j = 0
  · simp [z]
  · exact I.mul_mem_left _ (h j z)

theorem matrix_ideal_condition_holds_1 : paired_coordinate_frobenius_lift := fun n l H s => (lie_word_functional_of_index_bounds s).imp fun c hc => ⟨hc.1, fun Λ p μ hp cp w A _ φ₀ G₀ h1 h2 h3 ⟨g₀, a₀, e₀⟩ => by
  classical
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ}
  replace e := e.symm
  obtain ⟨φ, h, -⟩ := (prime_ideal_criterion p m A φ₀ hp h1 h2).1
  have G : PairedRepresentationBounds H μ (BasePointFreeForms m A) := (hc.2 p μ hp cp w).2 _ _ (generic_point_degree_comparison h1).2 (Ideal.mem_span_singleton_self _)
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have relation_idempotent_presentation : IsAdicComplete (power_series_ideal (Fin m) A) (BasePointFreeForms m A) := inferInstance
  have h_le_8477 : ∀ i, (X i ^ (r + 1) : BasePointFreeForms m A) ∈ power_series_ideal (Fin m) A := fun i => Ideal.pow_mem_of_mem _ (variable_mem_neg_weight i) _ r.succ_pos
  have dX : ∀ i j, deriv_eval_eq_sum_linear_coeff_mul_deriv i (X j : BasePointFreeForms m A) = if i = j then 1 else 0 := fun i j => by
    rw [show deriv_eval_eq_sum_linear_coeff_mul_deriv i (X j : BasePointFreeForms m A) = _ from pderiv_X i j, Pi.single_apply]; simp only [eq_comm]
  have pri_104 : ∀ i j, deriv_eval_eq_sum_linear_coeff_mul_deriv i (φ (X j)) = if i = j then ((r + 2 : ℕ) : BasePointFreeForms m A) * X i ^ (r + 1) else 0 := fun i j => by
    rw [h.2.2.1, derivation_pow, dX]
    split_ifs with z
    · subst z; simp
    · simp
  have h_diff_13 : ∀ i f, deriv_eval_eq_sum_linear_coeff_mul_deriv i (φ f) = ((r + 2 : ℕ) : BasePointFreeForms m A) * X i ^ (r + 1) * φ (deriv_eval_eq_sum_linear_coeff_mul_deriv i f) := fun i f => by
    rw [derivation_eval_chain_rule h hp _ (deriv_const_eq_zero i)]; simp only [pri_104, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let u : Fin m → complex_coordinate_condition n (BasePointFreeForms m A) := fun i => Pi.single (e i).1 1
  have root_system_element : ∀ i, wit_100 H μ Λ (u i) := fun i c z => by
    obtain rfl : c = (e i).1 := by_contra fun y => z (Pi.single_eq_of_ne y _)
    exact (e i).2
  have du : ∀ i j c, deriv_eval_eq_sum_linear_coeff_mul_deriv i (u j c) = 0 := fun i j c => by simp [u, Pi.single_apply, apply_ite (deriv_eval_eq_sum_linear_coeff_mul_deriv i), derivation_one_eq_zero]
  let Z : complex_coordinate_condition n (BasePointFreeForms m A) := ∑ i, (X i : BasePointFreeForms m A) • u i
  have h_loc_24168 : wit_100 H μ Λ Z := fun c z => by
    obtain ⟨i, -, y⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Finset.sum_apply c _ _).symm.trans_ne z)
    exact root_system_element i c (right_ne_zero_of_mul y)
  have hermitian_coordinate_derivation : ∀ i, deriv_eval_eq_sum_linear_coeff_mul_deriv i ∘ Z = u i := fun i => funext fun c => by simp [Z, du, dX, scaled_complexity_mul_powers]
  obtain ⟨g, hg⟩ : ∃ g, g = g₀.map C * ex H Z := ⟨_, rfl⟩
  have integral_projection_criterion : valuation_transform_condition H Λ g := hg ▸ siegel_arithmetic_action_mul (map_aeval_matrix a₀ C) (G.extension_condition_of_polynomial_subspace h_loc_24168)
  have dg : ∀ i, g.map (deriv_eval_eq_sum_linear_coeff_mul_deriv i) = g * ad H.L _ (u i) := fun i => by
    rw [hg, derivation_map_matrix_mul, map_ex_eq_mul_ad G _ h_loc_24168 (hermitian_coordinate_derivation i ▸ root_system_element i), hermitian_coordinate_derivation, show (g₀.map C).map (deriv_eval_eq_sum_linear_coeff_mul_deriv i) = 0 from Matrix.ext fun _ _ => deriv_const_eq_zero i _,
      zero_mul, zero_add, mul_assoc]
  set Q := theta_relation_value (r + 2) H μ (BasePointFreeForms m A) with hQ
  choose B hB using fun i => exists_analytic_auxiliary_set relation_idempotent_presentation (fun v => (X i ^ (r + 1) : BasePointFreeForms m A) • (g⁻¹ * Q) *ᵥ (φ ∘ v) - u i) fun k v v' z c => by
    rw [← Pi.sub_apply, sub_sub_sub_cancel_right, ← smul_sub, ← mulVec_sub]
    exact frame_valuation_bound_2 (h_le_8477 i) (mul_vec_apply_mem_subring _ _ fun j _ => by simpa using map_ideal_power_mem h hp (z j))
  have chart_repr_eventually_eq_comp : ∀ i, g *ᵥ (u i + B i) = (X i ^ (r + 1) : BasePointFreeForms m A) • Q *ᵥ (φ ∘ B i) := fun i => by
    nth_rewrite 1 [← hB i]
    rw [add_sub_cancel, mulVec_smul, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries integral_projection_criterion)]
  refine ⟨m, ⟨X, deriv_eval_eq_sum_linear_coeff_mul_deriv, B, φ, bounded_bilinear_relation_complexity _ H μ _ * g⟩, ⟨⟨generic_point_degree_comparison h1, lift hp h2 h.2.2.1 h.2.2.2⟩,
    fun T _ I hI differential_lie_comparison_reindex x τ hτ => exists_unique_adic_variable_lift hp h2 h3.2 hI differential_lie_comparison_reindex x τ hτ, dX, fun i c => not_imp_comm.1 fun z => ?_,
    fun i j c => ?_, ⟨e, ?_⟩, fun i => ?_, g, integral_projection_criterion, rfl⟩, h, fun i => ⟨rfl, deriv_const_eq_zero i⟩, ?_⟩
  · refine eq_zero_of_forall_pow_dvd relation_idempotent_presentation fun k => ?_
    show B i c ∈ _
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      rw [← hB i, Pi.sub_apply, show u i c = 0 from by_contra fun y => z (root_system_element i c y).2, sub_zero]
      refine frame_valuation_bound_2 (h_le_8477 i) (mul_vec_apply_mem_subring _ _ fun j y => map_ideal_power_mem h hp (ih j fun y' => z ?_))
      rw [hQ, theta_relation_value, mul_diagonal] at y
      simpa using add_mem ((eval_fixed_of_mem integral_projection_criterion).2 c j (left_ne_zero_of_mul y)) y'
  · show deriv_eval_eq_sum_linear_coeff_mul_deriv i (B j c) - deriv_eval_eq_sum_linear_coeff_mul_deriv j (B i c) = (ad H.L _ (B i) *ᵥ B j) c
    by_cases weighted_polynomial_degree : i = j
    · subst weighted_polynomial_degree
      have := congrFun (L.ad_mul_vec_eq_neg_swap (L := H.L) (B i) (B i)) c
      rw [sub_self, ← one_mul ((ad H.L _ (B i) *ᵥ B i) c), ← G.exists_rescaled_parameter_bounds]
      rw [Pi.neg_apply] at this
      linear_combination -Ring.inverse (2 : BasePointFreeForms m A) * this
    have D : ∀ i j, i ≠ j → g *ᵥ (ad H.L _ (u i) *ᵥ B j + deriv_eval_eq_sum_linear_coeff_mul_deriv i ∘ B j) =
        (X i ^ (r + 1) * X j ^ (r + 1) * ((r + 2 : ℕ) : BasePointFreeForms m A) : BasePointFreeForms m A) • Q *ᵥ (φ ∘ deriv_eval_eq_sum_linear_coeff_mul_deriv i ∘ B j) := fun i j weighted_polynomial_degree => by
      have := congrArg (deriv_eval_eq_sum_linear_coeff_mul_deriv i ∘ ·) (chart_repr_eventually_eq_comp j)
      simp only [← mulVec_smul, has_deriv_at_matrix_mul_vec] at this
      rw [dg, show Q.map (deriv_eval_eq_sum_linear_coeff_mul_deriv i) = 0 from derivation_diagonal_prime_pow _ _, zero_mulVec, zero_add, ← mulVec_mulVec, ← mulVec_add, mulVec_add (ad _ _ _),
        G.norm_bound_operator_action (root_system_element i) (root_system_element j), zero_add] at this
      rwa [show deriv_eval_eq_sum_linear_coeff_mul_deriv i ∘ (u j + B j) = deriv_eval_eq_sum_linear_coeff_mul_deriv i ∘ B j from funext fun c => by simp [du],
        show deriv_eval_eq_sum_linear_coeff_mul_deriv i ∘ ((X j ^ (r + 1) : BasePointFreeForms m A) • φ ∘ B j) = (X i ^ (r + 1) * X j ^ (r + 1) * ((r + 2 : ℕ) : BasePointFreeForms m A) : BasePointFreeForms m A) • φ ∘ deriv_eval_eq_sum_linear_coeff_mul_deriv i ∘ B j
          from funext fun c => derivative_constant_power_product (deriv_eval_eq_sum_linear_coeff_mul_deriv i) (r + 1) ((dX i j).trans (if_neg weighted_polynomial_degree)) (h_diff_13 i (B j c)), mulVec_smul] at this
    have E := L.SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion integral_projection_criterion.1.2 (u i + B i) (u j + B j)
    rw [chart_repr_eventually_eq_comp, chart_repr_eventually_eq_comp, L.ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, smul_smul, mulVec_mulVec _ _ Q, hQ, theta_matrix_intertwines_adjoint w, ← hQ, smul_mul_assoc,
      smul_mulVec, smul_smul, ← mulVec_mulVec, map_matrix_ad, map_mul_vec_comp_eq_comp_mul_vec, L.ad_add_3, add_mulVec, mulVec_add (ad _ _ _), mulVec_add (ad _ _ _),
      G.norm_bound_operator_action (root_system_element i) (root_system_element j), L.ad_mul_vec_eq_neg_swap (B i) (u j)] at E
    let K : complex_coordinate_condition n (BasePointFreeForms m A) := deriv_eval_eq_sum_linear_coeff_mul_deriv i ∘ B j - deriv_eval_eq_sum_linear_coeff_mul_deriv j ∘ B i - ad H.L _ (B i) *ᵥ B j
    have F : g *ᵥ K = (X i ^ (r + 1) * X j ^ (r + 1) * ((r + 2 : ℕ) : BasePointFreeForms m A) : BasePointFreeForms m A) • Q *ᵥ (φ ∘ K) := by
      rw [show φ ∘ K = φ ∘ deriv_eval_eq_sum_linear_coeff_mul_deriv i ∘ B j - φ ∘ deriv_eval_eq_sum_linear_coeff_mul_deriv j ∘ B i - φ ∘ (ad H.L _ (B i) *ᵥ B j) from funext fun c => by simp [K],
        mulVec_sub Q, mulVec_sub Q, smul_sub, smul_sub, ← D i j weighted_polynomial_degree, ← E, mul_comm (X i ^ _), ← D j i (Ne.symm weighted_polynomial_degree),
        ← mulVec_sub, ← mulVec_sub]
      congr 1
      simp only [K]; abel
    replace F := congrArg (g⁻¹ *ᵥ ·) F
    simp only [mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ (analytic_at_det_of_entries integral_projection_criterion), one_mulVec] at F
    refine sub_eq_zero.1 (eq_zero_of_forall_pow_dvd relation_idempotent_presentation (x := K c) fun k => ?_)
    clear_value K
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      rw [F]
      exact frame_valuation_bound_2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (h_le_8477 i))) (mul_vec_apply_mem_subring _ _ fun j _ => map_ideal_power_mem h hp (ih j))
  · rw [isUnit_iff_constantCoeff, RingHom.map_det, show constantCoeff.mapMatrix _ = -1 from Matrix.ext fun i j => ?_]
    · exact (isUnit_iff_isUnit_det _).1 isUnit_one.neg
    show constantCoeff (B i (e j).1) = _
    rw [← hB i]
    clear * -
    by_cases z : i = j <;> simp [u, Pi.single_apply, one_apply, Subtype.val_inj, eq_comm, z]
  · show (bounded_bilinear_relation_complexity _ H μ _ * g).map (deriv_eval_eq_sum_linear_coeff_mul_deriv i) + bounded_bilinear_relation_complexity _ H μ _ * g * ad H.L _ (B i) =
      ad H.L _ (∑ j, deriv_eval_eq_sum_linear_coeff_mul_deriv i (φ (X j)) • φ ∘ B j) * (bounded_bilinear_relation_complexity _ H μ _ * g)
    simp only [pri_104, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [derivation_map_matrix_mul, show (bounded_bilinear_relation_complexity _ H μ _).map (deriv_eval_eq_sum_linear_coeff_mul_deriv i) = 0 from derivation_diagonal_prime_pow _ _, zero_mul, zero_add, dg, mul_assoc, ← mul_add, ← mul_add,
      ← L.ad_add_3, integral_projection_criterion.1.2, chart_repr_eventually_eq_comp, L.ad_smul_of_comm_ring, L.ad_smul_of_comm_ring, ← mul_assoc, ← mul_assoc, mul_smul_comm, hQ, dual_theta_intertwines_adjoint w, mul_comm _ (X i ^ _),
      mul_smul, smul_mul_assoc _ (_ • _)]
  · show (bounded_bilinear_relation_complexity _ H μ _ * g).map constantCoeff = G₀
    rw [e₀, hg, Matrix.map_mul, Matrix.map_mul, map_canonical_polynomial, G.map_exp_sub_of_intertwines, show constantCoeff ∘ Z = 0 from funext fun c => by simp [Z],
      show (g₀.map C).map constantCoeff = g₀ from Matrix.ext fun _ _ => constantCoeff_C _]
    simp [ex, L.ad_zero_2]⟩

end finite_scale_index.RankedValueSpace.analytic_slice_decomposition
