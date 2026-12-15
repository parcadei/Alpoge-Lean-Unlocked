import P.ReindexSigmaOfAdmissible_M86136
import P.AevalPderivPolynomialAeval_M20897

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.weight_submonoid.Int_100
open Matrix MvPolynomial finite_scale_index.H finite_scale_index.N finite_scale_index.N.IntermediateFieldIntegrality_2
open Finsupp (degree)
open SiegelGeometry.scalar_extension_condition_1 (Int_100 ClosedProjectiveEmbedding)
variable {A S : Type} [CommRing A] [Algebra ℂ A] [CommRing S] {N r j D : ℕ} {R : PointedDifferentialAlgebra A N}

theorem eval_power_series_expansion (g : S →+* ℂ) (t : Fin r → A) (y : A) (x : ℕ × (Fin r →₀ ℕ) → S) (w : List (Fin N)) :
    R.exists_glued_residue_data w ((Polynomial.X ^ D + lo j D x).eval₂ (eval₂Hom ((algebraMap ℂ A).comp g) t) y) =
      R.exists_glued_residue_data w (y ^ D) + ∑ i ∈ reindex_sigma_of_admissible r j D, g (x i) * R.exists_glued_residue_data w (compare_compatible_matrix_images t i.2 * y ^ i.1) := by
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, lo, Polynomial.eval₂_finsetSum, residue_coordinate_eq, map_add, map_sum, ← residue_coordinate_eq]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Polynomial.eval₂_monomial, eval₂Hom_monomial, mul_assoc, RingHom.comp_apply, ← Algebra.smul_def, _root_.map_smul, ← residue_coordinate_eq,
    smul_eq_mul]

theorem norm_monomial_le_pow_degree {z : Fin r → ℂ} {ρ : ℝ} (h : ∀ i, ‖z i‖ ≤ ρ) : ∀ ν, ‖compare_compatible_matrix_images z ν‖ ≤ ρ ^ degree ν :=
  algebraic_independent_of_adjoin_eq_top (by simp) fun ν i k => by
    rw [monomial_add_single_1, degree_add_single_one, norm_mul, pow_succ]
    exact mul_le_mul k (h i) (norm_nonneg _) ((norm_nonneg _).trans k)

theorem monic_perturbation_coeff_bound {x : ℕ × (Fin r →₀ ℕ) → ℤ} {v Y : ℕ} (h : ∀ i ∈ reindex_sigma_of_admissible r j D, |x i| ≤ 2 ^ v) (l : (reindex_sigma_of_admissible r j D).card + v ≤ Y)
    (l' : j * D ≤ Y) (e : ℕ) : ClosedProjectiveEmbedding ((Polynomial.X ^ D + lo j D x).coeff e) Y (2 ^ Y) := fun z ρ h1 h2 => by
  have p : (1 : ℝ) ≤ 2 ^ v * ρ ^ Y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ h1)
  rw [Polynomial.coeff_add, lo, Polynomial.finsetSum_coeff, map_add, map_sum]
  refine (norm_add_le _ _).trans ((add_le_add (le_trans ?_ p) ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _
    (2 ^ v * ρ ^ Y) fun i m => ?_))).trans ?_)
  · rw [Polynomial.coeff_X_pow]
    split_ifs <;> simp
  · rw [Polynomial.coeff_monomial]
    split_ifs
    · rw [aeval_monomial, norm_mul, eq_intCast, Complex.norm_intCast]
      exact mul_le_mul (by exact_mod_cast h i m) ((norm_monomial_le_pow_degree h2 _).trans (pow_le_pow_right₀ h1 ((mem_reindexed_sigma_iff.1 m).2.trans_le
        ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans l')))) (norm_nonneg _) (by positivity)
    · rw [map_zero, norm_zero]
      positivity
  · rw [nsmul_eq_mul, ← one_add_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_right₀ one_le_two l)) (by positivity)
    rw [pow_add, add_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self) (by positivity)

theorem theta_pair_degree_bound {K : Equ_100} {M E : ℕ} (p : 0 < E) (d : 2 ^ M ∣ E) {t : Fin r → A} {y : A} (ht : ∀ i, theta_pair_condition R K M (E ^ 1) (t i))
    (hy : theta_pair_condition R K M (E ^ 1) y) (e : ℕ) : ∀ ν, theta_pair_condition R K M (E ^ (2 * e + 2 * degree ν)) (compare_compatible_matrix_images t ν * y ^ e) :=
  algebraic_independent_of_adjoin_eq_top (by simpa using theta_pair_pow p d hy e) fun ν i k => by
    rw [monomial_add_single_1, degree_add_single_one, mul_right_comm]
    exact (automorphy_factor_mul_of_mem p d k (ht i)).le p (by omega)

theorem finite_coordinate_algebra_estimate (K : Equ_100) [FiniteDimensional ℚ K] {ι : Type} {t : Fin r → A} {f : ι → A} {M : ℕ}
    (h : ∀ a e ν w, w.length ≤ M → R.exists_glued_residue_data w (compare_compatible_matrix_images t ν * f a ^ e) ∈ K) {p : Polynomial (MvPolynomial (Fin r) ℂ)} (m : integral_matrix_coefficient_bound j D p)
    (z : ∀ a, p.eval₂ (aeval t).toRingHom (f a) = 0) : ∃ P, integral_matrix_coefficient_bound j (Fintype.card (K →ₐ[ℚ] ℂ) * D) P ∧
      (∀ e ν (τ : ℂ ≃+* ℂ), τ ((P.coeff e).coeff ν) = (P.coeff e).coeff ν) ∧
      ∀ a, R.Flat M (P.eval₂ (eval₂Hom ((algebraMap ℂ A).comp (RingHom.id ℂ)) t) (f a)) := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap K ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have l1 : ∀ x, ∀ y ∈ K, (l (x * y) : ℂ) = l x * y := fun x y k => by
    rw [mul_comm x, mul_comm _ y]; exact congrArg Subtype.val (l.map_smul ⟨y, k⟩ x)
  obtain ⟨q, minpoly_eq_of_monic_irreducible, projective_realization_bound⟩ : ∃ q : Polynomial (MvPolynomial (Fin r) K), integral_matrix_coefficient_bound j D q ∧
      ∀ a, R.Flat M (q.eval₂ (eval₂Hom ((algebraMap ℂ A).comp (K.val : K →+* ℂ)) t) (f a)) := by
    refine ⟨_, monic_polynomial_matrix_condition fun i => l ((p.coeff i.1).coeff i.2), fun a w k => ?_⟩
    have e := eval_power_series_expansion (R := R) (j := j) (D := D) (RingHom.id ℂ) t (f a) (fun i => (p.coeff i.1).coeff i.2) w
    rw [← m.eq] at e
    have e' := congrArg (fun x => (K.val : K →+* ℂ) (l x)) (e.symm.trans ((congrArg (R.exists_glued_residue_data w) (z a)).trans ((residue_coordinate_eq R w 0).trans (map_zero _))))
    simp only [map_add, map_sum, map_zero] at e'
    rw [eval_power_series_expansion, ← e']
    exact congrArg₂ (· + ·) (congrArg Subtype.val (LinearMap.congr_fun hl ⟨_, by simpa using h a D 0 w k⟩)).symm
      (Finset.sum_congr rfl fun i _ => (l1 _ _ (h a _ _ w k)).symm)
  refine ⟨_, matrix_degree_finset_prod Finset.univ fun σ : K →ₐ[ℚ] ℂ => minpoly_eq_of_monic_irreducible.map (σ : K →+* ℂ), fun e ν τ => ?_, fun a => ?_⟩
  · have k : (∏ σ : K →ₐ[ℚ] ℂ, q.map (MvPolynomial.map (σ : K →+* ℂ))).map (MvPolynomial.map τ.toRingHom) =
        ∏ σ : K →ₐ[ℚ] ℂ, q.map (MvPolynomial.map (σ : K →+* ℂ)) := by
      rw [Polynomial.map_prod]
      refine Eq.trans (Finset.prod_congr rfl fun σ _ => ?_) (Function.Bijective.prod_comp
        (e := fun σ : K →ₐ[ℚ] ℂ => τ.toRingHom.toRatAlgHom.comp σ) (Finite.injective_iff_bijective.1 fun σ σ' c =>
          AlgHom.ext fun x => τ.injective (AlgHom.congr_fun c x)) fun σ => q.map (MvPolynomial.map (σ : K →+* ℂ)))
      rw [Polynomial.map_map]
      exact congrArg (fun g => q.map g) (RingHom.ext fun x => MvPolynomial.map_map _ _ x)
    conv_rhs => rw [← k, Polynomial.coeff_map, coeff_map]
    rfl
  · obtain ⟨Q, hQ⟩ := Finset.dvd_prod_of_mem (fun σ : K →ₐ[ℚ] ℂ => q.map (MvPolynomial.map (σ : K →+* ℂ))) (Finset.mem_univ K.val)
    rw [hQ, Polynomial.eval₂_mul, Polynomial.eval₂_map, show (eval₂Hom ((algebraMap ℂ A).comp (RingHom.id ℂ)) t).comp
      (MvPolynomial.map (K.val : K →+* ℂ)) = eval₂Hom ((algebraMap ℂ A).comp (K.val : K →+* ℂ)) t from RingHom.ext fun x => eval₂Hom_map_hom _ _ _ x]
    exact differential_transition_mul (projective_realization_bound a) _

theorem prime_ideal_criterion_of_residue_generator : bounded_integral_flat_relation := fun K r _ => by
  obtain ⟨c₀, cont_diff_at_smul_fderiv_apply⟩ := small K
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (K →ₐ[ℚ] ℂ) = n := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, m = fun W => n * W * (W * (n * W) + 1) ^ r := ⟨_, rfl⟩
  have pm : Int_100 m := by
    rw [hm]
    repeat' first | exact .analytic_at_matrix_of | exact .const _ | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  obtain ⟨c, hc⟩ : Int_100 fun W => m W + (2 * m W + 2 * (c₀ + 2 * (3 * W * (2 * (n * W) + 2 * (W * (n * W)))))) * (m W + 1) *
      (n * W + 1) + W * (n * W) + n * W := by
    repeat' first | exact pm | exact .analytic_at_matrix_of | exact .const _ | apply Int_100.add | apply Int_100.mul
  refine ⟨c + n, fun A _ _ N R ι t f j d M H p h p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul => ?_⟩
  obtain ⟨D₁, padic_field_derivation, D1, hD⟩ := exists_common_height_bound h
  have p0 : 0 < D₁ * 2 ^ M := by positivity
  replace hD := fun a m => (hD a m).up ((dvd_mul_right D₁ (2 ^ M)).trans (dvd_pow_self _ one_ne_zero)) (pow_pos p0 1)
  have tendsto_diagonal_of_uniform := fun a => theta_pair_degree_bound (R := R) (t := t) (y := f a) p0 (dvd_mul_left _ _) (fun i w l => hD _ (.inl ⟨i, w, l, rfl⟩))
    fun w l => hD _ (.inr ⟨a, w, l, rfl⟩)
  obtain ⟨P, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := finite_coordinate_algebra_estimate K (fun a e ν w l => (tendsto_diagonal_of_uniform a e ν w l).1) ⟨p1, rfl, projection_eq_of_bracket_eq_zero⟩ transpose_mul_form_eq_form_mul
  rw [hn] at bracket_quadratic_form_le
  have twm_100 : 2 ≤ M + H + j + d + 2 := by omega
  have y := (hc _ twm_100).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c n))
  have d0 := Nat.mul_le_mul (Nat.le_add_left n c) p2
  have d1 : n * p.natDegree ≤ n * (M + H + j + d + 2) := Nat.mul_le_mul_left _ (by omega)
  have d2 := Nat.mul_le_mul (show j ≤ M + H + j + d + 2 by omega) d1
  have e1 : D₁ * 2 ^ M ≤ 2 ^ (3 * (M + H + j + d + 2)) := (Nat.mul_le_mul_right _ D1).trans (by
    rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
  beta_reduce at y
  generalize n * p.natDegree = D at bracket_quadratic_form_le d0 d1 d2
  generalize M + H + j + d + 2 = W at y d1 d2 e1 ⊢
  have c1 : (reindex_sigma_of_admissible r j D).card ≤ m W := by
    rw [hm]; exact card_relation_witnesses.trans (Nat.mul_le_mul d1 (Nat.pow_le_pow_left (Nat.succ_le_succ d2) r))
  obtain ⟨Δ, X, x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two⟩ := cont_diff_at_smul_fderiv_apply _ (ι × {w : List (Fin N) // w.length ≤ M}) (reindex_sigma_of_admissible r j D)
    (fun a i => R.exists_glued_residue_data a.2 (compare_compatible_matrix_images t i.2 * f a.1 ^ i.1)) (fun a => R.exists_glued_residue_data a.2 (f a.1 ^ D)) _ _ _ _ (fun i => (P.coeff i.1).coeff i.2)
    (pow_pos p0 (2 * (n * W) + 2 * (W * (n * W)))) ((Nat.pow_le_pow_left e1 _).trans_eq (pow_mul _ _ _).symm) c1 rfl
    (fun a => ⟨by simpa using (tendsto_diagonal_of_uniform a.1 D 0 _ a.2.2).le p0 (by rw [map_zero]; omega), fun i k => (tendsto_diagonal_of_uniform a.1 _ _ _ a.2.2).le p0 (by
      have := (mem_reindexed_sigma_iff.1 k).2.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have := (mem_reindexed_sigma_iff.1 k).1
      omega)⟩) (fun i => definable_formula_exists_arrays _ _) fun a => by
      have := eva_104 a.1 _ a.2.2
      rw [bracket_quadratic_form_le.eq, eval_power_series_expansion] at this
      exact this
  generalize (2 * m W + 2 * (c₀ + 2 * (3 * W * (2 * (n * W) + 2 * (W * (n * W)))))) * (m W + 1) = v at y deformed_anticommutator cubic_parameter_bound
  have k := monic_polynomial_matrix_condition (j := j) (D := D) fun i => (Δ : ℤ) ^ (D - (i.1 + 1)) * X i
  refine ⟨Δ, _, x1, ⟨k.1, k.2.1.trans_le (by omega), monic_perturbation_coeff_bound (v := v * (n * W + 1)) (fun i l => ?_) (by omega) (by omega)⟩,
    k.2.1.trans_le d0, k.eval_weighted_scaling, fun a w l => mul_left_cancel₀ (Nat.cast_ne_zero.2 x1.ne' : (Δ : ℂ) ≠ 0) ?_⟩
  · rw [abs_mul, abs_pow, Nat.abs_cast, pow_mul, pow_succ]
    exact mul_le_mul ((pow_le_pow_left₀ Δ.cast_nonneg (by exact_mod_cast deformed_anticommutator) _).trans (pow_le_pow_right₀
      (one_le_pow₀ one_le_two) (by omega))) (cubic_parameter_bound i l) (abs_nonneg _) (by positivity)
  have s : ∀ (g : A) e, R.exists_glued_residue_data w (g * ((Δ : A) * f a) ^ e) = Δ ^ e * R.exists_glued_residue_data w (g * f a ^ e) := fun g e => by
    rw [← map_natCast (algebraMap ℂ A), ← Algebra.smul_def, smul_pow, mul_smul_comm, residue_coordinate_eq, _root_.map_smul, ← residue_coordinate_eq, smul_eq_mul]
  have differential_criterion_of_chordal_bounds : Δ * R.exists_glued_residue_data w (f a ^ D) + ∑ i ∈ reindex_sigma_of_admissible r j D, X i * R.exists_glued_residue_data w (compare_compatible_matrix_images t i.2 * f a ^ i.1) = 0 := delta_le_initial_mul_pow_two (a, ⟨w, l⟩)
  rw [RingHom.ext_int (Int.castRingHom A) ((algebraMap ℂ A).comp (Int.castRingHom ℂ)), eval_power_series_expansion, mul_zero, ← mul_zero ((Δ : ℂ) ^ D),
    ← differential_criterion_of_chordal_bounds, ← one_mul ((_ * f a) ^ D), s, one_mul, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, mul_left_comm]
  refine congrArg _ (Finset.sum_congr rfl fun i k => ?_)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show i.1 + 1 ≤ D from (mem_reindexed_sigma_iff.1 k).1)
  rw [s, Nat.add_sub_cancel_left, eq_intCast]
  push_cast
  ring

end finite_scale_index.weight_submonoid.Int_100
