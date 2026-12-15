import Mathlib
import P.EventuallyAndOfFieldExtensions_M17692
import P.SignedLevelActionGrowthBounds_M80857
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial
variable {g : ℕ}

private lemma differentiable_on_det {n : Type} [Fintype n] [DecidableEq n] {S : Set ℂ}
    {A : ℂ → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun t => A t i j) S) :
    DifferentiableOn ℂ (fun t => (A t).det) S := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine DifferentiableOn.fun_sum fun σ _ => ?_
  exact (differentiableOn_const _).mul (DifferentiableOn.fun_finsetProd fun i _ => h _ _)

private lemma differentiable_on_inverse_entry {n : Type} [Fintype n] [DecidableEq n] {S : Set ℂ}
    {A : ℂ → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun t => A t i j) S)
    (hd : ∀ t ∈ S, (A t).det ≠ 0) (i j : n) :
    DifferentiableOn ℂ (fun t => (A t)⁻¹ i j) S := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  refine ((differentiable_on_det h).inv hd).mul (differentiable_on_det fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableOn_const _
  · exact h _ _

private lemma det_period_difference_ne_zero (matrix_polynomial_data_1 : mv_polynomial_continuity_condition) {τ₀ τ : WittCoordinateLift g} (h₀ : τ₀ ∈ exi_130 g) (h : τ ∈ exi_130 g) :
    (τ - disjoint_average_norm_dist_bounds τ₀).det ≠ 0 := by
  obtain ⟨h1, h2, -⟩ := matrix_polynomial_data_1 g τ₀ h₀
  have hd := (h2 _ (h1 τ h).1).2.2
  have heq : (τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + co τ₀ τ = (τ - disjoint_average_norm_dist_bounds τ₀)⁻¹ := by
    unfold co; abel
  rw [heq, Matrix.det_nonsing_inv] at hd
  intro h0
  rw [h0, Ring.inverse_zero] at hd
  exact hd rfl

private def quadratic_differences {m : ℕ} (b : Fin m → WittCoordinateLift g) (c : Fin m → ℂ) : WittCoordinateLift g := ∑ k, c k • b k

private def period_coordinate_transform (τ₀ : WittCoordinateLift g) (W : HomogeneousDerivationPolynomial g ℂ) (s : WittCoordinateLift g) : WittCoordinateLift g :=
  derivation_to_triples τ₀ * (1 - hermitian_pairing_eq_twice_norm_sq τ₀ s) * cont_diff_at_complex_linear_apply W (exists_bounded_conjugate_cocharacter τ₀ + (2 : ℂ) • hermitian_pairing_eq_twice_norm_sq τ₀ s) * (1 + hermitian_pairing_eq_twice_norm_sq τ₀ s) * stacked_period_matrix τ₀

private lemma map_complex_linear_apply {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (v : HomogeneousDerivationPolynomial g R) (Y : upper_half_plane_relation g R) :
    (cont_diff_at_complex_linear_apply v Y).map f = cont_diff_at_complex_linear_apply (v.map f) (Y.map f) := by
  ext i j
  simp [cont_diff_at_complex_linear_apply, map_sum, map_mul]

private lemma homogeneous_derivation_polynomial_evaluation {m : ℕ} (τ₀ : WittCoordinateLift g) (b : Fin m → WittCoordinateLift g) :
    ∃ E : Fin g × Fin g → MvPolynomial (((power_series_order_ideal g × power_series_order_ideal g) × (power_series_order_ideal g × power_series_order_ideal g)) ⊕ Fin m) ℂ,
      ∀ (W : HomogeneousDerivationPolynomial g ℂ) (c : Fin m → ℂ) (p : Fin g × Fin g),
        eval (Sum.elim (fun q => W q.1 q.2) c) (E p) = period_coordinate_transform τ₀ W (quadratic_differences b c) p.1 p.2 := by
  classical
  let FilteredCoefficientConditions : ℂ →+* MvPolynomial (((power_series_order_ideal g × power_series_order_ideal g) × (power_series_order_ideal g × power_series_order_ideal g)) ⊕ Fin m) ℂ := C
  let lower_block_projection_1 := ∑ k, (X (Sum.inr k) : MvPolynomial (((power_series_order_ideal g × power_series_order_ideal g) × (power_series_order_ideal g × power_series_order_ideal g)) ⊕ Fin m) ℂ) • (b k).map FilteredCoefficientConditions
  let signed_maximal_minor_polynomial := (stacked_period_matrix (disjoint_average_norm_dist_bounds τ₀)).map FilteredCoefficientConditions * lower_block_projection_1 * (derivation_to_triples (disjoint_average_norm_dist_bounds τ₀)).map FilteredCoefficientConditions
  let WP : HomogeneousDerivationPolynomial g (MvPolynomial (((power_series_order_ideal g × power_series_order_ideal g) × (power_series_order_ideal g × power_series_order_ideal g)) ⊕ Fin m) ℂ) :=
    Matrix.of fun a b => X (Sum.inl (a, b))
  let semiring_polynomial := (derivation_to_triples τ₀).map FilteredCoefficientConditions * (1 - signed_maximal_minor_polynomial) * cont_diff_at_complex_linear_apply WP ((exists_bounded_conjugate_cocharacter τ₀).map FilteredCoefficientConditions + FilteredCoefficientConditions 2 • signed_maximal_minor_polynomial) * (1 + signed_maximal_minor_polynomial) * (stacked_period_matrix τ₀).map FilteredCoefficientConditions
  refine ⟨fun p => semiring_polynomial p.1 p.2, fun W c p => ?_⟩
  have hC : ∀ {a b : Type} [Fintype a] [Fintype b] (A : Matrix a b ℂ),
      (A.map FilteredCoefficientConditions).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = A := by
    intro a b _ _ A; ext i j; simp [FilteredCoefficientConditions]
  have hs : lower_block_projection_1.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = quadratic_differences b c := by
    ext i j
    simp [lower_block_projection_1, quadratic_differences, FilteredCoefficientConditions, Matrix.sum_apply]
  have hxi : signed_maximal_minor_polynomial.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = hermitian_pairing_eq_twice_norm_sq τ₀ (quadratic_differences b c) := by
    simp only [signed_maximal_minor_polynomial, Matrix.map_mul, hC, hs, hermitian_pairing_eq_twice_norm_sq]
  have hW : WP.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = W := by ext a b; simp [WP]
  have key : semiring_polynomial.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = period_coordinate_transform τ₀ W (quadratic_differences b c) := by
    have hx : ∀ i j, eval (Sum.elim (fun q => W q.1 q.2) c) (signed_maximal_minor_polynomial i j) = hermitian_pairing_eq_twice_norm_sq τ₀ (quadratic_differences b c) i j :=
      fun i j => by rw [← hxi]; rfl
    have h1 : (1 - signed_maximal_minor_polynomial).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = 1 - hermitian_pairing_eq_twice_norm_sq τ₀ (quadratic_differences b c) := by
      rw [← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply, hxi]
    have h2 : (1 + signed_maximal_minor_polynomial).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = 1 + hermitian_pairing_eq_twice_norm_sq τ₀ (quadratic_differences b c) := by
      rw [← RingHom.mapMatrix_apply, map_add, map_one, RingHom.mapMatrix_apply, hxi]
    have h3 : ((exists_bounded_conjugate_cocharacter τ₀).map FilteredCoefficientConditions + FilteredCoefficientConditions 2 • signed_maximal_minor_polynomial).map (eval (Sum.elim (fun q => W q.1 q.2) c)) =
        exists_bounded_conjugate_cocharacter τ₀ + (2 : ℂ) • hermitian_pairing_eq_twice_norm_sq τ₀ (quadratic_differences b c) := by
      ext i j; simp [FilteredCoefficientConditions, hx]
    simp only [semiring_polynomial, period_coordinate_transform, Matrix.map_mul, hC, map_complex_linear_apply, hW, h1, h2, h3]
  show eval _ (semiring_polynomial p.1 p.2) = _
  rw [← key]; rfl

private lemma linear_apply_add (W : HomogeneousDerivationPolynomial g ℂ) (Y Z : upper_half_plane_relation g ℂ) : cont_diff_at_complex_linear_apply W (Y + Z) = cont_diff_at_complex_linear_apply W Y + cont_diff_at_complex_linear_apply W Z := by
  ext i j
  simp [cont_diff_at_complex_linear_apply, mul_add, Finset.sum_add_distrib]

private lemma linear_apply_smul (W : HomogeneousDerivationPolynomial g ℂ) (e : ℂ) (Y : upper_half_plane_relation g ℂ) : cont_diff_at_complex_linear_apply W (e • Y) = e • cont_diff_at_complex_linear_apply W Y := by
  ext i j
  simp [cont_diff_at_complex_linear_apply, Finset.mul_sum, mul_left_comm]

private lemma hermitian_pairing_smul (τ₀ s : WittCoordinateLift g) (e : ℂ) : hermitian_pairing_eq_twice_norm_sq τ₀ (e • s) = e • hermitian_pairing_eq_twice_norm_sq τ₀ s := by
  simp [hermitian_pairing_eq_twice_norm_sq, Matrix.mul_smul, Matrix.smul_mul]

private lemma complex_linear_apply_expansion (τ₀ : WittCoordinateLift g) (W : HomogeneousDerivationPolynomial g ℂ) (s : WittCoordinateLift g) (e : ℂ) :
    period_coordinate_transform τ₀ W (e • s) = derivation_to_triples τ₀ * cont_diff_at_complex_linear_apply W (exists_bounded_conjugate_cocharacter τ₀) * stacked_period_matrix τ₀ +
      e • (derivation_to_triples τ₀ * ((2 : ℂ) • cont_diff_at_complex_linear_apply W (hermitian_pairing_eq_twice_norm_sq τ₀ s) + cont_diff_at_complex_linear_apply W (exists_bounded_conjugate_cocharacter τ₀) * hermitian_pairing_eq_twice_norm_sq τ₀ s - hermitian_pairing_eq_twice_norm_sq τ₀ s * cont_diff_at_complex_linear_apply W (exists_bounded_conjugate_cocharacter τ₀)) *
        stacked_period_matrix τ₀) +
      e ^ 2 • (derivation_to_triples τ₀ * ((2 : ℂ) • cont_diff_at_complex_linear_apply W (hermitian_pairing_eq_twice_norm_sq τ₀ s) * hermitian_pairing_eq_twice_norm_sq τ₀ s - hermitian_pairing_eq_twice_norm_sq τ₀ s * ((2 : ℂ) • cont_diff_at_complex_linear_apply W (hermitian_pairing_eq_twice_norm_sq τ₀ s)) -
        hermitian_pairing_eq_twice_norm_sq τ₀ s * cont_diff_at_complex_linear_apply W (exists_bounded_conjugate_cocharacter τ₀) * hermitian_pairing_eq_twice_norm_sq τ₀ s) * stacked_period_matrix τ₀) +
      e ^ 3 • (derivation_to_triples τ₀ * (-(hermitian_pairing_eq_twice_norm_sq τ₀ s * ((2 : ℂ) • cont_diff_at_complex_linear_apply W (hermitian_pairing_eq_twice_norm_sq τ₀ s)) * hermitian_pairing_eq_twice_norm_sq τ₀ s)) * stacked_period_matrix τ₀) := by
  simp only [period_coordinate_transform, hermitian_pairing_smul, linear_apply_add, linear_apply_smul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
    smul_smul, smul_add, smul_sub, smul_neg]
  module

private lemma hermitian_pairing_difference (τ₀ : WittCoordinateLift g) (W : HomogeneousDerivationPolynomial g ℂ) (s : WittCoordinateLift g) (i j : Fin g) :
    HasDerivAt (fun e : ℂ => period_coordinate_transform τ₀ W (e • s) i j)
      ((derivation_to_triples τ₀ * ((2 : ℂ) • cont_diff_at_complex_linear_apply W (hermitian_pairing_eq_twice_norm_sq τ₀ s) + cont_diff_at_complex_linear_apply W (exists_bounded_conjugate_cocharacter τ₀) * hermitian_pairing_eq_twice_norm_sq τ₀ s - hermitian_pairing_eq_twice_norm_sq τ₀ s * cont_diff_at_complex_linear_apply W (exists_bounded_conjugate_cocharacter τ₀)) *
        stacked_period_matrix τ₀) i j) 0 := by
  simp_rw [complex_linear_apply_expansion]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  set b := (derivation_to_triples τ₀ * ((2 : ℂ) • cont_diff_at_complex_linear_apply W (hermitian_pairing_eq_twice_norm_sq τ₀ s) + cont_diff_at_complex_linear_apply W (exists_bounded_conjugate_cocharacter τ₀) * hermitian_pairing_eq_twice_norm_sq τ₀ s - hermitian_pairing_eq_twice_norm_sq τ₀ s * cont_diff_at_complex_linear_apply W (exists_bounded_conjugate_cocharacter τ₀)) *
    stacked_period_matrix τ₀) i j
  have h := (((hasDerivAt_const (0 : ℂ) ((derivation_to_triples τ₀ * cont_diff_at_complex_linear_apply W (exists_bounded_conjugate_cocharacter τ₀) * stacked_period_matrix τ₀) i j)).add
    ((hasDerivAt_id (0 : ℂ)).mul_const b)).add ((hasDerivAt_pow 2 (0 : ℂ)).mul_const
      ((derivation_to_triples τ₀ * ((2 : ℂ) • cont_diff_at_complex_linear_apply W (hermitian_pairing_eq_twice_norm_sq τ₀ s) * hermitian_pairing_eq_twice_norm_sq τ₀ s - hermitian_pairing_eq_twice_norm_sq τ₀ s * ((2 : ℂ) • cont_diff_at_complex_linear_apply W (hermitian_pairing_eq_twice_norm_sq τ₀ s)) -
        hermitian_pairing_eq_twice_norm_sq τ₀ s * cont_diff_at_complex_linear_apply W (exists_bounded_conjugate_cocharacter τ₀) * hermitian_pairing_eq_twice_norm_sq τ₀ s) * stacked_period_matrix τ₀) i j))).add
    ((hasDerivAt_pow 3 (0 : ℂ)).mul_const
      ((derivation_to_triples τ₀ * (-(hermitian_pairing_eq_twice_norm_sq τ₀ s * ((2 : ℂ) • cont_diff_at_complex_linear_apply W (hermitian_pairing_eq_twice_norm_sq τ₀ s)) * hermitian_pairing_eq_twice_norm_sq τ₀ s)) * stacked_period_matrix τ₀) i j))
  convert h using 1
  · funext e
    simp
  · simp

private lemma eval_affine_matrix_pencil {m : ℕ} (A₀ : WittCoordinateLift g) (b : Fin m → WittCoordinateLift g) (c : Fin m → ℂ) :
    (A₀.map (MvPolynomial.C : ℂ → MvPolynomial (Fin m) ℂ) +
        ∑ k, (MvPolynomial.X k : MvPolynomial (Fin m) ℂ) • (b k).map MvPolynomial.C).map (eval c) =
      A₀ + quadratic_differences b c := by
  ext i j
  simp [quadratic_differences, Matrix.sum_apply, map_sum]

private lemma specialized_polynomial_ne_zero_of_det {m : ℕ} (A₀ B : WittCoordinateLift g) (b : Fin m → WittCoordinateLift g) (p : Fin g × Fin g) :
    ∃ P : Polynomial (MvPolynomial (Fin m) ℂ), ∀ c : Fin m → ℂ, (A₀ + quadratic_differences b c).det ≠ 0 →
      P.map (eval c) ≠ 0 ∧ (P.map (eval c)).eval ((B + (A₀ + quadratic_differences b c)⁻¹) p.1 p.2) = 0 := by
  set AP : Matrix (Fin g) (Fin g) (MvPolynomial (Fin m) ℂ) :=
    A₀.map MvPolynomial.C + ∑ k, (MvPolynomial.X k : MvPolynomial (Fin m) ℂ) • (b k).map MvPolynomial.C
  refine ⟨Polynomial.C AP.det * Polynomial.X -
    Polynomial.C (AP.det * MvPolynomial.C (B p.1 p.2) + AP.adjugate p.1 p.2), fun c hc => ?_⟩
  have is_unit_of_matrix_base_change : AP.map (eval c) = A₀ + quadratic_differences b c := eval_affine_matrix_pencil A₀ b c
  have dif_105 : eval c AP.det = (A₀ + quadratic_differences b c).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, is_unit_of_matrix_base_change]
  have hadj : eval c (AP.adjugate p.1 p.2) = (A₀ + quadratic_differences b c).adjugate p.1 p.2 := by
    rw [← is_unit_of_matrix_base_change, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
    rfl
  constructor
  · intro h0
    have h1 := congrArg (fun q => Polynomial.coeff q 1) h0
    simp [Polynomial.coeff_C, dif_105] at h1
    exact hc h1
  · rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_C]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [map_add, map_mul, dif_105, hadj, MvPolynomial.eval_C]
    simp only [Matrix.add_apply, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    field_simp
    ring
end SiegelGeometry

open Matrix Complex MvPolynomial SiegelGeometry in
theorem SiegelGeometry.DifferentialMatrices.adjoint_eigenvalue_of_geometry : SiegelGeometry.mv_polynomial_continuity_condition → SiegelGeometry.PadicLieComparison → SiegelGeometry.continuous_polynomial_bound → SiegelGeometry.complex_family_growth_of_derivative_test → SiegelGeometry.extension_elimination_condition → SiegelGeometry.adjoint_matrix_mul_vec_1 → SiegelGeometry.adjoint_mem_and_neg_eigenvalue := by
  intro matrix_polynomial_data_1 padic_lie_comparison_2 matrix_submodule_data_1 h_loc_21980 h_loc_16522 h_loc_1756 g 𝔥 𝔩 N v τ w hτ hw hrk hw0 wed_100 hadm h_loc_12790 h_exists_154
  classical
  set τ₀ := τ 0 with h_loc_6163
  have h₀ : τ₀ ∈ exi_130 g := hadm.1
  obtain ⟨co_mul_vec_eq_map_of_real_mul_vec, h_arg_539, h_arg_6675, -⟩ := matrix_polynomial_data_1 g τ₀ h₀
  obtain ⟨h_loc_24055, h_le_267, h_loc_10773⟩ := h_loc_1756 g τ₀ h₀
  have hsym : ∀ s ∈ slice 𝔩 τ₀, s.IsSymm := fun s hs => (((padic_lie_comparison_2 g τ₀ h₀).2.2.2 𝔩 h_loc_12790).1 s).1 hs |>.1
  set m := Module.finrank ℂ (slice 𝔩 τ₀)
  let b := Module.finBasis ℂ (slice 𝔩 τ₀)
  let bv : Fin m → WittCoordinateLift g := fun k => (b k : WittCoordinateLift g)
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend b.equivFun.toLinearMap
  let c : ℂ → Fin m → ℂ := fun t => φ (co τ₀ (τ t))
  have hsg : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ exi_130 g := fun t ht => (h_exists_154 t ht).1.1
  have hmem : ∀ t ∈ Metric.ball (0 : ℂ) 1, co τ₀ (τ t) ∈ slice 𝔩 τ₀ :=
    fun t ht => (matrix_submodule_data_1 g 𝔩 τ₀ h_loc_12790 (τ t) (hsg t ht)).1 (h_exists_154 t ht).1
  have h_mem_1205 : ∀ x ∈ slice 𝔩 τ₀, quadratic_differences bv (φ x) = x := by
    intro x hx
    have h1 : φ x = b.equivFun ⟨x, hx⟩ := LinearMap.congr_fun hφ ⟨x, hx⟩
    rw [h1]
    have h2 := congrArg Subtype.val (b.sum_equivFun ⟨x, hx⟩)
    rw [Submodule.coe_sum] at h2
    simp only [Submodule.coe_smul] at h2
    exact h2
  have hct : ∀ t ∈ Metric.ball (0 : ℂ) 1, quadratic_differences bv (c t) = co τ₀ (τ t) :=
    fun t ht => h_mem_1205 _ (hmem t ht)
  have hc0 : c 0 = 0 := by simp [c, ← h_loc_6163, h_arg_6675]
  have hc : DifferentiablePointGerm c := by
    intro k
    have hrep : ∀ t, c t k = ∑ i, ∑ j, co τ₀ (τ t) i j * φ (Matrix.single i j 1) k := by
      intro t
      conv_lhs => rw [show c t = φ (co τ₀ (τ t)) from rfl, Matrix.matrix_eq_sum_single (co τ₀ (τ t))]
      simp only [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show Matrix.single i j (co τ₀ (τ t) i j) = co τ₀ (τ t) i j • Matrix.single i j (1 : ℂ) by
        rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [hrep]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ => ?_
    refine DifferentiableOn.mul ?_ (differentiableOn_const _)
    simp only [co, Matrix.sub_apply]
    refine DifferentiableOn.sub ?_ (differentiableOn_const _)
    refine differentiable_on_inverse_entry (A := fun t => τ t - disjoint_average_norm_dist_bounds τ₀) (fun a b' => ?_)
      (fun t ht => det_period_difference_ne_zero matrix_polynomial_data_1 h₀ (hsg t ht)) i j
    simp only [Matrix.sub_apply]
    exact (hτ (a, b')).sub (differentiableOn_const _)
  obtain ⟨E, hE⟩ := homogeneous_derivation_polynomial_evaluation τ₀ bv
  have h_mem_1411 : ∀ p, ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (Sum.elim (exists_uniform_residue_bound w t) (c t)) (E p) = 0 := by
    intro p t ht
    have hd := co_mul_vec_eq_map_of_real_mul_vec (τ t) (hsg t ht)
    have hk : weighted_witt_matrix_condition (w t) (translate_witt_lift τ₀ (co τ₀ (τ t))) := by rw [hd.2]; exact (h_exists_154 t ht).2
    have h0 := h_le_267 _ hd.1 (w t) hk
    rw [show exists_uniform_residue_bound w t = fun q => w t q.1 q.2 from rfl, hE, hct t ht]
    simp only [period_coordinate_transform, h0, Matrix.zero_apply]
  let L : (Fin m → ℂ) →ₗ[ℂ] WittCoordinateLift g := (slice 𝔩 τ₀).subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hL : ∀ y, L y = quadratic_differences bv y := by
    intro y
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equivFun_symm_apply,
      Submodule.coe_sum, Submodule.coe_smul, Submodule.subtype_apply]
    rfl
  let U : Submodule ℂ (Fin m → ℂ) := (slice 𝔥 τ₀).comap L
  have has_deriv_at_radial_eval : ∀ y, (∀ p, deriv (fun e : ℂ => eval (Sum.elim (exists_uniform_residue_bound w 0) (c 0 + e • y)) (E p)) 0 = 0) →
      y ∈ U := by
    intro y hy
    set s := quadratic_differences bv y with hs
    have exists_bounded_automorphy_factor_1 : s ∈ slice 𝔩 τ₀ := by rw [hs, ← hL]; exact (b.equivFun.symm y).2
    set W : HomogeneousDerivationPolynomial g ℂ := v.map (Int.cast : ℤ → ℂ)
    have h_loc_24996 : ∀ p : Fin g × Fin g, (fun e : ℂ => eval (Sum.elim (exists_uniform_residue_bound w 0) (c 0 + e • y)) (E p)) =
        fun e => period_coordinate_transform τ₀ W (e • s) p.1 p.2 := by
      intro p; funext e
      rw [show exists_uniform_residue_bound w 0 = fun q => w 0 q.1 q.2 from rfl, hE, hc0, zero_add, hw0]
      congr 2
      simp [quadratic_differences, hs, Finset.smul_sum, smul_smul]
    have hD : derivation_to_triples τ₀ * ((2 : ℂ) • cont_diff_at_complex_linear_apply W (hermitian_pairing_eq_twice_norm_sq τ₀ s) + cont_diff_at_complex_linear_apply W (exists_bounded_conjugate_cocharacter τ₀) * hermitian_pairing_eq_twice_norm_sq τ₀ s - hermitian_pairing_eq_twice_norm_sq τ₀ s * cont_diff_at_complex_linear_apply W (exists_bounded_conjugate_cocharacter τ₀)) *
        stacked_period_matrix τ₀ = 0 := by
      ext i j
      have := hy (i, j)
      rw [h_loc_24996, (hermitian_pairing_difference τ₀ W s i j).deriv] at this
      simpa using this
    have happ := (h_loc_10773 𝔥 N v hadm wed_100).1
    have hinner : (2 : ℂ) • cont_diff_at_complex_linear_apply W (hermitian_pairing_eq_twice_norm_sq τ₀ s) + cont_diff_at_complex_linear_apply W (exists_bounded_conjugate_cocharacter τ₀) * hermitian_pairing_eq_twice_norm_sq τ₀ s - hermitian_pairing_eq_twice_norm_sq τ₀ s * cont_diff_at_complex_linear_apply W (exists_bounded_conjugate_cocharacter τ₀) =
        (2 : ℂ) • (cont_diff_at_complex_linear_apply W (hermitian_pairing_eq_twice_norm_sq τ₀ s) - (N : ℂ) • hermitian_pairing_eq_twice_norm_sq τ₀ s) := by
      rw [happ, Matrix.smul_mul, Matrix.mul_smul, (h_loc_24055 s).1, (h_loc_24055 s).2, smul_sub]
      module
    rw [hinner, Matrix.mul_smul, Matrix.smul_mul] at hD
    have hD' : derivation_to_triples τ₀ * (cont_diff_at_complex_linear_apply W (hermitian_pairing_eq_twice_norm_sq τ₀ s) - (N : ℂ) • hermitian_pairing_eq_twice_norm_sq τ₀ s) * stacked_period_matrix τ₀ = 0 :=
      (smul_eq_zero.mp hD).resolve_left two_ne_zero
    show L y ∈ slice 𝔥 τ₀
    rw [hL]
    exact (h_loc_10773 𝔥 N v hadm wed_100).2 s (hsym s exists_bounded_automorphy_factor_1) hD'
  have hU : Module.finrank ℂ U = Module.finrank ℂ ↥(slice 𝔩 τ₀ ⊓ slice 𝔥 τ₀) := by
    have h1 : U = ((slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype).comap b.equivFun.symm.toLinearMap := by
      simp only [U, L, Submodule.comap_comp]
    have h2 : (slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype =
        (slice 𝔩 τ₀ ⊓ slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype := by
      ext x; simp
    rw [h1, Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm, LinearEquiv.finrank_map_eq, h2]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  have h_loc_11388 : complex_family_growth (1 + Module.finrank ℂ U) c := h_loc_21980 _ (Fin g × Fin g) m 1 (exists_uniform_residue_bound w) c E U hw hc hrk h_mem_1411 has_deriv_at_radial_eval
  rw [← hU]
  refine (h_loc_16522 (Fin m) (Fin g × Fin g) (1 + Module.finrank ℂ U) c (exists_uniform_residue_bound τ) hc hτ h_loc_11388).2 fun p => ?_
  obtain ⟨P, hP⟩ := specialized_polynomial_ne_zero_of_det ((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹) (disjoint_average_norm_dist_bounds τ₀) bv p
  have hlo_168 : ∀ t ∈ Metric.ball (0 : ℂ) 1, ((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + quadratic_differences bv (c t)).det ≠ 0 ∧
      exists_uniform_residue_bound τ t p = (disjoint_average_norm_dist_bounds τ₀ + ((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + quadratic_differences bv (c t))⁻¹) p.1 p.2 := by
    intro t ht
    have hd := co_mul_vec_eq_map_of_real_mul_vec (τ t) (hsg t ht)
    rw [hct t ht]
    refine ⟨(h_arg_539 _ hd.1).2.2, ?_⟩
    conv_lhs => rw [show exists_uniform_residue_bound τ t p = τ t p.1 p.2 from rfl, ← hd.2]
    rfl
  refine ⟨P, ⟨0, Metric.mem_ball_self one_pos, (hP _ (hlo_168 0 (Metric.mem_ball_self one_pos)).1).1⟩,
    fun t ht => ?_⟩
  rw [(hlo_168 t ht).2]
  exact (hP _ (hlo_168 t ht).1).2
