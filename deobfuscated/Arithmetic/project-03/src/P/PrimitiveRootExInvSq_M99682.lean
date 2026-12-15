import P.ExistsValuationBalancingExponent_M67885
import P.ExistsThetaReindexing_M22836
import P.SemilinearDegreeTransfer_M48110
import P.ExistsUniformThetaExtension_M12506

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix w_arith.AbelianHeights_1 MvPolynomial

variable {g M n k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {K : Type} [Field K] {i s : K →+* ℂ} [NumberField K]

omit [NumberField K] in
private theorem exists_preimage_root_of_unity {N : ℕ} (N₀ : N ≠ 0) {ξ : K} (hξ : IsPrimitiveRoot ξ N) (s : K →+* ℂ) {u : ℂ}
    (hu : u ^ N = 1) : ∃ x, s x = u := by
  have : NeZero N := ⟨N₀⟩
  obtain ⟨j, -, hj⟩ := (hξ.map_of_injective s.injective).eq_pow_of_pow_eq_one hu
  exact ⟨ξ ^ j, by rw [map_pow, hj]⟩

private theorem primitive_root_ex_inv_sq (M₀ : M ≠ 0) : IsPrimitiveRoot (ex (1 / M ^ 2)) (2 * M ^ 2) := by
  convert Complex.isPrimitiveRoot_exp (2 * M ^ 2) (by positivity) using 1
  rw [ex]
  push_cast
  congr 1
  ring

omit [NumberField K] in
private theorem is_etale_polynomial_presentation.polynomial_presentation_scaled_permutation {ι : Type} {y : ι → K} {v : ι → ℂ} (h : is_etale_polynomial_presentation s y v) (σ : ι → ι)
    (e : ι → K) : is_etale_polynomial_presentation s (fun c => e c * y (σ c)) fun c => s (e c) * v (σ c) := by
  obtain ⟨κ, infinite_place_bounds_1, rfl⟩ := h
  exact ⟨κ, infinite_place_bounds_1, funext fun c => by simp [mul_left_comm]⟩

private theorem theta_presentation_comparison (M₀ : M ≠ 0) (h₄ : 4 ∣ M) (hM : differential_dimension_bound g ∣ M) (hn : n.Coprime M)
    (root : ∀ u : ℂ, u ^ (2 * M ^ 2) = 1 → ∃ x, s x = u) (h : Adj_101 Ω) (h' : Adj_101 Ω') {y : Der_100 g M → K}
    (hy : is_etale_polynomial_presentation s y (twisted_theta_family M n Ω 0)) (hy' : is_etale_polynomial_presentation s y (twisted_theta_family M n Ω' 0))
    {G : MvPolynomial (Der_100 g M) ℂ} (hG : G.IsHomogeneous k) :
    (∀ z, eval (twisted_theta_family M n Ω z) G = 0) ↔ ∀ z, eval (twisted_theta_family M n Ω' z) G = 0 := by
  obtain ⟨σ, ε, hε, -, -, exists_ring_maps_with_nilpotent_images⟩ := theta_series_specialization (g := g) M₀ h₄ hn
  have ε₀ (c) : ε c ≠ 0 := ne_zero_pow M₀ (hε c ▸ one_ne_zero)
  choose e he using fun c => root (ε (σ.symm c))⁻¹ (by
    rw [inv_pow, show 2 * M ^ 2 = M * (2 * M) by ring, pow_mul, hε, one_pow, inv_one])
  have rep {W} (hW : Adj_101 W) (r : is_etale_polynomial_presentation s y (twisted_theta_family M n W 0)) :
      is_etale_polynomial_presentation s (fun c => e c * y (σ.symm c)) (theta_value_at_level M W) := by
    convert r.polynomial_presentation_scaled_permutation σ.symm e using 1
    funext c
    rw [he, exists_ring_maps_with_nilpotent_images _ _ _ hW, inv_mul_cancel_left₀ (ε₀ _), σ.apply_symm_apply, theta_value_at_level]
  have ev {W} (hW : Adj_101 W) (z) : eval (twisted_theta_family M n W z) G =
      eval (the_102 M W z) (aeval (fun c => C (ε c) * X (σ c)) G) := by
    rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    simp only [RingHom.coe_coe, ← AlgHom.comp_apply, comp_aeval, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply, ← exists_ring_maps_with_nilpotent_images _ _ _ hW]
  simp only [ev h, ev h']
  exact the_100 s M₀ h₄ hM (root _ (primitive_root_ex_inv_sq M₀).pow_eq_one) h h' (rep h hy) (rep h' hy')
    (hG.aeval _ fun c => isHomogeneous_C_mul_X _ _)

omit [NumberField K] in
private theorem is_etale_polynomial_presentation.etale_presentation_transfer {ι : Type} {x y : ι → K} {v w : ι → ℂ} (hx : is_etale_polynomial_presentation i x v)
    (hy : is_etale_polynomial_presentation i y v) (v₀ : v ≠ 0) (hw : is_etale_polynomial_presentation s x w) : is_etale_polynomial_presentation s y w := by
  obtain ⟨κ, infinite_place_bounds_1, e⟩ := hx
  obtain ⟨μ, -, e'⟩ := hy
  obtain ⟨ν, finset_spec, rfl⟩ := hw
  obtain ⟨c, hc⟩ := Function.ne_iff.1 v₀
  have x₀ : x c ≠ 0 := fun k => hc (by simp [e, k])
  have y₀ : y c ≠ 0 := fun k => hc (by simp [e', k])
  have k (d) : x d = x c / y c * y d := by
    have e₁ : κ * i (x c) = μ * i (y c) := congrFun (e.symm.trans e') c
    have e₂ : κ * i (x d) = μ * i (y d) := congrFun (e.symm.trans e') d
    rw [div_mul_eq_mul_div, eq_div_iff y₀]
    refine i.injective (mul_left_cancel₀ infinite_place_bounds_1 ?_)
    rw [map_mul, map_mul]
    linear_combination i (y c) * e₂ - i (y d) * e₁
  refine ⟨ν * s (x c / y c), mul_ne_zero finset_spec ((map_ne_zero s).2 (div_ne_zero x₀ y₀)), funext fun d => ?_⟩
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
  rw [k d, map_mul, mul_assoc]

theorem twisted_theta_presentation_transfer (M₀ : M ≠ 0) (hM : polynomial_dimension_bound g ∣ M) {ζ : K} (hi : i ζ = ex (2 / M ^ 2))
    (hs : s ζ = ex (2 / M ^ 2) ^ n) (h : Adj_101 Ω) (h' : Adj_101 Ω') {y : Der_100 g M → K}
    (hy : is_etale_polynomial_presentation i y (theta_value_at_level M Ω)) (hy' : is_etale_polynomial_presentation s y (twisted_theta_family M n Ω' 0))
    {G : MvPolynomial (Der_100 g M) K} (hG : G.IsHomogeneous k) :
    (∀ z, eval₂ i (the_102 M Ω z) G = 0) ↔ ∀ z, eval₂ s (twisted_theta_family M n Ω' z) G = 0 := by
  obtain rfl | k₀ := eq_or_ne k 0
  · rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hG.totalDegree_le)]
    simp
  have hS : matrix_dimension_bound_1 g ∣ M := (dvd_mul_right _ _).trans hM
  have h₄ : 4 ∣ M := ((pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)).mul_right _).trans hS
  have hL := Nat.le_of_dvd (Nat.pos_of_ne_zero M₀) hS
  have N₀ : M * k ≠ 0 := mul_ne_zero M₀ k₀
  obtain ⟨_, hm⟩ := exists_uniform_theta_extension hL h₄ k₀
  obtain ⟨L, _, _, _, ⟨_, j, w, _, ⟨ξ, hξ⟩, hw⟩, r₁, r₂, _⟩ := hm Ω h K i y (hy.imp fun _ k => k.2)
  dsimp only at r₁ r₂
  subst r₂
  rw [r₁] at hw
  obtain ⟨t, rfl⟩ : ∃ t : L →+* ℂ, t.comp (algebraMap K L) = s := by
    let _ := s.toAlgebra
    have : Algebra.IsAlgebraic K L := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : L →ₐ[K] ℂ).comp_algebraMap⟩
  have p : IsPrimitiveRoot ξ (2 * (M * k) ^ 2) :=
    .of_map_of_injective (hξ ▸ primitive_root_ex_inv_sq N₀) j.injective
  have root (r : L →+* ℂ) (u : ℂ) (hu : u ^ (2 * (M * k) ^ 2) = 1) := exists_preimage_root_of_unity (by positivity) p r hu
  obtain ⟨η, m, hm, hj, ht⟩ := exists_valuation_balancing_exponent N₀ j t ⟨_, p.pow (by positivity) rfl⟩
  have e : ex (2 / (M * k : ℕ) ^ 2) ^ k ^ 2 = ex (2 / M ^ 2) := by
    have : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [ex, ex, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    field_simp
  have e₁ : η ^ k ^ 2 = algebraMap K L ζ := j.injective (by rw [map_pow, hj, e]; exact hi.symm)
  have e₂ : n ≡ m [MOD M ^ 2] := by
    rw [(is_primitive_root_ex_two_div_square M₀).eq_orderOf,
      ← ((is_primitive_root_ex_two_div_square M₀).isOfFinOrder (by positivity)).pow_eq_pow_iff_modEq, ← hs, RingHom.comp_apply,
      ← e₁, map_pow, ht, pow_right_comm, e]
  rw [twisted_theta_congr M₀ e₂] at hy' ⊢
  choose φ hφ using fun b : Der_100 g (M * k) => root j _ (relation_factor_pow_eq_one b)
  have wed_100 := hw.polynomial_presentation_scaled_permutation id φ
  simp only [hφ, id, theta_coefficient, ← theta_value_factorization h.1] at wed_100
  obtain ⟨W, hW, h_loc_10029⟩ := exists_twisted_theta_presentation (hL.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero k₀)))
    (h₄.mul_right k) hj ht h wed_100
  obtain ⟨x, hx⟩ := adjoint_orbit_of_coprime M₀ h₄ k₀ η fun c => φ c * w c
  obtain ⟨x₁, x₂⟩ := hx j 1 _ (Nat.coprime_one_left _) (by rw [pow_one, hj]) h (by rw [twisted_theta_one h]; exact wed_100)
  obtain ⟨x₃, x₄⟩ := hx t m W hm ht hW h_loc_10029
  simp only [twisted_theta_one h] at x₁ x₂
  have v₀ : the_102 M Ω 0 ≠ 0 := fun k => by
    obtain ⟨d, d₀, hd⟩ := normalized_point_identity (M := M) h 0
    refine normalized_point_ne_zero h (even_iff_two_dvd.2 (dvd_trans ⟨2, rfl⟩ h₄)) M₀ 0 (funext fun b => ?_)
    have := hd b
    rw [show eve_101 Ω (0 : V (Fin g)) = 0 by simpa using scale_estimate_real_smul 0 0, k] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (mul_ne_zero d₀ (ex_ne_zero_2 _))
  have ev (r : L →+* ℂ) (a) : eval (r ∘ x a) (map (r.comp (algebraMap K L)) G) = 0 ↔
      eval₂ (algebraMap K L) (x a) G = 0 := by
    rw [← eval₂_eq_eval_map, ← eval₂_comp_left, map_eq_zero]
  simp only [eval₂_eq_eval_map]
  rw [x₂ _ (hG.map _), ← theta_presentation_comparison (y := algebraMap K L ∘ y) M₀ h₄ ((dvd_mul_left _ _).trans hM)
    (hm.coprime_mul_right_right) (fun u hu => root t u (by
      rw [show 2 * (M * k) ^ 2 = 2 * M ^ 2 * k ^ 2 by ring, pow_mul, hu, one_pow])) hW h'
    (x₁.etale_presentation_transfer (y := algebraMap K L ∘ y) hy v₀ x₃) hy' (hG.map _), x₄ _ (hG.map _)]
  simp only [ev]

end NumberFieldEmbeddings_1
