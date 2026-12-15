import P.InvariantPairApproximation_M88224

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  {Y : EquivariantAnalyticCover g q m C Γ} {Y' : EquivariantAnalyticCover g q m' C' Γ}

noncomputable def SeparatingFormFamily.trivial_invariant_family {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) (q₀ : q ≠ 0) (j : V (Fin g) →+ C)
    (exists_theta_mem_mul_with_smul_identity : Function.Surjective j) (integral : ∀ a, j a = 0 → ∃ l, a = exists_kernel_vector_or_bounded_multiplier l) (exponent : ∀ l, j (q • exists_kernel_vector_or_bounded_multiplier l) = 0) :
    SeparatingFormFamily g q C ⊥ where
  Ω := Ω
  map := j
  action := 1
  exi_130 := h
  ne_zero := q₀
  surjective := exists_theta_mem_mul_with_smul_identity
  integral := integral
  exponent := exponent
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨EvenAutomorphicFunctionConditions Ω, h.integral_of_derivation_valuation_bounds, fun l hl => ?_, fun n _ => ⟨.id, 1, fun a _ => ⟨?_, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    · obtain ⟨l, rfl⟩ := integral l hl
      rw [show 16 • exists_kernel_vector_or_bounded_multiplier l = exists_kernel_vector_or_bounded_multiplier (16 • l) from (map_nsmul (period_lattice_hom g) 16 l).symm]
      refine (h.lattice_action_eq_sign_smul _).trans ?_
      rw [Even.neg_one_zpow, one_smul]
      rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
      exact Even.mul_right (by decide) _
    · rfl

theorem proportional_iff_cross_mul {R ι : Type} [Field R] {x y : ι → R} (h : y ≠ 0) :
    (∃ c, ∀ i, x i = c * y i) ↔ ∀ i j, x i * y j = x j * y i := by
  refine ⟨fun ⟨c, hc⟩ i j => by rw [hc, hc, mul_right_comm], fun k => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact ⟨x j / y j, fun i => by rw [div_mul_eq_mul_div, ← k, mul_div_cancel_right₀ _ hj]⟩

theorem eval_binary_form_smul {ι : Type} {Q : MvPolynomial ι ℂ} (h : Q.IsHomogeneous d) (c : ℂ) (x : ι → ℂ) :
    eval (fun i => c * x i) Q = c ^ d * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have e : ∑ v ∈ s.support, s v = d := by simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 hs)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem exists_homogeneous_polynomial_sum (w : (Fin d → Fin m) → ℂ) : ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous d ∧
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) :=
  ⟨∑ μ, MvPolynomial.C (w μ) * ∏ t, X (μ t), IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _, fun x => by simp⟩

theorem closed_coefficients_in_tower {Q : MvPolynomial (Fin m) ℂ} (h : Q.IsHomogeneous d) : ∃ w : (Fin d → Fin m) → ℂ,
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) := by
  obtain ⟨w, rfl⟩ := plane_point_data.exists_fourier_family _ Q h
  exact ⟨w, fun x => by simp⟩

theorem extension_degree_bound_ne_zero (k₀ : k ≠ 0) : extension_degree_bound g k ≠ 0 := by
  unfold extension_degree_bound polynomial_level_bound
  positivity

namespace EquivariantAnalyticCover

theorem derivation_test_ne_zero (a : V (Fin g)) : Y.exists_derivation_test_family a ≠ 0 := by
  obtain ⟨f, Λ, h⟩ := Y.invariant_spanning_family_criterion.exists_integral_projective_family
  obtain ⟨c, -, hc⟩ := h.value a
  exact right_ne_zero_of_smul (hc.symm.trans_ne (h.embeds.ne_zero _))

theorem cover_eq_iff_proportional {a b : V (Fin g)} :
    Y.cover.map a = Y.cover.map b ↔ ∃ c : ℂ, ∀ i, Y.exists_derivation_test_family a i = c * Y.exists_derivation_test_family b i := by
  obtain ⟨f, Λ, h⟩ := Y.invariant_spanning_family_criterion.exists_integral_projective_family
  obtain ⟨P, hP⟩ := Y.cover.exi_130.exists_continuous_linear_equiv_uniformization
  obtain ⟨s, s₀, hs⟩ := h.value a
  obtain ⟨t, t₀, ht⟩ := h.value b
  rw [← sub_eq_zero, ← map_sub, ← h.mem_iff, ← hP, map_sub, hP, ← h.embeds.fibre, hs, ht]
  refine ⟨fun ⟨c, hc⟩ => ⟨s⁻¹ * (c * t), fun i => ?_⟩, fun ⟨c, hc⟩ => ⟨s * c * t⁻¹, funext fun i => ?_⟩⟩
  · rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ s₀]
    exact congrFun hc i
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, inv_mul_cancel_left₀ t₀, mul_assoc]
    exact congrArg _ (hc i)

theorem exists_scalar_galois_coordinates {σ : Γ} {a b : V (Fin g)} : Y.action σ (Y.cover.map a) = Y.cover.map b ↔
    ∃ c : ℂ, ∀ i, σ.1 (Y.exists_derivation_test_family a i) = c * Y.exists_derivation_test_family b i := by
  refine ⟨Y.conjugate σ a b, fun ⟨c, hc⟩ => ?_⟩
  obtain ⟨a', ha⟩ := Y.cover.surjective (Y.action σ (Y.cover.map a))
  obtain ⟨t, ht⟩ := Y.conjugate σ a a' ha.symm
  have t₀ : t ≠ 0 := fun z => derivation_test_ne_zero a (funext fun i =>
    (map_eq_zero σ.1).1 ((ht i).trans (by rw [z, zero_mul])))
  exact ha.symm.trans (cover_eq_iff_proportional.2 ⟨t⁻¹ * c, fun i => by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ t₀]
    exact (ht i).symm.trans (hc i)⟩)

noncomputable def period_coordinate_vector_1 (l : coordinate_index_type_1 g k) : V (Fin g) := (16 : ℝ)⁻¹ • torsion_card_le_degree_pow (extension_degree_bound g k) (AdjointGeneratingTriple.up l)

theorem theta_table_compatible.exists_derivation_test_family {e : Eff_100.Alg_100 →+* ℂ} {c : The_100 g k m} (h : Y.theta_table_compatible e c) (l i) :
    Y.exists_derivation_test_family (period_coordinate_vector_1 l) i = e (c.value i l) :=
  (congrArg (Y.ψ i) (nsmul_inv_cast_smul (n := 16) (by decide) _)).trans (h i l)

theorem scaled_lattice_embedding_bound (k₀ : k ≠ 0) (hq : q ∣ k) {l : coordinate_index_type_1 g k} {x t}
    (h : AdjointGeneratingTriple.up l = x + (16 * k * extension_degree_bound g k) • t) :
    Y.cover.map (period_coordinate_vector_1 l) = Y.cover.map (((16 * extension_degree_bound g k : ℕ) : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier x) := by
  obtain ⟨r, rfl⟩ := hq
  have M₀ : (extension_degree_bound g (q * r) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (extension_degree_bound_ne_zero k₀)
  have e : period_coordinate_vector_1 l = ((16 * extension_degree_bound g (q * r) : ℕ) : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier x + r • q • exists_kernel_vector_or_bounded_multiplier t := by
    rw [period_coordinate_vector_1, torsion_card_le_degree_pow, h, AdjointGeneratingTriple.weierstrass_p_add, show exists_kernel_vector_or_bounded_multiplier (_ • t) = _ • exists_kernel_vector_or_bounded_multiplier t from map_nsmul (period_lattice_hom g) _ _]
    push_cast
    match_scalars <;> field_simp
  rw [e, map_add, map_nsmul, Y.cover.exponent, smul_zero, add_zero]

theorem exists_period_coordinate_lift (k₀ : k ≠ 0) (hq : q ∣ k) {P : C} (h : (16 * extension_degree_bound g k) • P = 0) :
    ∃ l : coordinate_index_type_1 g k, Y.cover.map (period_coordinate_vector_1 l) = P := by
  have M₀ := extension_degree_bound_ne_zero (g := g) k₀
  have := NeZero.mk (show 16 * k * extension_degree_bound g k ≠ 0 by positivity)
  obtain ⟨a, rfl⟩ := Y.cover.surjective P
  obtain ⟨x, hx⟩ := Y.cover.integral _ ((map_nsmul _ _ a).trans h)
  obtain ⟨l, hl⟩ := AdjointGeneratingTriple.dist_le_of_rare_residue_error (m := 16 * k * extension_degree_bound g k) x
  obtain ⟨t, ht⟩ := hl 0
  rw [show AdjointGeneratingTriple.up (0 : coordinate_index_type_1 g k) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at ht
  refine ⟨l, (scaled_lattice_embedding_bound k₀ hq (x := x) (t := -t) (by rw [ht, smul_neg, add_neg_cancel_right])).trans ?_⟩
  rw [← hx, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by positivity))]

end EquivariantAnalyticCover

end NumberFieldEmbeddings_1
