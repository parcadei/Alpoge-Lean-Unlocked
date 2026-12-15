import P.DiscreteOfIntegerCoordinates_M94749
import P.EllipticRelationDescent_M58607
import P.ExistsAffineGermFraction_M97626

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin g)} {T : period_coordinate_space (Fin c) →ₗ[ℝ] period_coordinate_space
    (Fin g)} {Λ : AddSubgroup (period_coordinate_space (Fin g))}

private theorem differentiable_theta_term (h : is_period_matrix Ω) (N : ℕ) :
    Differentiable ℂ (theta_term N Ω) :=
  differentiableOn_univ.1 (differentiable_on_theta_family (E := Fin g →
    ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) N).differentiableOn

private theorem complex_phase_mul_pow (t x y : ℂ) (m : ℕ) :
    complex_phase t * x * (complex_phase t * y) ^ m = complex_phase ((m + 1) * t) * (x * y ^ m) := by
  rw [mul_pow, add_mul, complex_phase_add, one_mul, complex_phase, complex_phase, ← Complex.exp_nat_mul,
    mul_left_comm (m : ℂ)]
  ring

private theorem theta_mul_pow_eq_sum (h : is_period_matrix Ω) (hN : Even N) (N₀ : N ≠ 0) :
    ∃ m : ℕ, ∀ b b', ∃ u : paired_residue_indices (Fin g) N → ℂ,
    ∀ z, theta_term 2 Ω z b * theta_term 2 Ω z b' ^ m = ∑ i,
      u i * theta_term N Ω z i := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((m : ℂ) + 1) * 2 ^ 2 = N ^ 2 := by
    obtain ⟨k, rfl⟩ := hN
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero 2 (show k ≠ 0 by omega))
    refine ⟨m, ?_⟩
    rw [← Nat.cast_succ, ← hm]
    push_cast
    ring
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have N₂ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have e (a b b') : theta_period_value 2 Ω a b * theta_period_value 2 Ω a b' ^ m =
      complex_phase (N ^ 2 * (complexify_vector_1 a.1 ⬝ᵥ period_vector Ω a)) * (theta_term 2 Ω
        (period_vector Ω a) b * theta_term 2 Ω (period_vector Ω a) b' ^ m) := by
    simp only [h.theta_eq_phase_smul, Pi.smul_apply, smul_eq_mul,
      complex_phase_mul_pow]
    rw [← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm]
  refine ⟨m, fun b b' => ?_⟩
  have d (b) : Differentiable ℂ fun z => theta_term 2 Ω ((N : ℂ)⁻¹ • z) b :=
    differentiable_pi.1 ((differentiable_theta_term h 2).comp (by fun_prop)) b
  obtain ⟨u, hu⟩ :=
    h.exists_theta_expansion (F := fun x =>
    theta_period_value 2 Ω ((N : ℝ)⁻¹ • x) b * theta_period_value 2 Ω ((N : ℝ)⁻¹ • x) b' ^ m) hN N₀
    ⟨_, (d b).mul ((d b').pow m), fun a => by
      simp only [e, period_map_real_smul, Prod.smul_fst, complexify_smul, smul_dotProduct,
        dotProduct_smul, smul_eq_mul,
        Pi.mul_apply, Pi.pow_apply]
      push_cast
      congr 2
      field_simp⟩ fun l => funext fun a => by
      simp only [stable_of_integral_pairing, smul_add, inv_smul_smul₀ N₁,
        h.theta_period_value_translate even_two, Pi.smul_apply, smul_eq_mul, complex_phase_mul_pow]
      rw [← mul_assoc, ← complex_phase_add, ← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm,
        real_pairing_smul_left_1, real_pairing_smul_left_1,
        real_pairing_skew_2]
      convert one_mul _
      convert complex_phase_zero
      push_cast
      field_simp
      ring
  obtain ⟨P, hP⟩ := h.exists_period_linear_equiv
  refine ⟨u, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  have k := congrFun hu ((N : ℝ) • a)
  simp only [inv_smul_smul₀ N₁, e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at k
  refine mul_left_cancel₀ (complex_phase_ne_zero _) (hP ▸ k.trans ?_)
  rw [Finset.mul_sum, hP]
  exact Finset.sum_congr rfl fun i _ =>
    (congrArg _ (congrFun (h.theta_eq_phase_smul N a) i)).trans
      (mul_left_comm _ _ _)

theorem theta_projective_torus_embedding (h : is_period_matrix Ω) (hN : Even N) (N₀ : N ≠ 0) :
    Pro_100 (theta_term N Ω) (period_subgroup_locus Ω) := by
  obtain ⟨P, hP⟩ := h.exists_period_linear_equiv
  have e : ∀ a,
    theta_term N Ω (P a) = complex_phase
    (-((N : ℂ) ^ 2 * (complexify_vector_1 a.1 ⬝ᵥ period_vector Ω a))) • theta_period_value N Ω a := fun a => by
    rw [h.theta_eq_phase_smul, smul_smul, ← complex_phase_add, neg_add_cancel,
      complex_phase_zero, one_smul, hP]
  have ne : ∀ z, theta_term N Ω z ≠ 0 := fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (complex_phase_ne_zero _) (h.theta_period_value_ne_zero hN N₀ a)
  obtain ⟨m, hm⟩ := theta_mul_pow_eq_sum h hN N₀
  refine ⟨differentiable_theta_term h N, ne, fun z t κ k => ?_, fun z w =>
    ⟨fun ⟨κ, k⟩ => ?_, fun k => ?_⟩,
    (theta_projective_embedding h).compact⟩
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((theta_projective_embedding h).ne_zero z)
    have b₁ : theta_term 2 Ω z b' ^ m ≠ 0 := pow_ne_zero _ b₀
    refine h.eq_zero_of_theta_derivative_proportional (z := z)
      (c := κ - m * theta_term 2 Ω z b' ^ (m - 1) * fderiv ℂ
      (theta_term 2 Ω) z t b' / theta_term 2 Ω z b' ^ m)
      (funext fun b => ?_)
    obtain ⟨u, hu⟩ := hm b b'
    have d₁ := hasDerivAt_pi.1 (has_deriv_at_translated_line (differentiable_theta_term h 2) z 0
      t)
    have d₂ := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_pi.1 (has_deriv_at_translated_line (differentiable_theta_term h N) z 0 t)
        i).const_mul (u i)
    simp only [← hu] at d₂
    have d₃ := d₂.unique ((d₁ b).fun_mul ((d₁ b').fun_pow m))
    simp only [add_zero, zero_smul, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ,
      ← Finset.mul_sum, ← hu] at d₃
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -d₃
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((theta_projective_embedding h).ne_zero w)
    have key (b) :
      theta_term 2 Ω z b * theta_term 2 Ω z b' ^ m = κ *
      (theta_term 2 Ω w b * theta_term 2 Ω w b' ^ m) := by
      obtain ⟨u, hu⟩ := hm b b'
      simp only [hu, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ, Finset.mul_sum]
    have b₁ : theta_term 2 Ω z b' ^ m ≠ 0 := right_ne_zero_of_mul (key b' ▸ mul_ne_zero
      (fun o => ne z (by rw [k, o, zero_smul])) (mul_ne_zero b₀ (pow_ne_zero _ b₀)))
    refine ((theta_projective_embedding h).fibre z w).1
      ⟨κ * theta_term 2 Ω w b' ^ m / theta_term 2 Ω z b' ^ m, funext fun b =>
      ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff b₁, key]
    ring
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨l, hl⟩ := mem_period_subgroup_iff_1.1 k
    rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
    rw [e, e, ← hl, h.theta_period_value_translate hN, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (complex_phase_ne_zero _)]⟩

theorem PeriodMapCompatibility.exists_lattice_embedding_with_scale (h_mem_2487 : is_period_matrix Ω) (h : PeriodMapCompatibility Ω Ω' T) (hN : Even N)
    (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, ∃ l', T (δ • period_lattice_vector l) = period_lattice_vector l') : ∃ f L, Pro_100 f L ∧
      (∀ a, period_vector Ω' a ∈ L ↔ ∃ l, T a = (N : ℝ) • period_lattice_vector l) ∧ ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧
        f (period_vector Ω' a) = κ • exi_109 N Ω (T a) := by
  obtain ⟨P, hP⟩ := h_mem_2487.exists_period_linear_equiv
  obtain ⟨Q, hQ⟩ := h.exi_130.exists_period_linear_equiv
  obtain ⟨A, hA⟩ := h.linear
  have E := theta_projective_torus_embedding h_mem_2487 hN N₀
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let B : (Fin c → ℂ) →L[ℂ] (Fin g → ℂ) := (N : ℂ)⁻¹ • A.mulVecLin.toContinuousLinearMap
  have hB (a) : B (period_vector Ω' a) = period_vector Ω ((N : ℝ)⁻¹ • T a) := by
    rw [period_map_real_smul, hA]
    simp [B]
  have mem (a) : B (period_vector Ω' a) ∈ period_subgroup_locus Ω ↔ ∃ l, T a = (N : ℝ) • period_lattice_vector l := by
    rw [hB, mem_period_subgroup_iff_1, ← hP]
    exact exists_congr fun l => by rw [P.injective.eq_iff, eq_inv_smul_iff₀ N₁, eq_comm]
  refine ⟨theta_term N Ω ∘ B, (period_subgroup_locus Ω).comap B.toLinearMap.toAddMonoidHom,
    ⟨E.differentiable.comp B.differentiable, fun z => E.ne_zero _, fun z t κ k => ?_, fun z w => ?_,
      Q '' Metric.closedBall 0 (N * δ), (isCompact_closedBall _ _).image Q.continuous, fun z => ?_⟩,
        mem,
    fun a => ⟨(complex_phase ((N : ℂ) ^ 2 * (complexify_vector_1 ((N : ℝ)⁻¹ • T a).1 ⬝ᵥ period_vector Ω
      ((N : ℝ)⁻¹ • T a))))⁻¹,
      inv_ne_zero (complex_phase_ne_zero _), ?_⟩⟩
  · rw [fderiv_comp z (E.differentiable _) B.differentiableAt, B.fderiv] at k
    obtain ⟨a, rfl⟩ := Q.surjective t
    have e : B (Q a) = 0 := E.projective_derivative_injective _ _ _ k
    rw [hQ, hB, ← hP, P.map_eq_zero_iff, smul_eq_zero_iff_right (inv_ne_zero N₁)] at e
    have e' := h.form a (-a.2, a.1)
    rw [e] at e'
    simp only [real_pairing, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg,
      sub_neg_eq_add, sub_zero] at e'
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Q.map_eq_zero_iff.2 (Prod.ext (dotProduct_self_eq_zero.1 (by linarith))
      (dotProduct_self_eq_zero.1 (by linarith)))
  · exact (E.fibre _ _).trans (by rw [← map_sub]; rfl)
  · obtain ⟨a, rfl⟩ := Q.surjective z
    have p : (0 : ℝ) < N * δ := by positivity
    obtain ⟨a, rfl⟩ : ∃ a', ((N : ℝ) * δ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨Q (((N : ℝ) * δ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))),
      ⟨_, ?_, rfl⟩, ?_⟩
    · have hx : ∀ x : Fin c → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      exact mul_le_of_le_one_right p.le (max_le (hx _) (hx _))
    · obtain ⟨l, hl⟩ := exponent (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋)
      rw [← map_sub, hQ]
      refine (mem _).2 ⟨l, ?_⟩
      rw [← hl, ← map_smul, ← smul_sub, mul_smul, Nat.cast_smul_eq_nsmul ℝ δ]
      refine congrArg (fun y => T ((N : ℝ) • δ • y)) ?_
      ext i <;> simp [period_lattice_vector]
  · rw [Function.comp_apply, hB, eq_inv_smul_iff₀ (complex_phase_ne_zero _),
      ← h_mem_2487.theta_eq_phase_smul]
    funext b
    rw [period_coordinate_eval_eq h_mem_2487, theta_period_value, smul_inv_smul₀ N₁]

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix MvPolynomial

variable {g c N δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin g)} {T : period_coordinate_space (Fin c) →ₗ[ℝ] period_coordinate_space
    (Fin g)}

noncomputable def period_preimage_subgroup (T : period_coordinate_space (Fin c) →ₗ[ℝ] period_coordinate_space (Fin g)) :
    AddSubgroup (period_coordinate_space (Fin c)) :=
  (finite_place_lattice g).comap T.toAddMonoidHom

theorem mem_period_preimage_iff {a : period_coordinate_space (Fin c)} :
    a ∈ period_preimage_subgroup T ↔ ∃ l, T a = period_lattice_vector l :=
  exists_congr fun _ => eq_comm

namespace PeriodMapCompatibility

theorem period_preimage_le_lattice (h : PeriodMapCompatibility Ω Ω' T) : period_preimage_subgroup T ≤ finite_place_lattice c :=
  fun a ⟨l, hl⟩ =>
  (h.integral a l hl.symm).imp fun _ => Eq.symm

theorem period_subgroup_lift (h : PeriodMapCompatibility Ω Ω' T) (he : CompatibleSelfAdjointProjection Ω e) (δ₀ : δ ≠ 0)
    (exists_bounded_rational_representation : ∀ l, ∃ l', δ • e (period_lattice_vector l) = period_lattice_vector l')
      (range : LinearMap.range T = LinearMap.range e) :
    (∀ l, δ • period_lattice_vector l ∈ period_preimage_subgroup T) ∧ ∀ b ∈ period_subgroup_transform (period_preimage_subgroup T), ∃ l,
      T b = e (period_lattice_vector l) := by
  let D := ((finite_place_lattice g).map (δ • e).toAddMonoidHom).comap T.toAddMonoidHom
  have le (y) (hy : y ∈ D) : ∃ l, y = period_lattice_vector l := by
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hy
    exact (exists_bounded_rational_representation l).elim fun l' hl' => h.integral y l' (hl.symm.trans hl')
  have key {x} (hx : derivation_coordinate_condition D x) : δ • x ∈ period_preimage_subgroup T := by
    refine mem_period_preimage_iff.2 (exists_lattice_vector_of_integral_pairing fun l => ?_)
    obtain ⟨a, ha⟩ := range.ge ⟨δ • period_lattice_vector l, rfl⟩
    obtain ⟨y, hy⟩ := range.le ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := hx a ⟨_, ⟨l, rfl⟩, (map_nsmul e δ _).symm.trans ha.symm⟩
    refine ⟨-n, ?_⟩
    rw [← h.form, ha, ← he.adjoint, ← hy, he.idempotent, hy, ← Nat.cast_smul_eq_nsmul ℝ,
      real_pairing_smul_right_2] at hn
    rw [real_pairing_skew_2, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, real_pairing_smul_left_1,
      hn, Int.cast_neg]
  refine ⟨fun l => key fun y hy => (le y hy).elim fun l' k =>
    ⟨_, k ▸ real_pairing_period_vectors l l'⟩, fun b hb => ?_⟩
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ :=
    mem_lattice_of_integral_pairings le (x := δ • b) fun x hx => (hb _ (key hx)).elim fun n hn => ⟨-n, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, real_pairing_smul_right_2] at hn ⊢
    rw [real_pairing_skew_2, mul_neg, hn, Int.cast_neg]⟩
  exact ⟨l, nsmul_right_injective δ₀ (hl.trans (map_nsmul T δ b)).symm⟩

theorem exists_auxiliary_of_orbit_approximation (h_mem_2487 : is_period_matrix Ω) (h : PeriodMapCompatibility Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0)
    (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • period_lattice_vector l ∈ period_preimage_subgroup T) (L : (paired_residue_indices (Fin g) N →
      ℂ) →ₗ[ℂ] (Option (Option (Fin c)) → ℂ)) :
    ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (polynomial_level_bound c N * (finite_place_lattice c).relIndex
        (period_subgroup_transform (period_preimage_subgroup T))) ∧
      ∀ a, eval (L (exi_109 N Ω (T a))) Q = 0 := by
  have J₀ := (sq_rel_index_period_transform_le δ₀ h.period_preimage_le_lattice exponent).1
  obtain ⟨R, hR, hi⟩ := plane_point_data.exists_independent_homogeneous_family (κ := Option (Fin c))
    (((c + 1) * N ^ 2) ^ c * (finite_place_lattice c).relIndex (period_subgroup_transform (period_preimage_subgroup T)))
  rw [Fintype.card_option, Fintype.card_fin] at hR
  rw [polynomial_level_bound, mul_assoc]
  refine plane_point_data.exists_vanishing_of_eval_dependent (fun a => L (exi_109 N Ω (T a))) hR hi fun hi => ?_
  have form (u) :=
    Wei_100.eval (N := N) (Ω := Ω) (x := fun a => L (exi_109 N Ω a)) (w := 1) (fun v => by
    have e : (fun a => L (exi_109 N Ω a) v) =
        ∑ b, (fun _ => L (fun j => if b = j then 1 else 0) v) * fun a => exi_109 N Ω a b := by
      funext x
      rw [LinearMap.pi_apply_eq_sum_univ]
      simp [mul_comm]
    rw [e]
    exact Finset.sum_induction _ _ (fun _ _ => Wei_100.add) Wei_100.exists_bounded_local_ideal_expansion fun b _ =>
      (Wei_100.const _).mul (weighted_frame_generic_point h_mem_2487 hN b)) (hR u)
  obtain ⟨A, hA⟩ := h.linear
  have e := periodic_germ_independence h.exi_130 hN N₀ (mul_ne_zero c.succ_ne_zero (mul_ne_zero
    (by positivity : ((c + 1) * N ^ 2) ^ c ≠ 0) J₀)) δ₀ h.period_preimage_le_lattice exponent
    (fun u => by
      simpa only [Fintype.prod_unique] using period_transformation_law.witt_filtration_finset_prod h.exi_130 (α := Unit)
        (fun _ => h_mem_2487) (fun _ => (form u).integral_of_derivation_valuation_bounds)
        (fun _ => T) (fun _ => A) (fun _ => hA) fun a b => by rw [Fintype.sum_unique, h.form])
    (fun u l hl => funext fun a => by
      obtain ⟨m, hm⟩ := mem_period_preimage_iff.1 hl
      rw [← congrFun ((form u).period m) (T a)]
      simp only [stable_of_integral_pairing, map_add, map_smul, hm, ← h.form]) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin,
    mul_right_comm c.succ,
    mul_pow _ (_ * _), mul_right_comm, ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) c.succ_ne_zero)

theorem period_map_frame_transfer (h_mem_2487 : is_period_matrix Ω) (h : PeriodMapCompatibility Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0)
    (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • period_lattice_vector l ∈ period_preimage_subgroup T) {S : Set (period_coordinate_space (Fin g) →
      ℂ)} (hS : ∀ F ∈ S, Wei_100 N Ω 1 F)
    {H : AddSubgroup (period_coordinate_space (Fin c))} (hH : ∀ a, a ∈ H ↔ ∀ F ∈ S,
      F (T ((N : ℝ) • a)) = 0) (le : period_preimage_subgroup T ≤ H)
    (finite : (period_preimage_subgroup T).relIndex H ≠ 0) : (period_preimage_subgroup T).relIndex H ≤
      polynomial_level_bound c N * (finite_place_lattice c).relIndex (period_subgroup_transform (period_preimage_subgroup T)) := by
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  obtain ⟨f, L, embeds, hL, hf⟩ :=
    h.exists_lattice_embedding_with_scale h_mem_2487 hN N₀ δ₀ fun l => mem_period_preimage_iff.1 (exponent l)
  obtain ⟨P, hP⟩ := h.exi_130.exists_period_linear_equiv
  let φ : period_coordinate_space (Fin c) →+ (Fin c → ℂ) ⧸ L := (QuotientAddGroup.mk' L).comp
    (P.toLinearEquiv.toAddMonoidHom.comp (DistribSMul.toAddMonoidHom _ (N : ℝ)))
  have hφ (a) : φ a = (period_vector Ω' ((N : ℝ) • a) : (Fin c → ℂ) ⧸ L) := hP ▸ rfl
  have ker : φ.ker = period_preimage_subgroup T := AddSubgroup.ext fun a => by
    simp only [AddMonoidHom.mem_ker, hφ, QuotientAddGroup.eq_zero_iff, hL, map_smul,
      mem_period_preimage_iff,
      smul_right_inj N₁]
  have exists_theta_mem_mul_with_smul_identity (z) : ∃ a, z = period_vector Ω' ((N : ℝ) • a) :=
    ⟨(N : ℝ)⁻¹ • P.symm z, by simp [N₁, ← hP]⟩
  have card : (period_preimage_subgroup T).relIndex H = Nat.card (H.map φ) :=
    ker ▸ AddSubgroup.relIndex_ker ..
  have fin : (H.map φ : Set ((Fin c → ℂ) ⧸ L)).Finite := Nat.finite_of_card_ne_zero (card ▸ finite)
  refine (card.trans (Set.ncard_eq_toFinset_card _ fin)).trans_le (embeds.elliptic_relation_descent (fun M => ?_)
    (S := {s | (fun a => s ⬝ᵥ exi_109 N Ω a) ∈ S}) fun z => ?_)
  · refine (h.exists_auxiliary_of_orbit_approximation h_mem_2487 hN N₀ δ₀ exponent M).imp fun Q hQ => ⟨hQ.1, hQ.2.1, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := exists_theta_mem_mul_with_smul_identity z
    obtain ⟨κ, -, hκ⟩ := hf ((N : ℝ) • a)
    rw [hκ, map_smul, eval_smul_of_homogeneous_ternary hQ.2.1, hQ.2.2, mul_zero]
  · obtain ⟨a, rfl⟩ := exists_theta_mem_mul_with_smul_identity z
    obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := hf ((N : ℝ) • a)
    rw [Set.Finite.mem_toFinset, ← hφ, SetLike.mem_coe, ← AddSubgroup.mem_comap,
      AddSubgroup.comap_map_eq, ker,
      sup_eq_left.2 le, hH, hκ]
    simp only [dotProduct_smul, smul_eq_zero_iff_right infinite_place_bounds_1]
    refine ⟨fun k s hs => k _ hs, fun k F hF => ?_⟩
    obtain ⟨s, hs⟩ := h_mem_2487.exists_theta_expansion hN N₀ (F := F) (by
      simpa using (hS F hF).integral_of_derivation_valuation_bounds) (by simpa using (hS F hF).period)
    obtain rfl : F = fun a => s ⬝ᵥ exi_109 N Ω a :=
      hs.trans (funext fun a => by simp [dotProduct, period_coordinate_eval_eq h_mem_2487])
    exact k s hF

end PeriodMapCompatibility

theorem finite_matrix_identity : integer_matrix_condition_5 := by
  intro g N Ω H S h_mem_2487 hN N₀ hS hH
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have closed : IsClosed (H : Set (period_coordinate_space (Fin g))) := by
    rw [show (H : Set _) = ⋂ F ∈ S, {x | F x = 0} from Set.ext fun x => by simp [hH]]
    exact isClosed_biInter fun F hF => isClosed_eq (hS F hF).integral_of_derivation_valuation_bounds.continuous_of_power_perturbation_bound continuous_const
  have period (l) : (N : ℝ) • period_lattice_vector l ∈ H := (hH _).2 fun F hF => by
    simpa [stable_of_integral_pairing, complex_phase_ne_zero, (hH _).1 H.zero_mem F hF] using congrFun
      ((hS F hF).period l) 0
  let W : Submodule ℝ (period_coordinate_space (Fin g)) :=
    { carrier := {v | ∀ t : ℝ, t • v ∈ H}
      add_mem' := fun {a b} ha hb t => smul_add t a b ▸ add_mem (ha t) (hb t)
      zero_mem' := fun t => by simp
      smul_mem' := fun s v wed_100 t => (smul_smul t s v).symm ▸ wed_100 _ }
  obtain ⟨e, he, hW⟩ := exists_compatible_projection h_mem_2487 W fun v wed_100 w hw t => (hH _).2 fun F hF =>
    DifferentiablePointGerm.homogeneous_smul_eq_zero (hS F hF).integral_of_derivation_valuation_bounds hw (fun s => (hH _).1 (wed_100 s) F hF) t
  have mem (x) : e x ∈ H := one_smul ℝ (e x) ▸ (hW _).1 (he.idempotent x) 1
  have low (l) : (N : ℝ) • (period_lattice_vector l - e (period_lattice_vector l)) ∈ H := by
    rw [smul_sub, ← map_smul]
    exact sub_mem (period l) (mem _)
  obtain ⟨δ, δ₀, hδ⟩ := he.monic_specialization_bound fun K hK => by
    refine ((finite_inter_compact_of_no_line (H := H ⊓ e.ker.toAddSubgroup)
      (closed.inter e.ker.closed_of_finiteDimensional) (fun v wed_100 =>
        ((hW v).2 fun t => (wed_100 t).1).symm.trans ?_)
      (hK.image (continuous_const_smul (N : ℝ)))).preimage (smul_right_injective _ N₁).injOn).subset
        ?_
    · simpa using (wed_100 1).2
    · rintro _ ⟨k, l, rfl⟩
      exact ⟨⟨low l, by simp [he.idempotent]⟩, _, k, rfl⟩
  have exists_bounded_rational_representation (l) :
    ∃ l', δ • (LinearMap.id - e : _ →ₗ[ℝ] _) (period_lattice_vector l) = period_lattice_vector l' :=
    (hδ l).elim fun l' hl =>
    ⟨(δ : ℤ) • l + (-1 : ℤ) • l', by
      rw [period_lattice_vector_add, period_lattice_vector_zsmul, period_lattice_vector_zsmul, ← hl]
      simp [sub_eq_add_neg, Nat.cast_smul_eq_nsmul]⟩
  obtain ⟨c, hc, Ω', T, hT, range⟩ := he.one_sub_block_diagonal.exists_period_map h_mem_2487 δ₀ exists_bounded_rational_representation
  obtain ⟨exponent, dual⟩ := hT.period_subgroup_lift he.one_sub_block_diagonal δ₀ exists_bounded_rational_representation range
  let H' := H.comap ((N : ℝ) • T).toAddMonoidHom
  have le : period_preimage_subgroup T ≤ H' := fun a ⟨l, hl⟩ => (congrArg ((N : ℝ) • · ∈ H) hl).mp (period l)
  have finite := relative_index_ne_zero δ₀ (H := H')
    (closed.preimage ((N : ℝ) • T).continuous_of_finiteDimensional) (fun v wed_100 => by
      obtain ⟨y, hy⟩ := range.le ⟨v, rfl⟩
      have zero : T v = 0 :=
        ((hW _).2 fun t => by simpa [H', smul_smul, N₁] using wed_100 (t * (N : ℝ)⁻¹)).symm.trans
        (by simp [← hy, he.idempotent])
      have form (b) : real_pairing v b = 0 := by
        rw [← hT.form, zero, real_pairing_skew_2, real_pairing_zero_right, neg_zero]
      ext i
      · simpa [real_pairing] using form (0, Pi.single i 1)
      · simpa [real_pairing] using form (Pi.single i 1, 0)) le exponent
  have upper := hT.period_map_frame_transfer h_mem_2487 hN N₀ δ₀ exponent hS (H := H') (fun a => by
    rw [map_smul]; exact hH _) le finite
  obtain ⟨J₀, lower⟩ := sq_rel_index_period_transform_le δ₀ hT.period_preimage_le_lattice exponent
  replace lower := lower.trans (AddSubgroup.relIndex_le_of_le_right (L := H')
    (fun b hb => (dual b hb).elim fun l hl => (congrArg ((N : ℝ) • · ∈ H) hl).mpr (low l)) finite)
  have bound : (period_preimage_subgroup T).relIndex H' ≤ polynomial_level_bound g N ^ 2 := by
    refine upper.trans
      ((Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right ((sq _).symm.trans_le (lower.trans upper))
      (Nat.pos_of_ne_zero J₀))).trans ((sq _).symm.trans_le ?_))
    unfold polynomial_level_bound
    gcongr
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨e, he, mem, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := range.ge ⟨(N : ℝ)⁻¹ • x, rfl⟩
  replace ha : (N : ℝ) • T a = x - e x := by simp [ha, smul_sub, N₁]
  obtain ⟨d, hd⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero finite) bound
  obtain ⟨l, hl⟩ :=
    mem_period_preimage_iff.1 (nsmul_mem ((period_preimage_subgroup T).nsmul_relIndex_mem (K := H')
    ((congrArg (· ∈ H) ha).mpr (sub_mem hx (mem x)))) d)
  exact ⟨l, by rw [← ha, ← hl, hd, mul_nsmul, map_nsmul, map_nsmul, smul_comm (N : ℝ),
    smul_comm (N : ℝ)]⟩

end NumberFieldEmbeddings_1

end
