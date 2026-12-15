import P.AffineRatioCoverBounds_M31453

namespace w_arith.UniformTestBounds
namespace ValuationDescent
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} (V : ValuationExtensionWithFrame L W) (D : Derivation K L L)

theorem exists_adjoin_coeffs_of_valuation_cover (wed_100 : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) {v : L} (v0 : v ≠ 0) :
    ∃ (a : K) (u : L), a ≠ 0 ∧ V.V.valuation u = 1 ∧ v = algebraMap K L a * u := by
  obtain ⟨a, ha⟩ := wed_100 v
  have a0 : algebraMap K L a ≠ 0 := fun e => v0 (by simpa [e] using ha)
  exact ⟨a, v / algebraMap K L a, by simpa using a0, by rw [map_div₀, ha, div_self (by simpa using a0)],
    (mul_div_cancel₀ _ a0).symm⟩

theorem iterated_derivation_constant (a : K) (u : L) : D (algebraMap K L a * u) = algebraMap K L a * D u := by
  rw [← Algebra.smul_def, ← Algebra.smul_def, D.map_smul]

theorem ten_variable_degree_induction (wed_100 : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) (hD : ∀ y ∈ V.V, D y ∈ V.V) :
    ∃ δ : Derivation (ResidueField W) V.extended_coordinate_values V.extended_coordinate_values, ∀ y ∈ V.V, V.dist_le_of_rare_residue_error (D y) = δ (V.dist_le_of_rare_residue_error y) := by
  have z : ∀ y ∈ V.V, V.dist_le_of_rare_residue_error y = 0 → V.dist_le_of_rare_residue_error (D y) = 0 := fun y hy e => by
    rcases eq_or_ne y 0 with rfl | frame_residual
    · rw [map_zero, V.ad_mul_vec_eq_zero_map]
    obtain ⟨a, u, -, hu, rfl⟩ := exists_adjoin_coeffs_of_valuation_cover V wed_100 frame_residual
    rw [V.valuation_bound_of_cusp_coeffs hy, map_mul, hu, mul_one] at e
    rw [V.valuation_bound_of_cusp_coeffs (hD _ hy), iterated_derivation_constant, map_mul]
    exact mul_lt_one_of_lt_of_le e ((V.V.valuation_le_one_iff _).2 (hD _ ((V.V.valuation_le_one_iff _).1 hu.le)))
  choose l scaled_det_eq_of_mem_span hl using V.exists_preimage_of_integral
  have key : ∀ y ∈ V.V, V.dist_le_of_rare_residue_error (D (l (V.dist_le_of_rare_residue_error y))) = V.dist_le_of_rare_residue_error (D y) := fun y hy => by
    rw [← sub_eq_zero, ← V.red_sub (hD _ (scaled_det_eq_of_mem_span _)) (hD _ hy), ← map_sub]
    exact z _ (sub_mem (scaled_det_eq_of_mem_span _) hy) (by rw [V.red_sub (scaled_det_eq_of_mem_span _) hy, hl, sub_self])
  refine ⟨.mk' { toFun z := V.dist_le_of_rare_residue_error (D (l z)), map_add' a b := ?_, map_smul' c a := ?_ } fun a b => ?_,
    fun y hy => (key y hy).symm⟩
  · rw [← V.residue_reduction_add (hD _ (scaled_det_eq_of_mem_span _)) (hD _ (scaled_det_eq_of_mem_span _)), ← map_add, ← key _ (add_mem (scaled_det_eq_of_mem_span a) (scaled_det_eq_of_mem_span b)), V.residue_reduction_add (scaled_det_eq_of_mem_span a) (scaled_det_eq_of_mem_span b),
      hl, hl]
  · obtain ⟨c, rfl⟩ := residue_surjective c
    have m := (V.above c).2 c.2
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, ← V.map_algebra_map_eq_algebra_map_residue, ← V.reduce_prime_pow_mul m (hD _ (scaled_det_eq_of_mem_span _)), ← iterated_derivation_constant,
      ← key _ (mul_mem m (scaled_det_eq_of_mem_span a)), V.reduce_prime_pow_mul m (scaled_det_eq_of_mem_span a), hl]
  · have := key _ (mul_mem (scaled_det_eq_of_mem_span a) (scaled_det_eq_of_mem_span b))
    rw [V.reduce_prime_pow_mul (scaled_det_eq_of_mem_span a) (scaled_det_eq_of_mem_span b), hl, hl, D.leibniz, smul_eq_mul, smul_eq_mul,
      V.residue_reduction_add (mul_mem (scaled_det_eq_of_mem_span a) (hD _ (scaled_det_eq_of_mem_span b))) (mul_mem (scaled_det_eq_of_mem_span b) (hD _ (scaled_det_eq_of_mem_span a))), V.reduce_prime_pow_mul (scaled_det_eq_of_mem_span a) (hD _ (scaled_det_eq_of_mem_span b)),
      V.reduce_prime_pow_mul (scaled_det_eq_of_mem_span b) (hD _ (scaled_det_eq_of_mem_span a)), hl, hl] at this
    exact this

theorem exists_factor_cyclic_quotient {s y : L} (hs : V.V.valuation s = 1) (hy : y ∈ V.V) (h₁ : D s ∈ V.V) (h₂ : D (s * y) ∈ V.V) :
    D y ∈ V.V := by
  have := sub_mem h₂ (mul_mem hy h₁)
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_right, ← V.V.valuation_le_one_iff, map_mul, hs,
    one_mul] at this
  exact (V.V.valuation_le_one_iff _).1 this

theorem exists_bounded_rational_representation (wed_100 : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) {x : L}
    (hp : ∀ p : K[X], aeval x p ∈ V.V ↔ ∀ n, p.coeff n ∈ W) (hx : D x ∈ V.V) {r : L} (hr : r ∈ K⟮x⟯) (m : r ∈ V.V) :
    D r ∈ V.V := by
  have poly : ∀ p : K[X], aeval x p ∈ V.V → D (aeval x p) ∈ V.V := fun p h => by
    rw [D.map_aeval, smul_eq_mul]
    refine mul_mem ((hp _).2 fun n => ?_) hx
    rw [coeff_derivative]
    exact mul_mem ((hp p).1 h _) (add_mem (natCast_mem W n) (one_mem W))
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff K r).1 hr
  rcases eq_or_ne (aeval x q) 0 with q0 | q0
  · simp [q0]
  obtain ⟨a, u, a0, hu, e⟩ := exists_adjoin_coeffs_of_valuation_cover V wed_100 q0
  have h_ne_zero_369 : algebraMap K L a ≠ 0 := by simpa using a0
  have mu := (V.V.valuation_le_one_iff _).1 hu.le
  have e₁ : u = aeval x (C a⁻¹ * q) := by rw [map_mul, aeval_C, e, map_inv₀, inv_mul_cancel_left₀ h_ne_zero_369]
  have e₂ : u * (aeval x p / aeval x q) = aeval x (C a⁻¹ * p) := by
    rw [e₁, map_mul, map_mul, mul_assoc, mul_div_cancel₀ _ q0]
  exact exists_factor_cyclic_quotient V D hu m (e₁ ▸ poly _ (e₁ ▸ mu)) (e₂ ▸ poly _ (e₂ ▸ mul_mem mu m))

variable [IsAlgClosed K] [CharZero K] [Mie_100 K L] (h : UniformLatticeHypotheses) (hW : ∀ q : ℚ, (q : K) ∈ W) {x : L}
  (hx : TranslatedFrame K V.V x)
include h hW hx

theorem line_estimate_of_local_max : ∃ s : Finset L, (∀ y ∈ s, y ∈ V.V) ∧ ∀ D : Derivation K L L, D x ∈ V.V → (∀ y ∈ s, D y ∈ V.V) →
    ∀ y ∈ V.V, D y ∈ V.V := by
  classical
  obtain ⟨-, wed_100, -, hp⟩ := (h.basic K L W hW).2.2.1 V
  obtain ⟨t, hp⟩ := hp x hx
  obtain ⟨-, -, -, -, cl, -, -, den, -⟩ := h.closure K L W hW x t
  obtain ⟨β, -, -, m, -, -, hβ⟩ := (h.frame K L W hW x t).2.2
  have generator_lattice_pairs : ∀ a, β a ∈ V.V := fun a => ((cl _).1 (m a)).2 V hx
  refine ⟨Finset.univ.image β, by simpa using generator_lattice_pairs, fun D has_deriv_at_linear_exp_action pulled_back_operator_condition y hy => ?_⟩
  have : ∀ z ∈ preserves_product_and_polynomial_of_approx W.toSubring x, D z ∈ V.V := fun z hz => by
    rw [← β.sum_repr z, map_sum]
    refine sum_mem fun a _ => ?_
    have r := hβ z ((cl z).1 hz).2 a V hx
    rw [IntermediateField.smul_def, smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem r (pulled_back_operator_condition _ (by simp))) (mul_mem (generator_lattice_pairs a) (exists_bounded_rational_representation V D wed_100 hp has_deriv_at_linear_exp_action (β.repr z a).2 r))
  obtain ⟨s, ms, hs, e⟩ := den V hx y hy
  exact exists_factor_cyclic_quotient V D hs hy (this _ ms) (this _ e)

theorem the_104 (hD : D x = 1) : ∀ y ∈ V.V, D y ∈ V.V := by
  obtain ⟨s, m, hs⟩ := line_estimate_of_local_max V h hW hx
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨_, wed_100, mv, -⟩ := hV V
  refine hs D (hD ▸ one_mem _) fun y hy => by_contra fun n => ?_
  obtain ⟨z, hz, top⟩ := s.exists_max_image (fun z => V.V.valuation (D z)) ⟨y, hy⟩
  rw [← V.V.valuation_le_one_iff, not_le] at n
  have exi_138 := n.trans_le (top y hy)
  have pos := zero_lt_one.trans exi_138
  have z0 : D z ≠ 0 := by simpa using pos.ne'
  have e : ∀ w, ((D z)⁻¹ • D) w = (D z)⁻¹ * D w := fun _ => rfl
  have small : V.V.valuation (((D z)⁻¹ • D) x) < 1 := by rwa [e, hD, mul_one, map_inv₀, inv_lt_one₀ pos]
  have homogeneous_relation_matrix := (V.V.valuation_le_one_iff _).1 small.le
  obtain ⟨δ, hδ⟩ := ten_variable_degree_induction V ((D z)⁻¹ • D) wed_100 (hs _ homogeneous_relation_matrix fun w hw => by
    rw [← V.V.valuation_le_one_iff, e, map_mul, map_inv₀, inv_mul_le_one₀ pos]; exact top w hw)
  have := finite_dimensional_adjoin_transcendental ((mv x).1 hx)
  have d0 := derivation_eq_zero_of_separable_generator inferInstance δ ((hδ x hx.1).symm.trans ((V.valuation_bound_of_cusp_coeffs homogeneous_relation_matrix).2 small))
  have := hδ z (m z hz)
  rw [d0, e, inv_mul_cancel₀ z0, V.pow_succ_le_sup] at this
  exact one_ne_zero this

end ValuationDescent
open ValuationDescent has_bounded_polynomial_representation.V

theorem ideal_bound_of_theta_bound (h : UniformLatticeHypotheses) : ideal_bound_condition_2 := by
  intro K L _ _ _ _ _ _ W hW d d0 V x hx
  obtain ⟨-, wed_100, -, hp⟩ := (h.basic K L W hW).2.2.1 V
  have x0 := shifted_factor_product_ne_zero d0 (hp x hx).1
  have e : ∀ w, ((d x)⁻¹ • d) w = d w / d x := fun _ => (div_eq_inv_mul _ _).symm
  have k := the_104 V ((d x)⁻¹ • d) h hW hx (by rw [e, div_self x0])
  obtain ⟨δ, hδ⟩ := ten_variable_degree_induction V _ wed_100 k
  simp only [e] at k hδ
  refine ⟨x0, fun v => ?_, δ, by rw [← hδ x hx.1, div_self x0, V.pow_succ_le_sup], fun y hy => ⟨k y hy, hδ y hy⟩⟩
  rcases eq_or_ne v 0 with rfl | v0
  · simp
  obtain ⟨a, u, a0, hu, rfl⟩ := exists_adjoin_coeffs_of_valuation_cover V wed_100 v0
  rw [iterated_derivation_constant, mul_div_mul_left _ _ (by simpa using a0), div_right_comm, ← V.V.valuation_le_one_iff, map_div₀, hu,
    div_one, V.V.valuation_le_one_iff]
  exact k _ ((V.V.valuation_le_one_iff _).1 hu.le)

end w_arith.UniformTestBounds
