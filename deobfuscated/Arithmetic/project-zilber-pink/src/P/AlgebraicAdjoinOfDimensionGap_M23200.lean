import P.ExistsIntegralAdjointSeparator_M70851

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.coordinate_neighborhood
open Matrix Sym_100.B
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal GermExpressionBound PlaceSpecialization exi_130 complex_of_rooted_direction_system exists_derivation_over_algebraic_extension toR congruent_at_prime coefficientNorm_1 nondegenerate_matrix_conditions exponential_coordinate_list)
variable {g n : ℕ}
section
variable {R : Type} [Field R] [CharZero R]
omit [CharZero R] in
def ev (x : power_series_order_ideal g → R) : upper_half_plane_relation g R →ₗ[R] power_series_order_ideal g → R := ⟨⟨fun A => A *ᵥ x, fun A B => add_mulVec A B x⟩, fun c A => smul_mulVec c A x⟩

theorem lie_map_preserves_pairing (φ : upper_half_plane_relation g R →ₗ[R] upper_half_plane_relation g R) (h1 : ∀ A, PlaceSpecialization A → PlaceSpecialization (φ A))
    (h2 : ∀ A B, PlaceSpecialization A → PlaceSpecialization B → φ (A * B - B * A) = φ A * φ B - φ B * φ A) {e f w : power_series_order_ideal g → R} {c : R} (lie_generators_eq_smul : exists_integral_adjoint_separator e f = 1)
    (c0 : c ≠ 0) (wei_121 : w ≠ 0) (hw : φ (sq_le_sum_norm_pow_sq e e) = c • sq_le_sum_norm_pow_sq w w) : ∃ β : upper_half_plane_relation g R, (∀ A, PlaceSpecialization A → φ A * β = β * A) ∧
      (∀ u, φ (sq_le_sum_norm_pow_sq u u) = c • sq_le_sum_norm_pow_sq (β *ᵥ u) (β *ᵥ u)) ∧ ∀ u v, c * exists_integral_adjoint_separator (β *ᵥ u) (β *ᵥ v) = exists_integral_adjoint_separator u v := by
  have gradient_eq_fderiv_sum : exists_integral_adjoint_separator f e = -1 := by rw [separator_skew, lie_generators_eq_smul]
  have adjoint_conjugate_bracket_coordinates : ∀ r, c • sq_le_sum_norm_pow_sq r w = 0 → r = 0 := fun r h => eq_zero_of_weighted_square_eq_zero wei_121 ((smul_eq_zero.1 h).resolve_left c0)
  have com_109 : ∀ A, PlaceSpecialization A → φ (sq_le_sum_norm_pow_sq (A *ᵥ e) e) = c • sq_le_sum_norm_pow_sq (φ A *ᵥ w) w := fun A a => by
    have := h2 A _ a (pair_place_specialization e e)
    rw [commutator_bilinear_leibniz a, hw, mul_smul_comm, smul_mul_assoc, ← smul_sub, commutator_bilinear_leibniz (h1 A a), mul_eq_smul_one_comm e, mul_eq_smul_one_comm w, map_add] at this
    linear_combination (norm := module) (2 : R)⁻¹ • this
  have exists_injective_matrix_extension : ∀ v, ∃ A, PlaceSpecialization A ∧ A *ᵥ e = v := fun v => ⟨-sq_le_sum_norm_pow_sq v f - (exists_integral_adjoint_separator v e / 2) • sq_le_sum_norm_pow_sq f f,
    (matrix_subspace_2 g R).sub_mem ((matrix_subspace_2 g R).neg_mem (pair_place_specialization v f)) ((matrix_subspace_2 g R).smul_mem _ (pair_place_specialization f f)), by
      rw [sub_mulVec, neg_mulVec, smul_mulVec, symmetric_tensor_mul_vec, symmetric_tensor_mul_vec, gradient_eq_fderiv_sum]; module⟩
  obtain ⟨σ, hσ⟩ := (ev e ∘ₗ (matrix_subspace_2 g R).subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun v => let ⟨A, a, q⟩ := exists_injective_matrix_extension v; ⟨⟨A, a⟩, q⟩)
  obtain ⟨β, K⟩ : ∃ β : upper_half_plane_relation g R, ∀ A, PlaceSpecialization A → φ A *ᵥ w = β *ᵥ A *ᵥ e :=
    ⟨LinearMap.toMatrix' (ev w ∘ₗ φ ∘ₗ (matrix_subspace_2 g R).subtype ∘ₗ σ), fun A a => by
      rw [← toLin'_apply (LinearMap.toMatrix' _), toLin'_toMatrix']
      have := com_109 _ ((matrix_subspace_2 g R).sub_mem a (σ (A *ᵥ e)).2)
      rw [sub_mulVec, show (σ (A *ᵥ e)).1 *ᵥ e = A *ᵥ e from LinearMap.congr_fun hσ _, exists_difference_square_factor, sub_self, map_zero, map_sub,
        sub_mulVec] at this
      exact sub_eq_zero.1 (adjoint_conjugate_bracket_coordinates _ this.symm)⟩
  have S1 : ∀ v, φ (sq_le_sum_norm_pow_sq v e) = c • sq_le_sum_norm_pow_sq (β *ᵥ v) w := fun v => by
    obtain ⟨A, a, rfl⟩ := exists_injective_matrix_extension v
    rw [com_109 A a, K A a]
  have be : β *ᵥ e = w := sub_eq_zero.1 (adjoint_conjugate_bracket_coordinates _ (by rw [exists_difference_square_factor, smul_sub, ← S1, hw, sub_self]))
  obtain ⟨d, hd⟩ : ∃ d : upper_half_plane_relation g R → (power_series_order_ideal g → R) → power_series_order_ideal g → R, ∀ A v, d A v = φ A *ᵥ β *ᵥ v - β *ᵥ A *ᵥ v := ⟨_, fun _ _ => rfl⟩
  have paired_coordinate_locus_1 : ∀ A, PlaceSpecialization A → ∀ v, φ (sq_le_sum_norm_pow_sq (A *ᵥ e) v) = c • sq_le_sum_norm_pow_sq (β *ᵥ A *ᵥ e) (β *ᵥ v) + c • sq_le_sum_norm_pow_sq (d A v) w := fun A a v => by
    have := h2 A _ a (pair_place_specialization v e)
    rw [commutator_bilinear_leibniz a, map_add, S1, S1, mul_smul_comm, smul_mul_assoc, ← smul_sub, commutator_bilinear_leibniz (h1 A a), K A a, mul_eq_smul_one_comm v,
      mul_eq_smul_one_comm (β *ᵥ v)] at this
    rw [hd, exists_difference_square_factor]
    linear_combination (norm := module) this
  have a : ∀ A t, PlaceSpecialization A → A *ᵥ e = t • e → ∀ v, d A v = 0 := fun A (t : R) a q v => adjoint_conjugate_bracket_coordinates _ (by
    have := paired_coordinate_locus_1 A a v
    rw [q, mulVec_smul, rank_one_smul_left, rank_one_smul_left, map_smul, mul_eq_smul_one_comm e, S1, be, mul_eq_smul_one_comm w] at this
    linear_combination (norm := module) -this)
  have b : ∀ A, PlaceSpecialization A → φ A *ᵥ β *ᵥ e = β *ᵥ A *ᵥ e := fun A a => by rw [be, K A a]
  have he : ∀ x, sq_le_sum_norm_pow_sq x e *ᵥ e = exists_integral_adjoint_separator x e • e := fun x => by rw [symmetric_tensor_mul_vec, skew_pairing_self_eq_zero, zero_smul, zero_add]
  have st : ∀ x F B v, PlaceSpecialization F → F *ᵥ e = x → PlaceSpecialization B →
      φ (sq_le_sum_norm_pow_sq x e) *ᵥ d B v = exists_integral_adjoint_separator e (B *ᵥ e) • d F v + exists_integral_adjoint_separator e v • d B x + exists_integral_adjoint_separator e x • d B v := fun x F B v p q r => by
    have aH : ∀ v, φ (sq_le_sum_norm_pow_sq x e) *ᵥ β *ᵥ v = β *ᵥ sq_le_sum_norm_pow_sq x e *ᵥ v := fun v => sub_eq_zero.1 (hd _ v ▸ a _ _ (pair_place_specialization x e) (he x) v)
    have := a (sq_le_sum_norm_pow_sq x e * B - B * sq_le_sum_norm_pow_sq x e + exists_integral_adjoint_separator x e • B - exists_integral_adjoint_separator e (B *ᵥ e) • F) (exists_integral_adjoint_separator x (B *ᵥ e)) ((matrix_subspace_2 g R).sub_mem
      ((matrix_subspace_2 g R).add_mem (commutator_mem_chart (pair_place_specialization x e) r) ((matrix_subspace_2 g R).smul_mem _ r)) ((matrix_subspace_2 g R).smul_mem _ p)) (by
        rw [sub_mulVec, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, he, q, symmetric_tensor_mul_vec,
          mulVec_smul]
        module) v
    rw [hd, map_sub, map_add, map_smul, map_smul, h2 _ _ (pair_place_specialization x e) r] at this
    simp only [hd, sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_add, mulVec_smul, aH, symmetric_tensor_mul_vec,
      b B r, separator_skew x e] at this ⊢
    linear_combination (norm := module) this
  have bounded_weighted_family_estimate : ∀ x, c * exists_integral_adjoint_separator (β *ᵥ x) w = exists_integral_adjoint_separator x e := fun x => smul_left_injective R wei_121 (by
    have := K _ (pair_place_specialization x e)
    rwa [he, mulVec_smul, be, S1, smul_mulVec, symmetric_tensor_mul_vec, skew_pairing_self_eq_zero, zero_smul, zero_add, smul_smul] at this)
  have n0 : ∀ B v, PlaceSpecialization B → exists_integral_adjoint_separator w (d B v) = 0 := fun B v r => by
    obtain ⟨F, p, q⟩ := exists_injective_matrix_extension e
    have := st e F B v p q r
    rw [a F 1 p (by rw [q, one_smul]), hd B e, b B r, sub_self, skew_pairing_self_eq_zero, hw, smul_mulVec, symmetric_tensor_mul_vec, ← two_smul R, smul_zero, smul_zero,
      zero_smul, add_zero, add_zero] at this
    simpa [c0, wei_121] using this
  have kill : ∀ z (k : ℕ), exists_integral_adjoint_separator w z = 0 → φ (sq_le_sum_norm_pow_sq f e) *ᵥ z = (k + 1 : R) • z → z = 0 := fun z k p q => by
    rw [S1, smul_mulVec, symmetric_tensor_mul_vec, p, zero_smul, zero_add] at q
    have := congrArg (exists_integral_adjoint_separator (β *ᵥ f)) q
    rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_left_comm, bounded_weighted_family_estimate, gradient_eq_fderiv_sum] at this
    have t : exists_integral_adjoint_separator (β *ᵥ f) z = 0 := (mul_eq_zero.1 (by linear_combination -this : (k + 2 : R) * exists_integral_adjoint_separator (β *ᵥ f) z = 0)).resolve_left
      (by exact_mod_cast (k + 1).succ_ne_zero)
    rw [t, zero_smul, smul_zero] at q
    exact (smul_eq_zero.1 q.symm).resolve_left (by exact_mod_cast k.succ_ne_zero)
  obtain ⟨F, p, q⟩ := exists_injective_matrix_extension f
  have d1 : d F f = 0 := kill _ 2 (n0 _ _ p) (by rw [st f F F f p q p, q, lie_generators_eq_smul]; module)
  have d2 : ∀ v, d F v = 0 := fun v => kill _ 1 (n0 _ _ p) (by rw [st f F F v p q p, q, lie_generators_eq_smul, d1]; module)
  have d3 : ∀ B, PlaceSpecialization B → d B f = 0 := fun B r => kill _ 1 (n0 _ _ r) (by rw [st f F B f p q r, lie_generators_eq_smul, d1]; module)
  have analytic_complexity_bound : ∀ B, PlaceSpecialization B → ∀ v, d B v = 0 := fun B r v => kill _ 0 (n0 _ _ r) (by rw [st f F B v p q r, lie_generators_eq_smul, d2, d3 B r]; module)
  refine ⟨β, fun A a => exists_complex_absolute_value fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← hd, analytic_complexity_bound A a], fun u => ?_,
    fun u v => smul_left_injective R wei_121 ?_⟩
  · obtain ⟨A, a, q⟩ := exists_injective_matrix_extension u
    have := paired_coordinate_locus_1 A a u
    rwa [analytic_complexity_bound A a, q, ← zero_smul R w, rank_one_smul_left, zero_smul, smul_zero, add_zero] at this
  · have := analytic_complexity_bound _ (pair_place_specialization u e) v
    rw [hd, S1, smul_mulVec, symmetric_tensor_mul_vec, symmetric_tensor_mul_vec, mulVec_add, mulVec_smul, mulVec_smul, be, separator_skew w, separator_skew e, ← bounded_weighted_family_estimate v] at this
    linear_combination (norm := module) this
end

def place_specialization_with_period_witness (Y : upper_half_plane_relation g ℚ) : Prop := PlaceSpecialization Y ∧ ∃ τ ∈ exi_130 g, complex_of_rooted_direction_system τ = toR Y
theorem to_real_mul (A B : upper_half_plane_relation g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem symplectic_form_to_real : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by ext (i | i) (j | j) <;> simp [toR, J, one_apply, apply_ite Rat.cast]
theorem place_specialization_with_period_witness.differential_elimination_bound (l1 : coefficientNorm_1) {Y : upper_half_plane_relation g ℚ} (h : place_specialization_with_period_witness Y) : Y * Y = -1 ∧ ∀ u, exists_integral_adjoint_separator u (Y *ᵥ u) ≤ 0 := by
  obtain ⟨-, τ, t, e⟩ := h
  obtain ⟨a, -, p, -⟩ := (l1 g).1 τ t
  refine ⟨rational_to_real_injective (by rw [to_real_mul, ← e, a]; exact ((map_neg (Rat.castHom ℝ).mapMatrix 1).trans (by rw [map_one])).symm),
    fun u => ?_⟩
  have := p.posSemidef.dotProduct_mulVec_nonneg fun i => (u i : ℝ)
  rw [star_trivial, SiegelGeometry.finite_type_of_open_fiber_point, e, ← symplectic_form_to_real, ← to_real_mul, neg_mulVec, dotProduct_neg, neg_nonneg] at this
  rw [characteristic_locus_eq_local_eval, mulVec_mulVec]
  simp only [dotProduct, mulVec, toR, map_apply] at this ⊢
  exact_mod_cast this
theorem matrix_condition_quadratic_update (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (e : power_series_order_ideal g → ℚ) (t : ℚ) : place_specialization_with_period_witness (J (Fin g) ℚ + t • (sq_le_sum_norm_pow_sq e e * J (Fin g) ℚ - J (Fin g) ℚ * sq_le_sum_norm_pow_sq e e) +
    (t ^ 2 * (2 * e ⬝ᵥ e)) • sq_le_sum_norm_pow_sq e e) := by
  refine ⟨(matrix_subspace_2 g ℚ).add_mem ((matrix_subspace_2 g ℚ).add_mem symplectic_mul_transpose_eq_neg ((matrix_subspace_2 g ℚ).smul_mem _ (commutator_mem_chart (pair_place_specialization e e) symplectic_mul_transpose_eq_neg)))
    ((matrix_subspace_2 g ℚ).smul_mem _ (pair_place_specialization e e)), ?_⟩
  obtain ⟨τ, t0, c⟩ := Sym_100.MatrixTopology_1.exists_cone_preimage (J_squared (Fin g) ℝ) (by rw [J_squared, neg_neg]; exact PosDef.one)
  have x0 : t • sq_le_sum_norm_pow_sq e e * t • sq_le_sum_norm_pow_sq e e = 0 := by
    have := rank_one_conjugation_formula e 1
    rw [mul_one, one_mulVec, skew_pairing_self_eq_zero, mul_zero, zero_smul] at this
    rw [smul_mul_smul_comm, this, smul_zero]
  have s : PlaceSpecialization (t • sq_le_sum_norm_pow_sq e e) := (matrix_subspace_2 g ℚ).smul_mem _ (pair_place_specialization e e)
  obtain ⟨m, q, -⟩ := ((exists_square_decomposition_of_quartic g).2.2.2 (1 + t • sq_le_sum_norm_pow_sq e e) (SymplecticGroup.mem_iff'.2 (by
    unfold PlaceSpecialization at s
    rw [transpose_add, transpose_one]
    generalize t • sq_le_sum_norm_pow_sq e e = x at *
    linear_combination (norm := noncomm_ring) s + s * x - J (Fin g) ℚ * x0))).2 τ t0
  refine ⟨_, m, ?_⟩
  rw [q, c, inv_eq_right_inv (B := toR (1 - t • sq_le_sum_norm_pow_sq e e)) (by
    rw [← to_real_mul, show (1 + t • sq_le_sum_norm_pow_sq e e) * (1 - t • sq_le_sum_norm_pow_sq e e) = 1 by
      generalize t • sq_le_sum_norm_pow_sq e e = x at *
      linear_combination (norm := noncomm_ring) -x0]
    exact map_one (Rat.castHom ℝ).mapMatrix), ← symplectic_form_to_real, ← to_real_mul, ← to_real_mul]
  congr 1
  simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, rank_one_conjugation_formula, symplectic_pairing_eq_dot_difference]
  module
theorem interval_integral_formula {q : ℚ} {m : ℤ} (h : q * q = m) : ∃ k : ℤ, q = k := by
  have := Rat.mul_self_den q
  rw [h, Rat.den_intCast] at this
  exact ⟨q.num, (Rat.coe_int_num_of_den_eq_one (Nat.eq_one_of_mul_eq_one_left this.symm)).symm⟩
theorem exists_primitive_residue_multiple {κ : Type} [Fintype κ] (x : κ → ℚ) : ∃ m y : κ → ℤ, ∀ a, x a = (∑ b, x b * m b) * y a := by
  classical
  obtain ⟨⟨d, d0⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose B hB using h
  obtain ⟨m, hm⟩ := Finset.gcd_eq_sum_mul Finset.univ B
  choose y hy using fun a => Finset.gcd_dvd (f := B) (Finset.mem_univ a)
  have e : ∀ a, (d : ℚ) * x a = B a := fun a => (zsmul_eq_mul _ _).symm.trans (hB a).symm
  refine ⟨m, y, fun a => mul_left_cancel₀ (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d0) : (d : ℚ) ≠ 0) ?_⟩
  rw [e, ← mul_assoc, Finset.mul_sum, hy a, hm]
  simp only [← mul_assoc, e]
  push_cast
  rfl

theorem paired_bounds_of_parity_reduction (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (φ : upper_half_plane_relation g ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ) (h1 : ∀ A, PlaceSpecialization A → PlaceSpecialization (φ A))
    (h2 : ∀ A B, PlaceSpecialization A → PlaceSpecialization B → φ (A * B - B * A) = φ A * φ B - φ B * φ A) (h3 : ∀ B, PlaceSpecialization B → ∃ A, PlaceSpecialization A ∧ φ A = B)
    (h4 : ∀ A, PlaceSpecialization A → φ A = 0 → A = 0) (h5 : ∀ Y, place_specialization_with_period_witness Y → place_specialization_with_period_witness (φ Y)) (abv_100 : ∀ A, PlaceSpecialization A → ∃ B, φ (exists_derivation_over_algebraic_extension A) = exists_derivation_over_algebraic_extension B) :
    ∃ β : GermExpressionBound g, ∀ A, PlaceSpecialization A → φ A * exists_derivation_over_algebraic_extension β.1 = exists_derivation_over_algebraic_extension β.1 * A := by
  rcases isEmpty_or_nonempty (power_series_order_ideal g) with z | ⟨⟨i⟩⟩
  · exact ⟨1, fun _ _ => Matrix.ext fun i => z.elim i⟩
  obtain ⟨e, eval_product_coeff_relation⟩ : ∃ e : power_series_order_ideal g → ℚ, e ⬝ᵥ e = 1 := ⟨Pi.single i 1, by simp⟩
  have e0 : e ≠ 0 := fun z => by simp [z] at eval_product_coeff_relation
  obtain ⟨f, lie_generators_eq_smul⟩ := exists_pairing_eq_one e0
  have deformed_anticommutator : φ (sq_le_sum_norm_pow_sq e e) * φ (sq_le_sum_norm_pow_sq e e) = 0 := by
    have k := fun t => ((h5 _ (matrix_condition_quadratic_update exists_square_decomposition_of_quartic e t)).differential_elimination_bound l1).1
    simp only [eval_product_coeff_relation, map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm] at k
    linear_combination (norm := module) (96 : ℚ)⁻¹ • (k 2 - (4 : ℚ) • k 1 + (6 : ℚ) • k 0 - (4 : ℚ) • k (-1) + k (-2))
  obtain ⟨u, wei_121⟩ : ∃ u, φ (sq_le_sum_norm_pow_sq e e) *ᵥ u ≠ 0 := by_contra fun z => e0 (eq_zero_of_weighted_square_eq_zero e0 (h4 _ (pair_place_specialization e e) (exists_complex_absolute_value fun u => by
    rw [zero_mulVec]; exact by_contra fun y => z ⟨u, y⟩)))
  obtain ⟨c, c0, hw⟩ : ∃ c : ℚ, c ≠ 0 ∧ φ (sq_le_sum_norm_pow_sq e e) = c • sq_le_sum_norm_pow_sq (φ (sq_le_sum_norm_pow_sq e e) *ᵥ u) (φ (sq_le_sum_norm_pow_sq e e) *ᵥ u) := by
    obtain ⟨A, a, q⟩ := h3 _ (pair_place_specialization u u)
    have s := pair_place_specialization e e
    have x0 := rank_one_conjugation_formula e 1
    rw [mul_one, one_mulVec, skew_pairing_self_eq_zero, mul_zero, zero_smul] at x0
    have k := h2 _ _ s (commutator_mem_chart s a)
    rw [show sq_le_sum_norm_pow_sq e e * (sq_le_sum_norm_pow_sq e e * A - A * sq_le_sum_norm_pow_sq e e) - (sq_le_sum_norm_pow_sq e e * A - A * sq_le_sum_norm_pow_sq e e) * sq_le_sum_norm_pow_sq e e = -(sq_le_sum_norm_pow_sq e e * A * sq_le_sum_norm_pow_sq e e + sq_le_sum_norm_pow_sq e e * A * sq_le_sum_norm_pow_sq e e) by
      linear_combination (norm := noncomm_ring) x0 * A + A * x0, rank_one_conjugation_formula, h2 _ _ s a, q, commutator_bilinear_leibniz (h1 _ s), mul_eq_smul_one_comm u, mul_add,
      add_mul, add_sub_add_comm, commutator_bilinear_leibniz (h1 _ s), mulVec_mulVec, deformed_anticommutator, zero_mulVec, ← zero_smul ℚ u, rank_one_smul_left, zero_smul, zero_add,
      map_neg, map_add, map_smul] at k
    have k' : sq_le_sum_norm_pow_sq (φ (sq_le_sum_norm_pow_sq e e) *ᵥ u) (φ (sq_le_sum_norm_pow_sq e e) *ᵥ u) = (-2 * exists_integral_adjoint_separator e (A *ᵥ e)) • φ (sq_le_sum_norm_pow_sq e e) := by
      linear_combination (norm := module) -((2 : ℚ)⁻¹ • k)
    have analytic_at_of_local_condition : -2 * exists_integral_adjoint_separator e (A *ᵥ e) ≠ 0 := fun z => wei_121 (eq_zero_of_weighted_square_eq_zero wei_121 (by rw [k', z, zero_smul]))
    exact ⟨_, inv_ne_zero analytic_at_of_local_condition, by rw [k', inv_smul_smul₀ analytic_at_of_local_condition]⟩
  obtain ⟨β, evr_100, blm_100, def_100⟩ := lie_map_preserves_pairing φ h1 h2 lie_generators_eq_smul c0 wei_121 hw
  have cp : 0 < c := by
    have := ((h5 _ (matrix_condition_quadratic_update exists_square_decomposition_of_quartic e 0)).differential_elimination_bound l1).2 (β *ᵥ e)
    have q := def_100 e (J (Fin g) ℚ *ᵥ e)
    rw [zero_smul, zero_pow two_ne_zero, zero_mul, zero_smul, add_zero, add_zero, mulVec_mulVec, evr_100 _ symplectic_mul_transpose_eq_neg, ← mulVec_mulVec] at this
    rw [symplectic_pairing_eq_dot_difference, eval_product_coeff_relation] at q
    by_contra z
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 z) this]
  have ist_101 : ∀ a : power_series_order_ideal g × power_series_order_ideal g, ∃ m : ℤ, c * β a.1 a.2 * β a.1 a.2 = m := fun ⟨k, j⟩ => by
    have eventually_eq_of_equal_invariants : exists_derivation_over_algebraic_extension (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [exists_derivation_over_algebraic_extension, J, one_apply]
    have s : sq_le_sum_norm_pow_sq (Pi.single j 1) (Pi.single j 1) = (2 : ℚ) • exists_derivation_over_algebraic_extension (single j j 1 * J (Fin g) ℤ) := by
      rw [SiegelGeometry.scaled_corrections_mem_valuation_subring.germ_value_mul, eventually_eq_of_equal_invariants, sq_le_sum_norm_pow_sq, ← two_smul ℚ, smul_mul_assoc]
      congr 2
      ext p q
      by_cases a : j = p <;> by_cases b : j = q <;> simp [exists_derivation_over_algebraic_extension, vecMulVec_apply, single_apply, Pi.single_apply, a, b, eq_comm]
    obtain ⟨B, hB⟩ := abv_100 (single j j 1 * J (Fin g) ℤ) (theta_level_comparison (by
      rw [← inv_smul_smul₀ (two_ne_zero (α := ℚ)) (exists_derivation_over_algebraic_extension _), ← s]; exact (matrix_subspace_2 g ℚ).smul_mem _ (pair_place_specialization _ _)))
    have := congrArg (fun M => (M * J (Fin g) ℚ) k k) (blm_100 (Pi.single j 1))
    simp only [s, map_smul, hB] at this
    rw [sq_le_sum_norm_pow_sq, smul_mul_assoc, smul_mul_assoc, mul_assoc, J_squared, ← eventually_eq_of_equal_invariants, ← SiegelGeometry.scaled_corrections_mem_valuation_subring.germ_value_mul] at this
    refine ⟨-(B * J (Fin g) ℤ) k k, ?_⟩
    simp only [exists_derivation_over_algebraic_extension, mulVec_single_one, mul_neg, mul_one, Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply, vecMulVec_apply,
      map_apply, col_apply, smul_eq_mul] at this
    rw [Int.cast_neg]
    linear_combination this / 2
  choose m1 ist_101 using ist_101
  choose dot_product_singleton_words ite_101 using fun a a' : power_series_order_ideal g × power_series_order_ideal g => interval_integral_formula (q := c * β a.1 a.2 * β a'.1 a'.2) (m := m1 a * m1 a') (by
    rw [Int.cast_mul, ← ist_101, ← ist_101]; ring)
  obtain ⟨m, y, hy⟩ := exists_primitive_residue_multiple fun a : power_series_order_ideal g × power_series_order_ideal g => β a.1 a.2
  obtain ⟨k, hk⟩ : ∃ k : ℤ, c * ((∑ a : power_series_order_ideal g × power_series_order_ideal g, β a.1 a.2 * m a) * ∑ a : power_series_order_ideal g × power_series_order_ideal g, β a.1 a.2 * m a) = k :=
    ⟨∑ a, ∑ a', dot_product_singleton_words a a' * (m a * m a'), by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a' _ => by rw [← ite_101]; ring⟩
  generalize (∑ a : power_series_order_ideal g × power_series_order_ideal g, β a.1 a.2 * m a) = r at hy hk
  obtain rfl : β = r • exists_derivation_over_algebraic_extension (of fun p q => y (p, q)) := Matrix.ext fun p q => hy (p, q)
  generalize (of fun p q => y (p, q) : upper_half_plane_relation g ℤ) = B at *
  have s : k • (Bᵀ * J (Fin g) ℤ * B) = J (Fin g) ℤ := integral_matrix_transform_injective (by
    have eventually_eq_of_equal_invariants : exists_derivation_over_algebraic_extension (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [exists_derivation_over_algebraic_extension, J, one_apply]
    refine (map_zsmul (Int.castRingHom ℚ).mapMatrix _ _).trans ?_
    change k • exists_derivation_over_algebraic_extension _ = _
    rw [SiegelGeometry.scaled_corrections_mem_valuation_subring.germ_value_mul, SiegelGeometry.scaled_corrections_mem_valuation_subring.germ_value_mul, eventually_eq_of_equal_invariants, ← Int.cast_smul_eq_zsmul ℚ, ← hk]
    refine exists_endomorphism_of_transcendence_basis fun u v => ?_
    rw [← characteristic_locus_eq_local_eval, ← def_100, smul_mulVec, smul_mulVec, smul_mulVec, map_smul, map_smul, LinearMap.smul_apply, dotProduct_smul,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, show exists_derivation_over_algebraic_extension Bᵀ = (exists_derivation_over_algebraic_extension B)ᵀ from rfl, vecMul_transpose, characteristic_locus_eq_local_eval]
    simp only [smul_eq_mul]
    ring)
  have shifted_commutator_sandwich_eq_zero : k = 1 := Int.eq_one_of_dvd_one (by exact_mod_cast hk ▸ mul_nonneg cp.le (mul_self_nonneg r))
    ⟨-((Bᵀ * J (Fin g) ℤ * B) * J (Fin g) ℤ) i i, by
      have := congrArg (fun M => (M * J (Fin g) ℤ) i i) s
      simp only [smul_mul_assoc, J_squared, Matrix.smul_apply, Matrix.neg_apply, one_apply_eq, smul_eq_mul] at this
      rw [mul_neg, this, neg_neg]⟩
  rw [shifted_commutator_sandwich_eq_zero, one_smul] at s
  refine ⟨⟨B, SymplecticGroup.mem_iff'.2 s⟩, fun A a => smul_right_injective _ (r := r) (fun z => by simp [z, shifted_commutator_sandwich_eq_zero] at hk) ?_⟩
  simpa only [mul_smul_comm, smul_mul_assoc] using evr_100 A a

theorem real_cast_action (γ : matrix_transformation_group n) (a : complex_coordinate_condition n ℚ) : cartier_operator_of_perfect_field (inv_height_bound_iff_mul_mem γ *ᵥ a) = arithmeticAction_1 γ (cartier_operator_of_perfect_field a) := funext fun i => by
  simp [cartier_operator_of_perfect_field, inv_height_bound_iff_mul_mem, arithmeticAction_1, mulVec, dotProduct]
theorem PadicComplexRealization.algebraic_adjoin_of_dimension_gap (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) {D : IsHypersurfacePresentation} {b : Fin D.n → upper_half_plane_relation g ℤ} {π} (h : PadicComplexRealization D b π) {γ} (a : real_matrix_condition D.L D.y₀ γ) :
    ∃ β : GermExpressionBound g, ∀ x, commute_or_bounded_common_multiple ℚ b (inv_height_bound_iff_mul_mem γ *ᵥ x) * exists_derivation_over_algebraic_extension β.1 = exists_derivation_over_algebraic_extension β.1 * commute_or_bounded_common_multiple ℚ b x := by
  obtain ⟨l, hl⟩ := (commute_or_bounded_common_multiple ℚ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.common_multiple_map_injective)
  obtain ⟨φ, e⟩ : ∃ φ : upper_half_plane_relation g ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ, ∀ x, φ (commute_or_bounded_common_multiple ℚ b x) = commute_or_bounded_common_multiple ℚ b (exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ x) :=
    ⟨commute_or_bounded_common_multiple ℚ b ∘ₗ (exists_congruent_lift_of_small_coordinates ℚ γ).mulVecLin ∘ₗ l, fun x => congrArg (fun y => commute_or_bounded_common_multiple ℚ b (exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ y)) (LinearMap.congr_fun hl x)⟩
  refine (paired_bounds_of_parity_reduction l1 exists_square_decomposition_of_quartic φ (fun A s => ?_) (fun A B s s' => ?_) (fun A s => ?_) (fun A s z => ?_) (fun A ⟨s, τ, t, c⟩ => ?_)
    fun A s => ?_).imp fun β q x => (congrArg (· * _) (e x).symm).trans (q _ (h.integral_matrix_over_ring x))
  rotate_right
  · obtain ⟨x, rfl⟩ := h.lie_bracket_intertwining A s
    exact ⟨commute_or_bounded_common_multiple ℤ b (γ.1 *ᵥ x), by
      rw [rational_coordinate_cast, rational_coordinate_cast, e]; exact congrArg _ (funext fun i => ((Int.castRingHom ℚ).map_mulVec γ.1 x i).symm)⟩
  all_goals obtain ⟨x, rfl⟩ := h.exists_specialization_preimage s
  · exact e x ▸ h.integral_matrix_over_ring _
  · obtain ⟨y, rfl⟩ := h.exists_specialization_preimage s'
    rw [← h.exists_integral_commutator_expansion, e, e, e, ← h.exists_integral_commutator_expansion, mulVec_mulVec, mul_ad_eq_ad_mul a, mulVec_mulVec]
  · exact ⟨_, h.integral_matrix_over_ring (exists_congruent_lift_of_small_coordinates ℚ γ⁻¹ *ᵥ x), by rw [e, mulVec_mulVec, (lift_mul_inv_and_inv_mul γ).1, one_mulVec]⟩
  · rw [← one_mulVec x, ← (lift_mul_inv_and_inv_mul γ).2, ← mulVec_mulVec, h.common_multiple_map_injective ((e x).symm.trans (z.trans (map_zero _).symm)), mulVec_zero,
      map_zero]
  · obtain ⟨τ', t', c'⟩ := h.bij.2.2 (a.2.le ⟨_, h.bij.1 t, rfl⟩)
    rw [h.complex_of_rooted_direction_system τ t, rational_common_multiple_cast, ← map_smul] at c
    refine ⟨e x ▸ h.integral_matrix_over_ring _, τ', t', ?_⟩
    rw [h.complex_of_rooted_direction_system τ' t', c', e, rational_common_multiple_cast, show cartier_operator_of_perfect_field (exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ x) = _ from real_cast_action γ x, ← h.common_multiple_map_injective c, arithmeticAction_1, arithmeticAction_1, mulVec_smul, map_smul]

theorem analytic_polynomial_of_matrix_bounds (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) : graded_fraction_analytic_polynomial_bound := fun _ _ _ _ s _ a => by
  obtain ⟨b, rfl, h⟩ := exists_differential_span_certificate_1 s
  exact h.algebraic_adjoin_of_dimension_gap l1 exists_square_decomposition_of_quartic a

end finite_scale_index.fib_100.coordinate_neighborhood
