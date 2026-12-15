import P.CubicSplittingBound_M23170
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
variable {i j i' j' : Fin n} {m m' : ℤ} {ν ν' ρ v : Fin l → ℤ} {Λ : IntegralLieBracketBasis l}

abbrev period_endomorphism_algebra (l : ℕ) := Module.End ℤ (Fin l → ℤ)
def cusp_norm_bounds (v ν : Fin l → ℤ) : period_endomorphism_algebra l where
  toFun w := w - (w ⬝ᵥ ν) • v
  map_add' a b := by rw [add_dotProduct, add_smul]; abel
  map_smul' c a := by rw [smul_dotProduct, RingHom.id_apply, smul_sub, smul_assoc]
theorem cusp_projection_eq (v ν w : Fin l → ℤ) : cusp_norm_bounds v ν w = w - (w ⬝ᵥ ν) • v := rfl
theorem dot_product_reflection (v ν w μ : Fin l → ℤ) : cusp_norm_bounds v ν w ⬝ᵥ μ = w ⬝ᵥ μ - w ⬝ᵥ ν * v ⬝ᵥ μ := by rw [cusp_projection_eq, sub_dotProduct, smul_dotProduct, smul_eq_mul]
theorem InvariantPolynomialCorrespondence.commute_or_bounded_common_multiple (c : InvariantPolynomialCorrespondence H i j m ν) (w) : cusp_norm_bounds (H.wt i) ν (cusp_norm_bounds (H.wt i) ν w) = w := by
  rw [cusp_projection_eq _ _ (cusp_norm_bounds _ _ _), dot_product_reflection, c.two, cusp_projection_eq]; module
theorem InvariantPolynomialCorrespondence.cusp_norm_mul_self (c : InvariantPolynomialCorrespondence H i j m ν) : cusp_norm_bounds (H.wt i) ν * cusp_norm_bounds (H.wt i) ν = 1 := LinearMap.ext c.commute_or_bounded_common_multiple
theorem InvariantPolynomialCorrespondence.real_imag_entry_realizations (c : InvariantPolynomialCorrespondence H i j m ν) : cusp_norm_bounds (H.wt i) ν (H.wt i) = -H.wt i := by rw [cusp_projection_eq, c.two]; module
theorem InvariantPolynomialCorrespondence.symm (c : InvariantPolynomialCorrespondence H i j m ν) : InvariantPolynomialCorrespondence H j i m (-ν) :=
  ⟨(add_comm _ _).trans c.adj_100, c.ne, by rw [dotProduct_neg, c.deriv_eq_sub_base_value, neg_neg], by
    rw [← neg_sub, smul_neg, c.exists_integral_commutator_expansion, ← smul_neg, diagonal_neg]; simp only [dotProduct_neg],
    fun a => by have := c.norm_sq_mul_pow_le_sum_of_squares a; rw [dotProduct_neg]; omega, fun k => by
      simp only [dotProduct_neg, neg_mul, Finset.sum_neg_distrib, mul_neg, c.form, neg_sq, c.exi_106, Pi.neg_apply]⟩
theorem InvariantPolynomialCorrespondence.derivation_residue_set (c : InvariantPolynomialCorrespondence H i j m ν) : cusp_norm_bounds (H.wt j) (-ν) = cusp_norm_bounds (H.wt i) ν := LinearMap.ext fun w => by
  rw [cusp_projection_eq, cusp_projection_eq, c.exi_106, dotProduct_neg, neg_smul_neg]
theorem add_weight_mem_range_of_column_ne_zero {M : transform_compatible n R} (h : M ∈ HomogeneousMonomialCircuit H R {v}) {b} (e : M *ᵥ Pi.single b 1 ≠ 0) : H.wt b + v ∈ Set.range H.wt := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 e
  exact ⟨a, by_contra fun f => ha (by simpa using h a b fun g => f (sub_eq_iff_eq_add'.1 g))⟩
variable (H Λ ρ) in
def AlgebraicCoordinateData (v : Fin l → ℤ) : Prop := v ∈ Set.range H.wt ∧ v ∈ Λ ∧ 0 < v ⬝ᵥ ρ
variable (H Λ ρ) in
def lie_subalgebra_condition (v : Fin l → ℤ) : Prop := AlgebraicCoordinateData H ρ Λ v ∧ ∀ a b, AlgebraicCoordinateData H ρ Λ a → AlgebraicCoordinateData H ρ Λ b → v ≠ a + b
variable (H) in
def configuration_set (p : (Fin l → ℤ) → Prop) : Set (period_endomorphism_algebra l) := {ω | ∃ i j m ν, InvariantPolynomialCorrespondence H i j m ν ∧ p (H.wt i) ∧ ω = cusp_norm_bounds (H.wt i) ν}
variable (H Λ) in
def wronskian_linear_combination_eventually : Submonoid (period_endomorphism_algebra l) := .closure (configuration_set H (· ∈ Λ))
theorem cusp_norm_mem_wronskian (c : InvariantPolynomialCorrespondence H i j m ν) (h : H.wt i ∈ Λ) : cusp_norm_bounds (H.wt i) ν ∈ wronskian_linear_combination_eventually H Λ := Submonoid.subset_closure ⟨i, j, m, ν, c, h, rfl⟩
theorem presentation_bound_wronskian : wronskian_linear_combination_eventually H Λ ≤ compatible_presentation_maps (wronskian_linear_combination_eventually H Λ) := Submonoid.closure_le.2 (by rintro _ ⟨i, j, m, ν, c, h, rfl⟩; exact ⟨_, cusp_norm_mem_wronskian c h, c.cusp_norm_mul_self, c.cusp_norm_mul_self⟩)
theorem AlgebraicCoordinateData.prime_power_window_not (h : AlgebraicCoordinateData H ρ Λ v) (h' : AlgebraicCoordinateData H ρ Λ (-v)) : False := by
  have := h.2.2; have := h'.2.2; rw [neg_dotProduct] at this; omega
theorem AlgebraicCoordinateData.eval_ne_zero_iff_eventually (h : AlgebraicCoordinateData H ρ Λ v) : v ≠ 0 := fun e => by simpa [e] using h.2.2
theorem weight_dot_induction {p : (Fin l → ℤ) → Prop} (h : ∀ v, AlgebraicCoordinateData H ρ Λ v → (∀ w, AlgebraicCoordinateData H ρ Λ w → w ⬝ᵥ ρ < v ⬝ᵥ ρ → p w) → p v)
    (wed_100 : AlgebraicCoordinateData H ρ Λ v) : p v := by
  induction e : (v ⬝ᵥ ρ).toNat using Nat.strong_induction_on generalizing v with
  | _ k ih => exact h v wed_100 fun w a b => ih _ (by have := a.2.2; omega) a rfl
theorem con_100 (h : ∀ a, lie_subalgebra_condition H ρ Λ a → a ⬝ᵥ ν ≤ 0) (wed_100 : AlgebraicCoordinateData H ρ Λ v) : v ⬝ᵥ ν ≤ 0 :=
  weight_dot_induction (p := fun v => v ⬝ᵥ ν ≤ 0) (fun v a ih => by_contra fun e => e (h v ⟨a, by
    rintro b c d f rfl
    have := d.2.2; have := f.2.2; have := ih b d; have := ih c f
    rw [add_dotProduct] at *
    omega⟩)) wed_100

variable (σ : Std H) {ω : period_endomorphism_algebra l}
include σ
theorem Std.exists_basis_with_residue_control (c : InvariantPolynomialCorrespondence H i j m ν) (wed_100 : v ∈ Set.range H.wt) (h : 0 < v ⬝ᵥ ν) :
    v - H.wt i ∈ Set.range H.wt ∧ cusp_norm_bounds (H.wt i) ν v ∈ Set.range H.wt := by
  obtain ⟨b, rfl⟩ := wed_100
  have m0 : (m / 2 : ℝ) ≠ 0 := by simpa using c.ne
  have s := single_mem_weight_space (H := H) (R := ℝ) (ν := ν) b
  have evr_100 := c.exists_uniform_witnesses σ.paired_bounds_of_standard_representation (μ := m / 2) (by ring) s
  have blm_100 := c.exists_uniform_witnesses σ.paired_bounds_of_standard_representation (μ := m / 2) (by ring) (adjoint_mem_shifted_weight_space s c.deriv_eq_sub_base_value)
  rw [c.z (adjoint_mem_shifted_weight_space s c.two) (by omega), mulVec_zero, zero_add] at evr_100
  have e := ad_single_mem_homogeneous_circuit (H := H) (R := ℝ) (S := {H.wt j}) rfl
  have n1 : ad H.L ℝ (Pi.single j 1) *ᵥ Pi.single b 1 ≠ 0 := fun f => by
    rw [f, mulVec_zero] at evr_100
    simpa [m0, h.ne'] using congrFun evr_100 b
  have power_growth_estimate_of_le_pow := add_weight_mem_range_of_column_ne_zero e n1
  rw [c.exi_106, ← sub_eq_add_neg] at power_growth_estimate_of_le_pow
  refine ⟨power_growth_estimate_of_le_pow, ?_⟩
  obtain f | f : H.wt b ⬝ᵥ ν = 1 ∨ H.wt b ⬝ᵥ ν = 2 := by have := c.norm_sq_mul_pow_le_sum_of_squares b; omega
  · rwa [cusp_projection_eq, f, one_smul]
  · rw [cusp_projection_eq, f, two_smul, sub_eq_add_neg, neg_add, ← c.exi_106]
    refine add_weight_mem_range_of_column_ne_zero (mul_mem_homogeneous_circuit e e (by rintro _ rfl _ rfl; rfl)) fun g => ?_
    rw [evr_100, mulVec_mulVec _ (ad H.L ℝ (Pi.single j 1)) (ad H.L ℝ (Pi.single j 1)), g, f, mulVec_smul, mulVec_zero, ← add_smul,
      eq_comm, smul_eq_zero] at blm_100
    exact blm_100.elim (fun t => m0 (by push_cast at t; linarith)) n1
theorem Std.weight_reflection_mem (c : InvariantPolynomialCorrespondence H i j m ν) (wed_100 : v ∈ Set.range H.wt) : cusp_norm_bounds (H.wt i) ν v ∈ Set.range H.wt := by
  rcases lt_trichotomy 0 (v ⬝ᵥ ν) with h | h | h
  exacts [(σ.exists_basis_with_residue_control c wed_100 h).2, by rwa [cusp_projection_eq, ← h, zero_smul, sub_zero], c.derivation_residue_set ▸ (σ.exists_basis_with_residue_control c.symm wed_100 (by simpa using h)).2]
theorem Std.neg_mem_weight_range (wed_100 : v ∈ Set.range H.wt) : -v ∈ Set.range H.wt := by
  obtain ⟨b, rfl⟩ := wed_100; exact (σ.adj_100 b).imp fun _ h => eq_neg_of_add_eq_zero_right h.1
theorem Std.weight_range_and_lattice_congruence (h : ω ∈ wronskian_linear_combination_eventually H Λ) : (∀ v ∈ Set.range H.wt, ω v ∈ Set.range H.wt) ∧ ∀ v, ω v - v ∈ Λ := by
  induction h using Submonoid.closure_induction with
  | one => exact ⟨fun _ a => a, fun v => by simp⟩
  | mul a b _ _ ha hb => exact ⟨fun v c => ha.1 _ (hb.1 v c), fun v => by simpa using add_mem (ha.2 (b v)) (hb.2 v)⟩
  | mem a h =>
    obtain ⟨i, j, m, ν, c, h, rfl⟩ := h
    exact ⟨fun _ => σ.weight_reflection_mem c, fun v => by rw [cusp_projection_eq, sub_sub_cancel_left]; exact neg_mem (zsmul_mem h _)⟩
theorem Std.weyl_action_preserves_lattice (h : ω ∈ wronskian_linear_combination_eventually H Λ) (wed_100 : v ∈ Λ) : ω v ∈ Λ := by simpa using add_mem ((σ.weight_range_and_lattice_congruence h).2 v) wed_100
theorem Std.dot_eq_of_eq_on_weights (h : ∀ v ∈ Set.range H.wt, ω v ⬝ᵥ ν' = v ⬝ᵥ ν) (v) : ω v ⬝ᵥ ν' = v ⬝ᵥ ν := by
  rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_dotProduct, smul_dotProduct, h _ (σ.base.1 k)]
theorem Std.conj' {ω' : period_endomorphism_algebra l} (h : ∀ v ∈ Set.range H.wt, ω v ∈ Set.range H.wt) (h' : ∀ v ∈ Set.range H.wt, ω' v ∈ Set.range H.wt)
    (k : ω' * ω = 1) (c : InvariantPolynomialCorrespondence H i j m ν) (c' : InvariantPolynomialCorrespondence H i' j' m' ν') (e : H.wt i' = ω (H.wt i)) :
    ω * cusp_norm_bounds (H.wt i) ν = cusp_norm_bounds (H.wt i') ν' * ω := by
  have s : ∀ d, ∀ v ∈ Set.range H.wt, ω v ⬝ᵥ ν' - v ⬝ᵥ ν = d → v - d • H.wt i ∈ Set.range H.wt ∧
      ω (v - d • H.wt i) ⬝ᵥ ν' - (v - d • H.wt i) ⬝ᵥ ν = d := fun d v a b => ⟨by
    have := h' _ (σ.weight_reflection_mem c' (h _ (σ.weight_reflection_mem c a)))
    rwa [show cusp_norm_bounds (H.wt i') ν' (ω (cusp_norm_bounds (H.wt i) ν v)) = ω (v - d • H.wt i) by
      simp only [cusp_projection_eq, map_sub, map_smul, ← e, sub_dotProduct, smul_dotProduct, c'.two, ← b, smul_eq_mul]
      module, ← Module.End.mul_apply, k] at this, by simp only [map_sub, map_smul, ← e, sub_dotProduct, smul_dotProduct, c.two, c'.two, smul_eq_mul]; omega⟩
  refine LinearMap.ext fun v => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, cusp_projection_eq, cusp_projection_eq, map_sub, map_smul, ← e, σ.dot_eq_of_eq_on_weights (ω := ω) (ν := ν) (ν' := ν') ?_ v]
  rintro _ ⟨b, rfl⟩
  obtain ⟨a1, a2⟩ := s _ _ ⟨b, rfl⟩ rfl
  obtain ⟨a3, le_one_sub_inv_mul⟩ := s _ _ a1 a2
  obtain ⟨⟨a, iterate_two_pow_le_ack⟩, -⟩ := s _ _ a3 le_one_sub_inv_mul
  have := c.norm_sq_mul_pow_le_sum_of_squares b
  have := c.norm_sq_mul_pow_le_sum_of_squares a
  simp only [iterate_two_pow_le_ack, sub_dotProduct, smul_dotProduct, c.two, smul_eq_mul] at this
  omega
theorem Std.conj (h : ω ∈ wronskian_linear_combination_eventually H Λ) (c : InvariantPolynomialCorrespondence H i j m ν) (c' : InvariantPolynomialCorrespondence H i' j' m' ν') (e : H.wt i' = ω (H.wt i)) :
    ω * cusp_norm_bounds (H.wt i) ν = cusp_norm_bounds (H.wt i') ν' * ω :=
  let ⟨_, a, _, b⟩ := presentation_bound_wronskian h; σ.conj' (σ.weight_range_and_lattice_congruence h).1 (σ.weight_range_and_lattice_congruence a).1 b c c' e
theorem Std.bounded_generated_family_transfer (wed_100 : AlgebraicCoordinateData H ρ Λ v) : ∃ i j m ν, InvariantPolynomialCorrespondence H i j m ν ∧ lie_subalgebra_condition H ρ Λ (H.wt i) ∧ 0 < v ⬝ᵥ ν := by
  obtain ⟨b, rfl⟩ := wed_100.1
  obtain ⟨_, _, μ, d⟩ := σ.lie_compatible_of_orthogonal_splitting wed_100.eval_ne_zero_iff_eventually
  by_contra! e
  refine absurd (d.two ▸ con_100 (ν := μ) ?_ wed_100) (by norm_num)
  rintro a h
  obtain ⟨i, rfl⟩ := h.1.1
  obtain ⟨j, m, ν, c⟩ := σ.lie_compatible_of_orthogonal_splitting h.1.eval_ne_zero_iff_eventually
  have a1 := c.weight_pairing_identity μ
  rw [Finset.sum_congr rfl fun a _ => mul_comm _ _, d.weight_pairing_identity] at a1
  exact nonpos_of_mul_nonpos_right (a1 ▸ mul_nonpos_of_nonneg_of_nonpos d.localized_indicator_weight_sub_eq.le (e i j m ν c h)) c.localized_indicator_weight_sub_eq

variable (r : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i ⬝ᵥ ρ ≠ 0)
include r
theorem Std.exi_200 (wed_100 : v ∈ Set.range H.wt) (h : v ∈ Λ) (h0 : v ≠ 0) : AlgebraicCoordinateData H ρ Λ v ∨ AlgebraicCoordinateData H ρ Λ (-v) := by
  obtain ⟨b, rfl⟩ := wed_100
  exact (r b h0 h).lt_or_gt.symm.imp (fun a => ⟨⟨b, rfl⟩, h, a⟩) fun a => ⟨σ.neg_mem_weight_range ⟨b, rfl⟩, neg_mem h, by simpa using a⟩
theorem Std.positive_root_image_up_to_sign (h : ω ∈ wronskian_linear_combination_eventually H Λ) (wed_100 : AlgebraicCoordinateData H ρ Λ v) : AlgebraicCoordinateData H ρ Λ (ω v) ∨ AlgebraicCoordinateData H ρ Λ (-ω v) :=
  σ.exi_200 r ((σ.weight_range_and_lattice_congruence h).1 v wed_100.1) (σ.weyl_action_preserves_lattice h wed_100.2.1) fun e => let ⟨ω', _, _, b⟩ := presentation_bound_wronskian h
    wed_100.eval_ne_zero_iff_eventually ((LinearMap.congr_fun b v).symm.trans (by rw [Module.End.mul_apply, e, map_zero]))
theorem Std.coordinate_data_of_weight_reduction (c : InvariantPolynomialCorrespondence H i j m ν) (s : lie_subalgebra_condition H ρ Λ (H.wt i)) (wed_100 : AlgebraicCoordinateData H ρ Λ v) (e : v ≠ H.wt i) : AlgebraicCoordinateData H ρ Λ (cusp_norm_bounds (H.wt i) ν v) := by
  refine (σ.positive_root_image_up_to_sign r (cusp_norm_mem_wronskian c s.1.2.1) wed_100).resolve_right fun h => ?_
  have d : 0 < v ⬝ᵥ ν := by
    have := h.2.2
    rw [neg_dotProduct, dot_product_reflection] at this
    exact pos_of_mul_pos_left (b := H.wt i ⬝ᵥ ρ) (by have := wed_100.2.2; omega) s.1.2.2.le
  have k := (σ.exi_200 r (σ.exists_basis_with_residue_control c wed_100.1 d).1 (sub_mem wed_100.2.1 s.1.2.1) (sub_ne_zero.2 e)).resolve_right fun k => s.2 _ _ wed_100 k (by abel)
  obtain ⟨b, rfl⟩ := wed_100.1
  obtain f | f : H.wt b ⬝ᵥ ν = 1 ∨ H.wt b ⬝ᵥ ν = 2 := by have := c.norm_sq_mul_pow_le_sum_of_squares b; omega
  · exact k.prime_power_window_not (by rwa [cusp_projection_eq, f, one_smul] at h)
  · exact s.2 _ _ k h (by rw [cusp_projection_eq, f]; module)
theorem Std.arithmetic_projector_induction {p : (Fin l → ℤ) → Prop} (hs : ∀ v, lie_subalgebra_condition H ρ Λ v → p v) (hr : ∀ i j m ν, InvariantPolynomialCorrespondence H i j m ν → lie_subalgebra_condition H ρ Λ (H.wt i) →
    ∀ v, AlgebraicCoordinateData H ρ Λ v → p v → p (cusp_norm_bounds (H.wt i) ν v)) (wed_100 : AlgebraicCoordinateData H ρ Λ v) : p v := weight_dot_induction (fun v a ih => by
  obtain ⟨i, j, m, ν, c, s, d⟩ := σ.bounded_generated_family_transfer a
  by_cases e : v = H.wt i
  · exact hs v (e ▸ s)
  · have := σ.coordinate_data_of_weight_reduction r c s a e
    exact c.commute_or_bounded_common_multiple v ▸ hr i j m ν c s _ this (ih _ this (by rw [dot_product_reflection]; exact sub_lt_self _ (mul_pos d s.1.2.2)))) wed_100
theorem Std.wronskian_eq_configuration_closure : wronskian_linear_combination_eventually H Λ = .closure (configuration_set H (lie_subalgebra_condition H ρ Λ)) := by
  refine le_antisymm (Submonoid.closure_le.2 ?_) (Submonoid.closure_mono fun _ ⟨i, j, m, ν, c, s, e⟩ => ⟨i, j, m, ν, c, s.1.2.1, e⟩)
  have k := fun v => σ.arithmetic_projector_induction r (v := v) (p := fun v => ∀ i j m ν, InvariantPolynomialCorrespondence H i j m ν → H.wt i = v → cusp_norm_bounds (H.wt i) ν ∈
      Submonoid.closure (configuration_set H (lie_subalgebra_condition H ρ Λ))) (fun v s i j m ν c e => Submonoid.subset_closure ⟨i, j, m, ν, c, e ▸ s, rfl⟩) (by
    intro i j m ν c s v a ih i' j' m' ν' c' e
    obtain ⟨b, rfl⟩ := a.1
    obtain ⟨_, _, _, d⟩ := σ.lie_compatible_of_orthogonal_splitting a.eval_ne_zero_iff_eventually
    have t : _ ∈ Submonoid.closure (configuration_set H (lie_subalgebra_condition H ρ Λ)) := Submonoid.subset_closure ⟨i, j, m, ν, c, s, rfl⟩
    have := mul_mem (mul_mem t (ih _ _ _ _ d rfl)) t
    rwa [σ.conj (cusp_norm_mem_wronskian c s.1.2.1) d c' e, mul_assoc, c.cusp_norm_mul_self, mul_one] at this)
  rintro _ ⟨i, j, m, ν, c, h, rfl⟩
  exact (σ.exi_200 r ⟨i, rfl⟩ h c.specialize_at_vanishing_parameter).elim (fun a => k _ a _ _ _ _ c rfl) fun a => c.derivation_residue_set ▸ k _ a _ _ _ _ c.symm c.exi_106
theorem Std.smooth_exterior_expression {L : List (period_endomorphism_algebra l)} (h : ∀ s ∈ L, s ∈ configuration_set H (lie_subalgebra_condition H ρ Λ)) : L.prod ∈ wronskian_linear_combination_eventually H Λ :=
  σ.wronskian_eq_configuration_closure r ▸ list_prod_mem fun s a => Submonoid.subset_closure (h s a)
theorem Std.exists_coordinate_basis_extension (c : InvariantPolynomialCorrespondence H i j m ν) (s : lie_subalgebra_condition H ρ Λ (H.wt i)) (L : List (period_endomorphism_algebra l)) (h : ∀ s ∈ L, s ∈ configuration_set H (lie_subalgebra_condition H ρ Λ))
    (e : AlgebraicCoordinateData H ρ Λ (-L.prod (H.wt i))) :
    ∃ L' : List (period_endomorphism_algebra l), (∀ s ∈ L', s ∈ configuration_set H (lie_subalgebra_condition H ρ Λ)) ∧ L'.length < L.length ∧ L'.prod = L.prod * cusp_norm_bounds (H.wt i) ν := by
  induction L with
  | nil => exact (s.1.prime_power_window_not e).elim
  | cons t L ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    rcases σ.positive_root_image_up_to_sign r (σ.smooth_exterior_expression r h2) s.1 with a | a
    · obtain ⟨i', j', m', ν', c', s', rfl⟩ := h1
      exact ⟨L, h2, by simp, by rw [List.prod_cons, mul_assoc, σ.conj (σ.smooth_exterior_expression r h2) c c'
        (by_contra fun f => (σ.coordinate_data_of_weight_reduction r c' s' a (Ne.symm f)).prime_power_window_not e), ← mul_assoc, c'.cusp_norm_mul_self, one_mul]⟩
    · obtain ⟨L', a1, a2, a3⟩ := ih h2 a
      exact ⟨t :: L', List.forall_mem_cons.2 ⟨h1, a1⟩, by simpa, by simp [a3, mul_assoc]⟩
theorem Std.weyl_induction {p : period_endomorphism_algebra l → Prop} (h1 : p 1) (hs : ∀ ω ∈ wronskian_linear_combination_eventually H Λ, ∀ i j m ν, InvariantPolynomialCorrespondence H i j m ν → lie_subalgebra_condition H ρ Λ (H.wt i) →
    AlgebraicCoordinateData H ρ Λ (ω (H.wt i)) → p ω → p (ω * cusp_norm_bounds (H.wt i) ν)) (h : ω ∈ wronskian_linear_combination_eventually H Λ) : p ω := by
  obtain ⟨L, a, rfl⟩ := Submonoid.exists_list_of_mem_closure ((σ.wronskian_eq_configuration_closure r).le h)
  clear h
  induction e : L.length using Nat.strong_induction_on generalizing L with
  | _ k ih =>
    obtain rfl | ⟨L, t, rfl⟩ := L.eq_nil_or_concat'
    · exact h1
    obtain ⟨i, j, m, ν, c, s, rfl⟩ := a t (by simp)
    have b := fun s h => a s (List.mem_append_left _ h)
    rw [List.prod_append, List.prod_singleton]
    rw [List.length_append, List.length_singleton] at e
    rcases σ.positive_root_image_up_to_sign r (σ.smooth_exterior_expression r b) s.1 with d | d
    · exact hs _ (σ.smooth_exterior_expression r b) i j m ν c s d (ih _ (by omega) L b rfl)
    · obtain ⟨L', a1, a2, a3⟩ := σ.exists_coordinate_basis_extension r c s L b d
      exact a3 ▸ ih _ (by omega) L' a1 rfl
theorem Std.eventually_wronskian_vanishing (d : ∀ v, AlgebraicCoordinateData H ρ Λ v → 0 ≤ v ⬝ᵥ ν) (h : ω ∈ wronskian_linear_combination_eventually H Λ) :
    (∀ v, AlgebraicCoordinateData H ρ Λ v → 0 ≤ ω v ⬝ᵥ ν) → ω ∈ wronskian_linear_combination_eventually H (homogeneous_pullback_vanishing Λ ν) :=
  σ.weyl_induction r (p := fun ω => (∀ v, AlgebraicCoordinateData H ρ Λ v → 0 ≤ ω v ⬝ᵥ ν) → ω ∈ wronskian_linear_combination_eventually H (homogeneous_pullback_vanishing Λ ν))
    (fun _ => one_mem _) (fun ω a i j m μ c s b ih k => by
      obtain ⟨i', e⟩ := b.1
      obtain ⟨_, _, _, c'⟩ := σ.lie_compatible_of_orthogonal_splitting (i := i') (e ▸ b.eval_ne_zero_iff_eventually)
      have z : H.wt i' ⬝ᵥ ν = 0 := by
        have := d _ b; have := k _ s.1
        rw [Module.End.mul_apply, c.real_imag_entry_realizations, map_neg, neg_dotProduct] at this
        rw [e]; omega
      rw [σ.conj a c c' e] at k ⊢
      exact mul_mem (cusp_norm_mem_wronskian c' ⟨e ▸ b.2.1, z⟩) (ih fun v f => by simpa [dot_product_reflection, z] using k v f)) h
theorem Std.invariant_pairing_unique (d : ∀ v, AlgebraicCoordinateData H ρ Λ v → 0 ≤ v ⬝ᵥ ν) (d' : ∀ v, AlgebraicCoordinateData H ρ Λ v → 0 ≤ v ⬝ᵥ ν') (h : ω ∈ wronskian_linear_combination_eventually H Λ) :
    (∀ v, ω v ⬝ᵥ ν' = v ⬝ᵥ ν) → ν' = ν :=
  σ.weyl_induction r (p := fun ω => (∀ v, ω v ⬝ᵥ ν' = v ⬝ᵥ ν) → ν' = ν) (fun k => funext fun s => by simpa using k (Pi.single s 1))
    (fun ω a i j m μ c s b ih k => ih fun v => by
      have h1 := d' _ b; have h2 := d _ s.1; have h3 := k (H.wt i); have h4 := k (cusp_norm_bounds (H.wt i) μ v)
      rw [Module.End.mul_apply, c.real_imag_entry_realizations, map_neg, neg_dotProduct] at h3
      rw [Module.End.mul_apply, c.commute_or_bounded_common_multiple, dot_product_reflection, show H.wt i ⬝ᵥ ν = 0 by omega] at h4
      omega) h
theorem Std.positive_system_stabilizer_trivial (h : ω ∈ wronskian_linear_combination_eventually H Λ) : (∀ v, AlgebraicCoordinateData H ρ Λ v → AlgebraicCoordinateData H ρ Λ (ω v)) → ω = 1 :=
  σ.weyl_induction r (p := fun ω => (∀ v, AlgebraicCoordinateData H ρ Λ v → AlgebraicCoordinateData H ρ Λ (ω v)) → ω = 1) (fun _ => rfl)
    (fun ω _ i j m μ c s b _ k => (b.prime_power_window_not (by simpa [c.real_imag_entry_realizations] using k _ s.1)).elim) h

end finite_scale_index.growth_subalgebra
