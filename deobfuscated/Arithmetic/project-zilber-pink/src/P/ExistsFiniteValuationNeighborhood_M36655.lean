import P.ExistsRationalShiftDiagonal_M07258
import P.DifferentialHeightData_M96404

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.M
open Matrix Filter Topology finite_scale_index.L finite_scale_index.E finite_scale_index.E.comm_ring_condition
variable {r : ℕ} [Fact r.Prime] {D : IsHypersurfacePresentation} {Z : complex_coordinate_condition D.n ℚ_[r]}

theorem commutator_mem_automorphy_submodule {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℚ_[r] 𝔸] {G : Submonoid 𝔸} {X Y : 𝔸} (b : has_normalized_inverse_data G) (h : automorphy_factor_submodule r G X) (h' : automorphy_factor_submodule r G Y) :
    automorphy_factor_submodule r G (X * Y - Y * X) := by
  choose k shifted_commutator_sandwich_eq_zero a a1 a2 using fun i : ℕ => ((eventually_ge_atTop i).and (h (1 / (i + 1)) Nat.one_div_pos_of_nat)).exists
  choose g g1 g2 lift_compatibility_of_intertwining using fun i => (b _ (a1 i)).2
  have ta : Tendsto a atTop (𝓝 X) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun i => (a2 i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have tg : Tendsto g atTop (𝓝 1) := tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (g := fun i => ‖(r : ℚ_[r]) ^ k i • a i‖)
    (fun _ => norm_nonneg _) (fun i => by
      rw [← g2 i, add_mul, one_mul, sub_add_cancel_left, norm_neg]; exact galois_valuation_estimate (b _ (g1 i)).1 _)
    (by simpa using (((weight_lt_of_forall_direction_lt (l := r)).comp (tendsto_atTop_mono shifted_commutator_sandwich_eq_zero tendsto_id)).smul ta).norm))
  refine automorphy_factor_submodule.ofl_100.mem_of_tendsto (mul_one (X * Y - Y * X) ▸ ((ta.mul_const Y).sub (ta.const_mul Y)).mul tg) (.of_forall fun i => ?_)
  have := (comm_ring_condition.sum_eval_partial_derivatives r G).smul_mem ((r : ℚ_[r]) ^ k i)⁻¹ ((comm_ring_condition.sum_eval_partial_derivatives r G).sub_mem (h'.conj b (a1 i) (g1 i) (g2 i)) h')
  rwa [show (1 + (r : ℚ_[r]) ^ k i • a i) * Y * g i - Y = (r : ℚ_[r]) ^ k i • ((a i * Y - Y * a i) * g i) by
    rw [← smul_mul_assoc, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    linear_combination (norm := noncomm_ring) Y * g2 i, inv_smul_smul₀ (pow_ne_zero _ analytic_at_of_local_condition)] at this
theorem exists_continuous_ad_exp_remainder (h : IsNilpotent (ad D.L ℚ_[r] Z)) : ∃ a : ℚ_[r] → transform_compatible D.n ℚ_[r], Continuous a ∧ a 0 = ad D.L _ Z ∧
    ∀ t, definable_of_reindexed_polynomials D (t • Z) = 1 + t • a t := by
  obtain ⟨N, e⟩ := h
  refine ⟨fun t => ∑ m ∈ Finset.range (N + 1), t ^ m • ((m + 1).factorial : ℚ)⁻¹ • ad D.L _ Z ^ (m + 1), by fun_prop,
    by simp [Finset.sum_range_succ'], fun t => ?_⟩
  rw [definable_of_reindexed_polynomials, ad_smul_of_comm_ring, IsNilpotent.exp_eq_sum (k := N + 2) (by rw [smul_pow, pow_add _ N, pow_add _ N, e, zero_mul, smul_zero]),
    Finset.sum_range_succ', add_comm, Finset.smul_sum]
  exact congrArg₂ _ (by simp) (Finset.sum_congr rfl fun m _ => by rw [smul_pow, smul_comm, smul_smul t, pow_succ' t])
theorem exp_mul_exp_neg_1 (h : IsNilpotent (ad D.L ℚ_[r] Z)) : definable_of_reindexed_polynomials D Z * definable_of_reindexed_polynomials D (-Z) = 1 := by rw [definable_of_reindexed_polynomials, definable_of_reindexed_polynomials, ad_neg_2]; exact h.exp_mul_exp_neg_self
theorem nilpotent_ad_smul (h : IsNilpotent (ad D.L ℚ_[r] Z)) (t : ℚ_[r]) : IsNilpotent (ad D.L _ (t • Z)) := ad_smul_of_comm_ring t Z ▸ h.smul t
def nilpotent_ad_exp (h : IsNilpotent (ad D.L ℚ_[r] Z)) (t : ℚ_[r]) : GL (Fin D.n) ℚ_[r] :=
  ⟨definable_of_reindexed_polynomials D (t • Z), definable_of_reindexed_polynomials D (-(t • Z)), exp_mul_exp_neg_1 (nilpotent_ad_smul h t), mul_eq_one_comm.1 (exp_mul_exp_neg_1 (nilpotent_ad_smul h t))⟩
theorem nilpotent_ad_exp_continuous_and_zero (h : IsNilpotent (ad D.L ℚ_[r] Z)) : Continuous (nilpotent_ad_exp h) ∧ nilpotent_ad_exp h 0 = 1 := by
  obtain ⟨a, c, -, e⟩ := exists_continuous_ad_exp_remainder h
  have : Continuous fun t : ℚ_[r] => definable_of_reindexed_polynomials D (t • Z) := by simp only [e]; fun_prop
  exact ⟨Units.continuous_iff.2 ⟨this, (this.comp continuous_neg).congr fun t => congrArg (definable_of_reindexed_polynomials D) (neg_smul t Z)⟩,
    Units.ext ((e 0).trans (by simp))⟩

theorem exists_finite_valuation_neighborhood : intermediate_field_valuation_bound_7 := by
  intro D r _ S N hN adjoin_image_eq_top_of_base_change
  let G : Submonoid (transform_compatible D.n ℚ_[r]) :=
    { carrier := {g | SurjectiveParabolicLieEndomorphism D.L g ∧ (g ∈ S ∧ ‖g‖ ≤ 1) ∧ ∃ g', (g' ∈ S ∧ ‖g'‖ ≤ 1) ∧ g * g' = 1}
      one_mem' := ⟨fun x => by simp, ⟨one_mem _, pow_le_pow_of_exponent_bound⟩, 1, ⟨one_mem _, pow_le_pow_of_exponent_bound⟩, mul_one 1⟩
      mul_mem' := fun {g k} ⟨a, b, g', c, d⟩ ⟨a', b', k', c', d'⟩ => ⟨a.mul a', ⟨mul_mem b.1 b'.1, (padic_value_prime_zpow b.2 _).trans b'.2⟩, k' * g',
        ⟨mul_mem c'.1 c.1, (padic_value_prime_zpow c'.2 _).trans c.2⟩, by rw [mul_assoc, ← mul_assoc k, d', one_mul, d]⟩ }
  have norm_sq_mul_pow_le_sum_of_squares : has_normalized_inverse_data G := fun g ⟨a, b, g', c, d⟩ => ⟨b.2, g', ⟨a.exi_104 d, c, g, b, mul_eq_one_comm.1 d⟩, d, mul_eq_one_comm.1 d⟩
  have al := adjoin_image_eq_top_of_base_change ((comm_ring_condition.sum_eval_partial_derivatives r G).comap (matrix_to_derivation_polynomial D.L ℚ_[r])) (fun x a y b => show automorphy_factor_submodule r G (ad D.L _ (ad D.L _ x *ᵥ y)) from
    ad_mul_vec_eq_commutator x y ▸ commutator_mem_automorphy_submodule norm_sq_mul_pow_le_sum_of_squares a b) fun Z m ε e => by
      obtain ⟨n, s⟩ := hN Z m
      obtain ⟨a, c, a0, complex_linear_part_basis⟩ := exists_continuous_ad_exp_remainder n
      have k : ∀ᶠ t : ℚ_[r] in 𝓝 0, definable_of_reindexed_polynomials D (t • Z) ∈ S ∧ ‖definable_of_reindexed_polynomials D (t • Z)‖ ≤ 1 := by
        filter_upwards [((continuous_id.smul c).norm.tendsto 0).eventually_lt_const (u := 1) (by simp)] with t h
        exact ⟨s t, (square_corner_bounds_inv (by simpa [complex_linear_part_basis] using h)).choose_spec.2.1⟩
      filter_upwards [weight_lt_of_forall_direction_lt.eventually k, (neg_zero (G := ℚ_[r]) ▸ weight_lt_of_forall_direction_lt.neg).eventually k, aeval_map_subring (l := r) ‖ad D.L ℚ_[r] Z‖ (pow_pos (tendsto_inv_pow_at_top_zero (l := r)) 2),
        weight_lt_of_forall_direction_lt.eventually (Metric.tendsto_nhds.1 (c.tendsto 0) ε e)] with j shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq
      have hm := exp_nilpotent_intertwining (L := D.L) (y := (r : ℚ_[r]) ^ j • Z) (by rw [ad_smul_of_comm_ring, norm_smul, norm_pow]; exact ad_mul_vec_eq_inclusion_mul_ad_mul_projection.le)
      have := exp_conjugate_nilpotent (nilpotent_ad_smul n (r ^ j)) (mul_one 1)
      rw [one_mul, mul_one, one_mul, mul_one] at this
      rw [this] at hm
      rw [neg_smul] at mul_106
      exact ⟨_, complex_linear_part_basis _ ▸ show definable_of_reindexed_polynomials D _ ∈ G from ⟨hm, shifted_commutator_sandwich_eq_zero, _, mul_106, exp_mul_exp_neg_1 (nilpotent_ad_smul n _)⟩, by rwa [a0, dist_eq_norm] at scaled_product_le_scaled_sq⟩
  obtain ⟨ε, e0, h⟩ := comm_ring_condition.exists_finite_valuation_neighborhood (l := r) norm_sq_mul_pow_le_sum_of_squares {g | SurjectiveParabolicLieEndomorphism D.L g} (fun g m x homogeneous_relation_matrix => m.1.mul homogeneous_relation_matrix) fun X t a h1 h2 h3 => by
    obtain ⟨y, rfl⟩ := ContinuousPrimeFamilies.aev_100 D.mem X t a h1 h2 h3
    exact al.ge (x := y) trivial
  refine ⟨ε, e0, fun g integral_projection_criterion d => Metric.mem_closure_iff.2 fun ε' e' => ?_⟩
  obtain ⟨k, m, d'⟩ := h g integral_projection_criterion.2 ((matrix_norm_lt_iff e0).2 d).le ε' e'
  exact ⟨k, m.2.1.1, by rwa [dist_comm, dist_eq_norm]⟩

theorem ad_nilpotent_of_nonzero_weight {K : Type} [Field K] [CharZero K] {h Z : complex_coordinate_condition D.n K} {m : ℤ} (m0 : m ≠ 0) (w : Z ∈ DifferentialHeightData (ad D.L _ h) m) :
    IsNilpotent (ad D.L K Z) := by
  have e := ad_mul_vec_eq_commutator (L := D.L) h Z
  rw [fixed_or_fixed_iff_ad_eigenvalue.1 w, ad_smul_of_comm_ring] at e
  generalize ad D.L _ h = H, ad D.L _ Z = B at e
  by_contra n
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => (j * m : K)) (fun i j e =>
    Nat.cast_injective (mul_right_cancel₀ (Int.cast_ne_zero.2 m0) e)) (fun j => Module.End.hasEigenvalue_of_hasEigenvector
      (x := B ^ j) ⟨Module.End.mem_eigenspace_iff.2 ?_, fun z => n ⟨j, z⟩⟩)
    (Module.End.finite_hasEigenvalue (LinearMap.mulLeft K H - LinearMap.mulRight K H))
  change H * B ^ j - B ^ j * H = _
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show H * B ^ (j + 1) - B ^ (j + 1) * H = (H * B ^ j - B ^ j * H) * B + B ^ j * (H * B - B * H) by rw [pow_succ]; noncomm_ring,
      ih, ← e, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← add_smul, Nat.cast_succ, add_one_mul]
theorem lie_submodule_eq_top {h : complex_coordinate_condition D.n ℚ_[r]} (t : ⨆ k, DifferentialHeightData (ad D.L _ h) k = ⊤) (w : Z ∈ DifferentialHeightData (ad D.L _ h) 2)
    (al : ∀ W : Submodule ℚ_[r] (complex_coordinate_condition D.n ℚ_[r]), Z ∈ W → (∀ b, ∀ w ∈ W, ad D.L _ b *ᵥ w ∈ W) → W = ⊤) (W) (s : Lie.Sub D.L W)
    (n : ∀ Y ∈ {Y | ∃ m ≠ 0, Y ∈ DifferentialHeightData (ad D.L _ h) m}, Y ∈ W) : W = ⊤ := by
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℚ_[r] (complex_coordinate_condition D.n ℚ_[r]), ∀ x, x ∈ U ↔ ∀ W, Lie.Sub D.L W ∧
    (∀ Y ∈ {Y | ∃ m ≠ 0, Y ∈ DifferentialHeightData (ad D.L _ h) m}, Y ∈ W) → x ∈ W := ⟨sInf _, fun _ => Submodule.mem_sInf⟩
  have u1 : Lie.Sub D.L U := fun x a y b => (hU _).2 fun W c => c.1 x ((hU x).1 a W c) y ((hU y).1 b W c)
  have mem_subfield_of_algebraic_sequence : ∀ Y m, m ≠ 0 → Y ∈ DifferentialHeightData (ad D.L _ h) m → Y ∈ U := fun Y m a b => (hU Y).2 fun W c => c.2 Y ⟨m, a, b⟩
  suffices H : ⊤ ≤ (ContinuousPrimeFamilies.ThetaOrbitSeparation (U : Set _) U).comap (matrix_to_derivation_polynomial D.L ℚ_[r]) from
    eq_top_iff.2 fun x _ => (hU x).1 ((al U (mem_subfield_of_algebraic_sequence Z 2 two_ne_zero w) fun b => H (x := b) trivial).ge trivial) W ⟨s, n⟩
  refine t.ge.trans (iSup_le fun m b combine_algebra_blocks y my => show ad D.L _ b *ᵥ y ∈ U from ?_)
  obtain rfl | m0 := eq_or_ne m 0
  · refine ((hU y).1 my (U ⊓ U.comap (ad D.L _ b).mulVecLin) ⟨fun x a y c => ⟨u1 x a.1 y c.1, ?_⟩, fun Y ⟨m, a, c⟩ =>
      ⟨mem_subfield_of_algebraic_sequence Y m a c, mem_subfield_of_algebraic_sequence _ m a (fixed_or_fixed_iff_ad_eigenvalue.2 ?_)⟩⟩).2
    · show ad D.L _ b *ᵥ ad D.L _ x *ᵥ y ∈ U
      rw [exists_section_derivative_matrix]
      exact U.add_mem (u1 _ a.2 y c.1) (u1 x a.1 _ c.2)
    · rw [mulVecLin_apply, exists_section_derivative_matrix, fixed_or_fixed_iff_ad_eigenvalue.1 combine_algebra_blocks, fixed_or_fixed_iff_ad_eigenvalue.1 c]; simp [ad_zero_2, mulVec_smul]
  · exact u1 b (mem_subfield_of_algebraic_sequence b m m0 combine_algebra_blocks) y my

end finite_scale_index.polynomial_differentiation_condition_1.M
