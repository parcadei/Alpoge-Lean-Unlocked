import P.AdjointRelationOfTraceSqEq_M67109
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ}

theorem torus_intertwines_basis_adjoint (ν) (u : Rˣ) (i) : H.exists_uniform_valuation_bound_of_is_algebraic ν u * ad H.L R (Pi.single i 1) = ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) : R) • (ad H.L R (Pi.single i 1) * H.exists_uniform_valuation_bound_of_is_algebraic ν u) := by
  rw [coeff_derivative_recurrence]
  ext a b
  by_cases e : H.L.c i a b = 0
  · simp [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, e]
  · simp [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, H.transfer_invariant_valuation_predicate _ _ _ e, _root_.zpow_add, mul_comm, mul_left_comm]
theorem weight_action_is_lie_automorphism (ν) (u : Rˣ) : SurjectiveParabolicLieEndomorphism H.L (H.exists_uniform_valuation_bound_of_is_algebraic ν u) := bounded_ratio_multiplier_of_joint_hypotheses fun i => by
  rw [torus_intertwines_basis_adjoint, WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, diagonal_mulVec_single, ← smul_eq_mul _ (1 : R), Pi.single_smul, ad_smul_of_comm_ring, smul_mul_assoc]
theorem mul_le_pow_add (ν) (u v : Rˣ) : H.exists_uniform_valuation_bound_of_is_algebraic ν u * H.exists_uniform_valuation_bound_of_is_algebraic ν v = H.exists_uniform_valuation_bound_of_is_algebraic ν (u * v) := by simp [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, _root_.mul_zpow]
theorem matrix_pow_prod_add_single (ν μ) (u : Rˣ) : H.exists_uniform_valuation_bound_of_is_algebraic ν u * H.exists_uniform_valuation_bound_of_is_algebraic μ u = H.exists_uniform_valuation_bound_of_is_algebraic (ν + μ) u := by simp [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, _root_.zpow_add]
theorem endomorphism_product_single (ν) : H.exists_uniform_valuation_bound_of_is_algebraic ν (1 : Rˣ) = 1 := by simp [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic]
theorem intertwine_root_element {g : transform_compatible n R} {c : R} (h : g * ad H.L R (Pi.single i 1) = c • (ad H.L R (Pi.single j 1) * g)) (a : R) : g * x H i a = x H j (c * a) * g := by
  simp only [x, pow_two, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc g, h, mul_assoc _ g,
    smul_smul, mul_assoc (ad H.L R (Pi.single j 1))]
  congr 2 <;> ring_nf
theorem torus_root_commutation (ν) (u : Rˣ) (i) (a : R) : H.exists_uniform_valuation_bound_of_is_algebraic ν u * x H i a = x H i ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) * a) * H.exists_uniform_valuation_bound_of_is_algebraic ν u :=
  intertwine_root_element (torus_intertwines_basis_adjoint ν u i) a

theorem low_weight_matrix_action {X Y : transform_compatible n R} {h μ a b u w : R} (hh : 2 * h = 1) (hu : u = 1 + μ * a * b)
    (hw : u * w = 1) {v : complex_coordinate_condition n R} (k : ℕ) (hk : k ≤ 2) (x0 : X *ᵥ v = 0) (x1 : X *ᵥ Y *ᵥ v = (k * μ) • v)
    (deformed_anticommutator : X *ᵥ Y *ᵥ Y *ᵥ v = ((2 * k - 2) * μ) • Y *ᵥ v) (mixed_anticommutator_eq_scaled_delta : k = 0 → Y *ᵥ v = 0) (y2 : k ≤ 1 → Y *ᵥ Y *ᵥ v = 0) :
    (1 + a • X + (h * a ^ 2) • X ^ 2) *ᵥ (1 + b • Y + (h * b ^ 2) • Y ^ 2) *ᵥ v =
      u ^ k • (1 + (b * w) • Y + (h * (b * w) ^ 2) • Y ^ 2) *ᵥ v := by
  simp only [pow_two X, pow_two Y, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_add,
    mulVec_smul, x0, x1, deformed_anticommutator, mulVec_zero, smul_zero, add_zero]
  interval_cases k
  · simp [mixed_anticommutator_eq_scaled_delta rfl]
  · simp only [y2 le_rfl]
    match_scalars <;> first | linear_combination -hu | linear_combination (-b) * hw
  · match_scalars
    · linear_combination (-u - 1 - μ * a * b) * hu + (μ * a * b) ^ 2 * (2 * h + 1) * hh
    · linear_combination (-b) * hu - b * u * hw + a * b ^ 2 * μ * hh
    · linear_combination (-h * b ^ 2 * (u * w + 1)) * hw
variable (H R ν) in
def DifferentialHeightData (k : ℤ) : Submodule R (complex_coordinate_condition n R) := .pi {a | H.wt a ⬝ᵥ ν ≠ k} ⊥
theorem adjoint_mem_shifted_weight_space {k d : ℤ} {v : complex_coordinate_condition n R} (h : v ∈ DifferentialHeightData H R ν k) (e : H.wt i ⬝ᵥ ν = d) : ad H.L R (Pi.single i 1) *ᵥ v ∈ DifferentialHeightData H R ν (k + d) :=
  fun a ha => show _ ⬝ᵥ _ = (0 : R) from Finset.sum_eq_zero fun b _ => by
    by_cases c : H.wt b ⬝ᵥ ν = k
    · exact mul_eq_zero_of_left (ad_single_mem_homogeneous_circuit (S := {H.wt i}) rfl a b fun f => ha (by
        rw [sub_eq_iff_eq_add.1 f, add_dotProduct, e, c, add_comm])) _
    · exact mul_eq_zero_of_right _ (h b c)
theorem diagonal_mul_vec_of_weight {k : ℤ} {v : complex_coordinate_condition n R} (h : v ∈ DifferentialHeightData H R ν k) (f : ℤ → R) : (diagonal fun a => f (H.wt a ⬝ᵥ ν)) *ᵥ v = f k • v :=
  funext fun a => by
    by_cases c : H.wt a ⬝ᵥ ν = k
    · simp [mulVec_diagonal, c]
    · simp [mulVec_diagonal, show v a = 0 from h a c]
theorem ad_single_mul_vec_self (i) : ad H.L R (Pi.single i 1) *ᵥ Pi.single i 1 = 0 := funext fun a => by
  have := H.L.alt i i a
  simp [coeff_derivative_recurrence, show H.L.c i a i = 0 by omega]
theorem single_mem_weight_space (s) : Pi.single s (1 : R) ∈ DifferentialHeightData H R ν (H.wt s ⬝ᵥ ν) := fun _ f => Pi.single_eq_of_ne (fun g => f (by rw [g])) _
theorem InvariantPolynomialCorrespondence.exi_106 (c : InvariantPolynomialCorrespondence H i j m ν) : H.wt j = -H.wt i := eq_neg_of_add_eq_zero_right c.adj_100
theorem InvariantPolynomialCorrespondence.specialize_at_vanishing_parameter (c : InvariantPolynomialCorrespondence H i j m ν) : H.wt i ≠ 0 := fun f => by simpa [f] using c.two
theorem InvariantPolynomialCorrespondence.deriv_eq_sub_base_value (c : InvariantPolynomialCorrespondence H i j m ν) : H.wt j ⬝ᵥ ν = -2 := by rw [c.exi_106, neg_dotProduct, c.two]
theorem InvariantPolynomialCorrespondence.coroot_bracket_basis (c : InvariantPolynomialCorrespondence H i j m ν) : H.wt j ≠ 0 := fun f => by simpa [f] using c.deriv_eq_sub_base_value
theorem InvariantPolynomialCorrespondence.z (c : InvariantPolynomialCorrespondence H i j m ν) {k v} (h : v ∈ DifferentialHeightData H R ν k) (f : k < -2 ∨ 2 < k) : v = 0 := funext fun a => h a fun g => by
  have := c.norm_sq_mul_pow_le_sum_of_squares a; omega
theorem InvariantPolynomialCorrespondence.exists_uniform_witnesses (c : InvariantPolynomialCorrespondence H i j m ν) (γ : PairedRepresentationBounds H R) {μ : R} (dot_product_singleton_words : 2 * μ = m) {k v} (h : v ∈ DifferentialHeightData H R ν k) :
    ad H.L R (Pi.single i 1) *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = ad H.L R (Pi.single j 1) *ᵥ ad H.L R (Pi.single i 1) *ᵥ v + (k * μ) • v := by
  rw [← sub_eq_iff_eq_add', mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, ← diagonal_mul_vec_of_weight h fun k => k * μ, coeff_derivative_recurrence, coeff_derivative_recurrence]
  congr 1
  ext s t
  have := congrArg (Int.cast : ℤ → R) (congrFun₂ c.exists_integral_commutator_expansion s t)
  refine γ.two.mul_left_cancel ?_
  by_cases f : s = t <;> simpa [f, Matrix.mul_apply, ← dot_product_singleton_words, mul_comm, mul_left_comm, mul_assoc, -zsmul_eq_mul] using this
theorem PairedRepresentationBounds.weighted_product_bound (γ : PairedRepresentationBounds H R) {a : R} (h : IsUnit a) : ∃ μ : R, 2 * μ = a ∧ IsUnit μ :=
  ⟨Ring.inverse 2 * a, by rw [← mul_assoc, Ring.mul_inverse_cancel _ γ.two, one_mul], γ.two.ringInverse.mul h⟩
theorem InvariantPolynomialCorrespondence.tendsto_of_flat_valuation_transfer (c : InvariantPolynomialCorrespondence H i j m ν) (γ : PairedRepresentationBounds H R) (hm : IsUnit (m : R)) (a b : R) (u : Rˣ) (e : 2 * u.1 = 2 + m * a * b) :
    x H i a * x H j b = x H j (b * u⁻¹.1) * H.exists_uniform_valuation_bound_of_is_algebraic ν u * x H i (a * u⁻¹.1) := by
  have hh := Ring.mul_inverse_cancel _ γ.two
  have hi := c.specialize_at_vanishing_parameter
  have deriv_eq_sub_base_value := c.deriv_eq_sub_base_value
  have hj := c.coroot_bracket_basis
  obtain ⟨μ, dot_product_singleton_words, mu⟩ := γ.weighted_product_bound hm
  have z : ∀ {k v}, v ∈ DifferentialHeightData H R ν k → k < -2 ∨ 2 < k → v = 0 := c.z
  have exists_integral_commutator_expansion : ∀ {k v}, v ∈ DifferentialHeightData H R ν k → ad H.L R (Pi.single i 1) *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = ad H.L R (Pi.single j 1) *ᵥ ad H.L R (Pi.single i 1) *ᵥ v + (k * μ) • v := c.exists_uniform_witnesses γ dot_product_singleton_words
  have top : ∀ (k : ℕ) {v}, k ≤ 2 → v ∈ DifferentialHeightData H R ν k → ad H.L R (Pi.single i 1) *ᵥ v = 0 →
      (x H i a * x H j b) *ᵥ v = (x H j (b * u⁻¹.1) * H.exists_uniform_valuation_bound_of_is_algebraic ν u * x H i (a * u⁻¹.1)) *ᵥ v := fun k v hk h x0 => by
    have h1 := adjoint_mem_shifted_weight_space h deriv_eq_sub_base_value
    have x1 := exists_integral_commutator_expansion h
    have deformed_anticommutator := exists_integral_commutator_expansion h1
    rw [x0, mulVec_zero, zero_add] at x1
    rw [x1, mulVec_smul, ← add_smul] at deformed_anticommutator
    have y2 : k ≤ 1 → ad H.L R (Pi.single j 1) *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = 0 := fun f => z (adjoint_mem_shifted_weight_space h1 deriv_eq_sub_base_value) (by omega)
    have := low_weight_matrix_action (X := ad H.L R (Pi.single i 1)) (Y := ad H.L R (Pi.single j 1)) (a := a) (b := b) hh
      (γ.two.mul_left_cancel (by rw [e, ← dot_product_singleton_words]; ring)) u.mul_inv k hk x0 (by simpa using x1)
      (deformed_anticommutator.trans (by congr 1; push_cast; ring)) (fun f => (γ.two.mul mu).neg.smul_eq_zero.1 (by
        rw [y2 (by omega), mulVec_zero, f] at deformed_anticommutator; rw [deformed_anticommutator]; congr 1; push_cast; ring)) y2
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, show x H i (a * u⁻¹.1) *ᵥ v = v by
      simp [x, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, x0], WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, diagonal_mul_vec_of_weight h fun k => ((u ^ k : Rˣ) : R), mulVec_smul]
    simpa only [x, zpow_natCast, Units.val_pow_eq_pow_val] using this
  have p1 := (γ.root_element_lie_automorphism hi a).mul (γ.root_element_lie_automorphism hj b)
  have p2 := ((γ.root_element_lie_automorphism hj (b * u⁻¹.1)).mul (weight_action_is_lie_automorphism ν u)).mul (γ.root_element_lie_automorphism hi (a * u⁻¹.1))
  have sg : ∀ s, Pi.single s (1 : R) ∈ DifferentialHeightData H R ν (H.wt s ⬝ᵥ ν) := single_mem_weight_space
  have fj : (x H i a * x H j b) *ᵥ Pi.single j 1 = (x H j (b * u⁻¹.1) * H.exists_uniform_valuation_bound_of_is_algebraic ν u * x H i (a * u⁻¹.1)) *ᵥ Pi.single j 1 := by
    have s0 := deriv_eq_sub_base_value ▸ sg j
    have s1 := adjoint_mem_shifted_weight_space s0 c.two
    have s2 := adjoint_mem_shifted_weight_space s1 c.two
    have exi_122 := exists_integral_commutator_expansion s0
    have evr_100 := exists_integral_commutator_expansion s1
    rw [ad_single_mul_vec_self, mulVec_zero, eq_comm, add_eq_zero_iff_eq_neg] at exi_122
    rw [exi_122, mulVec_neg, mulVec_smul, eq_comm, ← eq_sub_iff_add_eq] at evr_100
    have d := fun k v (h : v ∈ DifferentialHeightData H R ν k) => diagonal_mul_vec_of_weight h fun k => ((u ^ k : Rˣ) : R)
    simp only [← mulVec_mulVec, x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), one_mulVec, ad_single_mul_vec_self, mulVec_zero, smul_zero,
      add_zero, mulVec_add, mulVec_smul, WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, d _ _ s0, d _ _ s1, d _ _ s2, exi_122, evr_100, mulVec_neg, mulVec_sub]
    have hw := u.mul_inv
    have hu : u.1 = 1 + μ * a * b := γ.two.mul_left_cancel (by rw [e, ← dot_product_singleton_words]; ring)
    norm_num only
    rw [zpow_zero, _root_.zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_one]
    generalize u⁻¹.1 = w at *
    generalize Ring.inverse (2 : R) = h at *
    match_scalars <;> grind
  generalize x H i a * x H j b = P at *
  generalize x H j (b * u⁻¹.1) * H.exists_uniform_valuation_bound_of_is_algebraic ν u * x H i (a * u⁻¹.1) = Q at *
  have exi_145 : ∀ {v}, P *ᵥ v = Q *ᵥ v → P *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = Q *ᵥ ad H.L R (Pi.single j 1) *ᵥ v := fun h => by rw [p1.exists_integral_commutator_expansion, p2.exists_integral_commutator_expansion, fj, h]
  have cn : ∀ {t : R} {v}, IsUnit t → P *ᵥ t • v = Q *ᵥ t • v → P *ᵥ v = Q *ᵥ v := fun f h =>
    f.smul_left_cancel.1 (by rwa [mulVec_smul, mulVec_smul] at h)
  have t2 := fun v (h : v ∈ DifferentialHeightData H R ν 2) => top 2 le_rfl h (z (adjoint_mem_shifted_weight_space h c.two) (by omega))
  have t1 := fun v (h : v ∈ DifferentialHeightData H R ν 1) => top 1 one_le_two h (z (adjoint_mem_shifted_weight_space h c.two) (by omega))
  have t0 : ∀ v ∈ DifferentialHeightData H R ν 0, P *ᵥ v = Q *ᵥ v := fun v h => by
    have h2 := adjoint_mem_shifted_weight_space h c.two
    have := top 0 zero_le_two (sub_mem (Submodule.smul_mem _ (2 * μ) h) (adjoint_mem_shifted_weight_space h2 deriv_eq_sub_base_value)) (by
      rw [mulVec_sub, exists_integral_commutator_expansion h2, z (adjoint_mem_shifted_weight_space h2 c.two) (by omega), mulVec_smul]; simp)
    rw [mulVec_sub, mulVec_sub, exi_145 (t2 _ h2), sub_left_inj] at this
    exact cn (γ.two.mul mu) this
  have first_factor_relation_of_product : ∀ {k v}, v ∈ DifferentialHeightData H R ν k → k < 0 → IsUnit ((k : R) * μ) → P *ᵥ ad H.L R (Pi.single i 1) *ᵥ v = Q *ᵥ ad H.L R (Pi.single i 1) *ᵥ v → P *ᵥ v = Q *ᵥ v :=
    fun h f g t => cn g (by
      have := exists_integral_commutator_expansion h
      rw [z (adjoint_mem_shifted_weight_space h deriv_eq_sub_base_value) (by omega), mulVec_zero, eq_comm, add_eq_zero_iff_neg_eq] at this
      rw [← this, mulVec_neg, mulVec_neg, exi_145 t])
  refine Matrix.ext_of_mulVec_single fun s => ?_
  have h := sg s
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := c.norm_sq_mul_pow_le_sum_of_squares s
  generalize H.wt s ⬝ᵥ ν = k at *
  interval_cases k
  exacts [first_factor_relation_of_product h (by omega) (by simpa using (γ.two.mul mu).neg) (t0 _ (adjoint_mem_shifted_weight_space h c.two)),
    first_factor_relation_of_product h (by omega) (by simpa using mu) (t1 _ (adjoint_mem_shifted_weight_space h c.two)), t0 _ h, t1 _ h, t2 _ h]

end finite_scale_index.growth_subalgebra
