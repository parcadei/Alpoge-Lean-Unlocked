import P.IsIntegralOfPrimeLocalTests_M71454

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.ModularMatrix_2
open Matrix Finset ArithmeticRepresentations NumberFieldPrimes
open E (Equ_100)
open W (aeval_eq_zero_iff_of_prime_relation)

section
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {v : Val K} {r r' b : ℝ} {g k : GL (Fin n) K}
theorem separating_level_coordinates_mono_1 {ι κ : Type} {A : Matrix ι κ K} (h : SeparatingLevelCoordinates v r A) (l : r ≤ r') : SeparatingLevelCoordinates v r' A := fun i j => (h i j).trans l
theorem separating_coordinates_neg {ι κ : Type} {A : Matrix ι κ K} (h : SeparatingLevelCoordinates v r A) : SeparatingLevelCoordinates v r (-A) := fun i j => (v.ν.map_neg _).trans_le (h i j)
theorem separating_coordinates_int_matrix {ι κ : Type} (A : Matrix ι κ ℤ) : SeparatingLevelCoordinates v 1 (finite_type_countable_fibre_relations K A) := fun _ _ =>
  v.nonarchimedean_sum_le_one_mul.apply_intCast_le_one (by simp) v.ν.map_one v.ν.map_neg
theorem mem_congruence_subgroup_iff_1 (p : 0 ≤ r) : g ∈ bounded_linear_family L v r ↔ g ∈ G L K ∧ has_normalized_inverse_data v 1 g ∧ SeparatingLevelCoordinates v r (g.1 - 1) := by
  refine ⟨fun h => ⟨h.1, ⟨h.2.1.1, h.2.2.1⟩, abs_of_nonneg p ▸ h.2.1.2⟩, fun ⟨a, b, c⟩ => ⟨a, ⟨b.1, (abs_of_nonneg p).symm ▸ c⟩, b.2, ?_⟩⟩
  change SeparatingLevelCoordinates v _ (g⁻¹.1 - 1)
  rw [abs_of_nonneg p, show g⁻¹.1 - 1 = -(g⁻¹.1 * (g.1 - 1)) by rw [mul_sub, Units.inv_mul, mul_one, neg_sub]]
  exact separating_coordinates_neg (one_mul r ▸ b.2.mul c one_pos.le p)
theorem bounded_linear_family_mono (p : 0 ≤ r) (l : r ≤ r') : bounded_linear_family L v r ≤ bounded_linear_family L v r' := fun _ h =>
  let ⟨a, b, c⟩ := (mem_congruence_subgroup_iff_1 p).1 h; (mem_congruence_subgroup_iff_1 (p.trans l)).2 ⟨a, b, separating_level_coordinates_mono_1 c l⟩
theorem normalized_inverse_data_mul_2 (h : has_normalized_inverse_data v r g) (h' : has_normalized_inverse_data v r' k) (p : 0 ≤ r) (p' : 0 ≤ r') : has_normalized_inverse_data v (r * r') (g * k) :=
  ⟨h.1.mul h'.1 p p', by rw [_root_.mul_inv_rev, mul_comm r]; exact h'.2.mul h.2 p' p⟩
theorem conjugate_mem_bounded_family (hg : g ∈ G L K) (h : has_normalized_inverse_data v b g) (m : k ∈ bounded_linear_family L v r) (exi_122 : 0 ≤ b) (p : 0 ≤ r) (l : b * r * b ≤ 1) :
    g⁻¹ * k * g ∈ bounded_linear_family L v (b * r * b) := by
  have f : ∀ k ∈ bounded_linear_family L v r, SeparatingLevelCoordinates v (b * r * b) ((g⁻¹ * k * g).1 - 1) := fun k m => by
    rw [show (g⁻¹ * k * g).1 - 1 = g⁻¹.1 * (k.1 - 1) * g.1 by
      rw [mul_sub, sub_mul, mul_one, Units.inv_mul, Units.val_mul, Units.val_mul]]
    exact (h.2.mul ((mem_congruence_subgroup_iff_1 p).1 m).2.2 exi_122 p).mul h.1 (mul_nonneg exi_122 p) exi_122
  have f' : ∀ k ∈ bounded_linear_family L v r, SeparatingLevelCoordinates v 1 (g⁻¹ * k * g).1 := fun k m => by simpa using (separating_level_coordinates_mono_1 (f k m) l).add separating_identity
  exact (mem_congruence_subgroup_iff_1 (by positivity)).2 ⟨mul_mem (mul_mem (inv_mem hg) m.1) hg, ⟨f' k m, by
    simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using f' _ (inv_mem m)⟩, f k m⟩
end
theorem height_parameter_estimate_1 {D : IsHypersurfacePresentation} {M : ℕ} {δ w : growth_subalgebra D.n} (g : LocalSubgroupData D M δ w) (l : IntegralFieldRealization) {k η : rational_transform_condition_1 D.n l} (hk : k ∈ g.P l)
    (h : η ∈ bounded_linear_family D.L (exists_homogeneous_polynomial_over_algebra l) ‖((M ^ 3 : ℕ) : ℚ_[l])‖) : (k * g.t l)⁻¹ * η * (k * g.t l) ∈ g.K' l := by
  obtain ⟨-, a, b, c, d⟩ := (g.lo l).norm_kronecker_eq_mul
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, -⟩ := (mem_congruence_subgroup_iff_1 (norm_nonneg _)).1 (a hk)
  have p : (0 : ℝ) < l.1 ^ M.factorization l := pow_pos (one_pos.trans (exists_quartic_decomposition l)) _
  have e : 1 * l.1 ^ M.factorization l * ‖((M ^ 3 : ℕ) : ℚ_[l])‖ * (1 * l.1 ^ M.factorization l) =
      ((l.1 : ℝ) ^ M.factorization l)⁻¹ := by
    rw [Nat.cast_pow, norm_pow, isi_100 l g.pos.2.1]; field_simp
  exact b (e ▸ conjugate_mem_bounded_family (mul_mem shifted_commutator_sandwich_eq_zero c) (normalized_inverse_data_mul_2 mul_106 d one_pos.le p.le) h (by positivity) (norm_nonneg _)
    (e ▸ inv_le_one_of_one_le₀ (one_le_pow₀ (exists_quartic_decomposition l).le)))
section
variable {D D₁ : IsHypersurfacePresentation} {F : Equ_100} {ε : transform_compatible D.n ℂ} {q : ℕ} (b : Int_101 D D₁ F ε q)
theorem ext_map_witt_lift {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (k : transform_compatible D.n R) : (b.ext R k).map f = b.ext R' (k.map f) := by
  ext; simp [Int_101.ext, finite_type_countable_fibre_relations, Matrix.sum_apply, mul_apply]
theorem separating_level_coordinates_ext {K : Type} [Field K] {v : Val K} {r : ℝ} {k : transform_compatible D.n K} (h : SeparatingLevelCoordinates v r k) (p : 0 ≤ r) : SeparatingLevelCoordinates v r (b.ext K k) := fun i j => by
  rw [Int_101.ext, Matrix.sum_apply]
  exact log_sum_le_weighted_fibre_sum _ p fun a _ => by simpa using ((separating_coordinates_int_matrix _).mul h one_pos.le p).mul (separating_coordinates_int_matrix (b.X a)) (by simpa) one_pos.le i j
theorem map_mem_bounded_family {K : Type} [Field K] {v : Val K} {r : ℝ} {Φ : G D.L K →* G D₁.L K} (h : ∀ k, (Φ k).1.1 = b.ext K k.1.1) (p : 0 ≤ r)
    (k : G D.L K) (m : k.1 ∈ bounded_linear_family D.L v r) : (Φ k).1 ∈ bounded_linear_family D₁.L v r := by
  obtain ⟨-, a, c⟩ := (mem_congruence_subgroup_iff_1 p).1 m
  refine (mem_congruence_subgroup_iff_1 p).2 ⟨(Φ k).2, ⟨h k ▸ separating_level_coordinates_ext b a.1 one_pos.le, ?_⟩, ?_⟩
  · rw [← InvMemClass.coe_inv, ← map_inv, h]; exact separating_level_coordinates_ext b a.2 one_pos.le
  · have := h 1
    rw [map_one] at this
    rw [h, show (1 : transform_compatible D₁.n K) = b.ext K 1 from this, Int_101.ext, Int_101.ext, ← sum_sub_distrib]
    simpa only [Int_101.ext, Matrix.mul_sub, Matrix.sub_mul] using separating_level_coordinates_ext b c p
theorem admissible_polynomial_family_bounds (prime_matrix_integrality : integral_field_condition) (ex : intermediate_field_matrix_condition_4) (e : ε ∈ exists_common_valuation_denominator D.L ℂ) {g : growth_subalgebra D.n} (h : g ∈ Q D) : ∃ g₁ ∈ Q D₁,
    g₁.1 * finite_type_countable_fibre_relations ℚ b.ι = finite_type_countable_fibre_relations ℚ b.ι * g.1 ∧ ∀ l : IntegralFieldRealization, (admissible_polynomial_family_estimate l g₁).1 = b.ext _ (admissible_polynomial_family_estimate l g).1 ∧ (admissible_polynomial_family_estimate l g₁)⁻¹.1 = b.ext _ (admissible_polynomial_family_estimate l g)⁻¹.1 := by
  obtain ⟨Φ, hΦ⟩ := (ex _ _ _ _ _ b e).1 ℚ (Rat.castHom ℂ)
  have frame_residual : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have k : ∀ (l : IntegralFieldRealization) a, (admissible_polynomial_family_estimate l (Φ a).1).1 = b.ext _ (admissible_polynomial_family_estimate l a.1).1 := fun l a =>
    (congrArg (·.map (Rat.castHom ℚ_[l])) (hΦ a).1).trans (ext_map_witt_lift b _ _)
  refine ⟨Φ ⟨g, h.1⟩, ((prime_matrix_integrality D₁).1 _ (Φ _).2).2.2 ⟨_, b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1.2.2.2.1 _ frame_residual, ?_⟩, (hΦ _).2.1, fun l => ⟨k l _, ?_⟩⟩
  · have := b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1.2.2.2.1 _ ((((prime_matrix_integrality D).1 g h.1).2.1.1 h).2.2.2 _ frame_residual)
    change exists_positive_trace_ratio _ *ᵥ exists_positive_trace_ratio _ *ᵥ _ ∈ _ at this ⊢
    rwa [mulVec_mulVec, ← L.matrix_transform_mul_1, (hΦ _).2.1, L.matrix_transform_mul_1, ← mulVec_mulVec]
  · rw [← map_inv, ← map_inv, ← InvMemClass.coe_inv, ← map_inv]; exact k l _
end
theorem exists_common_coordinate_indexing {Γ H : Type} [Group Γ] [Group H] (ϱ : Γ →* H) (S : Subgroup H) (s : Finset H) (h : ∀ g, ∃ a ∈ s, a⁻¹ * ϱ g ∈ S) :
    (S.comap ϱ).index ≠ 0 ∧ (S.comap ϱ).index ≤ s.card := by
  choose a a1 a2 using h
  have f : Function.Injective fun x : Γ ⧸ S.comap ϱ => (⟨a x.out, a1 _⟩ : s) := fun x y e => by
    have := mul_mem (inv_mem (a2 x.out)) ((show a x.out = a y.out from Subtype.ext_iff.1 e) ▸ a2 y.out : (a x.out)⁻¹ * ϱ y.out ∈ S)
    rw [← x.out_eq, ← y.out_eq]
    exact QuotientGroup.eq.2 (by simpa [mul_assoc] using this)
  have := Finite.of_injective _ f
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ f).trans_eq (by simp)⟩
variable {D D' : IsHypersurfacePresentation} {i : GeneratedFunctionAlgebra D D'} {c q c₁ C C' q₁ : ℕ} {s : AbelianUniformizationData_1 i c q} {τ : LocalModelCompatibility s}
theorem factorization_le_outside_bad_primes (κ : IntegralHypersurfaceExtension τ c₁ C C' q₁) {l : IntegralFieldRealization} (m : l ∉ τ.𝓛) : κ.M.factorization l ≤ C' * q₁.factorization l := by
  have : (l.1 ^ κ.M.factorization l).Coprime (τ.N ^ 2) := Nat.Coprime.pow _ _ (Nat.Coprime.prod_right fun a h =>
    Nat.Coprime.pow_right _ ((Nat.coprime_primes l.2 a.2).2 fun e => m (Subtype.ext e ▸ h)))
  simpa using (l.2.pow_dvd_iff_le_factorization (pow_pos κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1 _).ne').1
    (this.dvd_of_dvd_mul_right ((Nat.ordProj_dvd _ _).trans κ.num.2.2.2.2))
theorem scale_error_le_fourth_pow (κ : IntegralHypersurfaceExtension τ c₁ C C' q₁) : D.n ≤ c₁ :=
  (κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1.2.1.ge.trans (rank_le_height _)).trans ((Nat.le_add_right _ _).trans κ.num.2.1)

theorem modular_condition_of_local_coordinates (lim : paired_orbit_test_and_nontriviality) (exists_complex_point_of_maximal_ideal : subfield_generation_condition_2) (lie_102 : count_of_invariant_set_family) (ex : intermediate_field_matrix_condition_4) (prime_matrix_integrality : integral_field_condition) (exists_local_derivation_coordinates : polynomial_scale_condition) : scalar_field_descent_condition := by
  intro C₃ c c₁
  obtain ⟨C₀, exists_complex_point_of_maximal_ideal⟩ := exists_complex_point_of_maximal_ideal c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨_, exists_complex_point_of_maximal_ideal⟩ := exists_complex_point_of_maximal_ideal C C' hC
  refine ⟨C₃ + (C + 3 * C') * c₁ ^ 2, fun D D' i q s τ q₁ κ => ?_⟩
  replace exists_complex_point_of_maximal_ideal := exists_complex_point_of_maximal_ideal D D' i q s τ q₁ κ
  have h_loc_23634 := s.mul_ad_eq_zero_of_weights.1.fa.2.2.1
  choose Φ hΦ using fun l : IntegralFieldRealization => (ex _ _ _ _ _ κ.b h_loc_23634).1 _ (τ.v l).κ
  have M0 : 0 < κ.M ^ 3 := pow_pos κ.g.pos.2.1 3
  refine ⟨⟨⟨{X | ∃ A : transform_compatible D.n ℤ, A.map Int.cast = X ∧ ∀ l : IntegralFieldRealization, ∃ k, has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) 1 k.1 ∧ (Φ l k).1 ∈ κ.g.P l ∧
    SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ (k.1.1 - finite_type_countable_fibre_relations _ A)}, ?_⟩, 1, Matrix.map_one _ Int.cast_zero Int.cast_one, fun l =>
      ⟨1, ⟨separating_identity, separating_identity⟩, by rw [map_one]; exact one_mem _, fun a b => by simp [finite_type_countable_fibre_relations]⟩⟩, ?_, ?_⟩
  · rintro _ _ ⟨A, rfl, a⟩ ⟨B, rfl, b⟩
    refine ⟨A * B, Matrix.map_mul (f := Int.castRingHom _), fun l => ?_⟩
    obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := a l
    obtain ⟨k', k1', ad_inclusion_eq, h_arg_11510⟩ := b l
    refine ⟨k * k', one_mul (1 : ℝ) ▸ normalized_inverse_data_mul_2 shifted_commutator_sandwich_eq_zero k1' one_pos.le one_pos.le, by rw [map_mul]; exact mul_mem mul_106 ad_inclusion_eq, ?_⟩
    rw [show (k * k').1.1 - finite_type_countable_fibre_relations _ (A * B) = k.1.1 * (k'.1.1 - finite_type_countable_fibre_relations _ B) + (k.1.1 - finite_type_countable_fibre_relations _ A) * finite_type_countable_fibre_relations _ B by
      rw [show finite_type_countable_fibre_relations ℚ_[l] (A * B) = finite_type_countable_fibre_relations _ A * finite_type_countable_fibre_relations _ B from Matrix.map_mul (f := Int.castRingHom _), Subgroup.coe_mul, Units.val_mul]
      noncomm_ring]
    exact SeparatingLevelCoordinates.add (by simpa only [one_mul] using shifted_commutator_sandwich_eq_zero.1.mul h_arg_11510 one_pos.le (norm_nonneg _))
      (by simpa only [mul_one] using ad_mul_vec_eq_inclusion_mul_ad_mul_projection.mul (separating_coordinates_int_matrix B) (norm_nonneg _) one_pos.le)
  · rintro R r2 mul_pow_add_sq_le γ₀ hγ ⟨A, hA, a⟩ α hα
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hα
    obtain ⟨coordinate_valuation, preserves_sum_symplectic_forms⟩ := (((prime_matrix_integrality D).2.1 3 _ three_pos).2 dvd_rfl).1 ⟨γ₀, hγ, rfl⟩
    obtain ⟨γ₁, g1, g2, lift_compatibility_of_intertwining⟩ := admissible_polynomial_family_bounds κ.b prime_matrix_integrality ex h_loc_23634 coordinate_valuation
    obtain ⟨y, hy, γ, hγ, e⟩ := mul_pow_add_sq_le (γ₁⁻¹ * x) ⟨mul_mem (inv_mem g1) (r2 hx).1, fun l => by
      obtain ⟨k₀, p₀, p₁⟩ := (r2 hx).2 l
      obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := a l
      obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -⟩ := (mem_congruence_subgroup_iff_1 (norm_nonneg _)).1 (preserves_sum_symplectic_forms l)
      have unit_equation_ratio_height_le : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ (finite_type_countable_fibre_relations _ A - (admissible_polynomial_family_estimate l (exists_factorial_unit_threshold_of_std γ₀)).1) := fun a b => by
        obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ hA a b).symm
        change ‖((A a b : ℤ) : ℚ_[l]) - ((γ₀.1 a b : ℚ) : ℚ_[l])‖ ≤ _
        rw [Rat.cast_intCast, ← Int.cast_sub, hz, Int.cast_mul, norm_mul, Int.cast_natCast]
        exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one z)
      have := height_parameter_estimate_1 κ.g l (mul_mem (inv_mem mul_106) p₀) (map_mem_bounded_family κ.b (fun k => (hΦ l k).1) (norm_nonneg _) (⟨_, map_zeta_ratio_inv_action⟩⁻¹ * k)
        ((mem_congruence_subgroup_iff_1 (norm_nonneg _)).2 ⟨Subtype.property _, one_mul (1 : ℝ) ▸ normalized_inverse_data_mul_2 ⟨determinant_product_equations_of_fintype.2, determinant_product_equations_of_fintype.1⟩ shifted_commutator_sandwich_eq_zero one_pos.le one_pos.le, by
          have := determinant_product_equations_of_fintype.2.mul (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.add unit_equation_ratio_height_le) one_pos.le (norm_nonneg _)
          rwa [one_mul, sub_add_sub_cancel, mul_sub, Units.inv_mul] at this⟩))
      rw [map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv,
        show (Φ l ⟨_, map_zeta_ratio_inv_action⟩).1 = admissible_polynomial_family_estimate l γ₁ from Units.ext ((hΦ l _).1.trans (lift_compatibility_of_intertwining l).1.symm)] at this
      exact ⟨_, mul_mem (inv_mem mul_106) p₀, by simpa [mul_assoc] using mul_mem this p₁⟩⟩
    refine ⟨_, mem_image_of_mem _ hy, γ⁻¹, inv_mem hγ, ?_⟩
    change _ * (exists_factorial_unit_threshold_of_std γ₀).1 = (exists_factorial_unit_threshold_of_std γ⁻¹).1 * _
    rw [map_inv, e, Matrix.mul_assoc, ← g2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, ← Units.val_mul]
    congr 2
    group
  intro Γ _ ρ exists_finite_level_representatives h
  choose ϱ li _ using fun l : IntegralFieldRealization => lim D Γ ρ l (τ.v l) exists_finite_level_representatives
  have exists_bounded_integer_kernel_generators : ∀ (l : IntegralFieldRealization) j, j ≤ (C + 3 * C') * q₁.factorization l → let H := (bounded_linear_family D.L (exists_homogeneous_polynomial_over_algebra l) (l.1 ^ j)⁻¹).comap (ϱ l)
      H.index ≠ 0 ∧ H.index ≤ l.1 ^ ((C + 3 * C') * c₁ ^ 2 * q₁.factorization l) := fun l j hj => by
    obtain ⟨t, t1, t2⟩ := lie_102 _ D.L l 0 j
    have := exists_common_coordinate_indexing (ϱ l) _ t fun g => t2 _ (li l g).1.1 ((pow_zero (l.1 : ℝ)).symm ▸ ((mem_congruence_subgroup_iff_1 (norm_nonneg _)).1 (li l g).1).2.1)
    refine ⟨this.1, this.2.trans (t1.trans (Nat.pow_le_pow_right l.2.pos ?_))⟩
    rw [mul_zero, zero_add, mul_right_comm]
    exact Nat.mul_le_mul hj (Nat.pow_le_pow_left (scale_error_le_fourth_pow κ) 2)
  classical
  have key : ∀ l : IntegralFieldRealization, ∃ H : Subgroup Γ, H.index ≠ 0 ∧ H.index ≤ (if l ∈ τ.𝓛 then C₃ else 1) *
      l.1 ^ ((C + 3 * C') * c₁ ^ 2 * q₁.factorization l) ∧ ∀ g ∈ H, (Φ l ⟨_, (li l g).1.1⟩).1 ∈ κ.g.P l := fun l => by
    split_ifs with m
    · obtain ⟨a, b⟩ := h l m _ (li l)
      obtain ⟨a', b'⟩ := exists_bounded_integer_kernel_generators l (C * q₁.factorization l) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      exact ⟨_, Subgroup.index_inf_ne_zero a a', Subgroup.index_inf_le.trans (Nat.mul_le_mul b b'), fun g k =>
        exists_complex_point_of_maximal_ideal l m _ k.2 k.1 _ (Subtype.property _) (hΦ l _).1⟩
    · obtain ⟨a', b'⟩ := exists_bounded_integer_kernel_generators l (3 * κ.M.factorization l) (by nlinarith only [factorization_le_outside_bad_primes κ m, Nat.zero_le (C * q₁.factorization l)])
      exact ⟨_, a', b'.trans_eq (one_mul _).symm, fun g k => (κ.off l m).2.1 ▸
        map_mem_bounded_family κ.b (fun k => (hΦ l k).1) (by positivity) _ k⟩
  choose H h1 h2 h3 using key
  refine ⟨⨅ l : κ.g.T, H l, Subgroup.index_iInf_ne_zero fun l => h1 l, (Subgroup.index_iInf_le _).trans ?_, fun g m =>
    ⟨_, rfl, fun l => ?_⟩⟩
  · have is_compatible_lie_extension : 0 < i.N := s.hy.2.2.2.2.2.2.2.2.1.1
    obtain ⟨_, exists_monic_division_degree_bound⟩ := exists_local_derivation_coordinates 0
    rw [prod_coe_sort κ.g.T fun l => (H l).index]
    refine (prod_le_prod' fun l _ => h2 l).trans ?_
    rw [prod_mul_distrib, prod_ite_mem, prod_const, pow_add]
    refine Nat.mul_le_mul ((pow_le_span_bounded_monomials (truncated_cubic_coefficient_le le_rfl C₃) _).trans ?_) ((Nat.le_of_dvd (pow_pos κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1 _) (prod_prime_pow_dvd _ _ fun l _ => by
      rw [pow_mul']; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) _)).trans (Nat.pow_le_pow_left
        (Nat.le_mul_of_pos_right _ ((pow_pos two_pos _).trans_le (exists_monic_division_degree_bound _ is_compatible_lie_extension).2)) _))
    rw [pow_mul']
    refine Nat.pow_le_pow_left (((Nat.pow_le_pow_right two_pos (card_le_card_of_injOn Subtype.val (fun l m => ?_)
      Subtype.val_injective.injOn)).trans (exists_monic_division_degree_bound _ is_compatible_lie_extension).2).trans (Nat.le_mul_of_pos_left _ κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1)) _
    obtain ⟨-, a, b, -⟩ := τ.pl l (mem_inter.1 m).2
    exact Nat.mem_primeFactors.2 ⟨l.2, (dvd_pow_self _ a.ne').trans b, is_compatible_lie_extension.ne'⟩
  by_cases t : l ∈ κ.g.T
  · exact ⟨_, ((mem_congruence_subgroup_iff_1 (norm_nonneg _)).1 (li l g).1).2.1, h3 l g (Subgroup.mem_iInf.1 m ⟨l, t⟩), (li l g).2 _ M0⟩
  · refine ⟨1, ⟨separating_identity, separating_identity⟩, by rw [map_one]; exact one_mem _, ?_⟩
    rw [Nat.cast_pow, norm_pow, isi_100 l κ.g.pos.2.1, Nat.factorization_eq_zero_of_not_dvd (mt (κ.g.pos.2.2.2 l).2 t), pow_zero,
      inv_one, one_pow, sub_eq_add_neg]
    exact separating_identity.add (separating_coordinates_neg (separating_coordinates_int_matrix _))

end finite_scale_index.finitary_prime_condition.ModularMatrix_2
