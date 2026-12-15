import P.IsIntegralOfPrimeLocalTests_M19736

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.IntegralPolynomial_2
open Matrix IsHypersurfacePresentation
open L (SurjectiveParabolicLieEndomorphism)
open multivariate_polynomial_analytic_hypothesis (Ari_100 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
open PolynomialMethods.IntegralPolynomial_7 (local_number_field_estimate)
section
variable {n p : ℕ}
theorem cartier_operator_of_smul {q : prime_matrix_type p} {N M : ℕ} {a : transform_compatible n (EventuallyRingHom p)} (d : N ∣ M) (h : CartierOperator q 1 ((N : EventuallyRingHom p) • a)) : CartierOperator q 1 ((M : EventuallyRingHom p) • a) := fun i j =>
  ((norm_mul (M : ℚ_[q.1.1]) _).trans_le (mul_le_mul_of_nonneg_right (padic_norm_le_of_dvd q d) (norm_nonneg _))).trans
    ((norm_mul (N : ℚ_[q.1.1]) _).symm.trans_le (h i j))
theorem commute_conj_iff {G : Type} [Group G] {w η t : G} (h : Commute (w⁻¹ * η * w) t) : Commute η (w * t * w⁻¹) := by
  have := h.map (MulAut.conj w)
  rwa [show MulAut.conj w (w⁻¹ * η * w) = η by rw [MulAut.conj_apply]; group] at this
theorem exists_subgroup_with_uniform_bound {ι : Type} (t : ι → U n p) (Z : U n p → Prop) (s : Finset ι)
    (h : ∀ i ∈ s, (∃ M, ∀ k : ℕ, IsTraceDualFrame M (t i ^ k)) ∧ Z (t i) ∧ ∀ η, Z η → Commute η (t i)) :
    ∃ (T : Subgroup (U n p)) (N : ℕ), (∀ i ∈ s, t i ∈ T) ∧ ∀ a ∈ T, IsTraceDualFrame N a ∧ ∀ η, Z η → Commute η a := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨⊥, 1, by simp, by
      rintro _ rfl
      exact ⟨trace_dual_one_iff.2 fun _ => ⟨one_out_action_eq_self, one_out_action_eq_self⟩, fun _ _ => .one_right _⟩⟩
  | cons i s m ih =>
    obtain ⟨T, N, a, b⟩ := ih fun j k => h j (Finset.mem_cons_of_mem k)
    obtain ⟨⟨M, c⟩, z, d⟩ := h i (Finset.mem_cons_self _ _)
    refine ⟨⟨⟨⟨{x | ∃ a ∈ T, ∃ k : ℤ, x = a * t i ^ k}, ?_⟩, 1, one_mem _, 0, by simp⟩, ?_⟩, N * M,
      (Finset.forall_mem_cons _ _).2 ⟨⟨1, one_mem _, 1, by simp⟩, fun j k => ⟨_, a j k, 0, by simp⟩⟩, ?_⟩
    · rintro _ _ ⟨x, u, k, rfl⟩ ⟨y, v, l, rfl⟩
      exact ⟨_, mul_mem u v, k + l, by rw [_root_.zpow_add, (((b y v).2 _ z).zpow_left k).mul_mul_mul_comm]⟩
    · rintro _ ⟨x, u, k, rfl⟩
      exact ⟨_, inv_mem u, -k, by rw [← (((b x u).2 _ z).zpow_left k).eq, _root_.mul_inv_rev, _root_.zpow_neg]⟩
    · rintro _ ⟨x, u, k, rfl⟩
      refine ⟨(b x u).1.mul ?_, fun η e => ((b x u).2 η e).mul_right ((d η e).zpow_right k)⟩
      obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
      exacts [(c k).reindex_bounded_family (_root_.zpow_natCast _ _).symm, (c k).exi_104.reindex_bounded_family (by rw [_root_.zpow_neg, _root_.zpow_natCast])]
end
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ}
theorem exists_coprime_multiplier {x : (transform_compatible D.n ℚ)ˣ} {d : ℕ} (h : D.Hom D x.1) (d0 : 0 < d) (a : ∃ A, pairing_condition_of_abs_det_le A = (d : ℚ) • x.1) (b : ∃ A, pairing_condition_of_abs_det_le A = (d : ℚ) • x⁻¹.1) :
    integral_matrix_polynomial_bound.WeightedPullbackData D D d x.1 := K.weighted_pullback_self_iff.2 ⟨d0, coe_units_inv x ▸ x.mul_inv, h, B.inv_mem_atlas_of_nonzero_value h ((isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero, a,
  coe_units_inv x ▸ b⟩

theorem polynomial_valuation_extension_3 : PolynomialMethods.IntegralPolynomial_7.intermediate_field_valuation_extension_property := fun D C p hp e h3 c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds grp red rat exists_fiber_sum_ge_div polynomial_relation_of_automorphic_norm P γ θ g N N₁ N₂ T ⟨⟨b, bs⟩, exists_rational_intertwiner_of_weight_vanishing, hg⟩ polynomial_coordinate_error hT ι s t ht l =>
    by_contra fun no => by
  classical
  replace no : ∀ i ∈ s, ∀ j ∈ s, IsTraceDualFrame 1 (g⁻¹ * ((t i)⁻¹ * t j) * g) → i = j := fun i a j b c => by_contra fun d => no ⟨i, a, j, b, d, c⟩
  obtain ⟨gp, ga, -⟩ := grp
  obtain ⟨g1, gi⟩ := gp _ (.inl (.inr rfl))
  have r2 := fun P Q => (red.2.1 P Q).2
  have h_loc_20501 := trace_dual_frame_of_cartier_conjugate hp.out hg.2.1 (trace_dual_frame_of_level bs.2.2.2.1) hg.2.2.1
  have h_loc_6982 : integral_matrix_candidates e γ θ γ := ⟨mem_integral_set_of_level_three bs.2.2.2.1, .refl _, exists_rational_intertwiner_of_weight_vanishing.2.2⟩
  let S : Submonoid (U D.n p) :=
    { carrier := {η | integral_matrix_candidates e γ θ η ∧ CompatibleValuationFamily P (P.exists_congruent_factor η.1) ∧ ∃ t ∈ T, IsTraceDualFrame 1 (g⁻¹ * (t * η) * g)}
      mul_mem' := fun ⟨a, b, t, c, d⟩ ⟨a', b', t', c', d'⟩ => ⟨⟨(gi _ a.1).2.2 _ a'.1, a.2.1.mul_left a'.2.1, a.2.2.mul_left a'.2.2⟩,
        (r2 _ _ b').2.1 _ (.inl (witt_lift_action_mul (P := P) _ _ ▸ (r2 _ _ b).2.2 _ (ga a'.1))), _, T.mul_mem c c',
        (d.mul d').reindex_bounded_family (conjugate_mul_of_commute ((hT _ c').2 _ (.inr a)) _ _ _)⟩
      one_mem' := ⟨⟨g1, .one_left _, .one_left _⟩, (witt_lift_one_apply (P := P)).symm ▸ (r2 _ _ exists_rational_intertwiner_of_weight_vanishing.2.1).2.1 _ (.inl (r2 _ _ exists_rational_intertwiner_of_weight_vanishing.2.1).1), 1, T.one_mem,
        (h_loc_20501.pow 0).reindex_bounded_family (by group)⟩ }
  have hS := polynomial_relation_of_automorphic_norm P b γ (S.map (Units.coeHom _)) (N₂ * (N₁ * 1 * N₁)) bs (by
    rintro _ ⟨η, ⟨a, b, t, c, d⟩, rfl⟩
    exact ⟨a.1, b, congrArg Units.val a.2.1, ((hT t c).1.exi_104.mul ((hg.2.1.mul d).mul hg.2.1.exi_104)).reindex_bounded_family (y := η) (by group)⟩)
  rw [Submonoid.coe_map, Units.coeHom_injective.encard_image, ← Nat.cast_pow] at hS
  have := finite_scale_index.IntegralPolynomial_2.alg_100 s (fun i j => ∃ η ∈ S, IsTraceDualFrame 1 (g⁻¹ * ((t i)⁻¹ * η * t j) * g)) (B := (3 * N * p) ^ integer_ring_criterion_of_saturation) (fun s' is_semisimple_ad_of_commuting l => ?_) fun j _ =>
    ⟨(encard_le_of_unique_relation _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.mul d.exi_104).reindex_bounded_family (by group))).trans hS,
      (encard_le_of_unique_relation _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.exi_104.mul d).reindex_bounded_family (by group))).trans hS⟩
  · have x1 : p ≤ N * p := Nat.le_mul_of_pos_left _ hg.2.2.2.1
    have deformed_anticommutator : 3 * N * p ≤ N * p * (N * p) := by rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    have cubic_parameter_bound : 2 * p ^ curve_point_bound_of_auxiliary_bounds + 1 ≤ N * p * (N * p) ^ curve_point_bound_of_auxiliary_bounds := (show _ ≤ 3 * p ^ curve_point_bound_of_auxiliary_bounds by have := pow_pos hp.out.pos curve_point_bound_of_auxiliary_bounds; omega).trans
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left x1 _))
    exact l.not_ge (this.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left deformed_anticommutator _) cubic_parameter_bound).trans_eq (by generalize N * p = X; ring)))
  have aeval_sum_eq_zero_iff := fun i (m : i ∈ s') => (ht i (is_semisimple_ad_of_commuting m)).1
  have key : ∀ i x M, Commute x (t i) → IsTraceDualFrame M (g⁻¹ * x * g) → matrix_level_condition M ((t i * g).1⁻¹ * x.1 * (t i * g).1) :=
    fun i x M c d => coe_units_inv (t i * g) ▸ d.reindex_bounded_family (y := (t i * g)⁻¹ * x * (t i * g)) (by
      conv_lhs => rw [← c.symm.inv_mul_cancel]
      group) rfl
  obtain ⟨i, m768693, j, exists_uniform_theta_exponent, ne, κ, h_loc_19066, h⟩ := exists_fiber_sum_ge_div _ _ γ θ ι _ (fun _ => P) (fun i => (t i * g).1) ⟨three_pos, dvd_rfl, K.curve_point_vanishing_of_fiber_hypotheses h3⟩
    l exists_rational_intertwiner_of_weight_vanishing.1 fun i m => ⟨(rat P b γ bs).1, exists_rational_intertwiner_of_weight_vanishing.2.1, K.mul_mem_fiber_index (ht i (is_semisimple_ad_of_commuting m)).2 polynomial_coordinate_error, key i γ 1 ((hT _ (aeval_sum_eq_zero_iff i m)).2 _ (.inr h_loc_6982)) h_loc_20501,
      key i θ N ((hT _ (aeval_sum_eq_zero_iff i m)).2 _ (.inl rfl)) hg.2.2.2⟩
  obtain ⟨⟨κ, rfl⟩, -⟩ := (gp _ (.inr ⟨_, rfl⟩)).2 κ h_loc_19066
  simp only [← coe_units_inv, ← Units.val_mul, Units.val_inj] at h
  have d : IsTraceDualFrame 1 (g⁻¹ * ((t i)⁻¹ * (t i * g * κ * (t j * g)⁻¹) * t j) * g) := (trace_dual_frame_of_level h_loc_19066).reindex_bounded_family (by group)
  have z : integral_matrix_candidates e γ θ _ := ⟨h.1, h.2.1, h.2.2.1⟩
  exact ⟨i, m768693, j, exists_uniform_theta_exponent, ne, _, ⟨z, (r2 _ _ h.2.2.2).1, _, T.mul_mem (T.inv_mem (aeval_sum_eq_zero_iff i m768693)) (aeval_sum_eq_zero_iff j exists_uniform_theta_exponent),
    d.reindex_bounded_family (by rw [mul_assoc (t i)⁻¹, ((hT _ (aeval_sum_eq_zero_iff j exists_uniform_theta_exponent)).2 _ (.inr z)).eq, mul_assoc (t i)⁻¹])⟩, d⟩

section
variable [hp : Fact p.Prime] (analytic_polynomial_of_matrix_bounds : E.graded_fraction_analytic_polynomial_bound) (not_countable_image_ball : E.UnitRatioConditions D) (h3 : 3 < p)
include analytic_polynomial_of_matrix_bounds not_countable_image_ball h3
theorem uniform_points_of_dehomogenization_2 {x : (transform_compatible D.n ℚ)ˣ} {F N₁ : ℕ} (hx : D.Hom D x.1) (sp : (minpoly ℚ x.1).Separable) (fixed_subfield : 0 < F) (n0 : 0 < N₁)
    {𝒪 : Submonoid (transform_compatible D.n ℚ)} (b : ∀ o ∈ 𝒪, ∃ A, pairing_condition_of_abs_det_le A = (N₁ : ℚ) • o) (o : (F : ℚ) • x.1 ∈ 𝒪 ∧ (F : ℚ) • x⁻¹.1 ∈ 𝒪) :
    ∃ t : U D.n p, t.1 ∈ fib_100 D p ∧ (∀ q : prime_matrix_type p, ¬ q.1.1 ∣ F → ev q t = ev q (le_pow_of_exponent_le p (x ^ local_number_field_estimate D.n))) ∧
      (∀ η, Commute η (le_pow_of_exponent_le p x) → Commute η t) ∧ ∃ M, ∀ k : ℕ, IsTraceDualFrame M (t ^ k) := by
  classical
  choose τ t1 t2 j matrix_submodule_bound_combined using fun q : prime_matrix_type p => PolynomialMethods.IntegralPolynomial_7.polynomial_prime_estimate_4 _ D.L q.1.1 (ev q (le_pow_of_exponent_le p x)) (L.killing_det_ne_zero D.mem) (map_ad_intertwining _ (map_ad_intertwining _ hx.1))
    ⟨_, sp.map (f := algebraMap ℚ _), by
      rw [Polynomial.aeval_map_algebraMap]
      exact (Polynomial.aeval_algHom_apply (Algebra.ofId ℚ ℚ_[q.1.1]).mapMatrix x.1 _).trans (by rw [minpoly.aeval, map_zero])⟩
  have ind : ∀ S : Finset (prime_matrix_type p), ∃ σ : U D.n p, σ.1 ∈ fib_100 D p ∧ ∀ q, ev q σ = if q ∈ S then τ q else 1 := fun S => by
    induction S using Finset.cons_induction with
    | empty => exact ⟨1, K.fiber_mem_of_subspace_divisor K.one_add_sqrt_le_two, by simp⟩
    | cons q S m ih =>
      obtain ⟨σ, a, c⟩ := ih
      obtain ⟨ρ, r1, r2⟩ := B.fiber_transform_compatibility h3 analytic_polynomial_of_matrix_bounds not_countable_image_ball (t1 q)
      obtain ⟨ρ, rfl⟩ := (B.field_automorphism_of_fiber h3 r1).1
      refine ⟨σ * ρ, K.mul_mem_fiber_index a r1, fun q' => ?_⟩
      rw [map_mul, c]
      obtain rfl | ne := eq_or_ne q' q
      · rw [if_neg m, if_pos (Finset.mem_cons_self _ _), one_mul]; exact Units.ext r2.1
      · rw [show ev q' ρ = 1 from Units.ext (r2.2 q' ne), mul_one]; simp [ne]
  obtain ⟨S, hS⟩ : ∃ S : Finset (prime_matrix_type p), ∀ q, q ∈ S ↔ q.1.1 ∣ F := ⟨F.divisors.preimage (·.1.1) fun _ _ _ _ e => Subtype.ext (Subtype.ext e),
    fun q => Finset.mem_preimage.trans (Nat.mem_divisors.trans (and_iff_left fixed_subfield.ne'))⟩
  obtain ⟨σ, a, c⟩ := ind S
  have e1 : ∀ q : prime_matrix_type p, ¬ q.1.1 ∣ F → ev q (le_pow_of_exponent_le p x ^ local_number_field_estimate D.n * σ) = ev q (le_pow_of_exponent_le p (x ^ local_number_field_estimate D.n)) := fun q m => by
    rw [map_mul, c, if_neg (mt (hS q).1 m), mul_one, map_pow (le_pow_of_exponent_le p)]
  refine ⟨le_pow_of_exponent_le p x ^ local_number_field_estimate D.n * σ, K.mul_mem_fiber_index (B.pow_mem_fiber_index (K.skew_adjoint_mem_fiber (exists_coprime_multiplier hx (mul_pos n0 fixed_subfield) (by rw [Nat.cast_mul, mul_smul]; exact b _ o.1)
    (by rw [Nat.cast_mul, mul_smul]; exact b _ o.2))) _) a, e1, fun η k => (k.pow_right _).mul_right (Units.ext (matrix_ext_of_eval_eq fun q =>
      congrArg Units.val (show ev q _ = ev q _ from ?_))), N₁ * ∏ q ∈ S, q.1.1 ^ j q, fun k => exists_bounded_germ_expression.2 ⟨mul_pos n0 (Finset.prod_pos fun q _ =>
        pow_pos q.1.2.pos _), fun q => ?_⟩⟩
  · rw [map_mul, map_mul, c]
    split_ifs
    exacts [t2 q _ (k.map (ev q)), Commute.one_right _]
  by_cases m : q.1.1 ∣ F
  · have e2 : ev q ((le_pow_of_exponent_le p x ^ local_number_field_estimate D.n * σ) ^ k) = (ev q (le_pow_of_exponent_le p x) ^ local_number_field_estimate D.n * τ q) ^ k := by
      rw [map_pow, map_mul, c, if_pos ((hS q).2 m), map_pow]
    have : ∀ y : U D.n p, (∀ u v, ‖(ev q y).1 u v‖ ≤ q.1.1 ^ j q) → CartierOperator q 1 (((N₁ * ∏ q ∈ S, q.1.1 ^ j q : ℕ) : EventuallyRingHom p) • y.1) := fun y r =>
      cartier_operator_of_smul ((Finset.dvd_prod_of_mem (fun q : prime_matrix_type p => q.1.1 ^ j q) ((hS q).2 m)).mul_left _) fun u v =>
        ((norm_mul ((q.1.1 ^ j q : ℕ) : ℚ_[q.1.1]) _).trans_le (mul_le_mul_of_nonneg_left (r u v) (norm_nonneg _))).trans_eq (by
          rw [Nat.cast_pow, norm_pow, Padic.norm_p, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 q.1.2.ne_zero), one_pow])
    exact ⟨this _ fun u v => e2 ▸ (matrix_submodule_bound_combined q k u v).1, this _ fun u v => by rw [map_inv, e2]; exact (matrix_submodule_bound_combined q k u v).2⟩
  have : ∀ (y : (transform_compatible D.n ℚ)ˣ) t, (F : ℚ) • y.1 ∈ 𝒪 → ev q (le_pow_of_exponent_le p (y ^ (local_number_field_estimate D.n * k))) = ev q t →
      CartierOperator q 1 (((N₁ * ∏ q ∈ S, q.1.1 ^ j q : ℕ) : EventuallyRingHom p) • t.1) := fun y t r e => cartier_operator_of_smul (dvd_mul_right _ _) (cartier_smul_of_eval_eq e
    (cartier_operator_of_scaled_relation (F := F ^ (local_number_field_estimate D.n * k)) (fun d => m (q.1.2.dvd_of_dvd_pow d)) (b _ (by
      rw [Nat.cast_pow, Units.val_pow_eq_pow_val, ← smul_pow]; exact pow_mem r _))))
  have e2 : ev q (le_pow_of_exponent_le p (x ^ (local_number_field_estimate D.n * k))) = ev q ((le_pow_of_exponent_le p x ^ local_number_field_estimate D.n * σ) ^ k) := by rw [map_pow _ _ k, e1 q m, pow_mul, map_pow _ _ k, map_pow _ _ k]
  exact ⟨this x _ o.1 e2, this x⁻¹ _ o.2 (by rw [inv_pow, map_inv, map_inv, map_inv, e2])⟩

variable {e : RationalMatrixAlgebraConditions D C p} {P : WittCoordinateLift e} {γ θ g w : U D.n p} {c N N₁ : ℕ} (h : PolynomialMethods.IntegralPolynomial_7.PeriodGrowthBounds e c) (hw : w.1 ∈ fib_100 D p) (iterated_directional_deriv : IsTraceDualFrame 1 w)
include h hw iterated_directional_deriv
theorem finite_product_modular_divisibility (d : ModularDivisibilityData e P γ θ g N N₁) (polynomial_coordinate_error : g.1 ∈ fib_100 D p) (𝒪 : Submonoid (transform_compatible D.n ℚ)) (b : ∀ o ∈ 𝒪, ∃ A, pairing_condition_of_abs_det_le A = (N₁ : ℚ) • o) {ι : Type}
    (s : Finset ι) (x : ι → (transform_compatible D.n ℚ)ˣ) (F : ι → ℕ) (hx : ∀ i ∈ s, (D.Hom D (x i).1 ∧ (minpoly ℚ (x i).1).Separable ∧ 0 < F i ∧
      ∀ j ∈ s, Commute (le_pow_of_exponent_le p (x j)) (le_pow_of_exponent_le p (x i))) ∧ (∀ η, η = θ ∨ integral_matrix_candidates e γ θ η → Commute (w⁻¹ * η * w) (le_pow_of_exponent_le p (x i))) ∧
      (F i : ℚ) • (x i).1 ∈ 𝒪 ∧ (F i : ℚ) • (x i)⁻¹.1 ∈ 𝒪) (l : (N * p) ^ c < s.card) : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧
      ∀ q : prime_matrix_type p, ¬ q.1.1 ∣ F i * F j → CartierOperator q 1 (g⁻¹ * (w * le_pow_of_exponent_le p ((x i ^ local_number_field_estimate D.n)⁻¹ * x j ^ local_number_field_estimate D.n) * w⁻¹) * g).1 ∧
        CartierOperator q 1 (g⁻¹ * (w * le_pow_of_exponent_le p ((x j ^ local_number_field_estimate D.n)⁻¹ * x i ^ local_number_field_estimate D.n) * w⁻¹) * g).1 := by
  choose! t t1 t2 matrix_submodule_bound_combined M integral_base_of_positive_level using fun i m => uniform_points_of_dehomogenization_2 analytic_polynomial_of_matrix_bounds not_countable_image_ball h3 (hx i m).1.1 (hx i m).1.2.1 (hx i m).1.2.2.1 d.hg.2.1.1 b (hx i m).2.2
  obtain ⟨T, N₂, T1, adjoint_translation_formula⟩ := exists_subgroup_with_uniform_bound (fun i => w * t i * w⁻¹) (fun η => (η = θ ∨ integral_matrix_candidates e γ θ η) ∨ ∃ j ∈ s, η = w * t j * w⁻¹) s fun i m =>
    ⟨⟨M i, fun k => ((iterated_directional_deriv.mul (integral_base_of_positive_level i m k)).mul iterated_directional_deriv.exi_104).reindex_bounded_family conj_pow.symm⟩, .inr ⟨i, m, rfl⟩, fun η a => commute_conj_iff (matrix_submodule_bound_combined i m _ (a.elim
      ((hx i m).2.1 η) fun ⟨j, m', a⟩ => by
        rw [a, show w⁻¹ * (w * t j * w⁻¹) * w = t j by group]
        exact (matrix_submodule_bound_combined j m' _ ((hx j m').1.2.2.2 i m)).symm))⟩
  obtain ⟨i, m768693, j, exists_uniform_theta_exponent, ne, r⟩ := h P γ θ g N N₁ N₂ T d polynomial_coordinate_error (fun t m => ⟨(adjoint_translation_formula t m).1, fun η a => (adjoint_translation_formula t m).2 η (.inl a)⟩) ι s _
    (fun i m => ⟨T1 i m, K.mul_mem_fiber_index (K.mul_mem_fiber_index hw (t1 i m)) (coe_units_inv w ▸ (K.fiber_mul_inv_and_mem h3 hw).2)⟩) l
  refine ⟨i, m768693, j, exists_uniform_theta_exponent, ne, fun q a => ?_⟩
  have a1 := t2 i m768693 q fun b => a (b.mul_right _)
  have a2 := t2 j exists_uniform_theta_exponent q fun b => a (b.mul_left _)
  have : ∀ i j, ev q (t i) = ev q (le_pow_of_exponent_le p (x i ^ local_number_field_estimate D.n)) → ev q (t j) = ev q (le_pow_of_exponent_le p (x j ^ local_number_field_estimate D.n)) →
      IsTraceDualFrame 1 (g⁻¹ * (w * ((t i)⁻¹ * t j) * w⁻¹) * g) → CartierOperator q 1 (g⁻¹ * (w * le_pow_of_exponent_le p ((x i ^ local_number_field_estimate D.n)⁻¹ * x j ^ local_number_field_estimate D.n) * w⁻¹) * g).1 :=
    fun i j a b r u v => entry_eq_of_eval_eq (show ev q (g⁻¹ * (w * ((t i)⁻¹ * t j) * w⁻¹) * g) =
      ev q (g⁻¹ * (w * le_pow_of_exponent_le p ((x i ^ local_number_field_estimate D.n)⁻¹ * x j ^ local_number_field_estimate D.n) * w⁻¹) * g) by simp only [map_mul, map_inv, a, b]) u v ▸ (trace_dual_one_iff.1 r q).1 u v
  exact ⟨this i j a1 a2 (r.reindex_bounded_family (by group)), this j i a2 a1 (r.exi_104.reindex_bounded_family (by group))⟩
theorem matrix_congruence_of_level_condition {b u} {W : ℕ → matrix_transformation_group D.n} (bs : AnalyticParametrization P b γ.1) (exists_rational_intertwiner_of_weight_vanishing : θ.1 ∈ fib_100 D p ∧ CompatibleValuationFamily P (P.exists_congruent_factor θ.1) ∧ Commute γ θ) (h_loc_23986 : IsTraceDualFrame N θ) (root_system_element : TwoPointTestFunction u γ.1)
    (lw : ∀ M, Ari_100 p M → matrix_congruent_at_level M (skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le (W M).1)) w.1) (Q : transform_compatible D.n ℚ → Prop) (hQ : ∀ s : (transform_compatible D.n ℚ)ˣ, D.Hom D s.1 → Q s.1 →
      ((minpoly ℚ s.1).Separable ∧ ∀ s' : (transform_compatible D.n ℚ)ˣ, D.Hom D s'.1 → Q s'.1 → Commute (le_pow_of_exponent_le p s') (le_pow_of_exponent_le p s)) ∧ ∀ η, η = θ ∨ integral_matrix_candidates e γ θ η → Commute (w⁻¹ * η * w) (le_pow_of_exponent_le p s)) {g : transform_compatible D.n ℚ} (lv : Ari_100 p N₁) (hg : D.Hom D g)
    (cg : skew_adjoint_of_hermitian_contraction p g * θ.1 = θ.1 * skew_adjoint_of_hermitian_contraction p g) (dg : polynomial_ideal_point_set_condition N₁ g) (invariant_form_functional : ∃ A, pairing_condition_of_abs_det_le (u (N₁ ^ 2)) * g = g * pairing_condition_of_abs_det_le A) :
    Set.encard {Λ : Set (transform_compatible D.n ℚ) | ∃ (s : transform_compatible D.n ℚ) (d : ℕ), D.Hom D s ∧ Q s ∧ d.Coprime N₁ ∧ polynomial_ideal_point_set_condition d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : transform_compatible D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = s ^ local_number_field_estimate D.n * pairing_condition_of_abs_det_le (W (N₁ ^ 2))⁻¹.1 * g * pairing_condition_of_abs_det_le A}} ≤ ((N * p) ^ c : ℕ) := by
  obtain ⟨g, rfl⟩ := polynomial_ideal_point_set_condition.exists_adjoin_coeffs_of_valuation_cover dg
  obtain ⟨A, invariant_form_functional⟩ := invariant_form_functional
  have exists_square_decomposition_of_quartic : Ari_100 p (N₁ ^ 2) := ⟨pow_pos lv.1 2, dvd_pow lv.2.1 two_ne_zero, lv.2.2.pow_left 2⟩
  have bounded_relation_complexity_comp := trace_pairing_nondegenerate (p := p) dg
  replace lw := valuation_condition_iff_cartier_1.1 (lw _ exists_square_decomposition_of_quartic)
  generalize W (N₁ ^ 2) = W at lw
  let V := exists_bounded_conjugate_cocharacter (Int.castRingHom ℚ) W
  have sub : ∀ x y : (transform_compatible D.n ℚ)ˣ, (∀ q : prime_matrix_type p, q.1.1 ∣ N₁ → CartierOperator q 1 ((le_pow_of_exponent_le p g)⁻¹ * (w * le_pow_of_exponent_le p (x⁻¹ * y) * w⁻¹) * le_pow_of_exponent_le p g).1) → ∀ B,
      (∃ (d' : ℕ) (A : transform_compatible D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = y.1 * V⁻¹.1 * g * pairing_condition_of_abs_det_le A) →
      ∃ (d' : ℕ) (A : transform_compatible D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = x.1 * V⁻¹.1 * g * pairing_condition_of_abs_det_le A := fun x y k B ⟨d, A, a, b⟩ => by
    obtain ⟨d', A', -, a', b'⟩ := exists_local_integral_of_valuation_mem {q : prime_matrix_type p | q.1.1 ∣ N₁} one_pos (α := (g⁻¹ * V * x⁻¹ * (y * V⁻¹ * g)).1) fun q m => by
      have := ((cartier_operator_conjugate (x := le_pow_of_exponent_le p V * w⁻¹) bounded_relation_complexity_comp (valuation_condition_iff_cartier_1.2 fun q => ?_) q).definable_matrix_mul_eq_one (k q m)).definable_matrix_mul_eq_one (cartier_operator_conjugate (x := w * le_pow_of_exponent_le p V⁻¹) bounded_relation_complexity_comp (valuation_condition_iff_cartier_1.2 fun q => ?_) q)
      · rw [← Units.val_mul, ← Units.val_mul, show _ * _ = le_pow_of_exponent_le p (g⁻¹ * V * x⁻¹ * (y * V⁻¹ * g)) by simp only [map_mul, map_inv]; group] at this
        rwa [Nat.cast_one, norm_one]
      · have := (lw q).mul (trace_dual_one_iff.1 iterated_directional_deriv q).2 (norm_nonneg _) one_pos.le
        rwa [mul_one, sub_mul, w.mul_inv] at this
      · have := (lw q).symm.mul (cartier_operator_of_integer_matrix W⁻¹.1) (norm_nonneg _) one_pos.le
        rwa [mul_one, sub_mul, ← local_matrix_map_mul, ← coordinate_map_mul_vec, W.mul_inv, K.det_bound_one, endpoint_order_one] at this
    refine ⟨d' * d, A' * A, (Nat.coprime_of_dvd fun l hl c c' => a' ⟨⟨l, hl⟩, fun e => ?_⟩ c' c).mul_left a, ?_⟩
    · exact hp.out.coprime_iff_not_dvd.1 lv.2.2.symm (e ▸ c')
    rw [Nat.cast_one, one_smul] at b'
    rw [Nat.cast_mul, mul_smul, b, coordinate_map_mul_vec, ← b', smul_mul_assoc, mul_smul_comm, ← mul_assoc]
    simp only [← Units.val_mul]
    congr 3
    group
  refine finite_scale_index.IntegralPolynomial_2.encard_le_of_finset_card_le fun s hs => not_lt.1 fun l => ?_
  have : ∀ Λ ∈ s, ∃ (x : (transform_compatible D.n ℚ)ˣ) (d : ℕ), D.Hom D x.1 ∧ Q x.1 ∧ d.Coprime N₁ ∧ polynomial_ideal_point_set_condition d x.1 ∧
      Λ = {B | ∃ (d' : ℕ) (A : transform_compatible D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = (x ^ local_number_field_estimate D.n).1 * V⁻¹.1 * g * pairing_condition_of_abs_det_le A} := fun Λ m => by
    obtain ⟨x, d, k⟩ := hs m
    obtain ⟨x, rfl⟩ := polynomial_ideal_point_set_condition.exists_adjoin_coeffs_of_valuation_cover k.2.2.2.1
    exact ⟨x, d, k⟩
  choose! x F x1 deformed_anticommutator cubic_parameter_bound delta_le_initial_mul_pow_two differential_criterion_of_chordal_bounds using this
  obtain ⟨i, m768693, j, exists_uniform_theta_exponent, ne, r⟩ := finite_product_modular_divisibility analytic_polynomial_of_matrix_bounds not_countable_image_ball h3 h hw iterated_directional_deriv (g := le_pow_of_exponent_le p g) ⟨⟨b, bs⟩, exists_rational_intertwiner_of_weight_vanishing, map_ad_intertwining _ hg.1, bounded_relation_complexity_comp, fun q => cartier_operator_conjugation_transfer bounded_relation_complexity_comp
    (valuation_condition_iff_cartier_1.1 (root_system_element _ exists_square_decomposition_of_quartic.1 exists_square_decomposition_of_quartic.2.2) q).symm (cartier_operator_congr ((mul_assoc _ _ _).trans ((congrArg (_ * ·) ((local_matrix_map_mul _ _).symm.trans
      ((congrArg _ invariant_form_functional).trans (local_matrix_map_mul _ _)))).trans ((le_pow_of_exponent_le p g).inv_mul_cancel_left _))) (cartier_operator_of_integer_matrix A)), h_loc_23986.reindex_bounded_family (by rw [mul_assoc, ← show le_pow_of_exponent_le p g * θ = θ * le_pow_of_exponent_le p g from Units.ext cg, inv_mul_cancel_left])⟩
    (K.skew_adjoint_mem_fiber (exists_coprime_multiplier hg dg.1 (dg.2.2.imp fun _ a => a.elim fun _ => And.left) (coe_units_inv g ▸ dg.2.2.elim fun _ a => a.imp fun _ => And.right))) (MonoidHom.mrange (Int.castRingHom ℚ).mapMatrix) (by rintro _ ⟨A, rfl⟩; exact ⟨_, matrix_cast_smul N₁ A⟩) s x F (fun i m =>
      let ⟨pair_eq_code_of_equality, _, A, B, a, b⟩ := delta_le_initial_mul_pow_two i m; let k := hQ _ (x1 i m) (deformed_anticommutator i m)
      ⟨⟨x1 i m, k.1.1, pair_eq_code_of_equality, fun j m' => k.1.2 _ (x1 j m') (deformed_anticommutator j m')⟩, k.2, ⟨A, a⟩, B, coe_units_inv (x i) ▸ b⟩) l
  replace r := fun (q : prime_matrix_type p) (m : q.1.1 ∣ N₁) => r q fun k => q.1.2.not_dvd_one (((cubic_parameter_bound i m768693).mul_left (cubic_parameter_bound j exists_uniform_theta_exponent)).gcd_eq_one ▸ Nat.dvd_gcd k m)
  exact ne ((differential_criterion_of_chordal_bounds i m768693).trans ((Set.ext fun B => ⟨sub _ _ (fun q m => (r q m).2) B, sub _ _ (fun q m => (r q m).1) B⟩).trans (differential_criterion_of_chordal_bounds j exists_uniform_theta_exponent).symm))

end
theorem natural_bound_of_arithmetic_variety (analytic_polynomial_of_matrix_bounds : E.graded_fraction_analytic_polynomial_bound) (aut : has_prescribed_valuation_exponents.field_extension_polynomial_condition) (exists_ring_model_of_product_independence : polynomial_family_property_1) (arithmetic_variety_of_minpoly : arithmetic_variety_condition_1) : PolynomialMethods.IntegralPolynomial_7.prime_polynomial_condition := fun D C p hp e h3 integer_ring_criterion_of_saturation c1 c2 curve_point_vanishing_of_fiber_hypotheses not_countable_image_ball lie_102 grp red matrix_criterion_of_valuation_reduction split_frame_polynomial_bound
    P b γ u t θ N W w 𝔱 V x bs mk root_system_element cN exists_rational_intertwiner_of_weight_vanishing matrix_condition_of_principal_part lw ⟨wK, ⟨x₀, homogeneous_relation_matrix⟩, tg⟩ hx tV hw c' hc => by
  have ga := grp.2.1
  obtain ⟨r1, r2, -⟩ := red
  replace split_frame_polynomial_bound := split_frame_polynomial_bound.2
  obtain ⟨w, rfl⟩ := isUnit_nonsing_inv_iff.1 (split_frame_polynomial_bound _ wK.1).1.1
  have h_loc_16146 := (split_frame_polynomial_bound _ bs.2.2.2.1.1).1
  obtain ⟨γ, rfl⟩ := h_loc_16146.1
  obtain ⟨θ, rfl⟩ := polynomial_ideal_point_set_condition.exists_adjoin_coeffs_of_valuation_cover (ideal_point_of_weighted_pullback exists_rational_intertwiner_of_weight_vanishing.1)
  simp only [root_coroot_compatibility_3, ← coe_units_inv, inv_inv] at wK tg
  have iterated_directional_deriv : IsTraceDualFrame 1 w := (trace_dual_frame_of_level wK).exi_104
  have localize_at_element : SurjectiveParabolicLieEndomorphism D.L w.1 := SurjectiveParabolicLieEndomorphism.exi_104 (split_frame_polynomial_bound _ wK.1).1.2 w.inv_mul
  have h_loc_7326 : Commute γ (le_pow_of_exponent_le p θ) := Units.ext (commute_of_mem_adjoin_1 exists_rational_intertwiner_of_weight_vanishing.2.1 h_loc_16146 (adic_completion_congr hp.out h3 root_system_element (exists_ring_model_of_product_independence D C _ _ _ mk t matrix_condition_of_principal_part)))
  have bounded_weighted_family_estimate : Commute w (le_pow_of_exponent_le p θ) := Units.ext (commute_of_mem_adjoin_1 exists_rational_intertwiner_of_weight_vanishing.2.1 ⟨w.isUnit, localize_at_element⟩ (by
    have := lifted_matrix_mul_vec_eq_zero hp.out h3 (Φ := 1) (z := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) (a := w.1 - 1) fun M l => ⟨pairing_condition_of_abs_det_le (W M).1 - 1, valuation_condition_iff_cartier_1.2 fun q => by
      rw [skew_adjoint_sub, endpoint_order_one, sub_sub_sub_cancel_right]; exact valuation_condition_iff_cartier_1.1 (lw M l.1 l.2.2) q, by
      rw [one_mul, sub_mulVec, one_mulVec, sub_eq_zero]; exact (local_approximation_bound.int_mul_vec_cast_rat _ _).symm.trans (congrArg prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (hw M l).1)⟩
    rwa [endpoint_order_one, one_mul, sub_mulVec, one_mulVec, sub_eq_zero] at this))
  have h_loc_15114 := K.skew_adjoint_mem_fiber (p := p) exists_rational_intertwiner_of_weight_vanishing.1
  have fx : ∀ η, integral_matrix_candidates e γ (le_pow_of_exponent_le p θ) η → ∀ z ∈ 𝔱, (w⁻¹ * η * w).1 *ᵥ isa_101 p z = isa_101 p z := fun η a z m =>
    (mulVec_mulVec _ _ _).symm.trans ((tg _ a.1).1.1 ⟨congrArg Units.val a.2.1, congrArg Units.val a.2.2⟩ z m)
  have witt_polynomial_component : w.1 ∈ fib_100 D p := by simpa only [← coe_units_inv, inv_inv] using (K.fiber_mul_inv_and_mem h3 wK.1).2
  have dt := fun s : (transform_compatible D.n ℚ)ˣ => ((isUnit_iff_isUnit_det _).1 s.isUnit).ne_zero
  refine And.symm ⟨⟨hx, fun z m => by_contra fun k => ?_, hw, trivial⟩, mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _),
    fun N₁ g lv hg gt dg invariant_form_functional => (matrix_congruence_of_level_condition analytic_polynomial_of_matrix_bounds not_countable_image_ball h3 (θ := le_pow_of_exponent_le p θ) lie_102 witt_polynomial_component iterated_directional_deriv bs ⟨h_loc_15114, ?_, h_loc_7326⟩
    (trace_pairing_nondegenerate (ideal_point_of_weighted_pullback exists_rational_intertwiner_of_weight_vanishing.1)) root_system_element (fun M l => lw M l.1 l.2.2) _ (fun s a b => ⟨⟨(aut D x₀ homogeneous_relation_matrix.1.1 _ a.1 (dt s) (fixes_residue_of_fixes_generators homogeneous_relation_matrix.1.2.2 b)).2.1,
      fun s' a' b' => let ⟨_, m, k⟩ := arithmetic_variety_of_minpoly D 𝔱 x₀ s homogeneous_relation_matrix ⟨a, dt s, b⟩
        Units.ext (commute_of_mem_adjoin_1 k ⟨(le_pow_of_exponent_le p s').isUnit, map_ad_intertwining (exists_ring_realization_of_stabilizer p) a'.1⟩ ((padic_cast_mul_vec _ _).trans (congrArg _ (b' _ m))))⟩, fun η c => ?_⟩) lv hg (commute_of_mem_adjoin_1 exists_rational_intertwiner_of_weight_vanishing.2.1
      ⟨(polynomial_ideal_point_set_condition.exists_adjoin_coeffs_of_valuation_cover dg).map (exists_ring_realization_of_stabilizer p).mapMatrix, map_ad_intertwining (exists_ring_realization_of_stabilizer p) hg.1⟩ (by rw [padic_cast_mul_vec, gt])) dg invariant_form_functional).trans
    (Nat.cast_le.2 (Nat.pow_le_pow_right (mul_pos exists_rational_intertwiner_of_weight_vanishing.1.1 hp.out.pos) hc))⟩
  · obtain ⟨φ, a, b⟩ := V.exists_dual_map_eq_bot_of_notMem k inferInstance
    have := (Submodule.span_le (p := LinearMap.ker (skew_adjoint_of_hermitian_contraction p (LinearMap.toMatrix' (φ.smulRight z)) * w⁻¹.1).mulVecLin)).2 (by
      rintro _ ⟨v, mv, rfl⟩
      refine lifted_matrix_mul_vec_eq_zero hp.out h3 fun M l => ⟨pairing_condition_of_abs_det_le (W M)⁻¹.1, valuation_condition_iff_cartier_1.2 fun q => K.cartier_operator_sub_inverses (valuation_condition_iff_cartier_1.1 (lw M l.1 l.2.2) q) (norm_nonneg _)
        (le_pow_of_exponent_le p (exists_bounded_conjugate_cocharacter (Int.castRingHom ℚ) (W M))).inv_mul w.mul_inv (cartier_operator_of_integer_matrix _) (trace_dual_one_iff.1 iterated_directional_deriv q).2, ?_⟩
      have i : ∀ v, pairing_condition_of_abs_det_le (W M)⁻¹.1 *ᵥ pairing_condition_of_abs_det_le (W M).1 *ᵥ v = v := fun v => by
        rw [mulVec_mulVec, ← coordinate_map_mul_vec, Units.inv_mul, K.det_bound_one, one_mulVec]
      obtain ⟨v', e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective ((pairing_condition_of_abs_det_le (W M).1).mulVecLin.restrict (hw M l).2) from
        fun _ _ e => Subtype.ext ((i _).symm.trans ((congrArg (_ *ᵥ ·.1) e).trans (i _)))) ⟨v, mv⟩
      rw [← mulVec_mulVec, ← show pairing_condition_of_abs_det_le (W M).1 *ᵥ v'.1 = v from congrArg Subtype.val e, i, LinearMap.toMatrix'_mulVec,
        LinearMap.smulRight_apply, show φ v' = 0 from b.le ⟨_, v'.2, rfl⟩, zero_smul]) (tV z m)
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, Units.inv_mul_cancel_right, padic_cast_mul_vec, LinearMap.toMatrix'_mulVec] at this
    exact smul_ne_zero a (fun e : z = 0 => k (e ▸ V.zero_mem)) (rational_coordinate_embedding_injective (this.trans (funext fun _ => funext fun _ => Rat.cast_zero.symm)))
  · obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact (((r2 _ _).2 (r1 P ok).1).2.1 ⟨P.y, P.a * skew_adjoint_of_hermitian_contraction p θ, P.E * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses θ⁻¹.1⟩ (.inr ⟨N, cN, θ, exists_rational_intertwiner_of_weight_vanishing.1, (coordinate_transform_fixed_point exists_rational_intertwiner_of_weight_vanishing matrix_condition_of_principal_part).symm,
      by rw [a1, one_mul, mul_one], by rw [Matrix.mul_assoc, ← matrix_lift_mul_2, θ.inv_mul, transform_single_one, Matrix.mul_one]⟩)).valuation_comparison_of_linear_forms _
  obtain ⟨t₀, m, k⟩ := arithmetic_variety_of_minpoly D 𝔱 x₀ s homogeneous_relation_matrix ⟨a, ((isUnit_iff_isUnit_det _).1 s.isUnit).ne_zero, b⟩
  refine Units.ext (commute_of_mem_adjoin_1 k ⟨Units.isUnit _, ((localize_at_element.exi_104 w.mul_inv).mul (split_frame_polynomial_bound _ (c.elim (· ▸ h_loc_15114) (ga ·.1))).1.2).mul localize_at_element⟩
    (c.elim (fun c => ?_) (fx _ · _ m)))
  have := fx (le_pow_of_exponent_le p θ ^ curve_point_vanishing_of_fiber_hypotheses) ⟨(split_frame_polynomial_bound _ h_loc_15114).2, h_loc_7326.symm.pow_left _, .pow_self _ _⟩ _ m
  rw [(bounded_weighted_family_estimate.pow_right _).inv_mul_cancel, ← map_pow] at this
  rw [c, bounded_weighted_family_estimate.inv_mul_cancel]
  exact (padic_cast_mul_vec _ _).trans (congrArg _ ((pow_one θ.1 ▸ (exists_rational_intertwiner_of_weight_vanishing.2.2 1 one_pos).2 _).2 (((exists_rational_intertwiner_of_weight_vanishing.2.2 _ matrix_criterion_of_valuation_reduction).2 _).1 (rational_coordinate_embedding_injective ((padic_cast_mul_vec _ _).symm.trans this)))))

end finite_scale_index.RankedValueSpace.IntegralPolynomial_2
