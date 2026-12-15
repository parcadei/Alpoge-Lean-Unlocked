import P.ExistsValuationAdaptedCoordinates_M35471

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.IntegralPolynomial_2
open Matrix IsHypersurfacePresentation
open L (SurjectiveParabolicLieEndomorphism)
open multivariate_polynomial_analytic_hypothesis (Ari_100 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
theorem commuting_group_product_cancel {G : Type} [Group G] {t x : G} (c : Commute x t) (g A B : G) :
    B * (((t * g)⁻¹ * (A * B))⁻¹ * (g⁻¹ * x * g) * ((t * g)⁻¹ * (A * B))) * B⁻¹ = A⁻¹ * x * A := by
  conv_rhs => rw [← c.symm.mul_inv_cancel]
  group
theorem conjugate_mul_of_commute {G : Type} [Group G] {t x : G} (c : Commute x t) (g s y : G) :
    g⁻¹ * (s * x) * g * (g⁻¹ * (t * y) * g) = g⁻¹ * (s * t * (x * y)) * g := by
  rw [mul_assoc s t, ← mul_assoc t, ← c.eq]; group
theorem encard_le_of_unique_relation {ι β : Type} {A : Set ι} {S : Set β} (R : ι → β → Prop) (h : ∀ i ∈ A, ∃ η ∈ S, R i η)
    (u : ∀ i ∈ A, ∀ j ∈ A, ∀ η, R i η → R j η → i = j) : A.encard ≤ S.encard := by
  choose f a b using h
  exact Function.Embedding.encard_le ⟨fun i => ⟨f i i.2, a _ _⟩, fun i j e => Subtype.ext (u _ i.2 _ j.2 _ (b _ _) 
    ((show f i i.2 = f j j.2 from congrArg Subtype.val e) ▸ b j j.2))⟩
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [hp : Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p)
def integral_matrix_candidates (γ θ η : U D.n p) : Prop := η.1 ∈ e.eventual_transform_set ∧ Commute η γ ∧ Commute η θ
structure ModularDivisibilityData (P : WittCoordinateLift e) (γ θ g : U D.n p) (N N₁ : ℕ) : Prop where
  bs : ∃ b, AnalyticParametrization P b γ.1
  exists_rational_intertwiner_of_weight_vanishing : θ.1 ∈ fib_100 D p ∧ CompatibleValuationFamily P (P.exists_congruent_factor θ.1) ∧ Commute γ θ
  hg : SurjectiveParabolicLieEndomorphism D.L g.1 ∧ IsTraceDualFrame N₁ g ∧ (∀ q, CartierOperator q 1 (g⁻¹ * γ * g).1) ∧ IsTraceDualFrame N (g⁻¹ * θ * g)
def PeriodGrowthBounds (c : ℕ) : Prop := ∀ P γ θ g N N₁ (T : Subgroup (U D.n p)), ModularDivisibilityData e P γ θ g N N₁ →
  (∀ t ∈ T, SurjectiveParabolicLieEndomorphism D.L t.1 ∧ IsTraceDualFrame N₁ t ∧ ∀ η, η = θ ∨ integral_matrix_candidates e γ θ η → Commute η t) → ∀ (ι : Type) (s : Finset ι) (t : ι → U D.n p),
    (∀ i ∈ s, t i ∈ T) → (N * p) ^ c < s.card → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ IsTraceDualFrame 1 (g⁻¹ * ((t i)⁻¹ * t j) * g)
theorem trace_dual_frame_of_level {k : U D.n p} (h : k.1 ∈ exists_subgroup_matrix_decomposition D p 3) : IsTraceDualFrame 1 k := trace_dual_one_iff.2 fun q => coe_units_inv k ▸ cartier_operator_and_inv h q
omit hp in
theorem lie_102 (grp : even_theta_relations_condition_5) (red : valuation_reduction_principle) (rat : theta_valuation_condition) (exists_fiber_sum_ge_div : simultaneous_centralizer_valuation_compatibility) (polynomial_relation_of_automorphic_norm : eventually_subset_of_iterate_locus_closure) (gen : prime_matrix_condition_14) : uniform_matrix_algebra_condition fun e c => PeriodGrowthBounds e c := fun D C g₀ complexity_select_option => by
  obtain ⟨N₀, 𝒮, n0, gen⟩ := gen D
  obtain ⟨c1, -, grp⟩ := grp D C g₀ complexity_select_option
  obtain ⟨c2, -, red⟩ := red D C g₀ complexity_select_option
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, rat⟩ := rat D C g₀ complexity_select_option
  obtain ⟨integer_ring_criterion_of_saturation, -, exists_fiber_sum_ge_div⟩ := exists_fiber_sum_ge_div (N₀ * 1 * N₀) D C g₀ complexity_select_option
  obtain ⟨curve_point_bound_of_auxiliary_bounds, -, polynomial_relation_of_automorphic_norm⟩ := polynomial_relation_of_automorphic_norm D C g₀ complexity_select_option
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + 2 * integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + 𝒮.card + 3 * N₀ ^ 4 + 3 * N₀ ^ 2 + 3, by omega,
    fun p hp e eg hc P γ θ g N N₁ T ⟨⟨b, bs⟩, exists_rational_intertwiner_of_weight_vanishing, hg⟩ hT ι s t ht l => by_contra fun no => ?_⟩
  classical
  replace no : ∀ i ∈ s, ∀ j ∈ s, IsTraceDualFrame 1 (g⁻¹ * ((t i)⁻¹ * t j) * g) → i = j := fun i a j b c => by_contra fun d => no ⟨i, a, j, b, d, c⟩
  obtain ⟨gp, ga, -⟩ := grp p e eg (by omega)
  obtain ⟨g1, gi⟩ := gp _ (.inl (.inr rfl))
  have r2 := fun P Q => ((red p e eg (by omega)).2.1 P Q).2
  have h_loc_20501 := trace_dual_frame_of_cartier_conjugate hp.out hg.2.1 (trace_dual_frame_of_level bs.2.2.2.1) hg.2.2.1
  have h_loc_6982 : integral_matrix_candidates e γ θ γ := ⟨mem_integral_set_of_level_three bs.2.2.2.1, .refl _, exists_rational_intertwiner_of_weight_vanishing.2.2⟩
  let S : Submonoid (U D.n p) :=
    { carrier := {η | integral_matrix_candidates e γ θ η ∧ CompatibleValuationFamily P (P.exists_congruent_factor η.1) ∧ ∃ t ∈ T, IsTraceDualFrame 1 (g⁻¹ * (t * η) * g)}
      mul_mem' := fun ⟨a, b, t, c, d⟩ ⟨a', b', t', c', d'⟩ => ⟨⟨(gi _ a.1).2.2 _ a'.1, a.2.1.mul_left a'.2.1, a.2.2.mul_left a'.2.2⟩,
        (r2 _ _ b').2.1 _ (.inl (witt_lift_action_mul (P := P) _ _ ▸ (r2 _ _ b).2.2 _ (ga a'.1))), _, T.mul_mem c c',
        (d.mul d').reindex_bounded_family (conjugate_mul_of_commute ((hT _ c').2.2 _ (.inr a)) _ _ _)⟩
      one_mem' := ⟨⟨g1, .one_left _, .one_left _⟩, (witt_lift_one_apply (P := P)).symm ▸ (r2 _ _ exists_rational_intertwiner_of_weight_vanishing.2.1).2.1 _ (.inl (r2 _ _ exists_rational_intertwiner_of_weight_vanishing.2.1).1), 1, T.one_mem,
        (h_loc_20501.pow 0).reindex_bounded_family (by group)⟩ }
  have hS := polynomial_relation_of_automorphic_norm p e eg (by omega) P b γ (S.map (Units.coeHom _)) (N₁ * (N₁ * 1 * N₁)) bs (by
    rintro _ ⟨η, ⟨a, b, t, c, d⟩, rfl⟩
    exact ⟨a.1, b, congrArg Units.val a.2.1, ((hT t c).2.1.exi_104.mul ((hg.2.1.mul d).mul hg.2.1.exi_104)).reindex_bounded_family (y := η) (by group)⟩)
  rw [Submonoid.coe_map, Units.coeHom_injective.encard_image, ← Nat.cast_pow] at hS
  have : ∀ i ∈ s, ∃ B ∈ 𝒮, ∃ A : U D.n p, A.1 ∈ fib_100 D p ∧ ∀ B' : (transform_compatible D.n ℚ)ˣ, B'.1 = B → IsTraceDualFrame 1 ((t i * g)⁻¹ * (A * le_pow_of_exponent_le p B')) := fun i m => by
    obtain ⟨B, a, d, α, k, h⟩ := gen p _ (t i * g).1 hp.out ⟨Units.isUnit _, (hT _ (ht i m)).1.mul hg.1⟩ ((hT _ (ht i m)).2.1.mul hg.2.1)
    refine ⟨B, a, ⟨_, _, K.matrix_transform_mul_inverse k, K.pullback_factor_inv_mul k⟩, K.skew_adjoint_mem_fiber k, ?_⟩
    rintro B rfl
    rwa [← coe_units_inv, local_matrix_map_mul] at h
  choose! f f1 A a1 a2 using this
  have := finite_scale_index.IntegralPolynomial_2.alg_100 s (fun i j => ∃ η ∈ S, IsTraceDualFrame 1 (g⁻¹ * ((t i)⁻¹ * η * t j) * g))
    (B := 𝒮.card * (3 * N₀ ^ 2 * (N₀ * N * N₀) * p) ^ integer_ring_criterion_of_saturation) (fun s' is_semisimple_ad_of_commuting l => ?_) fun j _ =>
    ⟨(encard_le_of_unique_relation _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.mul d.exi_104).reindex_bounded_family (by group))).trans hS,
      (encard_le_of_unique_relation _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.exi_104.mul d).reindex_bounded_family (by group))).trans hS⟩
  · have x1 : p ≤ N * p := Nat.le_mul_of_pos_left _ hg.2.2.2.1
    have deformed_anticommutator : 3 * N₀ ^ 2 * (N₀ * N * N₀) * p ≤ N * p * (N * p) := by
      rw [show 3 * N₀ ^ 2 * (N₀ * N * N₀) * p = 3 * N₀ ^ 4 * (N * p) by ring]; exact Nat.mul_le_mul_right _ (by omega)
    have cubic_parameter_bound : 2 * p ^ curve_point_bound_of_auxiliary_bounds + 1 ≤ N * p * (N * p) ^ curve_point_bound_of_auxiliary_bounds := (show _ ≤ 3 * p ^ curve_point_bound_of_auxiliary_bounds by have := pow_pos hp.out.pos curve_point_bound_of_auxiliary_bounds; omega).trans
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left x1 _))
    refine l.not_ge (this.trans ((Nat.mul_le_mul (Nat.mul_le_mul (show _ ≤ N * p by omega) (Nat.pow_le_pow_left deformed_anticommutator _)) cubic_parameter_bound).trans ?_))
    generalize N * p = X at *
    exact (show _ = X ^ (2 * integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + 2) by ring).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨B, m, l⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (fun i m => f1 i (is_semisimple_ad_of_commuting m)) l
  obtain ⟨B, rfl⟩ := polynomial_ideal_point_set_condition.exists_adjoin_coeffs_of_valuation_cover (n0 B m)
  have h_le_1636 := trace_pairing_nondegenerate (p := p) (n0 _ m)
  have k := fun i (m : i ∈ s'.filter (f · = B.1)) => a2 i (is_semisimple_ad_of_commuting (Finset.mem_filter.1 m).1) B (Finset.mem_filter.1 m).2.symm
  have aeval_sum_eq_zero_iff := fun i (m : i ∈ s'.filter (f · = B.1)) => ht i (is_semisimple_ad_of_commuting (Finset.mem_filter.1 m).1)
  have key : ∀ i ∈ s'.filter (f · = B.1), ∀ x M, Commute x (t i) → IsTraceDualFrame M (g⁻¹ * x * g) → matrix_level_condition (N₀ * M * N₀) ((A i).1⁻¹ * x.1 * (A i).1) :=
    fun i m x M c d => coe_units_inv (A i) ▸ ((h_le_1636.mul (((k i m).exi_104.mul d).mul (k i m))).mul h_le_1636.exi_104).reindex_bounded_family (commuting_group_product_cancel c _ _ _)
  obtain ⟨i, m768693, j, exists_uniform_theta_exponent, ne, κ, h_loc_19066, h⟩ := exists_fiber_sum_ge_div p e eg (by omega) _ _ γ θ ι _ (fun _ => P) (fun i => (A i).1)
    ⟨mul_pos three_pos (pow_pos h_le_1636.1 2), dvd_mul_right _ _, (Nat.coprime_of_lt_prime (mul_pos three_pos (pow_pos h_le_1636.1 2)).ne' (by omega) hp.out).symm⟩
    l exists_rational_intertwiner_of_weight_vanishing.1 fun i m => ⟨(rat p e eg (by omega) P b γ bs).1, exists_rational_intertwiner_of_weight_vanishing.2.1, a1 i (is_semisimple_ad_of_commuting (Finset.mem_filter.1 m).1), fun n =>
      key i m (γ ^ n) 1 (((hT _ (aeval_sum_eq_zero_iff i m)).2.2 _ (.inr h_loc_6982)).pow_left n) ((h_loc_20501.pow n).reindex_bounded_family (cartier_operator_pow_sub_pow _ _ _)),
      key i m θ N ((hT _ (aeval_sum_eq_zero_iff i m)).2.2 _ (.inl rfl)) hg.2.2.2⟩
  obtain ⟨⟨κ, rfl⟩, h_arg_4682, -⟩ := (gp _ (.inr ⟨_, rfl⟩)).2 κ h_loc_19066
  simp only [← coe_units_inv, ← Units.val_mul, Units.val_inj] at h h_arg_4682
  have c : ∀ x : U D.n p, x.1 ∈ exists_subgroup_matrix_decomposition D p (3 * N₀ ^ 2) → ∀ q, CartierOperator q 1 ((le_pow_of_exponent_le p B)⁻¹ * x * le_pow_of_exponent_le p B).1 := fun x m =>
    cartier_operator_conjugate h_le_1636 (valuation_condition_iff_cartier_1.2 fun q => (valuation_condition_iff_cartier_1.1 m.2.1 q).mono (padic_norm_le_of_dvd q (dvd_mul_left _ _)))
  have d : IsTraceDualFrame 1 (g⁻¹ * ((t i)⁻¹ * (A i * κ * (A j)⁻¹) * t j) * g) := (((k i m768693).mul (trace_dual_one_iff.2 fun q => ⟨c κ h_loc_19066 q,
    (by group : (le_pow_of_exponent_le p B)⁻¹ * κ⁻¹ * le_pow_of_exponent_le p B = ((le_pow_of_exponent_le p B)⁻¹ * κ * le_pow_of_exponent_le p B)⁻¹) ▸ c _ h_arg_4682 q⟩)).mul (k j exists_uniform_theta_exponent).exi_104).reindex_bounded_family (by group)
  have z : integral_matrix_candidates e γ θ _ := ⟨h.1, h.2.1, h.2.2.1⟩
  exact ⟨i, (Finset.mem_filter.1 m768693).1, j, (Finset.mem_filter.1 exists_uniform_theta_exponent).1, ne, _, ⟨z, (r2 _ _ h.2.2.2).1, _,
    T.mul_mem (T.inv_mem (aeval_sum_eq_zero_iff i m768693)) (aeval_sum_eq_zero_iff j exists_uniform_theta_exponent), d.reindex_bounded_family (by rw [mul_assoc (t i)⁻¹, ((hT _ (aeval_sum_eq_zero_iff j exists_uniform_theta_exponent)).2.2 _ (.inr z)).eq, mul_assoc (t i)⁻¹])⟩, d⟩

omit hp
variable {n : ℕ} {x y : U n p} {q : prime_matrix_type p}
def ev (q : prime_matrix_type p) : U n p →* (transform_compatible n ℚ_[q.1.1])ˣ := exists_bounded_conjugate_cocharacter (Pi.evalRingHom (fun q : prime_matrix_type p => ℚ_[q.1.1]) q)
theorem entry_eq_of_eval_eq (h : ev q x = ev q y) (i j) : x.1 i j q = y.1 i j q := congrArg (·.1 i j) h
theorem cartier_smul_of_eval_eq {N : ℕ} (h : ev q x = ev q y) (c : CartierOperator q 1 ((N : EventuallyRingHom p) • x.1)) : CartierOperator q 1 ((N : EventuallyRingHom p) • y.1) := fun i j =>
  (congrArg (‖(N : ℚ_[q.1.1]) * ·‖) (entry_eq_of_eval_eq h i j)).symm.trans_le (c i j)
theorem matrix_ext_of_eval_eq {κ κ' : Type} {a b : Matrix κ κ' (EventuallyRingHom p)} (h : ∀ q, a.map (Pi.evalRingHom (fun q : prime_matrix_type p => ℚ_[q.1.1]) q) =
    b.map (Pi.evalRingHom (fun q : prime_matrix_type p => ℚ_[q.1.1]) q)) : a = b := Matrix.ext fun i j => funext fun q => congrFun₂ (h q) i j
theorem flat_bound_of_surjective_tests (f : ∀ q : prime_matrix_type p, (transform_compatible n ℚ_[q.1.1])ˣ) : ∃ t : U n p, ∀ q, ev q t = f q :=
  have : (of fun i j q => (f q).1 i j : transform_compatible n (EventuallyRingHom p)) * (of fun i j q => (f q)⁻¹.1 i j : transform_compatible n (EventuallyRingHom p)) = 1 := matrix_ext_of_eval_eq fun q =>
    Matrix.map_mul.trans ((f q).mul_inv.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)
  ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, fun _ => Units.ext rfl⟩
theorem eval_weighted_degree_sum {Λ : IntegralLieBracket n} (h : ∀ q, SurjectiveParabolicLieEndomorphism Λ (ev q x).1) : SurjectiveParabolicLieEndomorphism Λ x.1 := R.map_lie_automorphism_iff.2 (matrix_ext_of_eval_eq fun q => by
  rw [Matrix.map_mul, Matrix.map_mul]; exact R.map_lie_automorphism_iff.1 (h q))
theorem cartier_operator_of_scaled_relation {N F : ℕ} {s : transform_compatible n ℚ} (a : ¬ q.1.1 ∣ F) (h : ∃ A, pairing_condition_of_abs_det_le A = (N : ℚ) • (F : ℚ) • s) : CartierOperator q 1 ((N : EventuallyRingHom p) • skew_adjoint_of_hermitian_contraction p s) := by
  have := cartier_operator_of_scaled_matrix (q := q) h
  rwa [rational_matrix_lift_nat_smul, smul_comm, ← mul_one (1 : ℝ), ← congrArg (· * 1) (Padic.norm_natCast_eq_one_iff.2 ((q.1.2.coprime_iff_not_dvd).2 a)),
    smod_iff_pow_dvd_sub (Nat.pos_of_ne_zero fun e : F = 0 => a (e ▸ dvd_zero _))] at this
include hp
variable {e} {P : WittCoordinateLift e} {γ θ g w : U D.n p} {c N N₁ : ℕ} (h : PeriodGrowthBounds e c) (hw : SurjectiveParabolicLieEndomorphism D.L w.1) (iterated_directional_deriv : IsTraceDualFrame 1 w)
include h hw iterated_directional_deriv
theorem modular_divisibility_of_parabolic_product (d : ModularDivisibilityData e P γ θ g N N₁) (𝒪 : Submonoid (transform_compatible D.n ℚ)) (b : ∀ o ∈ 𝒪, ∃ A, pairing_condition_of_abs_det_le A = (N₁ : ℚ) • o) {ι : Type} (s : Finset ι)
    (x : ι → (transform_compatible D.n ℚ)ˣ) (F : ι → ℕ) (hx : ∀ i ∈ s, SurjectiveParabolicLieEndomorphism D.L (x i).1 ∧ (∀ η, η = θ ∨ integral_matrix_candidates e γ θ η → Commute (w⁻¹ * η * w) (le_pow_of_exponent_le p (x i))) ∧
      (F i : ℚ) • (x i).1 ∈ 𝒪 ∧ (F i : ℚ) • (x i)⁻¹.1 ∈ 𝒪) (l : (N * p) ^ c < s.card) : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧
      ∀ q : prime_matrix_type p, ¬ q.1.1 ∣ F i * F j → CartierOperator q 1 (g⁻¹ * (w * le_pow_of_exponent_le p ((x i)⁻¹ * x j) * w⁻¹) * g).1 ∧
        CartierOperator q 1 (g⁻¹ * (w * le_pow_of_exponent_le p ((x j)⁻¹ * x i) * w⁻¹) * g).1 := by
  classical
  let φ := (MulAut.conj w).toMonoidHom.comp (le_pow_of_exponent_le p)
  let T : prime_matrix_type p → Subgroup (transform_compatible D.n ℚ)ˣ := fun q =>
    { carrier := {s | SurjectiveParabolicLieEndomorphism D.L s.1 ∧ (∀ η, η = θ ∨ integral_matrix_candidates e γ θ η → Commute (w⁻¹ * η * w) (le_pow_of_exponent_le p s)) ∧
        ∃ F : ℕ, ¬ q.1.1 ∣ F ∧ (F : ℚ) • s.1 ∈ 𝒪 ∧ (F : ℚ) • s⁻¹.1 ∈ 𝒪}
      mul_mem' := fun ⟨a, b, F, c, d⟩ ⟨a', b', F', c', d'⟩ => ⟨a.mul a', fun η m => map_mul (le_pow_of_exponent_le p) _ _ ▸ (b η m).mul_right (b' η m),
        F * F', q.1.2.not_dvd_mul c c', by rw [Nat.cast_mul, Units.val_mul, ← smul_mul_smul_comm]; exact mul_mem d.1 d'.1, by
          rw [_root_.mul_inv_rev, mul_comm F, Nat.cast_mul, Units.val_mul, ← smul_mul_smul_comm]; exact mul_mem d'.2 d.2⟩
      one_mem' := ⟨fun _ => by simp, fun η m => map_one (le_pow_of_exponent_le p) ▸ .one_right _, 1, q.1.2.not_dvd_one, by simp [one_mem]⟩
      inv_mem' := fun ⟨a, b, F, c, d⟩ => ⟨a.exi_104 (Units.mul_inv _), fun η m => map_inv (le_pow_of_exponent_le p) _ ▸ (b η m).inv_right, F, c, d.symm⟩ }
  choose t ht using fun i => flat_bound_of_surjective_tests fun q : prime_matrix_type p => ev q (φ (if q.1.1 ∣ F i then 1 else x i))
  have k : ∀ q, ∀ s ∈ T q, ∀ t, ev q (φ s) = ev q t → CartierOperator q 1 ((N₁ : EventuallyRingHom p) • t.1) := fun q s ⟨_, _, F, a, o, _⟩ t e => cartier_smul_of_eval_eq e (by
    have := ((trace_dual_one_iff.1 iterated_directional_deriv q).1.definable_matrix_mul_eq_one (cartier_operator_of_scaled_relation a (b _ o))).definable_matrix_mul_eq_one (trace_dual_one_iff.1 iterated_directional_deriv q).2
    rwa [mul_smul_comm, smul_mul_assoc] at this)
  obtain ⟨i, m768693, j, exists_uniform_theta_exponent, ne, r⟩ := h P γ θ g N N₁ (⨅ q, ((T q).map ((ev q).comp φ)).comap (ev q)) d (fun t m => by
    choose s m e using Subgroup.mem_iInf.1 m
    refine ⟨eval_weighted_degree_sum fun q => e q ▸ map_ad_intertwining _ ((hw.mul (map_ad_intertwining _ (m q).1)).mul (hw.exi_104 w.mul_inv)), exists_bounded_germ_expression.2 ⟨d.hg.2.1.1, fun q => ⟨k q _ (m q) _ (e q),
      k q _ ((T q).inv_mem (m q)) _ (by rw [map_inv, map_inv, map_inv]; exact congrArg _ (e q))⟩⟩, fun η a => Units.ext (matrix_ext_of_eval_eq fun q =>
        congrArg Units.val (show ev q _ = ev q _ from ?_))⟩
    have := (((m q).2.1 η a).map (MulAut.conj w)).map (ev q)
    rw [show MulAut.conj w (w⁻¹ * η * w) = η by rw [MulAut.conj_apply]; group] at this
    rw [map_mul, map_mul, ← e q]
    exact this) ι s t (fun i m => Subgroup.mem_iInf.2 fun q => ⟨_, by
      split_ifs with a; exacts [one_mem _, ⟨(hx i m).1, (hx i m).2.1, _, a, (hx i m).2.2⟩], (ht i q).symm⟩) l
  refine ⟨i, m768693, j, exists_uniform_theta_exponent, ne, fun q a => ?_⟩
  have a1 := ht i q
  have a2 := ht j q
  rw [if_neg fun b => a (b.mul_right _)] at a1
  rw [if_neg fun b => a (b.mul_left _)] at a2
  have : ∀ i j, ev q (t i) = ev q (φ (x i)) → ev q (t j) = ev q (φ (x j)) → IsTraceDualFrame 1 (g⁻¹ * ((t i)⁻¹ * t j) * g) →
      CartierOperator q 1 (g⁻¹ * φ ((x i)⁻¹ * x j) * g).1 := fun i j a b r u v =>
    entry_eq_of_eval_eq (show ev q (g⁻¹ * ((t i)⁻¹ * t j) * g) = ev q (g⁻¹ * φ ((x i)⁻¹ * x j) * g) by simp only [map_mul, map_inv, a, b]) u v ▸
      (trace_dual_one_iff.1 r q).1 u v
  exact ⟨this i j a1 a2 r, this j i a2 a1 (r.exi_104.reindex_bounded_family (by group))⟩
theorem mem_of_iterate_smul_relation {b u} {W : ℕ → matrix_transformation_group D.n} (bs : AnalyticParametrization P b γ.1) (exists_rational_intertwiner_of_weight_vanishing : θ.1 ∈ fib_100 D p ∧ CompatibleValuationFamily P (P.exists_congruent_factor θ.1) ∧ Commute γ θ) (h_loc_23986 : IsTraceDualFrame N θ) (root_system_element : TwoPointTestFunction u γ.1)
    (lw : ∀ M, Ari_100 p M → matrix_congruent_at_level M (skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le (W M).1)) w.1) (Q : transform_compatible D.n ℚ → Prop) (hQ : ∀ s : (transform_compatible D.n ℚ)ˣ, D.Hom D s.1 → Q s.1 →
      ∀ η, η = θ ∨ integral_matrix_candidates e γ θ η → Commute (w⁻¹ * η * w) (le_pow_of_exponent_le p s)) {g : transform_compatible D.n ℚ} (lv : Ari_100 p N₁) (hg : D.Hom D g)
    (cg : skew_adjoint_of_hermitian_contraction p g * θ.1 = θ.1 * skew_adjoint_of_hermitian_contraction p g) (dg : polynomial_ideal_point_set_condition N₁ g) (invariant_form_functional : ∃ A, pairing_condition_of_abs_det_le (u (N₁ ^ 2)) * g = g * pairing_condition_of_abs_det_le A) :
    Set.encard {Λ : Set (transform_compatible D.n ℚ) | ∃ (s : transform_compatible D.n ℚ) (d : ℕ), D.Hom D s ∧ Q s ∧ d.Coprime N₁ ∧ polynomial_ideal_point_set_condition d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : transform_compatible D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = s * pairing_condition_of_abs_det_le (W (N₁ ^ 2))⁻¹.1 * g * pairing_condition_of_abs_det_le A}} ≤ ((N * p) ^ c : ℕ) := by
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
      Λ = {B | ∃ (d' : ℕ) (A : transform_compatible D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = x.1 * V⁻¹.1 * g * pairing_condition_of_abs_det_le A} := fun Λ m => by
    obtain ⟨x, d, k⟩ := hs m
    obtain ⟨x, rfl⟩ := polynomial_ideal_point_set_condition.exists_adjoin_coeffs_of_valuation_cover k.2.2.2.1
    exact ⟨x, d, k⟩
  choose! x F x1 deformed_anticommutator cubic_parameter_bound delta_le_initial_mul_pow_two differential_criterion_of_chordal_bounds using this
  obtain ⟨i, m768693, j, exists_uniform_theta_exponent, ne, r⟩ := modular_divisibility_of_parabolic_product h hw iterated_directional_deriv (g := le_pow_of_exponent_le p g) ⟨⟨b, bs⟩, exists_rational_intertwiner_of_weight_vanishing, map_ad_intertwining _ hg.1, bounded_relation_complexity_comp, fun q => cartier_operator_conjugation_transfer bounded_relation_complexity_comp
    (valuation_condition_iff_cartier_1.1 (root_system_element _ exists_square_decomposition_of_quartic.1 exists_square_decomposition_of_quartic.2.2) q).symm (cartier_operator_congr ((mul_assoc _ _ _).trans ((congrArg (_ * ·) ((local_matrix_map_mul _ _).symm.trans
      ((congrArg _ invariant_form_functional).trans (local_matrix_map_mul _ _)))).trans ((le_pow_of_exponent_le p g).inv_mul_cancel_left _))) (cartier_operator_of_integer_matrix A)), h_loc_23986.reindex_bounded_family (by rw [mul_assoc, ← show le_pow_of_exponent_le p g * θ = θ * le_pow_of_exponent_le p g from Units.ext cg, inv_mul_cancel_left])⟩
    (MonoidHom.mrange (Int.castRingHom ℚ).mapMatrix) (by rintro _ ⟨A, rfl⟩; exact ⟨_, matrix_cast_smul N₁ A⟩) s x F (fun i m =>
      let ⟨_, _, A, B, a, b⟩ := delta_le_initial_mul_pow_two i m; ⟨(x1 i m).1, hQ _ (x1 i m) (deformed_anticommutator i m), ⟨A, a⟩, B, coe_units_inv (x i) ▸ b⟩) l
  replace r := fun (q : prime_matrix_type p) (m : q.1.1 ∣ N₁) => r q fun k => q.1.2.not_dvd_one (((cubic_parameter_bound i m768693).mul_left (cubic_parameter_bound j exists_uniform_theta_exponent)).gcd_eq_one ▸ Nat.dvd_gcd k m)
  exact ne ((differential_criterion_of_chordal_bounds i m768693).trans ((Set.ext fun B => ⟨sub _ _ (fun q m => (r q m).2) B, sub _ _ (fun q m => (r q m).1) B⟩).trans (differential_criterion_of_chordal_bounds j exists_uniform_theta_exponent).symm))

end finite_scale_index.RankedValueSpace.IntegralPolynomial_2
