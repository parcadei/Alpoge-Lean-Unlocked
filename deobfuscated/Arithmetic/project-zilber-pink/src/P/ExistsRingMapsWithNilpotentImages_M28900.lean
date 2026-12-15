import P.ReductionCompatible_M61038

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.X
open Matrix IsHypersurfacePresentation K BoundedLieFiltration IsLocalRing MvPowerSeries
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses AnalyticLocalSection Over)
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le)
open growth_subalgebra.ValuedPolynomialModules (map_mem_of_maps_to_subring)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L M N N' d : ℕ} {r : BoundedProductRing e.toLoc} {𝔞 : period_map_absolute_value_bound r N}
  {P P' Q Q' : WittCoordinateLift e} {A B : Type} [CommRing A] [CommRing B] {Γ Γ' : transform_compatible e.s.N A}
theorem subgroup_decomposition_membership (h3 : 3 < p) {j : ℕ} {κ} (h : ∀ M : ℕ, M.Coprime p → ∃ α, WeightedPullbackData D D (p ^ j) α ∧ matrix_congruent_at_level M (skew_adjoint_of_hermitian_contraction p α) κ ∧ skew_adjoint_of_hermitian_contraction p α ∈ exists_subgroup_matrix_decomposition D p 3) :
    κ ∈ exists_subgroup_matrix_decomposition D p 3 := by
  choose! α u v w using h
  choose! A hA using fun M c => (weighted_pullback_self_iff.1 (u M c)).2.2.2.2.1
  have p0 : p ^ j ≠ 0 := pow_ne_zero _ prod_vars_is_homogeneous.ne_zero
  haveI : NeZero (p ^ j * p ^ j) := ⟨mul_ne_zero p0 p0⟩
  let cl : ℕ → transform_compatible D.n (ZMod (p ^ j * p ^ j)) := fun M => (A M).map Int.cast
  obtain ⟨c, hc⟩ : ∃ c, ∀ M : ℕ, M.Coprime p → ∃ M' : ℕ, M'.Coprime p ∧ M ∣ M' ∧ cl M' = c := by
    by_contra! z
    choose m s t using z
    exact t _ _ (Nat.Coprime.prod_left fun c _ => s c) (Finset.dvd_prod_of_mem m (Finset.mem_univ _)) rfl
  have key : ∀ M M' : ℕ, M.Coprime p → M'.Coprime p → cl M = cl M' → ∃ Z, pairing_condition_of_abs_det_le Z = ((1 : ℕ) : ℚ) • ((α M)⁻¹ * α M') := fun M M' s s' t => by
    obtain ⟨B, hB⟩ := (weighted_pullback_self_iff.1 (u M s)).2.2.2.2.2
    choose Z int_109 using fun a b => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ t a b)
    have q : ((p ^ j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p0
    have : α M' = α M + ((p ^ j : ℕ) : ℚ) • pairing_condition_of_abs_det_le (of Z) := Matrix.ext fun a b => mul_left_cancel₀ q (by
      have h1 : ((A M a b : ℤ) : ℚ) = _ * _ := congrFun₂ (hA M s) a b
      have h2 : ((A M' a b : ℤ) : ℚ) = _ * _ := congrFun₂ (hA M' s') a b
      have h3 := congrArg (Int.cast : ℤ → ℚ) (int_109 a b)
      rw [Int.cast_sub, h1, h2, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at h3
      show _ = _ * (α M a b + _ * (Z a b : ℚ))
      linear_combination h3)
    exact ⟨1 + B * of Z, ((Int.castRingHom ℚ).mapMatrix.map_add _ _).trans (show pairing_condition_of_abs_det_le 1 + pairing_condition_of_abs_det_le _ = _ by
      rw [det_bound_one, coordinate_map_mul_vec, hB, this, mul_add, inv_mul_of_weighted_pullback (u M s), Nat.cast_one, one_smul, smul_mul_assoc, mul_smul_comm])⟩
  obtain ⟨M₀, c₀, -, t₀⟩ := hc 1 (Nat.coprime_one_left p)
  have i := inv_skew_adjoint_eq (p := p) (u M₀ c₀) ▸ inv_mem_matrix_set h3 (w M₀ c₀)
  rw [← one_mul κ, ← matrix_transform_mul_inverse (u M₀ c₀), mul_assoc]
  refine mul_mem_matrix_set (w M₀ c₀) (mem_third_level_of_subspace_divisor h3 fun M _ s => ?_)
  obtain ⟨M', s', l, t⟩ := hc M s
  obtain ⟨-, g1, g2, lift_compatibility_of_intertwining, -⟩ := weighted_pullback_self_iff.1 (weighted_pullback_comp (exists_left_inverse_pullback (u M₀ c₀)) (u M' s'))
  obtain ⟨γ, m, q⟩ := exists_witness_of_equiv_pullbacks (weighted_pullback_self_iff.2 ⟨one_pos, g1, g2, lift_compatibility_of_intertwining, key _ _ c₀ s' (t₀.trans t.symm), by
    rw [Matrix.mul_inv_rev, inv_eq_left_inv (mul_inv_eq_one_of_weighted_pullback (u M₀ c₀))]; exact key _ _ s' c₀ (t.trans t₀.symm)⟩) (Nat.coprime_one_left p)
    three_pos (curve_point_vanishing_of_fiber_hypotheses h3) (local_matrix_map_mul (p := p) _ _ ▸ mul_mem_matrix_set i (w M' s'))
  exact ⟨γ, m, valuation_condition_iff_cartier_1.2 fun z => by
    rw [← q, local_matrix_map_mul]
    exact (cartier_sub_self (norm_nonneg _)).coeff_mul_sub_extremes_mem ((valuation_condition_iff_cartier_1.1 (v M' s') z).mono (padic_norm_le_of_dvd z l)) (norm_nonneg _) (cartier_operator_and_inv i)
      ((valuation_condition_iff_cartier_1.1 (v M' s') z).symm.cartier_of_sub (padic_inv_norm_le_of_dvd z _) (cartier_operator_and_inv (w M' s')))⟩
theorem lie_compatibility_left_mul (h : LieEndomorphismCompatibility e N Γ) (h' : LieEndomorphismCompatibility e N' Γ') : LieEndomorphismCompatibility e (N + N') (Γ * Γ') := fun F _ _ f =>
  let ⟨g, u, t⟩ := h F f; let ⟨g', u', t'⟩ := h' F f
  ⟨g * g', mul_mem u u', by rw [Matrix.map_mul, t, t', smul_mul_smul_comm, pow_add]⟩
theorem lie_endomorphism_compatibility_map (h : LieEndomorphismCompatibility e N Γ) (τ : A →+* B) : LieEndomorphismCompatibility e N (Γ.map τ) := fun F _ _ f => h F (f.comp τ)
theorem zero_lie_endomorphism_compatible (t : IsUnit (2 : A)) (h : Γ ∈ growth_subalgebra.G e.H ⊤ ⊤) : LieEndomorphismCompatibility e 0 Γ := fun _ _ _ f =>
  ⟨_, map_mem_of_maps_to_subring f t (fun _ _ => trivial) h, by rw [pow_zero, one_smul]⟩
theorem lie_compatibility_of_bilinear_bound : LieEndomorphismCompatibility e 1 (bounded_bilinear_relation_complexity p e.H e.μ A) := fun F _ _ f =>
  have z : (p : F) ≠ 0 := Nat.cast_ne_zero.2 prod_vars_is_homogeneous.ne_zero
  ⟨_, growth_subalgebra.mem_group_of_mem_torus (growth_subalgebra.unit_image_mem (-e.μ) (u := Units.mk0 _ z) trivial trivial), by
    rw [map_canonical_polynomial, bounded_bilinear_relation_complexity, multivariate_polynomial_analytic_hypothesis.WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    have := abs_le.1 (weight_add_degree_le e.toHomogeneousMonomialCircuit i)
    rw [Pi.smul_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0, smul_eq_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ z,
      dotProduct_neg, Int.toNat_of_nonneg (by omega)]
    rfl⟩
theorem lie_compatibility_twisted_product {φ : A →+* A} (h : LieEndomorphismCompatibility e 1 Γ) (N : ℕ) : LieEndomorphismCompatibility e N (twisted_matrix_product φ Γ N) := by
  induction N with
  | zero => exact fun _ _ _ f => ⟨1, one_mem _, by rw [pow_zero, one_smul]; exact Matrix.map_one _ (map_zero f) (map_one f)⟩
  | succ N i => exact lie_compatibility_left_mul (lie_endomorphism_compatibility_map i φ) h
def satisfies_local_ideal_condition (e : RationalMatrixAlgebraConditions D 𝒞 p) : Prop := ∀ k : transform_compatible e.s.N e.W, Lie.ProductFieldAutomorphism e.H.L k → e.C (k.map e.W.subtype) ∈ growth_subalgebra.G e.H ⊤ ⊤ → k ∈ growth_subalgebra.G e.H ⊤ ⊤
theorem van_200 (k : IntegralMatrixHypotheses PrimeAdicLiftingHypotheses) (aut : growth_subalgebra.zilber_pink_height_bound_13) : IntegralMatrixHypotheses satisfies_local_ideal_condition := (k.eve_100 ((integral_matrix_of_induction aut).eve_100 (integral_matrix_of_induction growth_subalgebra.number_field_valuation_condition_holds_1))).mono
  fun e ⟨κ, ⟨c, l, 𝒟, _, u⟩, _, l', v⟩ k a m => by
  let j := e.K.subtype.comp e.W.subtype
  have o := affine_relation_system_of_lt_prime (e := e) κ.exists_bounded_degree_coefficients l (A := ⊤) (.id _) fun _ => trivial
  have t : IsUnit (2 : e.W) := .of_mul_eq_one_right _ (κ.g_of_lefschetz_and_symmetric_operators κ.ad_mul_vec_decomposition).exists_rescaled_parameter_bounds
  have w := u _ o
  have w' := u ℂ (affine_relation_system_of_lt_prime κ.exists_bounded_degree_coefficients l j fun _ => trivial)
  rw [(v _ ⊤ (affine_relation_system_of_lt_prime κ.exists_bounded_degree_coefficients l' (.id e.W) fun _ => trivial)).1] at w
  rw [(v _ ⊤ (affine_relation_system_of_lt_prime κ.exists_bounded_degree_coefficients l' j fun _ => trivial)).1] at w'
  clear u v
  obtain ⟨δ, ⟨h, k₀, m₀, s⟩, -⟩ := (w k).1 a
  obtain ⟨δ', ⟨h', k₁, m₁, s'⟩, -⟩ := (w 1).1 (one_action_witt_lift (Λ := ⊤)).1
  have q : ∀ {δ : transform_compatible e.s.N ℤ} {k k₀ : transform_compatible e.s.N e.W}, (c.factorial : e.W) • k = δ.map Int.cast * k₀ →
      (c.factorial : ℂ) • k.map j = δ.map Int.cast * k₀.map j := fun {δ k k₀} s => by
    have := (congrArg (·.map j) s).trans Matrix.map_mul
    convert this using 2 <;> ext <;> simp
  obtain rfl := ((w' (k.map j)).1 (map_aeval_matrix (Λ := ⊤) ⟨a, fun _ _ _ => trivial⟩ j).1).unique ⟨h, _, map_mem_of_maps_to_subring j t (fun _ _ => trivial) m₀, q s⟩
    ⟨h', _, mul_mem (map_mem_of_maps_to_subring j t (fun _ _ => trivial) m₁) m, by
      rw [← mul_assoc, ← q s', Matrix.map_one _ (map_zero j) (map_one j), smul_mul_assoc, one_mul]; rfl⟩
  obtain ⟨-, -, k₂, m₂, i⟩ := κ.rel _ ⊤ (.id _) (fun _ => trivial) k₁ m₁
  obtain ⟨b, -, o⟩ := o
  rw [← mul_one (δ.map _), ← i, ← mul_assoc, ← s', smul_mul_assoc, smul_mul_assoc, one_mul] at s
  exact smul_cancel_of_regular (IsUnit.of_mul_eq_one_right _ o).isRegular s ▸ mul_mem m₂ m₀
def rational_matrix_algebra_condition_1 (e : RationalMatrixAlgebraConditions D 𝒞 p) : Prop := ∀ d (α : transform_compatible D.n ℚ) y (E : OrthogonalTripotentDecomposition e), WeightedPullbackData D D d α → skew_adjoint_of_hermitian_contraction p α ∈ exists_subgroup_matrix_decomposition D p 3 → integral_matrix_polynomial_bound.Frame e.s y E →
  ∃ g : transform_compatible e.s.N ℂ, g ∈ growth_subalgebra.G e.H ⊤ (⊤ : Subring ℂ) ∧ E * intermediate_field_of_polynomial_hypotheses α = g * E
theorem constant_coeff_twisted_iterate (r : BoundedProductRing e.toLoc) (G : transform_compatible e.s.N (BasePointFreeForms 1 e.W)) (N : ℕ) :
    (G.map (r.φ₁ ^ N : _ →+* _)).map constantCoeff = (G.map constantCoeff).map (e.valuation_ring_endomorphism ^ N : _ →+* _) := by
  induction N with
  | zero => rfl
  | succ N i => rw [← map_coordinate_pow, ← map_coordinate_pow, ← i]; exact Matrix.ext fun _ _ => (DFunLike.congr_fun (constant_coeff_commutes_with_lift r) _).symm
namespace PrimeAdicLiftingHypotheses
variable (κ : PrimeAdicLiftingHypotheses e)
include κ
theorem mem_group_of_mul_mem_left {F : Type} [CommRing F] (j : e.W →+* F) {g h : transform_compatible e.s.N F} (u : g ∈ growth_subalgebra.G e.H ⊤ ⊤) (v : g * h ∈ growth_subalgebra.G e.H ⊤ ⊤) :
    h ∈ growth_subalgebra.G e.H ⊤ ⊤ := by
  obtain ⟨-, -, g', m, i⟩ := κ.rel _ ⊤ j (fun _ => trivial) g u
  simpa only [← mul_assoc, mul_eq_one_comm.1 i, one_mul] using mul_mem m v
theorem mem_group_of_mul_mem {F : Type} [CommRing F] (j : e.W →+* F) {g h : transform_compatible e.s.N F} (u : g ∈ growth_subalgebra.G e.H ⊤ ⊤) (v : h * g ∈ growth_subalgebra.G e.H ⊤ ⊤) :
    h ∈ growth_subalgebra.G e.H ⊤ ⊤ := by
  obtain ⟨-, -, g', m, i⟩ := κ.rel _ ⊤ j (fun _ => trivial) g u
  simpa only [mul_assoc, i, mul_one] using mul_mem v m
theorem exists_ring_maps_with_nilpotent_images (j : e.W →+* A) : IsUnit (2 : A) := .of_mul_eq_one_right _ ((κ.g_of_lefschetz_and_symmetric_operators κ.ad_mul_vec_decomposition).map j).exists_rescaled_parameter_bounds
theorem lie_compatibility_of_scaled_equation {γ : transform_compatible e.s.N e.W} {h h'} (u : h ∈ growth_subalgebra.G e.H ⊤ ⊤) (u' : h' ∈ growth_subalgebra.G e.H ⊤ ⊤)
    (t : h' * γ.map e.W.subtype = (p : e.K) ^ N • h) : LieEndomorphismCompatibility e N γ := fun F _ _ f => by
  have i : Function.Injective f := (injective_iff_map_eq_zero _).2 fun w z => eq_zero_of_all_prime_powers_dvd_1 κ.ad_mul_vec_decomposition fun n =>
    (ValuationRing.dvd_total _ w).resolve_right fun s => by simpa [z, prod_vars_is_homogeneous.ne_zero] using map_dvd f s
  have s := congrArg (fun M => (h'⁻¹ * M).map (IsFractionRing.lift i : e.K →+* F)) t
  simp only [← mul_assoc, (κ.preserves_sum_symplectic_forms u').2.1, one_mul, mul_smul_comm] at s
  refine ⟨_, map_mem_of_maps_to_subring (IsFractionRing.lift i) exists_rescaled_parameter_bounds (fun _ _ => trivial) (mul_mem (κ.preserves_sum_symplectic_forms u').2.2 u), Matrix.ext fun a b => ?_⟩
  exact (IsFractionRing.lift_algebraMap i _).symm.trans ((congrFun₂ s a b).trans
    (by rw [map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast]; rfl))
variable (prime_ideal_compatibility_holds : rational_matrix_algebra_condition e)
include prime_ideal_compatibility_holds
theorem lie_endomorphism_compatibility_pair (u : 𝔞.b ∈ growth_subalgebra.G e.H ⊤ ⊤) : LieEndomorphismCompatibility e N 𝔞.Γ ∧ LieEndomorphismCompatibility e 1 𝔞.G := by
  obtain ⟨_, _, γ, w, w', t, -, ⟨g₀, α, α', β, β', rfl, h, -, -, s, -, s'⟩, -⟩ := 𝔞.ok
  have n : ∀ k : transform_compatible e.s.N (BasePointFreeForms 1 e.W), valuation_transform_condition e.H ⊤ k ∧ k.map constantCoeff = 1 → LieEndomorphismCompatibility e 0 k := fun k h => zero_lie_endomorphism_compatible (κ.exists_ring_maps_with_nilpotent_images C) (prime_ideal_compatibility_holds _ C k h.1
    fun i j z => not_isUnit_zero (congrFun₂ (show (k - 1).map constantCoeff = 0 from (constantCoeff.mapMatrix.map_sub k 1).trans
      (sub_eq_zero.2 (h.2.trans (map_one _).symm))) i j ▸ z.map constantCoeff : IsUnit ((0 : transform_compatible e.s.N e.W) i j)))
  have b := h β (by simp)
  have g : LieEndomorphismCompatibility e 0 g₀ := fun F _ _ f => by
    obtain ⟨g, m, q⟩ := κ.lie_compatibility_of_scaled_equation (N := 1) w.1 (mul_mem u (map_mem_growth_subalgebra_1 w.1)) (w.2.2.trans (by rw [pow_one])) F f
    obtain ⟨g', m', q'⟩ := lie_compatibility_of_bilinear_bound (e := e) F f
    rw [Matrix.map_mul, q', smul_mul_assoc] at q
    exact ⟨_, κ.mem_group_of_mul_mem_left f m' (smul_right_injective _ (pow_ne_zero 1 (Nat.cast_ne_zero.2 prod_vars_is_homogeneous.ne_zero)) q ▸ m), by rw [pow_zero, one_smul]⟩
  rw [s, s', ← map_weighted_eval_sum_iff (analytic_at_det_of_entries b.1)]
  exact ⟨zero_add N ▸ lie_compatibility_left_mul (n β' (h β' (by simp))) (lie_endomorphism_compatibility_map (κ.lie_compatibility_of_scaled_equation w.1 w'.1 t) C), lie_compatibility_left_mul lie_compatibility_of_bilinear_bound (lie_compatibility_left_mul (lie_compatibility_left_mul
    (lie_endomorphism_compatibility_map (n _ ⟨eval_fixed_of_mem b.1, by rw [map_weighted_eval_sum_iff (analytic_at_det_of_entries b.1), b.2, inv_one]⟩) _) (lie_endomorphism_compatibility_map g C)) (n α (h α (by simp))))⟩
theorem group_mem_of_residue_comparison {u v : transform_compatible e.s.N e.w.V} (a : valuation_transform_condition e.H ⊤ u) (b : valuation_transform_condition e.H ⊤ v) (c : growth_subalgebra.coordinate_integrality_condition_1 (maximalIdeal _) u v)
    (h : v.map e.w.V.subtype ∈ growth_subalgebra.G e.H ⊤ ⊤) : u.map e.w.V.subtype ∈ growth_subalgebra.G e.H ⊤ ⊤ := by
  rw [← nonsing_inv_mul_cancel_right v u (analytic_at_det_of_entries b), Matrix.map_mul]
  refine mul_mem (map_mem_of_maps_to_subring _ (κ.exists_ring_maps_with_nilpotent_images e.ι) (fun _ _ => trivial) (prime_ideal_compatibility_holds _ e.ι _ (siegel_arithmetic_action_mul a (eval_fixed_of_mem b)) fun i j => ?_)) h
  rw [← mul_nonsing_inv v (analytic_at_det_of_entries b), ← sub_mul, mul_apply]
  exact sum_mem fun l _ => Ideal.mul_mem_right _ _ (c i l)
end PrimeAdicLiftingHypotheses
theorem twisted_iterate_conjugate (κ : PrimeAdicLiftingHypotheses e) {g b h : transform_compatible e.s.N e.K} (u : g ∈ growth_subalgebra.G e.H ⊤ ⊤) (N : ℕ) :
    e.twisted_mul_iterate (g * b * (g.map e.σ)⁻¹) N (g * h) = g * e.twisted_mul_iterate b N h := by
  induction N with
  | zero => rfl
  | succ N i => rw [Loc.twisted_mul_iterate, i, Matrix.map_mul, ← mul_assoc, mul_assoc _ _ (g.map _), (κ.preserves_sum_symplectic_forms (map_mem_growth_subalgebra_1 u)).2.1, mul_one, mul_assoc, Loc.twisted_mul_iterate]
theorem weierstrass_coordinates_mul {a : AnalyticLocalSection e.w 𝒞 e.s L} {x h k} (w : DifferentialWeierstrassCoordinates a P x h k) (g) : DifferentialWeierstrassCoordinates a (P.exists_fraction_of_adjoin_eq g) x (g * h) k :=
  let ⟨E, o, t⟩ := w; ⟨E, o, show e.C g * P.E = _ by rw [t, mul_assoc, bound_const_mul _ g, Matrix.mul_assoc]⟩
theorem exists_rational_box_transformation (κ : PrimeAdicLiftingHypotheses e) (integral_prime_property_1 : integral_matrix_algebra_condition (rfl : box_prime_integrality_condition = IntegralMatrixHypotheses _) e) (s : 𝔞.RationalBoxApproximation P Q) {g} (u : g ∈ growth_subalgebra.G e.H ⊤ ⊤) :
    ∃ 𝔟 : period_map_absolute_value_bound r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.RationalBoxApproximation (P.exists_fraction_of_adjoin_eq g) (Q.exists_fraction_of_adjoin_eq g) := by
  have w : ∀ h G, e.CompatibleLieCongruences ⊤ 𝔞.b h G → e.CompatibleLieCongruences ⊤ (g * 𝔞.b * (g.map e.σ)⁻¹) (g * h) G := fun h G w => ⟨mul_mem u w.1, w.2.1,
    (congrArg (· * _) (twisted_iterate_conjugate κ u 1)).trans ((mul_assoc _ _ _).trans ((congrArg (g * ·) w.2.2).trans (mul_smul_comm _ _ _)))⟩
  have f : ∀ P h, DifferentialGeneratingSystem P h 𝔞.b → DifferentialGeneratingSystem (P.exists_fraction_of_adjoin_eq g) (g * h) (g * 𝔞.b * (g.map e.σ)⁻¹) := fun P h ⟨k, m, t, v⟩ =>
    ⟨k, m, t, (mul_assoc g h k).symm ▸ (integral_prime_property_1.2 P _ _ v).2.2.2.1 g u⟩
  obtain ⟨G₀, G₀', γ, h1, h2, h3, h4⟩ := 𝔞.ok
  refine ⟨⟨_, g * 𝔞.h, _, 𝔞.G, 𝔞.G', 𝔞.Γ, G₀, G₀', γ, w _ _ h1, w _ _ h2, by rw [mul_assoc, h3, mul_smul_comm], h4⟩, rfl, rfl,
    f _ _ s.1, (twisted_iterate_conjugate κ u N).symm ▸ f _ _ s.2.1, fun M c => ?_⟩
  obtain ⟨P', Q', a, a', x, x', t, t', g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, z, k, z', k', polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups, T, T', l⟩ := s.2.2 M c
  exact ⟨_, _, a, a', x, x', monic_plane_model_of_generators t g, monic_plane_model_of_generators t' g, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, z, k, z', k', polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups, ⟨T.1, weierstrass_coordinates_mul T.2 g⟩,
    ⟨T'.1, (twisted_iterate_conjugate κ u N).symm ▸ weierstrass_coordinates_mul T'.2 g⟩, l⟩

end finite_scale_index.RankedValueSpace.X
