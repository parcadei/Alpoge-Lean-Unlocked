import P.TranscendenceBasisSpecializationStep_M71731
import P.ExistsRightInverseMinorBound_M32024
import P.AevalPreservesCongruence_M95820
import P.ExistsBoundedIndexSpanningFamily_M39966
import P.BinaryPolynomial_M45247

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace finite_scale_index.monomial_parameter_count_condition.K
open Matrix Polynomial finite_scale_index.L
open Lie (exists_integral_commutator_expansion ProductFieldAutomorphism)
open NormedSpace (exp)
open IntegralExtensions (GeneratedDegreeBound CompatibleLevelCorrespondences matrix_condition_quadratic_update ev)
open has_prescribed_valuation_exponents (bou_100 One)
open finite_scale_index.fib_100 (conjugate_period_lattice_trans is_symm_congr conjugate_period_lattice_mul conjugate_period_lattice_refl conjugate_period_lattice_of_dvd_1)
variable {n p : ℕ} [f : Fact p.Prime]

theorem subfield_property_of_polynomial_valuation : multivariate_integrality_condition := fun n p _ j a h => by
  choose A hA using h
  obtain rfl : a = 1 + (2 * p : ℤ_[p]) • of A := Matrix.ext fun i i' => eq_add_of_sub_eq' (hA i i')
  exact idempotent_fixed_of_congruence (j.comp PadicInt.Coe.ringHom) (j.injective.comp Subtype.val_injective) _
theorem sum_eval_partial_derivatives : dedekind_arithmetic_condition_68 := fun n p _ j 𝒮 Q h => by
  letI := j.toAlgebra
  obtain ⟨τ, β, s, F, i, rfl⟩ := exists_approx_of_decomposition_invariant ℚ_[p] Q
  have e : ∀ a, aeval_tower_eq_eval_map (∑ b ∈ s, β b • (F b).map (algebraMap ℚ_[p] ℂ)) (map_padic_matrix_to_complex j a) = ∑ b ∈ s, ev (.id _) (F b) (matrix_condition_quadratic_update a) • β b := fun a =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun b _ => (MvPolynomial.smul_eval _ _ _).trans ((mul_comm _ _).trans
      (congrArg (· * _) ((MvPolynomial.eval_map _ _ _).trans (MvPolynomial.eval₂_comp_left j (.id _) _ _).symm))))
  replace h := fun a m => linearIndependent_iff'.1 i s _ ((e a).symm.trans (h a m))
  refine ⟨fun a k => (e a).trans (Finset.sum_eq_zero fun b m => smul_eq_zero_of_left ?_ _), fun Θ k t => (map_sum _ _ _).trans
    (Finset.sum_eq_zero fun b m => (MvPolynomial.smul_eval _ _ _).trans (mul_eq_zero_of_right _ (eval_matrix_exponential_polynomial _ Θ (fun N =>
      by rw [MvPolynomial.eval₂_map]; exact k _ (fun a l => h a l b m) N) t)))⟩
  choose c c1 c2 using k
  exact tendsto_nhds_unique (tendsto_eval_of_padic_congruence (F b) a c c2) (tendsto_const_nhds.congr fun l => (h _ (c1 l) b m).symm)
theorem exists_finite_field_extension (matrix_lattice_of_coprime_level : SiegelGeometry.scalar_extension_condition_1.intermediate_field_matrix_condition_4) : exists_common_zero_with_prescribed_values := fun n Φ 𝔞 c h k => by
  obtain ⟨ψ, e⟩ := matrix_lattice_of_coprime_level _ _ ℂ ((Ideal.Quotient.mk 𝔞).comp (MvPolynomial.aeval (R := ℂ) Φ).toRingHom) (MvPolynomial.eval c)
    ((integral_aeval_of_power_sums Φ fun j => ⟨_, h j⟩).trans _ _ (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective))
    fun F m => k F (Ideal.Quotient.eq_zero_iff_mem.1 m)
  have : MvPolynomial.eval (fun i => ψ (Ideal.Quotient.mk 𝔞 (.X i))) = ψ.comp (Ideal.Quotient.mk 𝔞) := MvPolynomial.ringHom_ext
    (fun a => by simpa using (DFunLike.congr_fun e (.C a)).symm) (by simp)
  exact ⟨_, fun g m => by rw [this, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 m, map_zero],
    fun s => by simpa [this] using DFunLike.congr_fun e (.X s)⟩

abbrev homogeneous_frobenius_lift (p : ℕ) [Fact p.Prime] : transform_compatible n ℤ →+* transform_compatible n ℤ_[p] := (Int.castRingHom _).mapMatrix
abbrev dyadic_quadratic_valuation_bound (m : ℕ) : transform_compatible n ℤ_[p] →+* transform_compatible n (ZMod (p ^ m)) := (PadicInt.toZModPow m).mapMatrix
abbrev sum_mul_vec_smul (N : ℕ) : transform_compatible n ℤ →+* transform_compatible n (ZMod N) := (Int.castRingHom _).mapMatrix
theorem congruent_iff_dyadic_values_eq {m : ℕ} {a b : transform_compatible n ℤ_[p]} : (∀ i i', (p : ℤ_[p]) ^ m ∣ a i i' - b i i') ↔ dyadic_quadratic_valuation_bound m a = dyadic_quadratic_valuation_bound m b :=
  (forall₂_congr fun _ _ => by rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff]; rfl).trans
    Matrix.ext_iff
theorem dyadic_value_frobenius_lift (m : ℕ) (A : transform_compatible n ℤ) : dyadic_quadratic_valuation_bound m (homogeneous_frobenius_lift p A) = sum_mul_vec_smul _ A := Matrix.ext fun _ _ => map_intCast (PadicInt.toZModPow m) _
theorem congruent_iff_reduction_eq_2 {m : ℕ} {a : transform_compatible n ℤ_[p]} {A : transform_compatible n ℤ} : (∀ i i', (p : ℤ_[p]) ^ m ∣ a i i' - A i i') ↔ dyadic_quadratic_valuation_bound m a = sum_mul_vec_smul _ A :=
  (congruent_iff_dyadic_values_eq (b := homogeneous_frobenius_lift p A)).trans (by rw [dyadic_value_frobenius_lift])
theorem ext_of_all_reductions {a b : transform_compatible n ℤ_[p]} (h : ∀ m, dyadic_quadratic_valuation_bound m a = dyadic_quadratic_valuation_bound m b) : a = b :=
  Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun m => congrFun₂ (h m) i j
theorem exists_related_test_points (u : ℕ → transform_compatible n ℤ) (h : ∀ m, ConjugatePeriodLattice (p ^ m) (u m) (u (m + 1))) : ∃ a : transform_compatible n ℤ_[p], ∀ m, dyadic_quadratic_valuation_bound m a = sum_mul_vec_smul _ (u m) :=
  (tendsto_scaled_chart_subsequence u fun m i i' => by exact_mod_cast is_symm_congr (h m) i i').imp fun _ k m => congruent_iff_reduction_eq_2.1 (k m)
theorem automorphism_of_adjoint_congruences {L : IntegralLieBracket n} {a : transform_compatible n ℤ_[p]} {u : ℕ → transform_compatible n ℤ} (h : ∀ m, dyadic_quadratic_valuation_bound m a = sum_mul_vec_smul _ (u m)) {v} (i : ConjugatePeriodLattice (p ^ 1) (v * u 1) 1)
    (k : ∀ m x, ConjugatePeriodLattice (p ^ m) (u m * ad L ℤ x) (ad L ℤ (u m *ᵥ x) * u m)) : ProductFieldAutomorphism L a := by
  refine ⟨(isUnit_iff_isUnit_det a).2 (by_contra fun z => ?_), fun x => ext_of_all_reductions fun m => ?_⟩
  · have : Fact (1 < p ^ 1) := ⟨(pow_one p).symm ▸ f.1.one_lt⟩
    have e := congrArg det ((map_mul (sum_mul_vec_smul _) _ _).symm.trans ((fib_100.local_conjugacy_of_period_lattice.1 i).trans (map_one (sum_mul_vec_smul _))))
    rw [det_mul, ← h, ← RingHom.map_det _ a, show PadicInt.toZModPow 1 a.det = 0 from (PadicInt.ker_toZModPow 1).ge (by
      rwa [pow_one, ← PadicInt.maximalIdeal_eq_span_p]), mul_zero, det_one] at e
    exact zero_ne_one e
  choose z hz using fun i => ZMod.intCast_surjective (PadicInt.toZModPow m (x i))
  have e : ∀ (x : complex_coordinate_condition n ℤ_[p]) (z : complex_coordinate_condition n ℤ), (∀ i, (z i : ZMod (p ^ m)) = PadicInt.toZModPow m (x i)) →
      dyadic_quadratic_valuation_bound m (ad L _ x) = sum_mul_vec_smul _ (ad L ℤ z) := fun x z h => Matrix.ext fun _ _ => by simp [ad, Matrix.sum_apply, h, -zsmul_eq_mul]
  rw [map_mul, map_mul, e x z hz, e _ (u m *ᵥ z) fun i => by
    simp [mulVec, dotProduct, hz, show ∀ j, PadicInt.toZModPow m (a i j) = u m i j from congrFun₂ (h m) i], h, ← map_mul, ← map_mul]
  exact fib_100.local_conjugacy_of_period_lattice.1 (k m z)

theorem matrix_condition_of_eq_one (abs_charpoly_coeff_le : has_prescribed_valuation_exponents.integral_polynomial_condition_9) (fin : has_prescribed_valuation_exponents.complex_family_condition) (integral_base_of_positive_level : fib_100.multivariate_polynomial_condition_29) : analytic_continuity_criterion := fun D C k y l fl hk => by
  have p0 := pow_pos fl.1.pos
  choose! ρ h using fun σ (f : bou_100 k σ) => show ∃ a : transform_compatible D.n ℤ_[l], ∀ u, C.GaloisLevelCompatibility σ y y u → ∀ m, dyadic_quadratic_valuation_bound m a = sum_mul_vec_smul _ (u (l ^ m)) from
    let ⟨u, m⟩ := (integral_base_of_positive_level D C k y hk).2.1 σ f
    (exists_related_test_points _ fun i => (C.wf _ _ _ _ m).2.2.2.1 _ _ (p0 (i + 1)) (pow_dvd_pow l i.le_succ)).imp fun _ e v m' i =>
      (e i).trans (fib_100.local_conjugacy_of_period_lattice.1 ((fin D C k y hk _ (p0 i)).1 σ u v m m'))
  have mul : ∀ σ τ, bou_100 k σ → bou_100 k τ → ρ (σ * τ) = ρ σ * ρ τ := fun σ τ a b => ext_of_all_reductions fun m => by
    obtain ⟨u, c⟩ := (integral_base_of_positive_level D C k y hk).2.1 σ a
    obtain ⟨v, d⟩ := (integral_base_of_positive_level D C k y hk).2.1 τ b
    rw [map_mul, h σ a u c, h τ b v d, h _ ((has_prescribed_valuation_exponents.projection_sum_smul_eq_self k).mul_mem a b) _ (C.mul _ _ _ _ _ _ _ d c), map_mul]
  refine ⟨ρ, fun σ f => ?_, fun k' r m σ _ le tendsto_inv_pow_at_top_zero f => ?_⟩
  · obtain ⟨u, c⟩ := (integral_base_of_positive_level D C k y hk).2.1 σ f
    obtain ⟨v, -, e⟩ := C.inv _ _ _ _ c
    refine ⟨fun a => ⟨fun ⟨w, d, e⟩ => ext_of_all_reductions fun m => (congruent_iff_reduction_eq_2.1 (e m)).trans (h σ f w d m).symm, fun e => ⟨u, c, fun m =>
      congruent_iff_reduction_eq_2.2 (e ▸ h σ f u c m)⟩⟩, automorphism_of_adjoint_congruences (h σ f u c) (e _ (p0 1)) fun m x => ((C.wf _ _ _ _ c).2.2.2.2 _ (p0 m) x).1, fun i => ?_,
      fun u c m => congruent_iff_reduction_eq_2.2 (h σ f u c m)⟩
    induction i with
    | zero => exact ext_of_all_reductions fun m => (h 1 (fun _ _ => rfl) _ ((C.one y hk.1 _ _).2 ⟨1, one_mem _,
        ((congrArg (· *ᵥ y) (matrix_lift_one (R := ℝ))).trans (one_mulVec y)).symm, fun _ _ => conjugate_period_lattice_refl⟩) m).trans ((map_one _).trans (map_one _).symm)
    | succ i e => rw [pow_succ, mul _ _ ((has_prescribed_valuation_exponents.projection_sum_smul_eq_self k).pow_mem f i) f, e, pow_succ]
  obtain ⟨-, E, _, e⟩ := fin D C k y hk _ (p0 m)
  obtain ⟨q, v, a, b, c⟩ := abs_charpoly_coeff_le k' (k' ⊔ E) σ r inferInstance le_sup_left f tendsto_inv_pow_at_top_zero
  have g : bou_100 (k' ⊔ E) (σ⁻¹ * v.σ) := fun z h => σ.symm_apply_eq.2 (c z h)
  have g' : bou_100 k (σ⁻¹ * v.σ) := fun z h => g z ((le.trans le_sup_left) h)
  obtain ⟨u, d⟩ := (integral_base_of_positive_level D C k y hk).2.1 _ g'
  refine ⟨q, v, a, b, congruent_iff_dyadic_values_eq.2 ?_⟩
  rw [← mul_inv_cancel_left σ v.σ, mul _ _ (fun z h => f z (le h)) g', map_mul, h _ g' u d,
    show sum_mul_vec_smul _ (u _) = 1 from (fib_100.local_conjugacy_of_period_lattice.1 (e _ u (fun z h => g z (le_sup_right (a := k') h)) d)).trans (map_one (sum_mul_vec_smul _)), mul_one]

theorem exists_residue_matrix_witness : integral_polynomial_condition_45 := fun integral_base_of_positive_level weighted_projectors_mul_inverse fin g_of_lefschetz_and_symmetric_operators mul_le_small_rpow inr S transcendence_basis_specialization_step D complexity_select_option r₀ fr r2 y k cont_diff_at_smul_fderiv_apply hk => by
  obtain ⟨c, c', ζ, c0, z, transcendence_basis_specialization_step⟩ := transcendence_basis_specialization_step D complexity_select_option r₀ r2
  obtain ⟨N, is_compatible_lie_extension, g⟩ := (g_of_lefschetz_and_symmetric_operators D _).1 k y hk
  obtain ⟨-, E, _, hE⟩ := fin D _ k y hk r₀ fr.1.pos
  have := hk.2.1
  have := IntermediateField.adjoin.finiteDimensional z.isIntegral
  have lv : ∀ γ ∈ D.norm_kronecker_eq_mul 3, exists_congruent_lift_of_small_coordinates ℂ γ ∈ LieEndomorphismCompatibility D.L := fun γ m => by
    obtain ⟨ι⟩ := finite_scale_index.E.IntegralBases.uniformization_comparison_of_kernel_and_action (p := 3)
    obtain ⟨a, b⟩ := ((canonical_heights D 3).1 γ).1 m
    refine inr D _ ⟨.of_mul_eq_one _ (lift_mul_inv_and_inv_mul γ).1, mul_ad_eq_ad_mul a⟩ ((congrArg transform_valuation_condition (Matrix.ext fun _ _ => map_intCast
      ((ι.symm.toRingHom.comp (algebraMap ℚ_[3] _)).comp PadicInt.Coe.ringHom) _)).mp
      (mul_le_small_rpow _ 3 (ι.symm.toRingHom.comp (algebraMap _ _)) (homogeneous_frobenius_lift 3 γ.1) fun i i' => (IsUnit.mul_left_dvd (PadicInt.isUnit_iff.2
        (PadicInt.norm_natCast_eq_one_iff.2 (by decide : Nat.Coprime 3 2)))).2 ?_))
    simpa [one_apply] using Int.cast_dvd_cast (α := ℤ_[3]) _ _ (b i i')
  refine ⟨c, N * (c' + 3).factorial, k ⊔ E ⊔ .adjoin ℚ {ζ}, mul_pos is_compatible_lie_extension (Nat.factorial_pos _), inferInstance, fun q v nd o => ?_⟩
  have ok := o.mono (le_sup_left.trans le_sup_left)
  obtain ⟨γ, m⟩ := (integral_base_of_positive_level D _ k y hk).2.1 _ ok.exists_base_coordinates_of_galois_stable_line
  have eva_104 : c' + 3 < q := not_le.1 fun h => nd ((Nat.dvd_factorial v.hp.1.pos h).mul_left N)
  obtain ⟨_, e, x, w, 𝔱, _, δ, h, -⟩ := transcendence_basis_specialization_step q v y γ o.1 cont_diff_at_smul_fderiv_apply (hE _ _ (o.mono (le_sup_right.trans le_sup_left)).exists_base_coordinates_of_galois_stable_line m) (by omega)
    ((o.mono le_sup_right).exists_base_coordinates_of_galois_stable_line ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)) (g q v (fun h => nd (h.mul_right _)) ok) m
  obtain ⟨e0, -, ho, fx, ⟨_, -, -, d0, -⟩, ⟨-, -, B, -, hB, -⟩, ⟨P, p1, p2⟩, eq⟩ := h.frob
  obtain ⟨-, a1, a2, -⟩ := weighted_projectors_mul_inverse D x h.tor.1.1 δ ho.1 d0 ((mul_vec_mem_of_generators (W := LinearMap.eqLocus (exists_positive_trace_ratio δ).mulVecLin .id)).2
    (fun a b => (lifted_matrix_mul_vec δ a).trans (congrArg cartier_operator_of_perfect_field (fx a b))) h.tor.1.2.2)
  refine ⟨e, c * e, δ, e0, mul_pos c0 e0, ⟨((isUnit_iff_isUnit_det δ).2 d0.isUnit).map (Rat.castHom ℂ).mapMatrix,
    map_ad_intertwining (Rat.castHom ℂ) ho.1⟩, a1, fun b r => ⟨a2 b r, P, p1, ?_⟩, fun l fl j a lq ⟨u, m', ha⟩ => ?_⟩
  · have := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ δ (p := aeval (C ((q : ℚ) ^ c) * X) P) 
      ((aeval_algHom_apply ((aeval δ).restrictScalars ℤ) _ P).symm.trans ((congrArg (aeval · P) (by
        simp [Algebra.smul_def])).trans p2))) (mem_rootSet.1 r).2
    exact (congrArg (aeval · P) (by simp)).trans ((aeval_algHom_apply ((aeval b).restrictScalars ℤ) _ P).trans this)
  have cp := (Nat.coprime_primes fl.1 v.hp.1).2 lq
  have L : ∀ i, multivariate_polynomial_analytic_hypothesis.Ari_100 q (3 * l ^ i) := fun i => ⟨mul_pos three_pos (pow_pos fl.1.pos i), dvd_mul_right _ _,
    .mul_left ((Nat.coprime_primes Nat.prime_three v.hp.1).2 (by omega)) (cp.pow_left i)⟩
  obtain ⟨W, hW⟩ := exists_related_test_points (p := l) (fun i => (w (3 * l ^ i)).1) fun i => conjugate_period_lattice_of_dvd_1 (dvd_mul_left _ 3)
    ((h.cyclotomic_exponents_compatible _ (L i)).2 _ (L _) (mul_dvd_mul_left 3 (pow_dvd_pow l i.le_succ)))
  have scale_by_seven_fifths := automorphism_of_adjoint_congruences (L := D.L) hW (v := (w (3 * l ^ 1))⁻¹.1) (by rw [Units.inv_mul]; exact conjugate_period_lattice_refl) fun i x =>
    (((canonical_heights D 3).1 _).1 (h.cyclotomic_exponents_compatible _ (L i)).1).1.1 x ▸ conjugate_period_lattice_refl
  have automorphy_factor_norm_bounds : ∀ A : transform_compatible D.n ℤ, wei_130 j (homogeneous_frobenius_lift l A) = A.map Int.cast := fun A => Matrix.ext fun _ _ =>
    map_intCast (j.comp PadicInt.Coe.ringHom) _
  refine ⟨wei_130 j W, ?_, ?_⟩
  · have i := lv _ (inv_mem (h.cyclotomic_exponents_compatible _ (L 2)).1)
    rw [← one_mul (wei_130 j W), ← (lift_mul_inv_and_inv_mul (w (3 * l ^ 2))).1, mul_assoc]
    refine mul_mem (lv _ (h.cyclotomic_exponents_compatible _ (L 2)).1) (inr D _ ⟨(IsUnit.of_mul_eq_one _ (lift_mul_inv_and_inv_mul _).1).mul (scale_by_seven_fifths.1.map _),
      (split_frame_polynomial_bound i).1.mul (map_ad_intertwining _ scale_by_seven_fifths.2)⟩ ((congrArg transform_valuation_condition ((map_mul (wei_130 j) _ W).trans (congrArg (· * _) (automorphy_factor_norm_bounds _)))).mp
        (mul_le_small_rpow _ l j _ fun s t => (two_mul_prime_dvd_prime_sq l).trans (congruent_iff_dyadic_values_eq.2 ?_ s t))))
    rw [map_mul, dyadic_value_frobenius_lift, hW, ← map_mul, Units.inv_mul, map_one, map_one]
  generalize exists_valuation_witnesses : q ^ _ = d at hB
  have k : W * homogeneous_frobenius_lift l B = d • (a ^ (c * e) * W) := ext_of_all_reductions fun i => by
    obtain ⟨s, A, hA⟩ := eq _ (L i)
    have t : q ^ s • ((w (3 * l ^ i)).1 * B - d • (γ (3 * l ^ i) ^ (c * e) * (w (3 * l ^ i)).1)) = l ^ i • (3 * d) • A :=
      Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective (show (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _ by
        rw [map_nsmul, map_sub, map_mul _ _ B, map_nsmul, map_nsmul, map_nsmul, show (Int.castRingHom ℚ).mapMatrix B = _ from hB,
          mul_smul_comm]
        simp only [← Nat.cast_smul_eq_nsmul ℚ]
        push_cast at hA ⊢
        linear_combination (norm := skip) (d : ℚ) • hA
        simp only [RingHom.mapMatrix_apply, Int.coe_castRingHom, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le]
        module)
    replace t := congrArg (sum_mul_vec_smul (l ^ i)) t
    rw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (l ^ i)), ← Nat.cast_smul_eq_nsmul (ZMod (l ^ i)) (l ^ i),
      ZMod.natCast_self, zero_smul, ((ZMod.isUnit_iff_coprime _ _).2 (cp.symm.pow s i)).smul_eq_zero, map_sub, sub_eq_zero] at t
    rw [map_mul, map_nsmul, map_mul, map_pow, dyadic_value_frobenius_lift, hW, congruent_iff_reduction_eq_2.1 (ha i), ← map_mul, t, map_nsmul, map_mul, map_pow,
      show sum_mul_vec_smul (l ^ i) (u _) = sum_mul_vec_smul _ (γ (3 * l ^ i)) from fib_100.local_conjugacy_of_period_lattice.1 (conjugate_period_lattice_trans ((fin D _ k y hk _ (pow_pos fl.1.pos i)).1 _ _ _ m' m)
        (((S.C D).wf _ _ _ _ m).2.2.2.1 _ _ (L i).1 (dvd_mul_left _ 3)))]
  replace k := congrArg (wei_130 j) k
  rw [map_mul, map_nsmul, map_mul, map_pow, automorphy_factor_norm_bounds, show B.map Int.cast = (d : ℂ) • intermediate_field_of_polynomial_hypotheses δ ^ e from .trans (Matrix.ext fun s t => by
    simpa [multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ hB s t)) (congrArg _ (map_pow (Rat.castHom ℂ).mapMatrix δ e)),
    mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ] at k
  exact smul_right_injective _ (Nat.cast_ne_zero.2 (exists_valuation_witnesses ▸ pow_ne_zero _ v.hp.1.ne_zero)) k

end finite_scale_index.monomial_parameter_count_condition.K
