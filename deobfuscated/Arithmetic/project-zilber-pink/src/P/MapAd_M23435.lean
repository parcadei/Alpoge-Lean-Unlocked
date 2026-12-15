import Mathlib
import P.ExistsBoundedIntegerKernelGenerators_M39599
import P.ExistsMonicDivisionDegreeBound_M61512

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis
open Matrix Polynomial Filter Topology finite_scale_index.L Module
open scoped finite_scale_index.E.comm_ring_condition

section
variable {n : ℕ}

theorem finrank_ker_le_charpoly_trailing_degree {K : Type} [Field K] (B : transform_compatible n K) :
    finrank K (LinearMap.ker (Matrix.toLin' B)) ≤ B.charpoly.natTrailingDegree := by
  rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_zero_eq]
  apply Submodule.finrank_mono
  intro x hx
  rw [Module.End.mem_maxGenEigenspace]
  exact ⟨1, by simpa using hx⟩

theorem mul_vec_eq_zero_of_pow {K : Type} [Field K] (B : transform_compatible n K) (h : ∀ x, B *ᵥ B *ᵥ x = 0 → B *ᵥ x = 0) :
    ∀ (k : ℕ) (x : complex_coordinate_condition n K), (Matrix.toLin' B ^ k) x = 0 → B *ᵥ x = 0 := by
  intro k
  induction k with
  | zero => intro x hx; simp at hx; simp [hx]
  | succ k ih =>
    intro x hx
    rw [pow_succ, Module.End.mul_apply] at hx
    exact h x (by have := ih _ hx; simpa using this)

theorem charpoly_trailing_degree_eq_nullity {K : Type} [Field K] (B : transform_compatible n K) (h : ∀ x, B *ᵥ B *ᵥ x = 0 → B *ᵥ x = 0) :
    B.charpoly.natTrailingDegree = finrank K (LinearMap.ker (Matrix.toLin' B)) := by
  rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_zero_eq]
  have e : Module.End.maxGenEigenspace (Matrix.toLin' B) 0 = LinearMap.ker (Matrix.toLin' B) := by
    apply le_antisymm
    · intro x hx
      rw [Module.End.mem_maxGenEigenspace] at hx
      obtain ⟨k, hk⟩ := hx
      simp only [zero_smul, sub_zero] at hk
      rw [LinearMap.mem_ker, Matrix.toLin'_apply]
      exact mul_vec_eq_zero_of_pow B h k x hk
    · intro x hx
      rw [Module.End.mem_maxGenEigenspace]
      exact ⟨1, by simpa using hx⟩
  rw [e]

theorem exists_factor_of_simple_zero (f : ℤ[X]) (d : ℕ) (h0 : f.eval 0 = 0) (hd : 0 < d)
    (hs : (d : ℤ[X]) ∈ Ideal.span {f, derivative f}) :
    ∃ g : ℤ[X], f = X * g ∧ g.coeff 0 ≠ 0 := by
  obtain ⟨g, hg⟩ := (Polynomial.X_dvd_iff (f := f)).2 (by rwa [coeff_zero_eq_eval_zero])
  refine ⟨g, hg, fun symmetric_shear_conjugation => ?_⟩
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 hs
  have e := congrArg (eval 0) huv
  rw [hg] at e
  simp [derivative_mul, ← coeff_zero_eq_eval_zero, symmetric_shear_conjugation] at e
  omega

theorem kernel_stability_and_polynomial_projection {K : Type} [Field K] [CharZero K] (A : transform_compatible n K) (f g : ℤ[X]) (hfg : f = X * g)
    (symmetric_shear_conjugation : g.coeff 0 ≠ 0) (hA : aeval A f = 0) :
    (∀ x, A *ᵥ A *ᵥ x = 0 → A *ᵥ x = 0) ∧ (∀ z, A *ᵥ (((g.coeff 0 : K))⁻¹ • aeval A g) *ᵥ z = 0) ∧
      (∀ z, A *ᵥ z = 0 → (((g.coeff 0 : K))⁻¹ • aeval A g) *ᵥ z = z) := by
  have e1 : A * aeval A g = 0 := by
    have := congrArg (aeval A) hfg
    simpa [hA] using this.symm
  have e2 : aeval A g * A = 0 := by
    have := congrArg (aeval A) (hfg.trans (mul_comm _ _))
    simpa [hA] using this.symm
  have c0 : ((g.coeff 0 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 symmetric_shear_conjugation
  have spe_100 : ∀ z, A *ᵥ z = 0 → aeval A g *ᵥ z = ((g.coeff 0 : ℤ) : K) • z := by
    intro z hz
    have key : aeval A g = aeval A g.divX * A + algebraMap ℤ (transform_compatible n K) (g.coeff 0) := by
      conv_lhs => rw [← Polynomial.divX_mul_X_add g]
      simp
    rw [key]
    simp only [add_mulVec, ← mulVec_mulVec, hz, mulVec_zero, zero_add]
    rw [Algebra.algebraMap_eq_smul_one, ← Int.cast_smul_eq_zsmul K, Matrix.smul_mulVec, one_mulVec]
  refine ⟨fun x hx => ?_, fun z => ?_, fun z hz => ?_⟩
  · have k := congrArg (· *ᵥ x) e2
    simp only [← mulVec_mulVec, zero_mulVec] at k
    rw [spe_100 _ hx] at k
    exact (smul_eq_zero.1 k).resolve_left c0
  · rw [mulVec_mulVec, Matrix.mul_smul, e1, smul_zero, zero_mulVec]
  · rw [Matrix.smul_mulVec, spe_100 z hz, smul_smul, inv_mul_cancel₀ c0, one_smul]

theorem aeval_mul_vec_of_mem_ker {K : Type} [Field K] (A : transform_compatible n K) (p : K[X]) (b : complex_coordinate_condition n K) (hb : A *ᵥ b = 0) :
    aeval A p *ᵥ b = p.eval 0 • b := by
  have key : aeval A p = aeval A p.divX * A + algebraMap K (transform_compatible n K) (p.coeff 0) := by
    conv_lhs => rw [← Polynomial.divX_mul_X_add p]
    simp
  rw [key, coeff_zero_eq_eval_zero]
  simp only [add_mulVec, ← mulVec_mulVec, hb, mulVec_zero, zero_add]
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec]

theorem map_ad_3 {L : IntegralLieBracket n} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : complex_coordinate_condition n R) :
    (ad L R x).map φ = ad L S (fun i => φ (x i)) := by
  ext i j
  simp [ad, Matrix.sum_apply, map_sum, map_mul, Matrix.map_apply]

theorem aeval_matrix_map_1 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (B : transform_compatible n R) (p : R[X]) :
    aeval (B.map (algebraMap R S)) p = (aeval B p).map (algebraMap R S) := by
  have := Polynomial.aeval_algHom_apply ((Algebra.ofId R S).mapMatrix (m := Fin n)) B p
  exact this

open finite_scale_index.E.comm_ring_condition NormedSpace in
theorem ad_kernel_projection_estimate {l : ℕ} [Fact l.Prime] {L : IntegralLieBracket n} {a : complex_coordinate_condition n ℚ_[l]} (P : transform_compatible n ℚ_[l])
    (h : ∀ x, ad L ℚ_[l] a *ᵥ ad L ℚ_[l] a *ᵥ x = 0 → ad L ℚ_[l] a *ᵥ x = 0)
    (scaled_corrections_mem_valuation_subring : ∀ z, ad L ℚ_[l] a *ᵥ P *ᵥ z = 0) (BinaryPolynomial_1 : ∀ z, ad L ℚ_[l] a *ᵥ z = 0 → P *ᵥ z = z) :
    ∀ᶠ t in 𝓝 a, ∃ (v v' : transform_compatible n ℚ_[l]) (w : complex_coordinate_condition n ℚ_[l]), SurjectiveParabolicLieEndomorphism L v ∧ v * v' = 1 ∧ t = v *ᵥ (a + P *ᵥ w) := by
  have inj : ∀ z, (P - ad L ℚ_[l] a) *ᵥ z = 0 → z = 0 := fun z hz => by
    rw [sub_mulVec, sub_eq_zero] at hz
    have k := h z (hz ▸ scaled_corrections_mem_valuation_subring z)
    rw [← BinaryPolynomial_1 z k, hz, k]
  obtain ⟨c1, f, f1, f2⟩ := exists_strict_derivative_rank_one_update (matrix_to_derivation_polynomial L ℚ_[l]) P a
  have sj : f.toLinearMap.range = ⊤ := LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1
    ((injective_iff_map_eq_zero _).2 fun z hz => inj z (by
      rw [sub_mulVec, sub_eq_add_neg, ← ad_mul_vec_eq_neg_swap]; exact (f1 z).symm.trans hz)))
  have m := f2.map_nhds_eq_of_surj sj
  simp only [map_zero, exp_zero, mulVec_zero, add_zero, one_mulVec] at m
  rw [← m, eventually_map]
  have shifted_commutator_sandwich_eq_zero := Metric.tendsto_nhds.1 c1 1 one_pos
  have mul_106 := Metric.tendsto_nhds.1 ((matrix_to_derivation_polynomial L ℚ_[l]).toContinuousLinearMap.continuous.tendsto 0) _ (pow_pos (tendsto_inv_pow_at_top_zero (l := l)) 2)
  filter_upwards [shifted_commutator_sandwich_eq_zero, mul_106] with v d1 d2
  simp only [map_zero, exp_zero, dist_eq_norm, sub_zero] at d1 d2
  obtain ⟨v', e, -, -⟩ := square_corner_bounds_inv d1
  exact ⟨_, v', v, exp_nilpotent_intertwining (y := v) d2.le, e, rfl⟩

theorem semisimple_projection_estimate {l : ℕ} [Fact l.Prime] {L : IntegralLieBracket n} (A : transform_compatible n ℚ_[l]) (a0 : complex_coordinate_condition n ℚ_[l]) (hA : A = ad L ℚ_[l] a0)
    (P : transform_compatible n ℚ_[l]) (is_semisimple_ad_of_commuting : ∀ x, A *ᵥ A *ᵥ x = 0 → A *ᵥ x = 0) (scaled_corrections_mem_valuation_subring : ∀ z, A *ᵥ P *ᵥ z = 0)
    (BinaryPolynomial_1 : ∀ z, A *ᵥ z = 0 → P *ᵥ z = z) (m : ℕ) (is_term_binary_apply : m ≤ A.charpoly.natTrailingDegree)
    (h_loc_20508 : ∀ w b, A *ᵥ b = 0 → ad L ℚ_[l] (a0 + P *ᵥ w) *ᵥ b = 0) :
    ∀ᶠ t in 𝓝 a0, ∀ k < m, (ad L ℚ_[l] t).charpoly.coeff k = 0 := by
  subst hA
  filter_upwards [ad_kernel_projection_estimate P is_semisimple_ad_of_commuting scaled_corrections_mem_valuation_subring BinaryPolynomial_1] with t ⟨v, v', w, wed_100, e, ht⟩ k hk
  have aeval_tower_eq_eval_map : (ad L ℚ_[l] t).charpoly = (ad L ℚ_[l] (a0 + P *ᵥ w)).charpoly := by
    rw [ht, wed_100.adjoint_matrix_eq e]
    have := Matrix.charpoly_units_conj (⟨v, v', e, mul_eq_one_comm.1 e⟩ : (transform_compatible n ℚ_[l])ˣ) (ad L ℚ_[l] (a0 + P *ᵥ w))
    rw [Units.val_mk, Matrix.inv_eq_right_inv e] at this
    exact this
  rw [aeval_tower_eq_eval_map]
  apply coeff_eq_zero_of_lt_natTrailingDegree
  calc k < m := hk
    _ ≤ (ad L ℚ_[l] a0).charpoly.natTrailingDegree := is_term_binary_apply
    _ = finrank ℚ_[l] (LinearMap.ker (Matrix.toLin' (ad L ℚ_[l] a0))) := charpoly_trailing_degree_eq_nullity _ is_semisimple_ad_of_commuting
    _ ≤ _ := Submodule.finrank_mono fun b hb => by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hb ⊢; exact h_loc_20508 w b hb
    _ ≤ _ := finrank_ker_le_charpoly_trailing_degree _

theorem aeval_cast_ad_eq_zero {D : IsHypersurfacePresentation} {𝔱 : RootCorootAxioms D.n} {B : ℕ} {a : complex_coordinate_condition D.n ℤ} {f : ℤ[X]} {d : ℕ} (T : Adj_100 D 𝔱 B a f d)
    (K : Type) [Field K] [CharZero K] : aeval (ad D.L K (fun i => (a i : K))) f = 0 := by
  have e : ad D.L K (fun i => (a i : K)) = (ad D.L ℤ a).map (algebraMap ℤ K) := by rw [map_ad_3]; simp
  rw [e, aeval_matrix_map_1, T.cont_diff_and_polynomial_of_linear_generators.2.2.2.1]
  simp

theorem finrank_eq_ad_trailing_degree {D : IsHypersurfacePresentation} {𝔱 : RootCorootAxioms D.n} {B : ℕ} {a : complex_coordinate_condition D.n ℤ} {f : ℤ[X]} {d : ℕ} (T : Adj_100 D 𝔱 B a f d) :
    finrank ℚ 𝔱 = (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)).charpoly.natTrailingDegree := by
  obtain ⟨g, hfg, symmetric_shear_conjugation⟩ := exists_factor_of_simple_zero f d T.cont_diff_and_polynomial_of_linear_generators.2.2.1 T.van_200.1 T.van_200.2.2
  obtain ⟨is_semisimple_ad_of_commuting, -, -⟩ := kernel_stability_and_polynomial_projection (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) f g hfg symmetric_shear_conjugation (aeval_cast_ad_eq_zero T ℚ)
  rw [charpoly_trailing_degree_eq_nullity _ is_semisimple_ad_of_commuting]
  have e : 𝔱 = LinearMap.ker (Matrix.toLin' (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a))) := by
    ext b
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    exact (T.ker b).1
  exact congrArg (fun V : RootCorootAxioms D.n => finrank ℚ V) e

theorem eventually_charpoly_coeff_eq_zero {D : IsHypersurfacePresentation} {𝔱 : RootCorootAxioms D.n} {B : ℕ} {a : complex_coordinate_condition D.n ℤ} {f : ℤ[X]} {d : ℕ} (T : Adj_100 D 𝔱 B a f d) :
    ∀ᶠ t in 𝓝 (fun i => (a i : ℚ_[2])), ∀ k < finrank ℚ 𝔱, (ad D.L ℚ_[2] t).charpoly.coeff k = 0 := by
  obtain ⟨g, hfg, symmetric_shear_conjugation⟩ := exists_factor_of_simple_zero f d T.cont_diff_and_polynomial_of_linear_generators.2.2.1 T.van_200.1 T.van_200.2.2
  obtain ⟨A, hA⟩ : ∃ A, A = ad D.L ℚ_[2] (fun i => (a i : ℚ_[2])) := ⟨_, rfl⟩
  obtain ⟨divisor_section_space_1, h_lt_831⟩ : ∃ divisor_section_space_1, divisor_section_space_1 = ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) := ⟨_, rfl⟩
  obtain ⟨is_semisimple_ad_of_commuting, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1⟩ := kernel_stability_and_polynomial_projection A f g hfg symmetric_shear_conjugation (hA ▸ aeval_cast_ad_eq_zero T ℚ_[2])
  obtain ⟨-, h_arg_12914, -⟩ := kernel_stability_and_polynomial_projection divisor_section_space_1 f g hfg symmetric_shear_conjugation (h_lt_831 ▸ aeval_cast_ad_eq_zero T ℚ)
  have h_loc_19459 : A = divisor_section_space_1.map (algebraMap ℚ ℚ_[2]) := by rw [hA, h_lt_831, map_ad_3]; simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
  have is_term_binary_apply : finrank ℚ 𝔱 ≤ A.charpoly.natTrailingDegree := by
    rw [finrank_eq_ad_trailing_degree T, ← h_lt_831, h_loc_19459, Matrix.charpoly_map]
    exact le_natTrailingDegree ((Matrix.charpoly_monic _).map _).ne_zero fun j hj => by
      rw [coeff_map, coeff_eq_zero_of_lt_natTrailingDegree hj, map_zero]
  have log_height_rat_cast_le_1 : ∀ k : complex_coordinate_condition D.n ℚ, divisor_section_space_1 *ᵥ k = 0 → ∀ b, A *ᵥ b = 0 →
      ad D.L ℚ_[2] (fun i => algebraMap ℚ ℚ_[2] (k i)) *ᵥ b = 0 := by
    intro k hk b hb
    have hmem := (T.ker k).2 ((T.ker k).1.2 (h_lt_831 ▸ hk))
    rw [← h_lt_831] at hmem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨p, h_le_5329⟩ := hmem
    have hp : aeval divisor_section_space_1 p = ad D.L ℚ k := h_le_5329
    by_cases com_109 : k = 0
    · subst com_109; simp [ad]
    have h1 : p.eval 0 • k = 0 := by rw [← aeval_mul_vec_of_mem_ker divisor_section_space_1 p k hk]; exact (congrArg (· *ᵥ k) hp).trans (ad_mul_vec_self_1 k)
    have hp0 : p.eval 0 = 0 := (smul_eq_zero.1 h1).resolve_right com_109
    have h2 : ad D.L ℚ_[2] (fun i => algebraMap ℚ ℚ_[2] (k i)) = aeval A (p.map (algebraMap ℚ ℚ_[2])) := by
      rw [← map_ad_3, ← hp, aeval_map_algebraMap, h_loc_19459, aeval_matrix_map_1]
    rw [h2, aeval_mul_vec_of_mem_ker A _ b hb, ← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_eq_eval_zero, hp0, map_zero, zero_smul]
  obtain ⟨PQ, hPQ⟩ : ∃ PQ : transform_compatible D.n ℚ, PQ = (((g.coeff 0 : ℤ) : ℚ))⁻¹ • aeval divisor_section_space_1 g := ⟨_, rfl⟩
  have hP : ((g.coeff 0 : ℚ_[2]))⁻¹ • aeval A g = PQ.map (algebraMap ℚ ℚ_[2]) := by
    have hM : aeval A g = (aeval divisor_section_space_1 g).map (algebraMap ℚ ℚ_[2]) := by
      rw [← aeval_map_algebraMap ℚ, h_loc_19459, aeval_matrix_map_1, aeval_map_algebraMap]
    ext i j
    simp [hPQ, hM]
  have h_loc_20508 : ∀ w b, A *ᵥ b = 0 →
      ad D.L ℚ_[2] ((fun i => (a i : ℚ_[2])) + (((g.coeff 0 : ℚ_[2]))⁻¹ • aeval A g) *ᵥ w) *ᵥ b = 0 := by
    intro w b hb
    rw [ad_eq_structure_matrix, map_add, add_mulVec, ← ad_eq_structure_matrix, ← hA, hb, zero_add, hP]
    let Ψ : complex_coordinate_condition D.n ℚ_[2] →ₗ[ℚ_[2]] complex_coordinate_condition D.n ℚ_[2] :=
      { toFun := fun v => matrix_to_derivation_polynomial D.L ℚ_[2] v *ᵥ b
        map_add' := fun x y => by simp [map_add, add_mulVec]
        map_smul' := fun r x => by simp [map_smul, smul_mulVec] }
    have hr : LinearMap.range (PQ.map (algebraMap ℚ ℚ_[2])).mulVecLin ≤ LinearMap.ker Ψ := by
      rw [Matrix.range_mulVecLin, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hj : divisor_section_space_1 *ᵥ (fun i => PQ i j) = 0 := by
        have := h_arg_12914 (Pi.single j 1)
        rw [← hPQ, mulVec_single_one] at this
        exact this
      have := log_height_rat_cast_le_1 _ hj b hb
      exact this
    exact hr ⟨w, rfl⟩
  exact semisimple_projection_estimate A _ hA _ is_semisimple_ad_of_commuting scaled_corrections_mem_valuation_subring BinaryPolynomial_1 _ is_term_binary_apply h_loc_20508

theorem finrank_le_of_adjoint_kernel {D : IsHypersurfacePresentation} {𝔱 h_arg_1795 : RootCorootAxioms D.n} {B B' : ℕ} {a a' : complex_coordinate_condition D.n ℤ} {f f' : ℤ[X]} {d d' : ℕ}
    (T : Adj_100 D 𝔱 B a f d) (T' : Adj_100 D h_arg_1795 B' a' f' d') : finrank ℚ 𝔱 ≤ finrank ℚ h_arg_1795 := by
  rw [finrank_eq_ad_trailing_degree T']
  obtain ⟨u, hu⟩ : ∃ u : complex_coordinate_condition D.n ℚ, u = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a' - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a := ⟨_, rfl⟩
  have hc : Tendsto (fun j : ℕ => (fun i => (a i : ℚ_[2])) + ((2 : ℚ_[2]) ^ j) • (fun i => algebraMap ℚ ℚ_[2] (u i)))
      atTop (𝓝 (fun i => (a i : ℚ_[2]))) := by
    have h0 := finite_scale_index.E.comm_ring_condition.weight_lt_of_forall_direction_lt (l := 2)
    have hcont : Continuous fun s : ℚ_[2] => (fun i => (a i : ℚ_[2])) + s • (fun i => algebraMap ℚ ℚ_[2] (u i)) := by
      fun_prop
    have h1 := (hcont.tendsto 0).comp h0
    simpa [Function.comp_def] using h1
  obtain ⟨J, blo_104⟩ := eventually_atTop.1 (hc.eventually (eventually_charpoly_coeff_eq_zero T))
  refine le_natTrailingDegree (Matrix.charpoly_monic _).ne_zero fun k hk => ?_
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin D.n) (Fin D.n) ℚ[X],
      M = (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)).map C + (X : ℚ[X]) • (ad D.L ℚ u).map C := ⟨_, rfl⟩
  have hQ : ∀ s : ℚ, (M.charpoly.coeff k).eval s = (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a + s • u)).charpoly.coeff k := by
    intro s
    have e1 : (M.charpoly.coeff k).eval s = (M.charpoly.map (evalRingHom s)).coeff k := by
      rw [coeff_map, coe_evalRingHom]
    have e2 : M.map (evalRingHom s) = ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a + s • u) := by
      rw [ad_eq_structure_matrix, map_add, map_smul, ← ad_eq_structure_matrix, ← ad_eq_structure_matrix, hM]
      ext i j
      (simp; ring)
    rw [e1, ← Matrix.charpoly_map, e2]
  have scaled_root_bound : ∀ j ≥ J, (M.charpoly.coeff k).eval ((2 : ℚ) ^ j) = 0 := by
    intro j hj
    rw [hQ]
    have h := blo_104 j hj k hk
    have spe_100 : ad D.L ℚ_[2] ((fun i => (a i : ℚ_[2])) + ((2 : ℚ_[2]) ^ j) • (fun i => algebraMap ℚ ℚ_[2] (u i))) =
        (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a + (2 : ℚ) ^ j • u)).map (algebraMap ℚ ℚ_[2]) := by
      rw [map_ad_3]
      congr 1
    rw [spe_100, Matrix.charpoly_map, coeff_map] at h
    exact (map_eq_zero_iff _ (algebraMap ℚ ℚ_[2]).injective).1 h
  have hinf : Set.Infinite {x | IsRoot (M.charpoly.coeff k) x} := by
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (f := fun j : ℕ => (2 : ℚ) ^ (j + J)) ?_)
    · rintro _ ⟨j, rfl⟩
      exact scaled_root_bound _ (Nat.le_add_left J j)
    · intro x y hxy
      have := pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1) hxy
      omega
  have h1 := hQ 1
  rw [eq_zero_of_infinite_isRoot _ hinf, eval_zero, one_smul, hu, add_sub_cancel] at h1
  exact h1.symm

theorem finite_differentiation : differential_estimate_1 := fun _ _ _ _ _ _ _ _ _ _ _ T T' => le_antisymm (finrank_le_of_adjoint_kernel T T') (finrank_le_of_adjoint_kernel T' T)

end
end finite_scale_index.integral_polynomial_hypothesis
