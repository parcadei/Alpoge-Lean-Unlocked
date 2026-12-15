import P.ExistsBoundedCounterexampleCondition_M52569
import P.BlockMatrixCommutatorEq_M23711

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.MonomialPhaseOperator
open Matrix finite_scale_index.L finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations finite_scale_index.ValuationLinearAlgebra.Q finite_scale_index.IntegralValuations.InvariantTensorStabilizer
open finite_scale_index.fib_100.int_102 (coordinate_map_mul_vec representation_ext)
open finite_scale_index.fib_100 (pairing_condition_of_abs_det_le conjugate_period_lattice_refl is_symm_congr conjugate_period_lattice_trans conjugate_period_lattice_mul local_conjugacy_of_period_lattice representation_sequence_condition)
open finite_scale_index.integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials ContainsSpecialLinear_1)
variable {D : IsHypersurfacePresentation} {p d n i : ℕ} {v : PadicComplexValuation p} {V : ValuationSubring ℂ} {𝔱 : RootCorootAxioms D.n}

theorem integral_of_prime_tests (hp : p.Prime) (v : PadicComplexValuation p) {z : ℤ} (k : ℕ) : ∀ x : ℚ, p ^ k * x = z → (x : ℂ) ∈ v.V → ∃ y : ℤ, x = y := by
  induction k with
  | zero => exact fun x h _ => ⟨z, by simpa using h⟩
  | succ k j =>
    intro x h m
    obtain ⟨y, e⟩ := j (p * x) (by rw [← h]; ring) (by push_cast; exact mul_mem (natCast_mem _ p) m)
    by_cases c : (p : ℤ) ∣ y
    · obtain ⟨y, rfl⟩ := c
      exact ⟨y, mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (by exact_mod_cast e)⟩
    have a := valuation_eq_one_of_coprime (v := v) hp ((Nat.Prime.coprime_iff_not_dvd hp).2 (mt Int.natCast_dvd.2 c)).symm
    have b : (y.natAbs : ℂ) = p * (y.sign * x) := by
      rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_mul, ← Rat.cast_intCast y, ← e]; push_cast; ring
    rw [b, map_mul] at a
    exact (a.not_lt (mul_lt_one_of_lt_of_le v.lt ((v.V.valuation_le_one_iff _).2 (mul_mem (intCast_mem _ _) m)))).elim
def components_smul_imaginary_unit (V : ValuationSubring ℂ) (n : ℕ) : Subring (transform_compatible n ℚ) := (valuation_matrix_subring V n).comap (Rat.castHom ℂ).mapMatrix
theorem dependent_pair_germ_bound (A : transform_compatible n ℤ) : pairing_condition_of_abs_det_le A ∈ components_smul_imaginary_unit V n := matrix_mem_valuation_subring A
theorem zero_free_polydisc_iff_ring_bifiltration {c : ℚ} {X : transform_compatible n ℚ} (h : (c : ℂ) ∈ V) (k : X ∈ components_smul_imaginary_unit V n) : c • X ∈ components_smul_imaginary_unit V n := mem_valuation_matrix_iff.2 fun a b =>
  (Rat.cast_mul c (X a b)).symm.subst (motive := (· ∈ V)) (mul_mem h (mem_valuation_matrix_iff.1 k a b))
theorem matrix_bound_of_spectral_control (hp : p.Prime) (c : d.Coprime p) (k : ℕ) : ((k / d : ℚ) : ℂ) ∈ v.V := (v.V.valuation_le_one_iff _).1 (by
  push_cast; rw [map_div₀, valuation_eq_one_of_coprime hp c, div_one]; exact (v.V.valuation_le_one_iff _).2 (natCast_mem _ k))
theorem recursive_weight_bound (hp : p.Prime) (v : PadicComplexValuation p) (projection_eq_of_bracket_eq_zero : Nat.Coprime 3 p) {u w : ℕ → transform_compatible n ℤ} {α α' θ θ' β : transform_compatible n ℚ} {A₁ A₂ T₁ T₂ B : transform_compatible n ℤ}
    (l : ScaledFiltrationCompatibility u w α β) (eventually_one_le_weighted_norm_sq : representation_sequence_condition u) (bounded_weighted_family_estimate : representation_sequence_condition w) (analytic_tensor_entry : ConjugatePeriodLattice 3 (w 3) 1) (u1 : ∀ M : ℕ, M.Coprime p → ConjugatePeriodLattice M (u M) 1)
    (exists_uniform_adjoint_residual_bound : ∀ N, 0 < N → ∃ U, ConjugatePeriodLattice N (u N * U) 1) (a₁ : pairing_condition_of_abs_det_le A₁ = ((p ^ i : ℕ) : ℚ) • α) (a₂ : pairing_condition_of_abs_det_le A₂ = ((p ^ i : ℕ) : ℚ) • α') (directional_valuation_bounds : α * α' = 1)
    (t₁ : pairing_condition_of_abs_det_le T₁ = (d : ℚ) • θ) (t₂ : pairing_condition_of_abs_det_le T₂ = (d : ℚ) • θ') (c : d.Coprime p)
    (b : (d : ℚ) • (θ - pairing_condition_of_abs_det_le (u (p ^ (2 * i + 1)))) = (p ^ (2 * i + 1) : ℚ) • pairing_condition_of_abs_det_le B) (η : Eqv p 3 (α * (θ * α' * θ')) 1) :
    ∃ G, pairing_condition_of_abs_det_le G = β * (θ * α' * θ') ∧ ConjugatePeriodLattice 3 G 1 := by
  obtain ⟨d₀, A₀, B₀, d0, a₀, b₀, l⟩ := l
  obtain ⟨e, d₁, c₁, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd d0.ne' p hp.ne_one
  replace c₁ := ((Nat.Prime.coprime_iff_not_dvd hp).2 c₁).symm
  have zero_free_polydisc_zero_iff : ∀ {k : ℕ}, k.Coprime p → 0 < k := fun h => Nat.pos_of_ne_zero (by rintro rfl; exact hp.ne_one (by simpa using h))
  have z₁ : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (zero_free_polydisc_zero_iff c₁).ne'
  have z : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (zero_free_polydisc_zero_iff c).ne'
  have zp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have k : ∀ N, 0 < N → ∃ W, pairing_condition_of_abs_det_le (w N) * α = β * pairing_condition_of_abs_det_le (u N) + ((N : ℚ) / (p ^ e * d₁)) • pairing_condition_of_abs_det_le W := fun N h => (exists_matrix_difference_multiple (l N h)).imp fun W t => by
    rw [coordinate_map_mul_vec, coordinate_map_mul_vec, show pairing_condition_of_abs_det_le A₀ = _ from a₀, show pairing_condition_of_abs_det_le B₀ = _ from b₀, mul_smul_comm, smul_mul_assoc, ← smul_sub] at t
    rw [div_eq_inv_mul, mul_smul, ← t, Nat.cast_mul, Nat.cast_pow, inv_smul_smul₀ (by positivity), add_sub_cancel]
  have map_polynomial_family_comp : β = ((p : ℚ) ^ e * d₁)⁻¹ • pairing_condition_of_abs_det_le B₀ := by rw [show pairing_condition_of_abs_det_le B₀ = _ from b₀, Nat.cast_mul, Nat.cast_pow, inv_smul_smul₀ (by positivity)]
  have h1 : Eqv p 3 (β * (θ * α' * θ')) 1 := by
    have cN := (projection_eq_of_bracket_eq_zero.mul_left c₁).mul_left (c.pow_left 2)
    obtain ⟨W, t⟩ := k _ (zero_free_polydisc_zero_iff cN)
    obtain ⟨W', t'⟩ := exists_matrix_difference_multiple (u1 _ cN)
    refine eqv_trans (eqv_symm ⟨e + i, (B₀ * W' + W) * (T₁ * A₂ * T₂), ?_⟩) (eqv_trans (eqv_mul_left (integer_matrix_tuple_closure (w (3 * d₁ * d ^ 2))) η)
      (by rw [mul_one, ← det_bound_one]; exact equivalent_of_conjugate_lattices ((pullback_matrix_congruence bounded_weighted_family_estimate (zero_free_polydisc_zero_iff cN) ⟨d₁ * d ^ 2, by ring⟩).1 analytic_tensor_entry)))
    rw [← mul_assoc _ α, ← sub_mul, t, sub_eq_iff_eq_add.1 t', det_bound_one, show integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le _ = (pairing_condition_of_abs_det_le (B₀ * W') + pairing_condition_of_abs_det_le W) * pairing_condition_of_abs_det_le (T₁ * A₂ * T₂) from
      (coordinate_map_mul_vec _ _).trans (congrArg (· * _) ((Int.castRingHom ℚ).mapMatrix.map_add _ _)), coordinate_map_mul_vec, coordinate_map_mul_vec, coordinate_map_mul_vec, t₁, t₂, a₂, mul_add β,
      mul_one, add_right_comm, add_sub_cancel_right, map_polynomial_family_comp]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, smul_add, smul_smul]
    congr 2 <;> (push_cast; field_simp; ring)
  have h2 : β * (θ * α' * θ') ∈ components_smul_imaginary_unit v.V n := by
    have is_compatible_lie_extension := pow_pos hp.pos (e + (2 * i + 1))
    obtain ⟨W, t⟩ := k _ is_compatible_lie_extension
    obtain ⟨U, s⟩ := exists_uniform_adjoint_residual_bound _ is_compatible_lie_extension
    obtain ⟨W₂, s⟩ := exists_matrix_difference_multiple s
    obtain ⟨W₃, r⟩ := exists_matrix_difference_multiple (eventually_one_le_weighted_norm_sq _ _ is_compatible_lie_extension (pow_dvd_pow p (Nat.le_add_left (2 * i + 1) e)))
    set U₀ := pairing_condition_of_abs_det_le (u (p ^ (e + (2 * i + 1))))
    set w₀ := w (p ^ (e + (2 * i + 1)))
    replace t : β * U₀ = pairing_condition_of_abs_det_le w₀ * α - (((p ^ (2 * i + 1) : ℕ) : ℚ) / d₁) • pairing_condition_of_abs_det_le W := by
      rw [t, eq_sub_iff_add_eq]; congr 2; push_cast; field_simp; ring
    have q : ((p ^ i : ℕ) : ℚ) • β = (pairing_condition_of_abs_det_le w₀ * pairing_condition_of_abs_det_le A₁ - (((p ^ (3 * i + 1) : ℕ) : ℚ) / d₁) • pairing_condition_of_abs_det_le W) * pairing_condition_of_abs_det_le U -
        (((p ^ (3 * i + 1) : ℕ) : ℚ) / d₁) • (pairing_condition_of_abs_det_le B₀ * pairing_condition_of_abs_det_le W₂) := by
      rw [coordinate_map_mul_vec, det_bound_one, sub_eq_iff_comm] at s
      rw [← mul_one β, ← s, mul_sub, ← mul_assoc, t, a₁, show pairing_condition_of_abs_det_le B₀ = _ from b₀]
      simp only [smul_mul_assoc, mul_smul_comm, sub_mul, smul_sub, smul_smul]
      congr 2; congr 1
      all_goals (push_cast; field_simp; ring)
    have y : θ = U₀ + (p ^ (2 * i + 1) : ℚ) • ((((1 : ℕ) : ℚ) / d) • pairing_condition_of_abs_det_le B + pairing_condition_of_abs_det_le W₃) := by
      rw [smul_add, smul_comm, ← b, ← Nat.cast_pow, ← r, smul_smul, Nat.cast_one, one_div_mul_cancel z, one_smul]; abel
    have : β * (θ * α' * θ') = (pairing_condition_of_abs_det_le w₀ - (((p ^ (i + 1) : ℕ) : ℚ) / d₁) • (pairing_condition_of_abs_det_le W * pairing_condition_of_abs_det_le A₂) + (((p : ℕ) : ℚ) / (1 : ℕ)) •
        (((p ^ i : ℕ) : ℚ) • β * ((((1 : ℕ) : ℚ) / d) • pairing_condition_of_abs_det_le B + pairing_condition_of_abs_det_le W₃) * pairing_condition_of_abs_det_le A₂)) * ((((1 : ℕ) : ℚ) / d) • pairing_condition_of_abs_det_le T₂) := by
      generalize (((1 : ℕ) : ℚ) / d) • pairing_condition_of_abs_det_le B + pairing_condition_of_abs_det_le W₃ = X at y
      rw [t₂, smul_smul _ (d : ℚ), Nat.cast_one, one_div_mul_cancel z, one_smul, ← mul_assoc, ← mul_assoc, y, mul_add, t, add_mul, sub_mul,
        mul_assoc _ α, directional_valuation_bounds, mul_one, a₂]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 3; congr 1
      all_goals (push_cast; field_simp; ring)
    rw [this, q]
    exact mul_mem (add_mem (sub_mem (dependent_pair_germ_bound _) (zero_free_polydisc_iff_ring_bifiltration (matrix_bound_of_spectral_control hp c₁ _) (mul_mem (dependent_pair_germ_bound _) (dependent_pair_germ_bound _)))) (zero_free_polydisc_iff_ring_bifiltration (matrix_bound_of_spectral_control hp (Nat.coprime_one_left p) _)
      (mul_mem (mul_mem (sub_mem (mul_mem (sub_mem (mul_mem (dependent_pair_germ_bound _) (dependent_pair_germ_bound _)) (zero_free_polydisc_iff_ring_bifiltration (matrix_bound_of_spectral_control hp c₁ _) (dependent_pair_germ_bound _))) (dependent_pair_germ_bound _)) (zero_free_polydisc_iff_ring_bifiltration (matrix_bound_of_spectral_control hp c₁ _)
        (mul_mem (dependent_pair_germ_bound _) (dependent_pair_germ_bound _)))) (add_mem (zero_free_polydisc_iff_ring_bifiltration (matrix_bound_of_spectral_control hp c _) (dependent_pair_germ_bound _)) (dependent_pair_germ_bound _))) (dependent_pair_germ_bound _)))) (zero_free_polydisc_iff_ring_bifiltration (matrix_bound_of_spectral_control hp c _) (dependent_pair_germ_bound _))
  obtain ⟨j, Z, t⟩ := id h1
  choose G hG using fun a b => integral_of_prime_tests hp v (z := 3 * Z a b) j _ ((congrFun₂ t a b).trans (by simp)) (mem_valuation_matrix_iff.1 ((components_smul_imaginary_unit v.V n).sub_mem h2 (one_mem _)) a b)
  have : pairing_condition_of_abs_det_le (of G + 1) = β * (θ * α' * θ') := ((Int.castRingHom ℚ).mapMatrix.map_add _ _).trans
    (eq_sub_iff_add_eq.1 (Matrix.ext fun a b => (hG a b).symm.trans (by rw [map_one])))
  exact ⟨_, this, conjugate_period_lattice_of_equiv projection_eq_of_bracket_eq_zero (by rwa [this, det_bound_one])⟩
theorem ordered_family_iso_of_conjugate_lattice {G : transform_compatible D.n ℤ} (h : D.Hom D (pairing_condition_of_abs_det_le G)) (c : ConjugatePeriodLattice 3 G 1) : D.OrderedFamilyIso D (pairing_condition_of_abs_det_le G) := ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2
  (Ne.isUnit fun z => by
    have := congrArg det (local_conjugacy_of_period_lattice.1 c)
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, map_one, det_one,
      Int.cast_eq_zero.1 ((Int.cast_det G).trans z), map_zero] at this
    exact absurd this (by decide)))).trans (Fintype.card_fin _), rfl, h⟩
theorem scaled_filtration_compatibility_self (fn : galois_level_hom_compatibility) (hp : p.Prime) {C : D.LevelIndexedCoordinateFamily} {σ c u δ} (n : C.GaloisLevelCompatibility σ c c u) (h : D.Hom D δ) (f : trdeg_of_independent_coordinate_polynomials δ c = c)
    (u1 : ∀ M : ℕ, M.Coprime p → ConjugatePeriodLattice M (u M) 1) : ScaledFiltrationCompatibility u u δ δ := by
  obtain ⟨β, -, ⟨d, A, B, d0, a, -, l⟩, -⟩ := fn D D C C σ δ c c c u u h n (f.symm ▸ n : C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials δ c) c u)
  obtain rfl : A = B := sub_eq_zero.1 (Matrix.ext fun i j => by
    have c := u1 (p * ((A - B) i j).natAbs + 1) (by simp)
    have := conjugate_period_lattice_trans (conjugate_period_lattice_mul (is_symm_congr c) conjugate_period_lattice_refl) (conjugate_period_lattice_trans (l _ (Nat.succ_pos _)) (conjugate_period_lattice_mul conjugate_period_lattice_refl c))
    rw [Matrix.one_mul, Matrix.mul_one] at this
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (this i j) (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hp.pos)))
  exact ⟨d, A, A, d0, a, a, l⟩
theorem projective_chart_of_galois_compatibility (t1 : polynomial_family_property_1) {C : D.LevelIndexedCoordinateFamily} {σ c u} (b : ContainsSpecialLinear_1 D c 𝔱) (n : C.GaloisLevelCompatibility σ c c u) : ∀ a ∈ 𝔱, fib_100.ProjectiveBoxChart u a a := fun a m => by
  have e : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (fun i => (((∏ i, (a i).den : ℕ) : ℚ) * a i).num) = ((∏ i, (a i).den : ℕ) : ℚ) • a := funext fun i =>
    Rat.coe_int_num_of_den_eq_one (denominator_dvd_support_gap (by simp) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  refine ⟨_, _, _, Finset.prod_pos fun i _ => (a i).pos, e, e, fun N h i => t1 D C σ c u n _ ?_ N i h⟩
  rw [e]
  refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field _ = 0) ?_ (by simp [ad_zero_2])
    (fun _ _ _ _ s t => by rw [ad_add_3, add_mulVec, s, t, add_zero]) (fun _ _ _ s => by rw [ad_smul_of_comm_ring, smul_mulVec, s, smul_zero]) b.1.2.2
  rintro _ ⟨x, r, rfl⟩
  have : ad D.L ℝ (cartier_operator_of_perfect_field x) = (ad D.L ℚ x).map (Rat.castHom ℝ) := by ext; simp [ad, cartier_operator_of_perfect_field, Matrix.sum_apply]
  exact funext fun j => (this ▸ ((Rat.castHom ℝ).map_mulVec _ _ j).symm :
    _ = Rat.castHom ℝ _).trans (by rw [(b.2.1 x).1 r _ (𝔱.smul_mem _ m)]; simp)
theorem mul_vec_eq_self_of_mem_fixed_space {θ : transform_compatible D.n ℚ} (h : ∀ a ∈ 𝔱, θ *ᵥ a = a) {x} (m : x ∈ exists_uniform_bound_of_small_sq_integral 𝔱) : intermediate_field_of_polynomial_hypotheses θ *ᵥ x = x :=
  (Submodule.span_le (p := LinearMap.eqLocus (intermediate_field_of_polynomial_hypotheses θ).mulVecLin .id)).2 (by
    rintro _ ⟨a, r, rfl⟩
    exact funext fun j => by simpa [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℂ) (congrFun (h a r) j)) m
theorem exists_algebraic_dual_coordinates {ι : Type} [Fintype ι] (e : Module.Basis ι ℂ (complex_coordinate_condition n ℂ)) (a : ∀ i j, IsAlgebraic ℚ (e i j)) : ∃ N : ι → Fin n → ℂ,
    (∀ i b, IsAlgebraic ℚ (N i b)) ∧ ∀ (Δ : transform_compatible n ℂ) a b, Δ a b = ∑ i, (Δ *ᵥ e i) a * N i b := by
  let ε := e.indexEquiv (Pi.basisFun ℂ (Fin n))
  let M : transform_compatible n Alg_100 := of fun b j => ⟨e (ε.symm j) b, mem_algebraicClosure_iff.2 (a _ _)⟩
  have u := (isUnit_iff_isUnit_det ((algebraMap Alg_100 ℂ).mapMatrix M)).1 (linearIndependent_cols_iff_isUnit.1
    (e.linearIndependent.comp _ ε.symm.injective))
  rw [← RingHom.map_det] at u
  refine ⟨fun i b => M⁻¹ (ε i) b, fun i b => mem_algebraicClosure_iff.1 (M⁻¹ (ε i) b).2, fun Δ a b => ?_⟩
  conv_lhs => rw [← mul_one Δ, ← map_one (algebraMap Alg_100 ℂ).mapMatrix, ← mul_nonsing_inv M (Ne.isUnit fun z => u.ne_zero
    (by rw [z, map_zero])), map_mul, ← mul_assoc, mul_apply, ← ε.sum_comp]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun j => (Δ *ᵥ e j) a * _) (ε.symm_apply_apply i)
theorem valuation_mul_vec_lt_one {A : transform_compatible n ℂ} {x : complex_coordinate_condition n ℂ} (h : ∀ a b, V.valuation (A a b) < 1) (k : ∀ a, x a ∈ V) (a) : V.valuation ((A *ᵥ x) a) < 1 :=
  V.valuation.map_sum_lt (s := .univ) (f := fun b => A a b * x b) one_ne_zero fun b _ => (map_mul _ _ _).trans_lt
    (mul_lt_one_of_lt_of_le (h a b) ((V.valuation_le_one_iff _).2 (k b)))
theorem valuation_eigenvalue_sub_lt_one {A P : transform_compatible n ℂ} {l : Fin n → ℂ} {ω : ℂ} (u : P.det ≠ 0) (e : A * P = P * diagonal l)
    (h : ∀ b c, V.valuation (A b c - if b = c then ω else 0) < 1) (j) : V.valuation (l j - ω) < 1 := by
  obtain ⟨b, -, m⟩ := Finset.univ.exists_max_image (fun b => V.valuation (P b j)) ⟨j, Finset.mem_univ _⟩
  have z : P b j ≠ 0 := fun z => u (det_eq_zero_of_column_eq_zero j fun a => by simpa [z] using m a (Finset.mem_univ _))
  have := valuation_mul_vec_lt_one (A := of fun b c => A b c - if b = c then ω else 0) (x := fun a => P a j / P b j) h (fun a =>
    (V.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (m a (Finset.mem_univ _)) zero_le)) b
  have e := congrFun₂ e b j
  rw [mul_diagonal, mul_apply] at e
  convert this using 2
  simp [mulVec, dotProduct, sub_mul, ← mul_div_assoc, sub_div, ← Finset.sum_div, e, z]
variable (ρ : ArithmeticProjectorData D 𝔱)
theorem exists_compatible_valuation_family (k) : ad D.L ℂ (Complex.I • block_mem_lie_algebra_iff D.y₀) *ᵥ ρ.e k = (if k.1 ∈ Set.range ρ.J then 1 - (k.2.1 : ℂ) else 0) • ρ.e k := by
  rw [ρ.finite_criterion_of_specialization, ad_sum_1, sum_mulVec]
  simp only [ρ.wt, ← Finset.sum_smul]
  split_ifs with h
  · obtain ⟨j, h⟩ := h; simp [← h]
  · rw [Finset.sum_eq_zero fun j _ => if_neg fun z => h ⟨j, z⟩]
theorem exists_bounded_analytic_order (k) : D.complex_structure_intertwine D.y₀ *ᵥ ρ.e k = (-Complex.I * if k.1 ∈ Set.range ρ.J then 1 - (k.2.1 : ℂ) else 0) • ρ.e k := by
  rw [mul_smul, ← exists_compatible_valuation_family, ad_smul_of_comm_ring, smul_mulVec, smul_smul]; simp [IsHypersurfacePresentation.complex_structure_intertwine]
theorem derivation_bound_of_galois {k : Fin ρ.r × Fin 3} (h : k.1 ∉ Set.range ρ.J) : weighted_integrality_condition D (ρ.e k) := fun y m => by
  obtain ⟨Ω, c, s⟩ := exists_commuting_diagonal_operator (e := ρ.e) ρ.wt fun σ => if σ = k.1 then 1 else 0
  have q : Ω * Ω = Ω := matrix_ext_of_eval_eq ρ.e fun j => by rw [← mulVec_mulVec, s, mulVec_smul, s]; split_ifs <;> simp
  have eventually_one_le_weighted_norm_sq : ∀ y ∈ D.X, D.complex_structure_intertwine y ^ 3 = -D.complex_structure_intertwine y := fun y m => ad_cube_eq_neg (connectedComponentIn_subset _ _ m)
  have z : ∀ y ∈ D.X, (1 + Ω * D.complex_structure_intertwine y ^ 2) * (Ω * D.complex_structure_intertwine y) = 0 := fun y m => by
    rw [add_mul, one_mul, mul_assoc, ← mul_assoc _ Ω, ← ((show Commute Ω (D.complex_structure_intertwine y) from c _).pow_right 2).eq, mul_assoc, ← pow_succ, eventually_one_le_weighted_norm_sq y m,
      ← mul_assoc, q, mul_neg, add_neg_cancel]
  have contract_wedge : ∀ y ∈ D.X, (1 + Ω * D.complex_structure_intertwine y ^ 2) * (1 + Ω * D.complex_structure_intertwine y ^ 2) = 1 + Ω * D.complex_structure_intertwine y ^ 2 := fun y m => by
    rw [mul_add, mul_one, add_eq_left]; nth_rw 2 [pow_two]; rw [← mul_assoc Ω, ← mul_assoc, z y m, zero_mul]
  let f : complex_coordinate_condition D.n ℝ → ℂ := fun y => (1 + Ω * D.complex_structure_intertwine y ^ 2).det
  have : det _ = det _ := isPreconnected_connectedComponentIn.constant_of_mapsTo (f := f)
    (Set.toFinite ({0, 1} : Set ℂ)).isDiscrete (Continuous.continuousOn (by unfold f IsHypersurfacePresentation.complex_structure_intertwine ad block_mem_lie_algebra_iff; fun_prop)) (fun y m =>
      IsIdempotentElem.iff_eq_zero_or_one.1 ((det_mul _ _).symm.trans (congrArg det (contract_wedge y m)))) m
    (mem_connectedComponentIn D.mem)
  have z₀ : Ω * D.complex_structure_intertwine D.y₀ = 0 := matrix_ext_of_eval_eq ρ.e fun j => by
    rw [← mulVec_mulVec, exists_bounded_analytic_order, mulVec_smul, s, zero_mulVec]
    by_cases t : j.1 = k.1
    · rw [t, if_neg h, mul_zero, zero_smul]
    · rw [if_neg t, zero_smul, smul_zero]
  rw [pow_two (D.complex_structure_intertwine D.y₀), ← mul_assoc, z₀, zero_mul, add_zero, det_one] at this
  have := ((isUnit_iff_isUnit_det _).2 (this ▸ isUnit_one)).mul_right_eq_zero.1 (z y m)
  rw [← one_smul ℂ (ρ.e k), ← if_pos (t := (1 : ℂ)) (e := 0) (rfl : k.1 = k.1), ← s, mulVec_mulVec, IsHypersurfacePresentation.complex_structure_intertwine, ← c]
  exact (congrArg (· *ᵥ _) this).trans (zero_mulVec _)
theorem opposite_eigenvalues_mul_eq_one {g g' : transform_compatible D.n ℂ} (a : SurjectiveParabolicLieEndomorphism D.L g) (e : g * g' = 1) {σ} {l l' : ℂ} (h : g *ᵥ ρ.e (σ, 0) = l • ρ.e (σ, 0))
    (h' : g *ᵥ ρ.e (σ, 2) = l' • ρ.e (σ, 2)) : l * l' = 1 := by
  have z : ρ.e (σ, 0) ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ ρ.e (σ, 2) ≠ 0 := fun z => ρ.e.ne_zero (σ, 0) ((nondegenerate_of_det_ne_zero
    (killing_det_ne_zero (R := ℂ) D.mem)).eq_zero_of_ortho fun w => (toLinearMap₂'_apply' _ _ w).symm.trans (LinearMap.congr_fun (ρ.e.ext
      (f₂ := 0) fun ⟨τ, t⟩ => by
      have := ad_skew_adjoint (L := D.L) (ρ.e (σ, 1)) (ρ.e (σ, 0)) (ρ.e (τ, t))
      rw [ρ.wt, ρ.wt, smul_dotProduct, mulVec_smul, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul, smul_eq_zero] at this
      rw [toLinearMap₂'_apply']
      refine this.elim (fun q => ?_) id
      obtain rfl | r := eq_or_ne σ τ
      · fin_cases t
        · norm_num at q
        · norm_num at q
        · exact z
      · simp [r] at q) w))
  have := congrArg (fun K => ρ.e (σ, 0) ⬝ᵥ K *ᵥ ρ.e (σ, 2)) (a.scaled_mul_mem_filtration e)
  simp only [← mulVec_mulVec] at this
  rw [dotProduct_mulVec _ gᵀ, vecMul_transpose, h, h', smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul] at this
  exact (mul_eq_right₀ z).1 this
theorem fin {U g g' : transform_compatible D.n ℂ} {l : Fin ρ.r → ℂ} {ω : ℂ} (ev : ∀ k a, ρ.e k a ∈ V) (c : ∀ a b, V.valuation ((U - g) a b) < 1)
    (a : SurjectiveParabolicLieEndomorphism D.L g) (e : g * g' = 1) (f : ∀ σ, g *ᵥ ρ.e (σ, 1) = ρ.e (σ, 1)) (h : ∀ σ, g *ᵥ ρ.e (σ, 0) = l σ • ρ.e (σ, 0))
    (w : ∀ j, V.valuation (l (ρ.J j) - ω) < 1) (tez_100 : V.valuation ω = 1)
    (o : ∀ x, (∀ a, x a ∈ V) → weighted_integrality_condition D x → ∀ a, V.valuation (((1 - U) *ᵥ x) a) < 1) (k b) :
    V.valuation (((U - (1 + (ω - 1) • D.pm D.y₀ + (ω⁻¹ - 1) • D.exi_101 D.y₀)) *ᵥ ρ.e k) b) < 1 := by
  have q : ∀ t : ℂ, D.complex_structure_intertwine D.y₀ *ᵥ ρ.e k = (-Complex.I * t) • ρ.e k → (1 + (ω - 1) • D.pm D.y₀ + (ω⁻¹ - 1) • D.exi_101 D.y₀) *ᵥ ρ.e k =
      (1 + (ω - 1) * (t ^ 2 + t) / 2 + (ω⁻¹ - 1) * (t ^ 2 - t) / 2) • ρ.e k := fun t s => by
    simp only [IsHypersurfacePresentation.pm, IsHypersurfacePresentation.exi_101, add_mulVec, sub_mulVec, smul_mulVec, neg_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, s, mulVec_smul]
    match_scalars
    linear_combination (-((ω - 1) * (t ^ 2 + t) + (ω⁻¹ - 1) * (t ^ 2 - t)) / 2) * Complex.I_mul_I
  rw [sub_mulVec, q _ (exists_bounded_analytic_order ρ k)]
  split_ifs with r
  · obtain ⟨l', s⟩ := exists_eigenvalue_of_fixes_basis (e := ρ.e) ρ.wt a f k
    rw [← sub_add_sub_cancel _ (g *ᵥ ρ.e k), ← sub_mulVec, s, ← sub_smul]
    refine V.valuation.map_add_lt (valuation_mul_vec_lt_one c (ev k) b) ((map_mul _ _ _).trans_lt
      (mul_lt_one_of_lt_of_le ?_ ((V.valuation_le_one_iff _).2 (ev k b))))
    obtain ⟨_, t⟩ := k
    obtain ⟨j, rfl⟩ := r
    have y := fun t => smul_left_injective ℂ (ρ.e.ne_zero (ρ.J j, t))
    fin_cases t
    · convert w j using 2
      rw [y _ (s.symm.trans (h _))]; simp; ring
    · rw [y _ (s.symm.trans ((f _).trans (one_smul ℂ _).symm))]; simp
    · have z := (V.valuation.map_eq_of_sub_lt (tez_100 ▸ w j)).trans tez_100
      have z' := V.valuation.ne_zero_iff.1 (z ▸ one_ne_zero)
      have h_loc_21597 := V.valuation.ne_zero_iff.1 (tez_100 ▸ one_ne_zero)
      convert (show V.valuation (-(l (ρ.J j) - ω) / (l (ρ.J j) * ω)) < 1 by
        rw [map_div₀, map_mul, z, tez_100, Valuation.map_neg, mul_one, div_one]; exact w j) using 2
      rw [eq_inv_of_mul_eq_one_right (opposite_eigenvalues_mul_eq_one ρ a e (h _) s)]; norm_num; field_simp
  · have := o _ (ev k) (derivation_bound_of_galois ρ r) b
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, Valuation.map_sub_swap] at this
    simpa using this

end finite_scale_index.ValuationLinearAlgebra.MonomialPhaseOperator
