import P.FieldRangeLeOfRatiosGenerate_M36557
import P.AevalPreservesCongruence_M95820
import P.HomIntertwinesAd_M13423
import P.PermutedCoordinateValuationGap_M68241

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.ArithmeticProjectorData
open Matrix finite_scale_index.L finite_scale_index.fib_100
open W (aeval_eq_zero_iff_of_prime_relation)
variable {D D' : IsHypersurfacePresentation} {l m n : ℕ}

def c (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℚ := A.map Int.cast
theorem coeff_expansion_mul_mem (A : Matrix (Fin l) (Fin m) ℤ) (B : Matrix (Fin m) (Fin n) ℤ) : c (A * B) = c A * c B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem add_mem_coefficient_space (A B : Matrix (Fin m) (Fin n) ℤ) : c (A + B) = c A + c B := Matrix.ext fun _ _ => Int.cast_add _ _
theorem expansion_mem_sub (A B : Matrix (Fin m) (Fin n) ℤ) : c (A - B) = c A - c B := Matrix.ext fun _ _ => Int.cast_sub _ _
theorem map_int_smul (k : ℤ) (A : Matrix (Fin m) (Fin n) ℤ) : c (k • A) = (k : ℚ) • c A := Matrix.ext fun _ _ => Int.cast_mul _ _
theorem completion_one_apply : c (1 : transform_compatible n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem exists_matrix_difference_multiple {N : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ} (h : ConjugatePeriodLattice N A B) : ∃ R, A = B + (N : ℤ) • R := by
  choose R hR using h
  exact ⟨of R, sub_eq_iff_eq_add'.1 (Matrix.ext hR)⟩
theorem period_congruence_iff_map_matrix_eq {N : ℕ} {A B : transform_compatible n ℤ} : ConjugatePeriodLattice N A B ↔ (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).symm
theorem rational_action_mul (α : Matrix (Fin l) (Fin m) ℚ) (β : Matrix (Fin m) (Fin n) ℚ) (y : complex_coordinate_condition n ℝ) : aeval_eq_zero_iff_of_prime_relation (α * β) y = aeval_eq_zero_iff_of_prime_relation α (aeval_eq_zero_iff_of_prime_relation β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem growth_one_apply (y : complex_coordinate_condition n ℝ) : aeval_eq_zero_iff_of_prime_relation (1 : transform_compatible n ℚ) y = y := (congrArg (· *ᵥ y) trace_ratio_one).trans (one_mulVec y)
theorem arithmetic_action_eq_evaluation {M : ℕ} (d : 3 ∣ M) {A : transform_compatible D.n ℤ} (g : ConjugatePeriodLattice M A 1) (h : D.Hom D (c A)) : ∃ γ ∈ D.norm_kronecker_eq_mul M, ∀ y, arithmeticAction_1 γ y = aeval_eq_zero_iff_of_prime_relation (c A) y := by
  have e : exists_positive_trace_ratio (c A) = A.map (Int.cast : ℤ → ℝ) := Matrix.ext fun _ _ => Rat.cast_intCast _
  have d0 : A.det ≠ 0 := fun z => by
    have := congrArg det (period_congruence_iff_map_matrix_eq.1 (conjugate_period_lattice_of_dvd_1 d g))
    rw [← RingHom.map_det, z, map_zero, map_one, det_one] at this
    exact zero_ne_one this
  have r : analytic_on_complex_ball.differential_height_family_condition D (A.map (Int.cast : ℤ → ℝ)) := ⟨⟨((Int.cast_det A).symm.trans_ne (Int.cast_ne_zero.2 d0)).isUnit, e ▸ hom_intertwines_ad h⟩,
    e ▸ (h.2 : ∀ y ∈ D.X, exists_positive_trace_ratio (c A) *ᵥ y ∈ D.X)⟩
  have k := congrArg det (SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration r.1.2 (mul_nonsing_inv _ r.1.1))
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (killing_det_ne_zero D.mem)] at k
  have u : IsUnit A.det := IsUnit.of_mul_eq_one A.det (Int.cast_injective (α := ℝ) (by
    rw [Int.cast_mul, Int.cast_det, Int.cast_one]; exact k))
  have inj : Function.Injective ((Int.castRingHom ℝ).mapMatrix : transform_compatible D.n ℤ →+* transform_compatible D.n ℝ) := Matrix.map_injective Int.cast_injective
  refine ⟨⟨A, A⁻¹, mul_nonsing_inv _ u, nonsing_inv_mul _ u⟩, Subgroup.subset_closure ⟨⟨fun x => inj ?_, Set.Subset.antisymm
    (Set.image_subset_iff.2 r.2) fun x hx => ⟨_, (analytic_on_complex_ball.P.finite_family_inv r).2 x hx, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x)
      (mul_nonsing_inv _ r.1.1)).trans (one_mulVec x))⟩⟩, g⟩, fun y => (congrArg (· *ᵥ y) e).symm⟩
  rw [map_mul, map_mul, ← analytic_on_complex_ball.Y.ad_int_cast_2, ← analytic_on_complex_ball.Y.ad_int_cast_2]
  exact (r.1.2 _).trans (congrArg (fun v => ad D.L ℝ v * _) (funext fun i => (RingHom.map_mulVec (Int.castRingHom ℝ) _ x i).symm))

variable (D D') in
structure IsRationalIsomorphismWithDenominators (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (α' : Matrix (Fin D.n) (Fin D'.n) ℚ) (q : ℕ) : Prop where
  hom : D.Hom D' α ∧ D'.Hom D α'
  inv : α * α' = 1 ∧ α' * α = 1
  den : ∃ (a a' : ℕ), ∃ A A', c A = (a : ℚ) • α ∧ c A' = (a' : ℚ) • α' ∧ q = a * a'
variable {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {α' : Matrix (Fin D.n) (Fin D'.n) ℚ} {q : ℕ}
theorem IsRationalIsomorphismWithDenominators.symm (h : IsRationalIsomorphismWithDenominators D D' α α' q) : IsRationalIsomorphismWithDenominators D' D α' α q :=
  ⟨h.hom.symm, h.inv.symm, let ⟨a, a', A, A', e, e', f⟩ := h.den; ⟨a', a, A', A, e', e, f.trans (mul_comm _ _)⟩⟩
theorem exists_inverse_with_denominator (h : D.OrderedFamilyIso D' α) {N : ℕ} (d : ∀ i k, (α i k).den ∣ N) : ∃ α', IsRationalIsomorphismWithDenominators D D' α α' (N ^ 2 * (scaled_mul_mem_filtration D.L ℤ).det.natAbs) := by
  have sj := (bijective_mul_vec_and_image_cover h).2
  obtain ⟨n, L, y₀, p⟩ := D
  obtain ⟨n', L', h_loc_24971, p'⟩ := D'
  obtain ⟨rk, rfl : n = n', h⟩ := h
  change transform_compatible n ℚ at α
  have u : IsUnit α.det := (isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2
    ((Fintype.card_fin _).trans (rk.symm.trans (rank_eq_finrank_span_cols _)))))
  have i := mul_nonsing_inv α u
  have i' := nonsing_inv_mul α u
  have a : ∀ x, ad L' ℚ (α *ᵥ x) = α * ad L ℚ x * α⁻¹ := fun x => by
    rw [show α * ad L ℚ x = ad L' ℚ (α *ᵥ x) * α from h.1 x, mul_assoc, i, mul_one]
  have k : αᵀ * (scaled_mul_mem_filtration L' ℚ * α) = scaled_mul_mem_filtration L ℚ := exists_endomorphism_of_transcendence_basis fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, a, a, mul_assoc α, mul_assoc α,
      trace_mul_comm]
    simp only [mul_assoc, i', mul_one]
    rw [← mul_assoc α⁻¹, i', one_mul]
  choose A hA using fun i k => show ∃ z : ℤ, (z : ℚ) = N * α i k from let ⟨t, e⟩ := d i k
    ⟨(α i k).num * t, by rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]⟩
  have eA : c (of A) = (N : ℚ) • α := Matrix.ext hA
  obtain ⟨s, hs⟩ : (scaled_mul_mem_filtration L ℤ).det ∣ (scaled_mul_mem_filtration L ℤ).det.natAbs := Int.dvd_natAbs.2 dvd_rfl
  refine ⟨α⁻¹, ⟨h, fun x => ?_, fun x hx => ?_⟩, ⟨i, i'⟩, N, N * (scaled_mul_mem_filtration L ℤ).det.natAbs, _, s • ((scaled_mul_mem_filtration L ℤ).adjugate * ((of A)ᵀ * scaled_mul_mem_filtration L' ℤ)),
    eA, ?_, by rw [sq, mul_assoc]⟩
  · have := a (α⁻¹ *ᵥ x)
    rw [mulVec_mulVec, i, one_mulVec] at this
    show α⁻¹ * ad L' ℚ x = ad L ℚ (α⁻¹ *ᵥ x) * α⁻¹
    rw [this, ← mul_assoc, ← mul_assoc, i', one_mul]
  · obtain ⟨y, hy, rfl⟩ := sj hx
    exact Set.mem_of_eq_of_mem ((rational_action_mul α⁻¹ α y).symm.trans (by rw [i', growth_one_apply])) hy
  have shifted_commutator_sandwich_eq_zero : αᵀ * c (scaled_mul_mem_filtration L' ℤ) = c (scaled_mul_mem_filtration L ℤ) * α⁻¹ := by
    rw [show c (scaled_mul_mem_filtration L ℤ) = αᵀ * (c (scaled_mul_mem_filtration L' ℤ) * α) from k.symm, mul_assoc, mul_assoc, i, mul_one]
  show c (s • ((scaled_mul_mem_filtration L ℤ).adjugate * ((of A)ᵀ * scaled_mul_mem_filtration L' ℤ))) = ((N * (scaled_mul_mem_filtration L ℤ).det.natAbs : ℕ) : ℚ) • α⁻¹
  rw [map_int_smul, coeff_expansion_mul_mem, coeff_expansion_mul_mem, show c (of A)ᵀ = (N : ℚ) • αᵀ from congrArg transpose eA, smul_mul_assoc, shifted_commutator_sandwich_eq_zero, mul_smul_comm, ← mul_assoc, ← coeff_expansion_mul_mem,
    adjugate_mul, map_int_smul, completion_one_apply, smul_mul_assoc, one_mul, Nat.cast_mul, ← Int.cast_natCast (scaled_mul_mem_filtration L ℤ).det.natAbs, hs, Int.cast_mul]
  module

theorem move (fn : galois_level_hom_compatibility) (b : IsRationalIsomorphismWithDenominators D D' α α' q) {C : D.LevelIndexedCoordinateFamily} (C' : D'.LevelIndexedCoordinateFamily) {M L : ℕ} (p : 0 < M) (d : 3 ∣ M) (h_loc_19327 : 0 < L) (exists_monic_division_degree_bound : q * M ∣ L)
    {σ : ℂ ≃+* ℂ} (z : σ (C'.ζ M) = C'.ζ M) {y y' u} (m : C.GaloisLevelCompatibility σ y y' u) (g : ConjugatePeriodLattice L (u L) 1) :
    SiegelGeometry.F.FilteredMatrixExpansion D'.X (C'.θ M) σ (aeval_eq_zero_iff_of_prime_relation α y) (aeval_eq_zero_iff_of_prime_relation α y') := by
  have w := C.wf _ _ _ _ m
  obtain ⟨x, v, m', g'⟩ := (C'.ex M σ p d z).1 _ (b.hom.1.2 y w.1)
  obtain ⟨β, J, ⟨t, A, B, t0, hA, hB, l⟩, rfl⟩ := fn D D' C C' σ α y y' x u v b.hom.1 m m'
  obtain ⟨u', -, e⟩ := C.inv _ _ _ _ m
  have is_compatible_lie_extension := Nat.mul_pos t0 h_loc_19327
  have c1 : ConjugatePeriodLattice L (u' (t * L)) 1 := by
    have := conjugate_period_lattice_mul (conjugate_period_lattice_refl (A := u' (t * L))) (conjugate_period_lattice_trans (is_symm_congr (w.2.2.2.1 _ _ is_compatible_lie_extension (dvd_mul_left L t))) g)
    rw [mul_one] at this
    exact conjugate_period_lattice_trans (is_symm_congr this) (conjugate_period_lattice_of_dvd_1 (dvd_mul_left _ _) (e _ is_compatible_lie_extension))
  obtain ⟨T, e1⟩ := exists_matrix_difference_multiple c1
  have e2 := conjugate_period_lattice_trans (is_symm_congr ((C'.wf _ _ _ _ m').2.2.2.1 M _ is_compatible_lie_extension (((dvd_mul_left M q).trans exists_monic_division_degree_bound).mul_left t))) g'
  obtain ⟨R', spe_100⟩ := exists_matrix_difference_multiple (reverse_mul_congruent_one (e _ is_compatible_lie_extension))
  obtain ⟨R, finite_prime_condition_of_max_valuation_diff⟩ := exists_matrix_difference_multiple (l _ is_compatible_lie_extension)
  generalize v (t * L) = V at e2 finite_prime_condition_of_max_valuation_diff
  have integral_polynomial_hypothesis_of_aux_conditions : V * A * u' (t * L) - ((t * L : ℕ) : ℤ) • (R * u' (t * L) + B * R') = B := by
    rw [finite_prime_condition_of_max_valuation_diff, Matrix.add_mul, Matrix.mul_assoc B, spe_100, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add]
    abel
  generalize R * u' (t * L) + B * R' = Y at integral_polynomial_hypothesis_of_aux_conditions
  have eval_zero_combination_eq_sq : c V * α * c (u' (t * L)) - (L : ℚ) • c Y = β := smul_right_injective _ (Nat.cast_ne_zero.2 t0.ne' : (t : ℚ) ≠ 0) (by
    have := congrArg c integral_polynomial_hypothesis_of_aux_conditions
    rw [expansion_mem_sub, coeff_expansion_mul_mem, coeff_expansion_mul_mem, map_int_smul, show c A = _ from hA, show c B = _ from hB, Matrix.mul_smul, Matrix.smul_mul, Int.cast_natCast,
      Nat.cast_mul, mul_smul, ← smul_sub] at this
    exact this)
  obtain ⟨a, a', A₀, A₁, pair_eq_code_of_equality, f1, rfl⟩ := b.den
  obtain ⟨k, hk⟩ := exists_monic_division_degree_bound
  have h_loc_14860 : c (V + (M : ℤ) • ((k : ℤ) • (V * (A₀ * (T * A₁))) - (a * k : ℤ) • (Y * A₁))) = β * α' := by
    rw [← eval_zero_combination_eq_sq, e1]
    simp only [add_mem_coefficient_space, expansion_mem_sub, map_int_smul, coeff_expansion_mul_mem, completion_one_apply, pair_eq_code_of_equality, f1, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, b.inv.1, hk]
    push_cast
    module
  obtain ⟨γ, g1, g2⟩ := arithmetic_action_eq_evaluation d (conjugate_period_lattice_trans (fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl) e2) (by
    rw [h_loc_14860]
    exact ⟨fun x => by rw [Matrix.mul_assoc, b.hom.2.1, ← Matrix.mul_assoc, J.1, Matrix.mul_assoc, mulVec_mulVec], fun x hx =>
      Set.mem_of_eq_of_mem (rational_action_mul β α' x) (J.2 _ (b.hom.2.2 x hx))⟩ :
        D'.Hom D' (c (V + (M : ℤ) • ((k : ℤ) • (V * (A₀ * (T * A₁))) - (a * k : ℤ) • (Y * A₁)))))
  have h1 := b.hom.1.2 y' w.2.1
  obtain ⟨h0, h2, s, s0, hs⟩ := (C'.ex M σ p d z).2 _ _ _ m' g'
  obtain ⟨s', s1, hs'⟩ := ((C'.base M p d).1.sep _ h1 _ h2).2 ⟨γ, g1, ((g2 (aeval_eq_zero_iff_of_prime_relation α y')).trans (by
    rw [h_loc_14860, ← rational_action_mul, Matrix.mul_assoc, b.inv.2, Matrix.mul_one]; rfl)).symm⟩
  exact ⟨h0, h1, s'⁻¹ * s, mul_ne_zero (inv_ne_zero s1) s0, by rw [mul_smul]; exact (eq_inv_smul_iff₀ s1).2 (hs'.symm.trans hs)⟩

end finite_scale_index.polynomial_differential_condition_15.ArithmeticProjectorData
