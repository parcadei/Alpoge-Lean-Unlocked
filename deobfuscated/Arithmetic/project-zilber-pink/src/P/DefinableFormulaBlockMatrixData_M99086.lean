import P.ExistsChartForParameterFiber_M85863

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.PolynomialSpan_3
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration finite_scale_index.RankedValueSpace.K finite_scale_index.L finite_scale_index.PadicLieComparison.Q Filter Topology
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open Lie (ProductFieldAutomorphism)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : HomogeneousMonomialCircuit} {E : DifferentialGeneratingSystem s D} {q c : transform_compatible s.s.N ℂ} {x y : complex_coordinate_condition D.n ℝ} {Z a z : complex_coordinate_condition s.s.N ℂ} {Λ : growth_subalgebra.IntegralLieBracketBasis s.l}
  {U : RootCorootAxioms D.n} {t : complex_coordinate_condition D.n ℤ} {N M : ℕ} {θ : transform_compatible D.n ℚ} {K : IntermediateField ℚ ℂ} {g : integral_matrix_polynomial_bound.IntegerRingDomain C s.s K N} {ξ : g.R →+* ℂ}

theorem isolate_weight_component {n : ℕ} {A B : transform_compatible n ℚ} (h : B ∈ Algebra.adjoin ℚ {A}) {l r : ℚ} (k : ∀ a, A *ᵥ a = l • a → B *ᵥ a = r • a)
    (o : Fin n → ∃ a ≠ 0, A *ᵥ a = l • a) {F : Type} [Field F] [CharZero F] {m : ℕ} {E : Matrix (Fin m) (Fin n) F} {A' : transform_compatible m F}
    (c : ∀ a, E *ᵥ A.map Rat.cast *ᵥ a = A' *ᵥ E *ᵥ a) {a} (e : A' *ᵥ E *ᵥ a = (l : F) • E *ᵥ a) : E *ᵥ B.map Rat.cast *ᵥ a = (r : F) • E *ᵥ a := by
  obtain ⟨r', h⟩ : ∃ r : ℚ, ∀ (F : Type) [Field F] [CharZero F] (m : ℕ) (E : Matrix (Fin m) (Fin n) F) (A' : transform_compatible m F),
      (∀ a, E *ᵥ A.map Rat.cast *ᵥ a = A' *ᵥ E *ᵥ a) → ∀ a, A' *ᵥ E *ᵥ a = (l : F) • E *ᵥ a → E *ᵥ B.map Rat.cast *ᵥ a = (r : F) • E *ᵥ a := by
    clear k
    induction h using Algebra.adjoin_induction with
    | mem x e => exact ⟨l, fun F _ _ m E A' c a h => by rw [show x = A from e, c, h]⟩
    | algebraMap r => exact ⟨r, fun F _ _ m E A' c a h => by
        rw [← mulVec_smul, algebraMap_eq_diagonal, diagonal_map Rat.cast_zero]
        exact congrArg _ (funext fun i => mulVec_diagonal _ _ i)⟩
    | add x y _ _ u v => exact u.elim fun r u => v.elim fun r' v => ⟨r + r', fun F _ _ m E A' c a h => by
        rw [Matrix.map_add _ Rat.cast_add, add_mulVec, mulVec_add, u F m E A' c a h, v F m E A' c a h, Rat.cast_add, add_smul]⟩
    | mul x y _ _ u v => exact u.elim fun r u => v.elim fun r' v => ⟨r * r', fun F _ _ m E A' c a h => by
        have v := v F m E A' c a h
        rw [show (x * y).map Rat.cast = x.map Rat.cast * y.map Rat.cast from Matrix.map_mul (f := Rat.castHom F), ← mulVec_mulVec,
          u F m E A' c _ (by rw [v, mulVec_smul, h, smul_comm]), v, smul_smul, Rat.cast_mul]⟩
  obtain i | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fin n)
  · rw [← mulVec_smul]; exact congrArg _ (Subsingleton.elim _ _)
  obtain ⟨b, exi_122, u⟩ := o i
  have := h ℚ n 1 A (fun a => by rw [one_mulVec, one_mulVec]; rfl) b (by rwa [one_mulVec])
  rw [one_mulVec, one_mulVec] at this
  exact smul_left_injective ℚ exi_122 (this.symm.trans (k b u)) ▸ h F m E A' c a e
theorem valuation_bound_of_canonical_data (F : Type) [Field F] [CharZero F] (t : complex_coordinate_condition D.n ℤ) : (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)).map Rat.cast = ad D.L F fun i => t i := by
  ext; simp [ad, Matrix.sum_apply, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
theorem exists_bounded_annihilating_polynomials (G : GeneralPosition_1 D U t y) : ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = 0 := by
  rw [ad_mul_vec_eq_neg_swap, neg_eq_zero, show cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = fun i => (t i : ℝ) from funext fun i => Rat.cast_intCast _, ← valuation_bound_of_canonical_data]
  refine (Submodule.span_le (p := LinearMap.ker (mulVecLin _))).2 ?_ G.1.2.2
  rintro _ ⟨b, m, rfl⟩
  exact funext fun i => ((Rat.castHom ℝ).map_mulVec _ b i).symm.trans (by rw [G.2.2.1 b m]; simp)
theorem analytic_growth_of_local_bounds (p : ZeroFreePolydisc s E 0 y) (h : q * E = c * E) : q = c := by
  obtain ⟨S, u⟩ := (zero_free_polydisc_zero_iff.1 p).2.1
  exact Matrix.ext_of_mulVec_single fun i => by rw [← u.eval_sum_smul_basis (Pi.single i 1), mulVec_mulVec, h, ← mulVec_mulVec]
theorem exists_rational_intertwiner_of_weight_vanishing (T : EvenAutomorphicFunctionConditions D t θ M) (p : ZeroFreePolydisc s E 0 y) (h : ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = 0) : trdeg_of_independent_coordinate_polynomials θ y = y ∧ ∃ c, ProductFieldAutomorphism s.H.L c ∧ RingBifiltration s.H s.μ c ∧
    E * intermediate_field_of_polynomial_hypotheses θ = c * E ∧ ∀ z, ad s.H.L ℂ (E *ᵥ fun i => t i) *ᵥ z = 0 ↔ (c - 1) *ᵥ z = 0 := by
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := T.2.2 1 one_pos
  rw [pow_one] at shifted_commutator_sandwich_eq_zero mul_106
  have o : Fin D.n → ∃ a ≠ 0, ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ a = 0 := fun i => (eq_or_ne (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) 0).elim
    (fun e => ⟨Pi.single i 1, by simp, by rw [e, ad_zero_2, zero_mulVec]⟩) fun e => ⟨_, e, ad_mul_vec_self_1 _⟩
  have e1 := @isolate_weight_component _ _ _ T.2.1 0 1 (fun a => by simpa using (mul_106 a).2) (by simpa using o)
  have e2 := @isolate_weight_component _ _ _ shifted_commutator_sandwich_eq_zero 1 0 (fun a => by simpa using (mul_106 a).1) (by simpa [mul_106] using o)
  have f : trdeg_of_independent_coordinate_polynomials θ y = y := by
    simpa [trdeg_of_independent_coordinate_polynomials] using e1 (E := 1) (a := y) (fun a => (one_mulVec _).trans (congrArg _ (one_mulVec a).symm)) (by
      rw [ad_mul_vec_eq_neg_swap, neg_eq_zero, show cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = fun i => (t i : ℝ) from funext fun i => Rat.cast_intCast _, ← valuation_bound_of_canonical_data] at h
      simpa using h)
  have f' : trdeg_of_independent_coordinate_polynomials θ⁻¹ y = y := by rw [← f, ← action_iff_mul_action, inv_mul_of_weighted_pullback T.1, trace_one_ne_zero_of_finite_extension, f]
  obtain ⟨c, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := exists_filtered_automorphism p (f' ▸ zero_free_polydisc_of_transform (E' := E * intermediate_field_of_polynomial_hypotheses θ) p (exists_left_inverse_pullback T.1) (by
    rw [Matrix.mul_assoc, ← finite_scale_index.RankedValueSpace.K.matrix_lift_mul_2, mul_inv_eq_one_of_weighted_pullback T.1, finite_scale_index.RankedValueSpace.K.transform_single_one, Matrix.mul_one]))
  obtain ⟨S, u⟩ := (zero_free_polydisc_zero_iff.1 p).2.1
  refine ⟨f, c, c1, c2, curve_point_vanishing_of_fiber_hypotheses, fun z => ?_⟩
  rw [← u.eval_sum_smul_basis z, sub_mulVec, sub_eq_zero, one_mulVec]
  have integer_ring_criterion_of_saturation : ∀ a, E *ᵥ intermediate_field_of_polynomial_hypotheses θ *ᵥ a = c *ᵥ E *ᵥ a := fun a =>
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a) curve_point_vanishing_of_fiber_hypotheses).trans (mulVec_mulVec _ _ _).symm)
  exact ⟨fun b => (integer_ring_criterion_of_saturation _).symm.trans ((e1 (fun a => valuation_bound_of_canonical_data ℂ t ▸ u.complex_linear_part_basis _ a) (b.trans (by simp))).trans (by simp)), fun b =>
    (u.complex_linear_part_basis _ _).symm.trans (valuation_bound_of_canonical_data ℂ t ▸ (e2 integer_ring_criterion_of_saturation (b.trans (by simp))).trans (by simp))⟩
theorem mem_image_iff_mul_vec_mem (A : root_lattice_data s U t y Λ (q * E)) (u : ProductFieldAutomorphism s.H.L q) : z ∈ E.mulVec '' invariant_eq_prod_one_sub_sq D U t y ↔ q *ᵥ z ∈ growth_coordinate_locus s Λ := by
  rw [← A.2.2]
  exact exists_congr fun b => and_congr_right fun _ => by rw [← mulVec_mulVec, (mulVec_injective_of_isUnit u.1).eq_iff]
theorem exists_matrix_kernel_witness (gt : mem_growth_locus_iff_ad_zero_and_automorphy) (A : root_lattice_data s U t y Λ (q * E)) (u : ProductFieldAutomorphism s.H.L q) : z ∈ E.mulVec '' invariant_eq_prod_one_sub_sq D U t y ↔
    ad s.H.L ℂ (E *ᵥ fun i => t i) *ᵥ z = 0 ∧ automorphy_factor_submodule s Λ (q *ᵥ z) := by
  rw [mem_image_iff_mul_vec_mem A u, gt D s U t y Λ _ A, ← mulVec_mulVec, ← SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion u.2, (mulVec_injective_of_isUnit u.1).eq_iff' (mulVec_zero q)]
theorem zero_free_of_series_evaluation (h : g.power_series_evaluation_condition ξ y E) : ZeroFreePolydisc s E 0 y := ⟨(g.fr _ _ _ h).1, by rw [neg_zero, exists_separating_vanishing_polynomial, Matrix.one_mul]; exact (g.fr _ _ _ h).2.1⟩
theorem def_100 (C : D.LevelIndexedCoordinateFamily) : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 three_pos dvd_rfl).1
theorem theta_coordinates_eq_ratios (h : g.power_series_evaluation_condition ξ y E) : C.θ 3 y g.i ≠ 0 ∧ ∀ j, ξ (g.f j) = C.θ 3 y j / C.θ 3 y g.i :=
  have k := g.fr _ _ _ h
  have n : C.θ 3 y g.i ≠ 0 := fun e => (def_100 C).model.ne y k.1 (funext fun j => by rw [← k.2.2.1 j, e, mul_zero]; rfl)
  ⟨n, fun j => eq_div_of_mul_eq n (k.2.2.1 j)⟩
theorem exists_bounded_projective_scaling (h : ProductFieldAutomorphism s.H.L q) : valuation_transform_condition s.H ⊤ q := ⟨h, fun _ _ _ => trivial⟩

end finite_scale_index.PadicLieComparison.PolynomialSpan_3
