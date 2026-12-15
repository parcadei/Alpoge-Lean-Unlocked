import P.ExistsGluedResidueData_M38800

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.SelfAdjointLieProjection
open Filter PowerSeries Matrix Nat
variable {R S A n : Type} [CommRing R] [CommRing S] [CommRing A] [Fintype n] [DecidableEq n] {m p : ℕ}

structure ThetaTransformationLaw (p : ℕ) (A : Type) [CommRing A] : Prop where
  aeval_mem_span_of_quotient_span : ∀ k : ℕ, k ≠ 0 → IsRegular (k : A)
  p0 : p ≠ 0
  q : ∀ j, ∃ q : A, (j + 1)! • q = (p : A) ^ j
variable (p) in
def GeneratedFunctionAlgebra (k a : ℕ) (f : A⟦X⟧) : Prop := ∀ j ≤ k, (p : A) ^ j ∣ p ^ a * coeff j f
theorem GeneratedFunctionAlgebra.mul {k a b : ℕ} {f g : A⟦X⟧} (h : GeneratedFunctionAlgebra p k a f) (h' : GeneratedFunctionAlgebra p k b g) : GeneratedFunctionAlgebra p k (a + b) (f * g) := fun j l => by
  rw [coeff_mul, Finset.mul_sum]
  refine Finset.dvd_sum fun c e => ?_
  replace e : c.1 + c.2 = j := by simpa using e
  rw [← e, pow_add, pow_add, mul_mul_mul_comm]
  exact mul_dvd_mul (h _ (by omega)) (h' _ (by omega))
theorem GeneratedFunctionAlgebra.local_number_field_estimate {k a b : ℕ} {M N : Matrix n n A⟦X⟧} (h : ∀ i j, GeneratedFunctionAlgebra p k a (M i j)) (h' : ∀ i j, GeneratedFunctionAlgebra p k b (N i j)) (i j : n) :
    GeneratedFunctionAlgebra p k (a + b) ((M * N) i j) := fun c l => by
  rw [mul_apply, map_sum, Finset.mul_sum]; exact Finset.dvd_sum fun r _ => (h i r).mul (h' r j) c l
abbrev CompatibleRingLift (p : ℕ) : Subring A⟦X⟧ := (rescale (p : A)).range
theorem mem_compatible_lift_iff_coeff_dvd {f : A⟦X⟧} : f ∈ CompatibleRingLift p ↔ ∀ j, (p : A) ^ j ∣ coeff j f := ⟨fun ⟨g, e⟩ j => ⟨_, e ▸ coeff_rescale g _ j⟩, fun h => by
  choose g e using h
  exact ⟨mk g, PowerSeries.ext fun j => by rw [coeff_rescale, coeff_mk, e]⟩⟩
theorem GeneratedFunctionAlgebra.reindex_bounded_family {f : A⟦X⟧} (h : f ∈ CompatibleRingLift p) (k : ℕ) : GeneratedFunctionAlgebra p k 0 f := fun j _ => (mem_compatible_lift_iff_coeff_dvd.1 h j).mul_left _
theorem specialize_const_eq_sq (c a : A) : rescale c (C a) = C a := PowerSeries.ext fun j => by cases j <;> simp [coeff_rescale, coeff_C]
theorem constant_mem_compatible_lift (a : A) : C a ∈ CompatibleRingLift p := ⟨_, specialize_const_eq_sq _ a⟩
theorem constant_comp_mem_compatible_ring_lift (x : R →+* A) (f : R) : C.comp x f ∈ CompatibleRingLift p := constant_mem_compatible_lift _
omit [Fintype n] [DecidableEq n] in
theorem GeneratedFunctionAlgebra.map {x : R →+* A⟦X⟧} (h : ∀ f, x f ∈ CompatibleRingLift p) (M : Matrix n n R) (k : ℕ) (i j : n) : GeneratedFunctionAlgebra p k 0 (M.map x i j) := .reindex_bounded_family (h _) k
namespace ThetaTransformationLaw
variable (T : ThetaTransformationLaw p A)
def map_aeval_eq_zero_of_ker_le : InseparableResidueComparison A⟦X⟧ where
  J := (Ideal.span {X} ^ ·)
  haus _ := eq_zero_of_mem_all_ideal_powers
  tendsto_of_completion_fixed _ _ := exists_weighted_bounds_of_projective_orbit
  aeval_mem_span_of_quotient_span k a h := PowerSeries.ext fun j => (T.aeval_mem_span_of_quotient_span _ k.succ_ne_zero).2 (by
    beta_reduce
    rw [← coeff_mul_C, map_natCast, cast_succ, h, map_zero, zero_mul])
  π := C (p : A) * X
  reg a h := PowerSeries.ext fun j => (T.aeval_mem_span_of_quotient_span _ T.p0).1 (by
    simpa only [mul_assoc, coeff_C_mul, coeff_succ_X_mul, map_zero, mul_zero] using congrArg (coeff (j + 1)) h)
  q j := C (T.q j).choose * X ^ j
  hq j := by rw [← smul_mul_assoc, ← map_nsmul, (T.q j).choose_spec, map_pow, mul_pow]
  number_field_evaluation_estimate k := cofinite_eq_atTop ▸ (eventually_ge_atTop k).mono fun j l =>
    Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right l (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) j))
theorem is_algebraic_of_mem_adjoin_1 (T' : ThetaTransformationLaw p S) (f : A →+* S) : T.map_aeval_eq_zero_of_ker_le.SubspaceDivisorData T'.map_aeval_eq_zero_of_ker_le (InseparableResidueComparison.transfer_invariant_valuation_predicate (PowerSeries.map f)) := InseparableResidueComparison.subspace_divisor_of_map_uniformizer _ (fun k z => by
  simp only [map_aeval_eq_zero_of_ker_le, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact fun h => by simpa using map_dvd (PowerSeries.map f) h) (by simp [map_aeval_eq_zero_of_ker_le])
include T in
theorem exists_monic_division_degree_bound {a b c k : ℕ} {z : A} (h : (p : A) ^ k ∣ p ^ a * z) (l : a + c ≤ b + k) : (p : A) ^ c ∣ p ^ b * z := by
  obtain ⟨w, e⟩ := h
  exact ⟨p ^ (b + k - (a + c)) * w, ((T.aeval_mem_span_of_quotient_span _ T.p0).pow a).1 (by
    beta_reduce
    rw [mul_left_comm, e, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← pow_add, add_tsub_cancel_of_le l])⟩
variable {u : Fin m → A⟦X⟧} {a : (Fin m → ℕ) → A⟦X⟧}
theorem coe (j : ℕ) : ∀ᶠ s in atTop, coeff j (T.map_aeval_eq_zero_of_ker_le.S u a) = ∑ I ∈ s, coeff j (T.map_aeval_eq_zero_of_ker_le.co I * (InseparableResidueComparison.local_congruence_of_intertwining u I * a I)) :=
  (T.map_aeval_eq_zero_of_ker_le.InvariantLieSubalgebra u a (j + 1)).mono fun s h => by
    rw [← map_sum, ← sub_eq_zero, ← map_sub]
    exact X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1 (Ideal.span_singleton_pow (X : A⟦X⟧) _ ▸ h)) j j.lt_succ_self
theorem term (I : Fin m → ℕ) (z : A⟦X⟧) :
    T.map_aeval_eq_zero_of_ker_le.co I * (InseparableResidueComparison.local_congruence_of_intertwining u I * (∏ i, (I i)!) • z) = InseparableResidueComparison.local_congruence_of_intertwining (fun i => T.map_aeval_eq_zero_of_ker_le.π * u i) I * z := by
  rw [mul_smul_comm, mul_smul_comm, ← smul_mul_assoc, InseparableResidueComparison.co_mul_vec_eq_map_of_real_mul_vec, ← Finset.prod_pow_eq_pow_sum, ← mul_assoc, InseparableResidueComparison.local_congruence_of_intertwining, InseparableResidueComparison.local_congruence_of_intertwining,
    ← Finset.prod_mul_distrib]
  simp only [mul_pow]
theorem scaled_span_pow_mul_mem {k b g : ℕ} (hu : ∀ i, T.map_aeval_eq_zero_of_ker_le.π * u i ∈ CompatibleRingLift p ∧ (p : A⟦X⟧) ^ g ∣ T.map_aeval_eq_zero_of_ker_le.π * u i) (h : ∀ I, ∑ i, I i ≤ k →
    ∃ Q ∈ CompatibleRingLift p, p ^ (b + (g * ∑ i, I i - k)) • a I = (∏ i, (I i)!) • Q) : GeneratedFunctionAlgebra p k b (T.map_aeval_eq_zero_of_ker_le.S u a) := fun j l => by
  obtain ⟨s, e⟩ := (T.coe (u := u) (a := a) j).exists
  rw [e, Finset.mul_sum]
  refine Finset.dvd_sum fun I _ => ?_
  have d : ∀ r, (∀ i, r ∣ T.map_aeval_eq_zero_of_ker_le.π * u i) → r ^ ∑ i, I i ∣ InseparableResidueComparison.local_congruence_of_intertwining (fun i => T.map_aeval_eq_zero_of_ker_le.π * u i) I := fun r t => by
    rw [← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow_of_dvd (t i) _
  by_cases c : ∑ i, I i ≤ j
  · obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := h I (c.trans l)
    have := congrArg (coeff j) (T.term (u := u) I Q)
    rw [← definable_formula_exists_arrays, mul_smul_comm, mul_smul_comm, map_nsmul, nsmul_eq_mul, cast_pow] at this
    by_cases o : g * ∑ i, I i ≤ j
    · exact T.exists_monic_division_degree_bound (this ▸ mem_compatible_lift_iff_coeff_dvd.1 (mul_mem (prod_mem fun i _ => pow_mem (hu i).1 _) bracket_quadratic_form_le) j) (by omega)
    · obtain ⟨w, t⟩ := (d _ fun i => (hu i).2).mul_right Q
      rw [t, ← pow_mul, ← map_natCast (C (R := A)), ← map_pow, coeff_C_mul] at this
      exact T.exists_monic_division_degree_bound ⟨_, this⟩ (by omega)
  · have := congrArg (coeff j) (T.term (u := u) I (a I))
    rw [X_pow_dvd_iff.1 ((d X fun i => (dvd_mul_left _ _).mul_right _).mul_right _) j (by omega), mul_smul_comm,
      mul_smul_comm, map_nsmul, nsmul_eq_mul] at this
    rw [(T.aeval_mem_span_of_quotient_span _ (Finset.prod_ne_zero_iff.2 fun i _ => factorial_ne_zero _)).1 (this.trans (mul_zero _).symm), mul_zero]
    exact dvd_zero _
variable (c : PeriodGrowthBounds R n m) {t : Fin m → R} (e : SplitInvariantFrame p t) (dt : ∀ i j, c.d i (t j) = if i = j then 1 else 0)
include e dt
theorem projection_mem_compatible_lift (x : R →+* A) (hu : ∀ i, u i ∈ CompatibleRingLift p) (f : R) : c.lie_projection_bound_mono T.map_aeval_eq_zero_of_ker_le (C.comp x) u f ∈ CompatibleRingLift p := mem_compatible_lift_iff_coeff_dvd.2 fun j => by
  choose w hw using hu
  let N : Ideal A⟦X⟧ := .span {(p : A⟦X⟧) ^ j, X ^ (j + 1)}
  let I : Ideal (A⟦X⟧ ⧸ N) := .span {(p : A⟦X⟧ ⧸ N), Ideal.Quotient.mk N X}
  have := adic_complete_of_nilpotent (I := I) ((Ideal.FG.isNilpotent_iff_le_nilradical (Submodule.fg_span (by simp))).2 (Ideal.span_le.2
    (Set.pair_subset (mem_nilradical.2 ⟨j, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (.inl rfl))⟩)
      (mem_nilradical.2 ⟨j + 1, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (.inr rfl))⟩))))
  have differential_lie_comparison_reindex : (p : A⟦X⟧ ⧸ N) ∈ I := Ideal.subset_span (.inl rfl)
  have iterated_function_operator : ∀ z, Ideal.Quotient.mk N (X * z) ∈ I := fun z => map_mul (Ideal.Quotient.mk N) X z ▸
    I.mul_mem_right _ (Ideal.subset_span (.inr rfl))
  obtain ⟨τ, ⟨t1, t2⟩, -⟩ := e _ I this differential_lie_comparison_reindex ((Ideal.Quotient.mk N).comp (C.comp x))
    (fun i => Ideal.Quotient.mk N (C (x (t i)) + X * w i)) fun i => by simpa using iterated_function_operator _
  let ρ := Ideal.quotientMap (I := N) N (rescale (p : A)) (Ideal.span_le.2 (Set.pair_subset
    (Ideal.subset_span (.inl (by simp))) (Ideal.mem_span_pair.2 ⟨0, C (p : A) ^ (j + 1), by simp [mul_pow]⟩)))
  have r : ∀ z, ρ (Ideal.Quotient.mk N z) = Ideal.Quotient.mk N (rescale (p : A) z) := fun _ => rfl
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (τ f)
  obtain ⟨a, b, h⟩ := Ideal.mem_span_pair.1 (Ideal.Quotient.eq.1 ((DFunLike.congr_fun (e.ext differential_lie_comparison_reindex
    (x' := (Ideal.Quotient.mk N).comp (c.lie_projection_bound_mono T.map_aeval_eq_zero_of_ker_le (C.comp x) u)) (x := ρ.comp τ) (fun f => by
      obtain ⟨a, b, h⟩ := Ideal.mem_span_pair.1 (t1 f)
      obtain ⟨y, k⟩ := (c.projection_matrix_congruences T.map_aeval_eq_zero_of_ker_le (C.comp x) u).1 f
      rw [RingHom.comp_apply, RingHom.comp_apply, eq_add_of_sub_eq k, eq_add_of_sub_eq h.symm]
      simp only [RingHom.comp_apply, map_add, map_mul, r, specialize_const_eq_sq, rescale_X, add_sub_add_right_eq_sub, map_natCast, map_aeval_eq_zero_of_ker_le,
        mul_assoc]
      exact sub_mem (I.mul_mem_right _ differential_lie_comparison_reindex) (add_mem (I.mul_mem_left _ differential_lie_comparison_reindex) (I.mul_mem_left _ (I.mul_mem_right _ differential_lie_comparison_reindex))))
    fun i => by simp only [RingHom.comp_apply, t2, r, c.projection_on_dual_coordinates _ _ _ dt, map_add (rescale _), map_mul (rescale _), specialize_const_eq_sq,
      rescale_X, hw]; rfl) f).trans ((congrArg ρ hz.symm).trans (r z))))
  rw [eq_add_of_sub_eq h.symm, map_add, map_add, coeff_rescale, ← map_natCast (C (R := A)), ← map_pow, coeff_mul_C,
    X_pow_dvd_iff.1 (dvd_mul_left (X ^ (j + 1)) b) j j.lt_succ_self, add_zero]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)
theorem frobenius_scaling_of_pow_mem_subring (x : R →+* A) (hu : ∀ i, u i ∈ CompatibleRingLift p) {ψ : R →+* R} (l : ∀ f, (p : R) ∣ ψ f - f ^ p) : ∃ v : Fin m → A⟦X⟧, ∀ k,
    c.lie_projection_bound_mono T.map_aeval_eq_zero_of_ker_le (C.comp x) u (ψ (t k)) = C.comp x (ψ (t k)) + T.map_aeval_eq_zero_of_ker_le.π * v k ∧ T.map_aeval_eq_zero_of_ker_le.π * v k ∈ CompatibleRingLift p ∧ (p : A⟦X⟧) ^ 2 ∣ T.map_aeval_eq_zero_of_ker_le.π * v k := by
  have d := fun f => Dvd.dvd.trans (a := (p : A⟦X⟧)) ⟨X, by simp [map_aeval_eq_zero_of_ker_le]⟩ ((c.projection_matrix_congruences T.map_aeval_eq_zero_of_ker_le (C.comp x) u).1 f)
  choose v wed_100 using fun k => (c.projection_matrix_congruences T.map_aeval_eq_zero_of_ker_le (C.comp x) u).1 (ψ (t k))
  refine ⟨v, fun k => ⟨eq_add_of_sub_eq' (wed_100 k), wed_100 k ▸ sub_mem (T.projection_mem_compatible_lift c e dt x hu _) (constant_mem_compatible_lift _), wed_100 k ▸ ?_⟩⟩
  obtain ⟨g, h⟩ := l (t k)
  rw [eq_add_of_sub_eq h, map_add, map_add, map_mul, map_mul, map_natCast, map_natCast, add_sub_add_comm, ← mul_sub, map_pow,
    map_pow]
  exact dvd_add (sq (p : A⟦X⟧) ▸ mul_dvd_mul_left _ (d g)) (by simpa using dvd_sub_pow_of_dvd_sub (d (t k)) 1)
end ThetaTransformationLaw
variable (p) in
def PeriodGrowthBounds.recursive_degree_bound_1 (c : PeriodGrowthBounds R n m) (k a : ℕ) : Prop := ∀ I, ∑ i, I i = k → ∀ i j, ∃ Q, p ^ a • c.exists_glued_residue_data (exists_eventual_affine_exponent I) i j = (∏ i, (I i)!) • Q
theorem PeriodGrowthBounds.recursive_degree_bound_1.mono {c : PeriodGrowthBounds R n m} {k a b : ℕ} (h : c.recursive_degree_bound_1 p k a) (l : a ≤ b) : c.recursive_degree_bound_1 p k b := fun I e i j => (h I e i j).elim
  fun Q t => ⟨p ^ (b - a) • Q, by rw [smul_comm, ← t, smul_smul, ← pow_add, tsub_add_cancel_of_le l]⟩
theorem ThetaTransformationLaw.uniformizer_divisibility_of_degree_bound (T : ThetaTransformationLaw p A) (c : PeriodGrowthBounds R n m) {u : Fin m → A⟦X⟧} {x : R →+* A⟦X⟧} {k b g : ℕ} (hx : ∀ f, x f ∈ CompatibleRingLift p)
    (hu : ∀ i, T.map_aeval_eq_zero_of_ker_le.π * u i ∈ CompatibleRingLift p ∧ (p : A⟦X⟧) ^ g ∣ T.map_aeval_eq_zero_of_ker_le.π * u i) (h : ∀ l ≤ k, c.recursive_degree_bound_1 p l (b + (g * l - k))) (i j : n) :
    GeneratedFunctionAlgebra p k b (c.Y T.map_aeval_eq_zero_of_ker_le x u i j) := c.matrix_eq_period_product T.map_aeval_eq_zero_of_ker_le x u i j ▸ T.scaled_span_pow_mul_mem hu fun I l => (h _ l I rfl i j).elim fun Q t =>
  ⟨x Q, hx Q, by rw [← map_nsmul, t, map_nsmul]⟩
theorem ThetaTransformationLaw.co (T : ThetaTransformationLaw p R) (I : Fin m → ℕ) : ∃ q : R, (∏ i, (I i)!) • q = (p : R) ^ ∑ i, I i := by
  choose q s using fun j => show ∃ q : R, j ! • q = (p : R) ^ j by
    cases j with
    | zero => simp
    | succ j => exact (T.q j).elim fun q s => ⟨p * q, by rw [← mul_smul_comm, s, _root_.pow_succ']⟩
  exact ⟨_, by rw [← Finset.prod_smul _ _ fun i => q (I i), ← Finset.prod_pow_eq_pow_sum]; simp only [s]⟩
theorem ThetaTransformationLaw.aeval_preserves_congruence (T : ThetaTransformationLaw p R) : ThetaTransformationLaw p (MvPolynomial (Fin m) R) := ⟨fun k z => (Commute.isRegular_iff (.all _)).2 fun a b s =>
    MvPolynomial.ext _ _ fun I => (T.aeval_mem_span_of_quotient_span k z).1 (by
      simpa only [← map_natCast MvPolynomial.C, MvPolynomial.coeff_C_mul] using congrArg (·.coeff I) s),
  T.p0, fun j => (T.q j).elim fun q s => ⟨.C q, by rw [← map_nsmul, s, map_pow, map_natCast]⟩⟩
theorem ThetaTransformationLaw.relative_differential_annulus_bound (T : ThetaTransformationLaw p R) {a : (Fin m → ℕ) → R} {b : ℕ} (I : Fin m → ℕ) (h : (p : MvPolynomial (Fin m) R) ^ ∑ i, I i ∣
    p ^ b • coeff (∑ i, I i) (T.aeval_preserves_congruence.map_aeval_eq_zero_of_ker_le.S (fun i => C (.X i)) fun I => C.comp MvPolynomial.C (a I))) :
    ∃ Q, p ^ b • a I = (∏ i, (I i)!) • Q := by
  choose co hc using T.co (m := m)
  obtain ⟨w, hw⟩ := h
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := ((T.aeval_preserves_congruence.coe (u := fun i => C (.X i)) (a := fun I => C.comp MvPolynomial.C (a I))
    (∑ i, I i)).and (eventually_ge_atTop {I})).exists
  have k : ∀ K, T.aeval_preserves_congruence.map_aeval_eq_zero_of_ker_le.co K * (InseparableResidueComparison.local_congruence_of_intertwining (fun i => C (.X i)) K * C.comp MvPolynomial.C (a K)) =
      C (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm K) (co K * a K)) * X ^ ∑ i, K i := fun K => by
    rw [T.aeval_preserves_congruence.map_aeval_eq_zero_of_ker_le.compressed_linear_combination (Finset.prod_ne_zero_iff.2 fun i _ => factorial_ne_zero _) ((T.aeval_preserves_congruence.map_aeval_eq_zero_of_ker_le.co_mul_vec_eq_map_of_real_mul_vec K).trans
      (show _ = _ • (C (MvPolynomial.C (co K)) * X ^ ∑ i, K i) by
        rw [← smul_mul_assoc, ← map_nsmul, ← map_nsmul, hc]; simp [ThetaTransformationLaw.map_aeval_eq_zero_of_ker_le, mul_pow]))]
    simp [MvPolynomial.monomial_eq, InseparableResidueComparison.local_congruence_of_intertwining, Finsupp.prod_fintype]
    ring
  rw [map_zeta_ratio_inv_action, ← cast_pow, ← nsmul_eq_mul] at hw
  replace hw := congrArg (·.coeff (Finsupp.equivFunOnFinite.symm I)) hw
  beta_reduce at hw
  rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem I
    (determinant_product_equations_of_fintype (Finset.mem_singleton_self I)) fun K _ o => by
      rw [k, coeff_C_mul, coeff_X_pow]; split_ifs <;> simp [o], k, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one,
    MvPolynomial.coeff_monomial, if_pos rfl] at hw
  exact ⟨_, ((T.aeval_mem_span_of_quotient_span _ T.p0).pow (∑ i, I i)).1 (by
    beta_reduce
    rw [mul_smul_comm (∏ i, _), ← cast_pow p (∑ i, I i), ← nsmul_eq_mul _ (w.coeff _), ← hw, cast_pow, ← hc,
      smul_mul_assoc, mul_smul_comm])⟩
theorem inv_product_pos_and_le_inv_mul_pow (T : ThetaTransformationLaw p R) (c : PeriodGrowthBounds R n m) {t : Fin m → R} (e : SplitInvariantFrame p t) (dt : ∀ i j, c.d i (t j) = if i = j then 1 else 0)
    {ψ : R →+* R} (l : ∀ f, (p : R) ∣ ψ f - f ^ p) (h : ∀ i f, c.d i (ψ f) = ∑ k, c.d i (ψ (t k)) * ψ (c.d k f))
    {G G' : Matrix n n R} (fl : ∀ i, G.map (c.d i) + G * c.B i = (∑ k, c.d i (ψ (t k)) • (c.B k).map ψ) * G)
    (g : G' * G = p ^ 2 • 1) (E : ℕ) (inverse_matrix_relations : 0 < E) (k : ℕ) : c.recursive_degree_bound_1 p k (8 * E + k / E) := by
  have step : ∀ k a, (∀ l ≤ k, c.recursive_degree_bound_1 p l (a + (2 * l - k))) → c.recursive_degree_bound_1 p k (a + 2) := by
    rintro _ a s I rfl i j
    refine T.relative_differential_annulus_bound (a := fun I => c.exists_glued_residue_data (exists_eventual_affine_exponent I) i j) I ?_
    rw [← c.matrix_eq_period_product]
    have hu : ∀ i : Fin m, C (MvPolynomial.X (R := R) i) ∈ CompatibleRingLift p := fun _ => constant_mem_compatible_lift _
    generalize T.aeval_preserves_congruence = T', MvPolynomial.C (σ := Fin m) (R := R) = x
    obtain ⟨v, wed_100⟩ := T'.frobenius_scaling_of_pow_mem_subring c e dt x hu l
    have := GeneratedFunctionAlgebra.local_number_field_estimate (GeneratedFunctionAlgebra.map (T'.projection_mem_compatible_lift c e dt x hu) G' _) (GeneratedFunctionAlgebra.local_number_field_estimate (T'.uniformizer_divisibility_of_degree_bound c (x := (C.comp x).comp ψ) (constant_comp_mem_compatible_ring_lift (x.comp ψ))
      (fun k => (wed_100 k).2) s) (GeneratedFunctionAlgebra.map (constant_comp_mem_compatible_ring_lift x) G _)) i j _ le_rfl
    rwa [(c.linear_differential_operator_identity c ψ _ h fl fun k => (wed_100 k).1).2, ← mul_assoc, ← Matrix.map_mul, g, ← RingHom.mapMatrix_apply, map_nsmul, map_one,
      smul_mul_assoc, one_mul, Matrix.smul_apply, map_nsmul, zero_add, add_zero, ← cast_pow p a, ← nsmul_eq_mul, smul_smul,
      ← pow_add] at this
  have b : ∀ k, c.recursive_degree_bound_1 p k k := by
    rintro _ I rfl i j
    exact (T.co I).elim fun q s => ⟨q * _, by rw [← smul_mul_assoc, s, nsmul_eq_mul, cast_pow]⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases o : k ≤ 8 * E
    · exact (b k).mono (le_add_right o)
    refine (step k (8 * E + k / E - 2) fun l s => ?_).mono (by generalize k / E = a; omega)
    rcases s.eq_or_lt with rfl | s
    · exact (b l).mono (by omega)
    refine (ih l s).mono ?_
    have := Nat.div_le_div_right (c := E) s.le
    by_cases r : l + 2 * E ≤ k
    · have := Nat.div_le_div_right (c := E) r
      rw [Nat.add_mul_div_right _ _ inverse_matrix_relations] at this
      omega
    · omega

end finite_scale_index.SelfAdjointLieProjection
