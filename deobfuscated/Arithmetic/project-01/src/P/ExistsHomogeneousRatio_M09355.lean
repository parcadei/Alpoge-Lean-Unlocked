import P.FieldRangeLeOfRatiosGenerate_M73263
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.admissible_local_sections
open MvPolynomial IntermediateField E291425
open ValuedFieldExtensions_6 (exists_intermediate_field_with_indep_generators)
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] {x : Fin (2 + 1) → Ω}

theorem exists_homogeneous_ratio {a : Ω} (ha : a ∈ adjoin κ (exists_intermediate_field_with_indep_generators x)) : ∃ (A B : GeneratedDegreeBound κ 2) (m : ℕ), A.IsHomogeneous m ∧ B.IsHomogeneous m ∧
    aeval x B ≠ 0 ∧ a = aeval x A / aeval x B := by
  have z : ∃ (A B : GeneratedDegreeBound κ 2) (m : ℕ), A.IsHomogeneous m ∧ B.IsHomogeneous m ∧ aeval x B ≠ 0 ∧ 0 = aeval x A / aeval x B :=
    ⟨0, 1, 0, isHomogeneous_zero _ _ _, isHomogeneous_one _ _, by simp, by simp⟩
  induction ha using adjoin_induction with
  | mem a h =>
    obtain ⟨i, j, rfl⟩ := h
    by_cases e : x j = 0
    exacts [by rwa [e, div_zero], ⟨X i, X j, 1, isHomogeneous_X _ _, isHomogeneous_X _ _, by simpa using e, by simp⟩]
  | algebraMap c => exact ⟨C c, 1, 0, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp⟩
  | add a b _ _ h h' =>
    obtain ⟨A, B, m, a1, a2, a3, rfl⟩ := h
    obtain ⟨A', B', m', evr_100, blm_100, def_100, rfl⟩ := h'
    exact ⟨A * B' + B * A', B * B', _, (a1.mul blm_100).add (a2.mul evr_100), a2.mul blm_100, by simp [a3, def_100], by simp [div_add_div _ _ a3 def_100]⟩
  | inv a _ h =>
    obtain ⟨A, B, m, a1, a2, a3, rfl⟩ := h
    by_cases e : aeval x A = 0
    exacts [by rwa [e, zero_div, _root_.inv_zero], ⟨B, A, m, a2, a1, e, inv_div _ _⟩]
  | mul a b _ _ h h' =>
    obtain ⟨A, B, m, a1, a2, a3, rfl⟩ := h
    obtain ⟨A', B', m', evr_100, blm_100, def_100, rfl⟩ := h'
    exact ⟨A * A', B * B', _, a1.mul evr_100, a2.mul blm_100, by simp [a3, def_100], by simp [div_mul_div_comm]⟩
theorem exists_coprime_homogeneous_ratio {a : Ω} (ha : a ∈ adjoin κ (exists_intermediate_field_with_indep_generators x)) (a0 : a ≠ 0) : ∃ A B : GeneratedDegreeBound κ 2, CommonFormallyEtaleHypersurfaceChart A ∧ CommonFormallyEtaleHypersurfaceChart B ∧
    A.totalDegree = B.totalDegree ∧ IsRelPrime A B ∧ aeval x B ≠ 0 ∧ a = aeval x A / aeval x B := by
  obtain ⟨A, B, m, a1, a2, a3, rfl⟩ := exists_homogeneous_ratio ha
  have exists_preimage_of_mem_degree_zero : A ≠ 0 := fun e => a0 (by simp [e])
  have constantZero_1 : B ≠ 0 := fun e => a3 (by simp [e])
  obtain ⟨A, B, c, h, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors A exists_preimage_of_mem_degree_zero B
  have e := (a1.totalDegree exists_preimage_of_mem_degree_zero).trans (a2.totalDegree constantZero_1).symm
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul exists_preimage_of_mem_degree_zero) (right_ne_zero_of_mul exists_preimage_of_mem_degree_zero),
    totalDegree_mul_of_isDomain (left_ne_zero_of_mul constantZero_1) (right_ne_zero_of_mul constantZero_1)] at e
  rw [map_mul] at a3
  exact ⟨A, B, (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous a1 exists_preimage_of_mem_degree_zero).1.integral_condition_of_dvd (dvd_mul_left _ _), (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous a2 constantZero_1).1.integral_condition_of_dvd (dvd_mul_left _ _),
    add_left_cancel e, h, right_ne_zero_of_mul a3, by rw [map_mul, map_mul, mul_div_mul_left _ _ (left_ne_zero_of_mul a3)]⟩
theorem homogeneous_ratio_mem_adjoin {A B : GeneratedDegreeBound κ 2} {m : ℕ} (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m) (h : x 0 ≠ 0) :
    aeval x A / aeval x B ∈ adjoin κ (exists_intermediate_field_with_indep_generators x) := by
  have k : ∀ P : GeneratedDegreeBound κ 2, aeval ((x 0)⁻¹ • x) P ∈ adjoin κ (exists_intermediate_field_with_indep_generators x) := fun P => (Algebra.adjoin_le (S := (adjoin κ (exists_intermediate_field_with_indep_generators x)).toSubalgebra)
    (Set.range_subset_iff.2 fun i => subset_adjoin κ (exists_intermediate_field_with_indep_generators x) ⟨i, 0, (div_eq_inv_mul _ _).symm⟩))
      ((Algebra.adjoin_range_eq_range_aeval κ ((x 0)⁻¹ • x)).ge ⟨P, rfl⟩)
  rw [← mul_div_mul_left _ _ (pow_ne_zero m (inv_ne_zero h)), ← aeval_smul_of_homogeneous_3 hA, ← aeval_smul_of_homogeneous_3 hB]
  exact div_mem (k A) (k B)
variable [IsAlgClosed κ]
theorem normalized_inverse_modular_branch_1 {a : Ω} (h : IsAlgebraic κ a) : ∃ c, algebraMap κ Ω c = a := minpoly.mem_range_of_degree_eq_one κ a
  (IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible h.isIntegral))
theorem exists_affine_nonzero_of_homogeneous {A : GeneratedDegreeBound κ 2} {m : ℕ} (h : A.IsHomogeneous m) (h0 : A ≠ 0) : ∃ p : Fin (2 + 1) → κ, p 0 = 1 ∧ aeval p A ≠ 0 := by
  obtain ⟨p, hp⟩ := not_forall.1 fun e => mul_ne_zero (X_ne_zero 0) h0 (MvPolynomial.funext e)
  rw [map_zero, map_mul, eval_X, mul_eq_zero, not_or] at hp
  exact ⟨(p 0)⁻¹ • p, inv_mul_cancel₀ hp.1, by rw [aeval_smul_of_homogeneous_3 h]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hp.1)) hp.2⟩
theorem exists_transcendental_rational_specialization {P Q : GeneratedDegreeBound κ 2} {m : ℕ} (hP : P.IsHomogeneous m) (hQ : Q.IsHomogeneous m) (entry_condition : Q ≠ 0) (h : ∀ c, P ≠ C c * Q) :
    ∃ θ : GeneratedDegreeBound κ 2 →ₐ[κ] RatFunc κ, θ Q ≠ 0 ∧ Transcendental κ (θ P / θ Q) ∧
      ∀ A B, CommonFormallyEtaleHypersurfaceChart A → CommonFormallyEtaleHypersurfaceChart B → IsRelPrime A B → θ A ≠ 0 ∨ θ B ≠ 0 := by
  obtain ⟨p, p0, hp⟩ := exists_affine_nonzero_of_homogeneous hQ entry_condition
  obtain ⟨p', h_lt_1216, hp'⟩ := exists_affine_nonzero_of_homogeneous ((hP.sub (hQ.C_mul (aeval p P / aeval p Q))).mul ((isHomogeneous_X κ 1).sub
    ((isHomogeneous_X κ 0).C_mul (p 1)))) (mul_ne_zero (sub_ne_zero.2 (h _)) fun e => by
      simpa using congrArg (eval (Pi.single 1 1)) e)
  simp only [map_mul, map_sub, aeval_C, aeval_X, h_lt_1216, mul_one, Algebra.algebraMap_self, RingHom.id_apply, mul_ne_zero_iff] at hp'
  obtain ⟨y, hy⟩ : ∃ y, y = fun i => Polynomial.C (p' i - p i) * Polynomial.X + Polynomial.C (p i) := ⟨_, rfl⟩
  have e0 : ∀ A, Polynomial.aeval (0 : κ) (aeval y A) = aeval p A := fun A => by rw [comp_aeval_apply]; simp [hy]
  have e1 : ∀ A, Polynomial.aeval (1 : κ) (aeval y A) = aeval p' A := fun A => by rw [comp_aeval_apply]; simp [hy]
  let j := IsScalarTower.toAlgHom κ (Polynomial κ) (RatFunc κ)
  have inj : Function.Injective j := IsFractionRing.injective _ _
  have q0 : j (aeval y Q) ≠ 0 := (map_ne_zero_iff _ inj).2 fun e => hp (by rw [← e0, e, map_zero])
  refine ⟨j.comp (aeval y), q0, fun e => ?_, fun A B a b c => by_contra fun e => ?_⟩
  · obtain ⟨c, hc⟩ := normalized_inverse_modular_branch_1 e
    have : algebraMap κ _ c * aeval y Q = aeval y P := inj (by rw [map_mul, j.commutes]; exact (eq_div_iff q0).1 hc)
    have a0 := congrArg (Polynomial.aeval (0 : κ)) this
    have a1 := congrArg (Polynomial.aeval (1 : κ)) this
    rw [map_mul, AlgHom.commutes] at a0 a1
    rw [e0, e0] at a0
    rw [e1, e1] at a1
    exact hp'.1 (by rw [← a0, ← a1, mul_div_cancel_right₀ _ hp, sub_self])
  · obtain ⟨ρ, U, V, family_projection_1, hρ⟩ := elim a b c 0 1 (by decide)
    have a' : aeval y A = 0 := (map_eq_zero_iff _ inj).1 (not_not.1 (not_or.1 e).1)
    have b' : aeval y B = 0 := (map_eq_zero_iff _ inj).1 (not_not.1 (not_or.1 e).2)
    have : Polynomial.aeval (y 1) ρ = aeval y U * aeval y A + aeval y V * aeval y B := hρ _ y (by simp [hy, p0, h_lt_1216])
    obtain ⟨c, hc⟩ := normalized_inverse_modular_branch_1 (κ := κ) (a := j (y 1)) ⟨ρ, family_projection_1, by rw [Polynomial.aeval_algHom_apply, this, a', b']; simp⟩
    have := congrArg (·.coeff 1) (inj ((j.commutes c).trans hc))
    exact hp'.2 (by simpa [hy, Polynomial.coeff_C] using this.symm)
theorem exists_simple_intermediate_generator (hx : AlgebraicIndependent κ x) {u : Ω} (hu : u ∈ adjoin κ (exists_intermediate_field_with_indep_generators x)) (local_condition_of_not_dvd : Transcendental κ u)
    (L : IntermediateField κ Ω) (hL : ∀ a ∈ L, a ∈ adjoin κ (exists_intermediate_field_with_indep_generators x) ∧ IsAlgebraic κ⟮u⟯ a) : ∃ w ∈ L, L ≤ κ⟮w⟯ := by
  obtain ⟨P, Q, m, hP, hQ, entry_condition, rfl⟩ := exists_homogeneous_ratio hu
  obtain ⟨θ, t1, t2, matrix_submodule_bound_combined⟩ := exists_transcendental_rational_specialization hP hQ (fun e => entry_condition (by simp [e])) fun c e => local_condition_of_not_dvd (by
    rw [e, map_mul, mul_div_cancel_right₀ _ entry_condition, aeval_C]; exact isAlgebraic_algebraMap c)
  have := RingHom.ker_isPrime θ
  have n0 : ∀ B : (RingHom.ker θ).primeCompl, aeval x B.1 ≠ 0 := fun B e => B.2 (((map_eq_zero_iff _ hx).1 e).symm ▸ zero_mem _)
  let j : Localization.AtPrime (RingHom.ker θ) →ₐ[κ] Ω :=
    IsLocalization.liftAlgHom (M := (RingHom.ker θ).primeCompl) (f := aeval x) fun B => (n0 B).isUnit
  let e : Localization.AtPrime (RingHom.ker θ) →ₐ[κ] RatFunc κ :=
    IsLocalization.liftAlgHom (M := (RingHom.ker θ).primeCompl) (f := θ) fun B => Ne.isUnit B.2
  have hj : ∀ A B, j (IsLocalization.mk' _ A B) = aeval x A / aeval x B.1 := fun A B =>
    (IsLocalization.lift_mk'_spec _ A _ B).2 (mul_div_cancel₀ _ (n0 B)).symm
  have he : ∀ A B, e (IsLocalization.mk' _ A B) = θ A / θ B.1 := fun A B =>
    (IsLocalization.lift_mk'_spec _ A _ B).2 (mul_div_cancel₀ _ B.2).symm
  have inj : Function.Injective j := (injective_iff_map_eq_zero j).2 fun z hz => by
    obtain ⟨A, B, rfl⟩ := IsLocalization.exists_mk'_eq (RingHom.ker θ).primeCompl z
    rw [(map_eq_zero_iff _ hx).1 ((div_eq_zero_iff.1 ((hj A B).symm.trans hz)).resolve_right (n0 B)), IsLocalization.mk'_zero]
  have exists_uniform_adjoint_residual_bound : ∀ z, e z ≠ 0 → (j z)⁻¹ ∈ j.range := fun z hz => by
    obtain ⟨A, B, rfl⟩ := IsLocalization.exists_mk'_eq (RingHom.ker θ).primeCompl z
    exact ⟨IsLocalization.mk' _ B.1 ⟨A, (div_ne_zero_iff.1 (he A B ▸ hz)).1⟩, (hj _ _).trans (by rw [hj, inv_div])⟩
  let S : Subalgebra κ⟮aeval x P / aeval x Q⟯ Ω := ⟨j.range.toSubsemiring, fun a => by
    obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff κ _).1 a.2
    change a.1 ∈ j.range
    rw [h, ← hj P ⟨Q, t1⟩, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, div_eq_mul_inv]
    refine (eq_or_ne s 0).elim (fun e => by simp [e]) fun s0 => mul_mem ⟨_, rfl⟩ (exists_uniform_adjoint_residual_bound _ fun z => t2 ⟨s, s0, ?_⟩)
    rwa [← Polynomial.aeval_algHom_apply, he] at z⟩
  have le : L.toSubalgebra ≤ j.range := fun a ha => (eq_or_ne a 0).elim (fun e => e.symm ▸ zero_mem _) fun a0 => by
    obtain ⟨A, B, a1, a2, -, a3, -, le_one_sub_inv_mul⟩ := exists_coprime_homogeneous_ratio (hL a ha).1 a0
    rcases matrix_submodule_bound_combined A B a1 a2 a3 with h | h
    · exact inv_inv a ▸ S.inv_mem_of_algebraic (x := ⟨a⁻¹, _, (hj B ⟨A, h⟩).trans (by rw [le_one_sub_inv_mul, inv_div])⟩) (hL a ha).2.inv
    · exact ⟨_, (hj A ⟨B, h⟩).trans le_one_sub_inv_mul.symm⟩
  let g : L →ₐ[κ] RatFunc κ := (e.comp (AlgEquiv.ofInjective j inj).symm.toAlgHom).comp (Subalgebra.inclusion le)
  have root_system_element := RatFunc.Luroth.eq_adjoin_generator (E := g.fieldRange)
  obtain ⟨w, hw⟩ := root_system_element.ge (mem_adjoin_simple_self κ _)
  refine ⟨w, w.2, fun a ha => ?_⟩
  obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff κ _).1 (root_system_element.le ⟨⟨a, ha⟩, rfl⟩)
  change g w = _ at hw
  change g _ = _ at h
  rw [← hw, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, ← map_div₀] at h
  refine (mem_adjoin_simple_iff κ _).2 ⟨r, s, (congrArg L.val (g.injective h)).trans ?_⟩
  rw [map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]; rfl
theorem linear_independent_of_transcendental_ratio {A B : GeneratedDegreeBound κ 2} (h : Transcendental κ (aeval x A / aeval x B)) : LinearIndependent κ ![A, B] := by
  have constantZero_1 : aeval x B ≠ 0 := fun e => h (by rw [e, div_zero]; exact isAlgebraic_zero)
  refine LinearIndependent.pair_symm_iff.1 ((LinearIndependent.pair_iff' fun e => constantZero_1 (by simp [e])).2 fun c e => h ?_)
  rw [← e, map_smul, Algebra.smul_def, mul_div_cancel_right₀ _ constantZero_1]
  exact isAlgebraic_algebraMap c

omit [IsAlgClosed κ] in
theorem homogenized_pair_common_zero {r s : Polynomial κ} (tendsto_inv_pow_at_top_zero : r ≠ 0) (s0 : s ≠ 0) (cp : IsRelPrime r s) {e : ℕ} (he : e = max r.natDegree s.natDegree)
    (y : Fin 2 → κ) (hy : ∀ i, eval y (![r.homogenize e, s.homogenize e] i) = 0) : y = 0 := by
  have h0 : eval y (r.homogenize e) = 0 := hy 0
  have h1 : eval y (s.homogenize e) = 0 := hy 1
  by_cases mixed_anticommutator_eq_scaled_delta : y 1 = 0
  · have k : ∀ p : Polynomial κ, eval y (p.homogenize e) = p.coeff e * y 0 ^ e := fun p => by
      rw [Polynomial.homogenize, map_sum, Finset.sum_eq_single (e, 0) (fun b hb ne => ?_) (by simp)]
      · simp [eval_monomial, Finsupp.prod_fintype]
      · have : b.2 ≠ 0 := fun z => ne (Prod.ext (by simpa [z] using hb) z)
        simp [eval_monomial, Finsupp.prod_fintype, mixed_anticommutator_eq_scaled_delta, this]
    rw [k] at h0 h1
    have : y 0 ^ e = 0 := (max_choice _ _).elim (fun q => (mul_eq_zero.1 h0).resolve_left ((he.trans q).symm ▸
      Polynomial.leadingCoeff_ne_zero.2 tendsto_inv_pow_at_top_zero)) fun q => (mul_eq_zero.1 h1).resolve_left
        ((he.trans q).symm ▸ Polynomial.leadingCoeff_ne_zero.2 s0)
    exact funext (Fin.forall_fin_two.2 ⟨eq_zero_of_pow_eq_zero this, mixed_anticommutator_eq_scaled_delta⟩)
  · rw [Polynomial.eval_homogenize (by omega) y mixed_anticommutator_eq_scaled_delta, mul_eq_zero, or_iff_left (pow_ne_zero _ mixed_anticommutator_eq_scaled_delta)] at h0 h1
    exact absurd (cp (Polynomial.dvd_iff_isRoot.2 h0) (Polynomial.dvd_iff_isRoot.2 h1)) (Polynomial.not_isUnit_X_sub_C _)
theorem coprime_homogeneous_pair_comparison {f : DifferentialLieComparison κ 2} (d2 : 2 ≤ f.d) {l : ℕ} (analytic_at_of_local_condition : 0 < l) (hx : AlgebraicIndependent κ x) {A B : GeneratedDegreeBound κ 2} (a1 : CommonFormallyEtaleHypersurfaceChart A)
    (a2 : CommonFormallyEtaleHypersurfaceChart B) (a3 : A.totalDegree = B.totalDegree) (le_one_sub_inv_mul : IsRelPrime A B) (c2 : IsRelPrime ((f.pow l).pull A) ((f.pow l).pull B))
    {w : Ω} (exists_ring_maps_with_nilpotent_images : Transcendental κ w) (iterate_ack_le_higher_ack : w = aeval x A / aeval x B) {r s : Polynomial κ}
    (h : aeval x ((f.pow l).pull A) / aeval x ((f.pow l).pull B) = Polynomial.aeval w r / Polynomial.aeval w s) : cross_ratio_in_subfield f := by
  have blm_100 : B.IsHomogeneous A.totalDegree := a3 ▸ a2.2
  have iterate_two_pow_le_ack := (map_ne_zero_iff _ hx).2 a2.1
  have hA := (f.pow l).singular_etale_pull_degree a1
  have pb := (map_ne_zero_iff _ hx).2 ((f.pow l).singular_etale_pull_degree a2).1.1
  have n0 := div_ne_zero_iff.1 (h.symm.trans_ne (div_ne_zero ((map_ne_zero_iff _ hx).2 hA.1.1) pb))
  obtain ⟨r, s, c, cp, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors r (fun e => n0.1 (by simp [e])) s
  simp only [map_mul, mul_ne_zero_iff] at h n0
  rw [mul_div_mul_left _ _ n0.1.1] at h
  obtain ⟨e, he⟩ : ∃ e, e = max r.natDegree s.natDegree := ⟨_, rfl⟩
  have ev : ∀ p : Polynomial κ, p.natDegree ≤ e → aeval x (aeval ![A, B] (p.homogenize e)) = aeval x B ^ e * Polynomial.aeval w p :=
    fun p hp => by
      rw [comp_aeval_apply, ← show _ = Polynomial.aeval w p from Polynomial.aeval_homogenize_of_eq_one hp ![w, 1] rfl,
        ← aeval_smul_of_homogeneous_3 (Polynomial.isHomogeneous_homogenize p)]
      exact congrArg (aeval · _) (funext fun i => by fin_cases i <;> simp [iterate_ack_le_higher_ack, mul_div_cancel₀ _ iterate_two_pow_le_ack])
  have nz := homogenized_pair_common_zero (fun z => n0.1.2 (by simp [z])) (fun z => n0.2.2 (by simp [z])) cp he
  have hh : ∀ i, (![r.homogenize e, s.homogenize e] i).IsHomogeneous e :=
    Fin.forall_fin_two.2 ⟨r.isHomogeneous_homogenize, s.isHomogeneous_homogenize⟩
  obtain ⟨M, q, -, hq⟩ := exists_homogeneous_power_certificate _ e hh nz
  have c1 : IsRelPrime (aeval ![A, B] (r.homogenize e)) (aeval ![A, B] (s.homogenize e)) := fun d d1 d2 => by
    have k : ∀ i, d ∣ ![A, B] i ^ (M + e) := fun i => by
      have := congrArg (aeval ![A, B]) (hq i)
      rw [Fin.sum_univ_two, map_add, map_mul, map_mul, map_pow, aeval_X] at this
      exact this ▸ dvd_add (d1.mul_left _) (d2.mul_left _)
    exact le_one_sub_inv_mul.pow (k 0) (k 1)
  have id : (f.pow l).pull A * aeval ![A, B] (s.homogenize e) = aeval ![A, B] (r.homogenize e) * (f.pow l).pull B := hx (by
    rw [map_mul, map_mul, ev _ (by omega), ev _ (by omega)]
    linear_combination aeval x B ^ e * (div_eq_div_iff pb n0.2.2).1 h)
  obtain ⟨v, wed_100⟩ := associated_of_dvd_dvd (c1.dvd_of_dvd_mul_right (id ▸ dvd_mul_right _ _))
    (c2.dvd_of_dvd_mul_right (id ▸ dvd_mul_right _ _))
  obtain ⟨c, c0, hc⟩ := isUnit_iff_eq_C_of_isReduced.1 v.isUnit
  rw [hc, mul_comm] at wed_100
  have hB : C c * aeval ![A, B] (s.homogenize e) = (f.pow l).pull B :=
    mul_left_cancel₀ (right_ne_zero_of_mul (wed_100 ▸ hA.1.1)) (by rw [← id, ← wed_100]; ring)
  have hAB : ∀ i, (![A, B] i).IsHomogeneous A.totalDegree := Fin.forall_fin_two.2 ⟨a1.2, blm_100⟩
  have m0 : 0 < A.totalDegree := Nat.pos_of_ne_zero fun z => exists_ring_maps_with_nilpotent_images (by
    rw [iterate_ack_le_higher_ack, totalDegree_eq_zero_iff_eq_C.1 z, totalDegree_eq_zero_iff_eq_C.1 (a3.symm.trans z), aeval_C, aeval_C, ← map_div₀]
    exact isAlgebraic_algebraMap _)
  have exists_valuation_witnesses : f.d ^ l = e := Nat.eq_of_mul_eq_mul_left m0 (by
    rw [mul_comm, ← f.iterate_degree, ← hA.2]; exact (wed_100 ▸ ((hh 0).aeval _ hAB).C_mul c :).totalDegree hA.1.1)
  have e2 : 2 ≤ e := exists_valuation_witnesses ▸ d2.trans (Nat.le_self_pow analytic_at_of_local_condition.ne' _)
  refine ⟨l, _, ![A, B], ⟨fun i => C c * ![r.homogenize e, s.homogenize e] i, e, by omega, fun i => (hh i).C_mul c,
    fun y hy => nz y fun i => (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (hy i))).resolve_left (by simpa using c0.ne_zero)⟩, analytic_at_of_local_condition, e2, hAB,
    linear_independent_of_transcendental_ratio (iterate_ack_le_higher_ack ▸ exists_ring_maps_with_nilpotent_images), Fin.forall_fin_two.2 ⟨wed_100.symm.trans ?_, hB.symm.trans ?_⟩⟩ <;>
    exact ((map_mul (aeval ![A, B]) _ _).trans (congrArg (· * _) (aeval_C _ c))).symm

theorem number_field_polynomial_of_coordinate_projection : arithmetic_polynomial_condition_4 := fun eventually_distance_bound_of_rationality κ Ω _ _ _ _ _ _ f d2 l (x : Fin (2 + 1) → Ω) φ u analytic_at_of_local_condition st hu => by
  have hx : AlgebraicIndependent κ x := st.lift.ind
  have hφ : ∀ A, φ (aeval x A) = aeval x ((f.pow l).pull A) := fun A => by
    rw [comp_aeval_apply, DifferentialLieComparison.aeval_pull]; exact congrArg (aeval · A) (funext st.lift.app)
  obtain ⟨w, ⟨tez_100, twm_100⟩, hw⟩ := exists_simple_intermediate_generator hx hu st.transcendental_div_of_algebraic_independent (adjoin κ (exists_intermediate_field_with_indep_generators x) ⊓ (algebraicClosure κ⟮u⟯ Ω).restrictScalars κ)
    fun a h => ⟨h.1, mem_algebraicClosure_iff.1 h.2⟩
  have exists_ring_maps_with_nilpotent_images : Transcendental κ w := fun h => st.transcendental_div_of_algebraic_independent (mem_algebraicClosure_iff.1 (adjoin_simple_le_iff.2
    (mem_algebraicClosure_iff.2 h) (hw ⟨hu, (algebraicClosure κ⟮u⟯ Ω).algebraMap_mem ⟨u, mem_adjoin_simple_self κ u⟩⟩)))
  have wei_121 : w ≠ 0 := fun e => exists_ring_maps_with_nilpotent_images (e ▸ isAlgebraic_zero)
  obtain ⟨A, B, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := exists_coprime_homogeneous_ratio tez_100 wei_121
  have blm_100 : B.IsHomogeneous A.totalDegree := a3 ▸ a2.2
  have e1 : φ w = aeval x ((f.pow l).pull A) / aeval x ((f.pow l).pull B) := by rw [iterate_ack_le_higher_ack, map_div₀, hφ, hφ]
  have le : κ⟮u⟯ ≤ ((algebraicClosure κ⟮u⟯ Ω).restrictScalars κ).comap φ :=
    adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 st.keep)
  have m1 : φ w ∈ adjoin κ (exists_intermediate_field_with_indep_generators x) := by
    rw [e1]; exact homogeneous_ratio_mem_adjoin ((f.pow l).is_homogeneous_pull a1.2) ((f.pow l).is_homogeneous_pull blm_100) (hx.ne_zero 0)
  let ρ : κ⟮u⟯ →+* algebraicClosure κ⟮u⟯ Ω := (φ.toRingHom.comp (algebraMap κ⟮u⟯ Ω)).codRestrict _ fun a => le a.2
  have dot_product_singleton_words : IsAlgebraic (algebraicClosure κ⟮u⟯ Ω) (φ.toRingHom w) :=
    (mem_algebraicClosure_iff.1 twm_100).ringHom_of_comp_eq ρ φ.toRingHom ρ.injective (RingHom.ext fun _ => rfl)
  obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff κ _).1 (hw ⟨m1, mem_algebraicClosure_iff.2 (dot_product_singleton_words.restrictScalars κ⟮u⟯)⟩)
  exact coprime_homogeneous_pair_comparison d2 analytic_at_of_local_condition hx a1 a2 a3 le_one_sub_inv_mul ((eventually_distance_bound_of_rationality.1 κ 2 (f.pow l)).2 A B le_one_sub_inv_mul) exists_ring_maps_with_nilpotent_images iterate_ack_le_higher_ack (e1.symm.trans h)

end AlgebraicCoordinates_1.admissible_local_sections
