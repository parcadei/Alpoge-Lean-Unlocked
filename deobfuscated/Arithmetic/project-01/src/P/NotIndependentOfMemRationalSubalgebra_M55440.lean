module
public import P.UniformModelCondition_M38986

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial Module

section Functions

variable {ι X : Type} [Fintype ι]

omit [Fintype ι] in
private lemma aeval_function_apply (w : ι → X → ℂ) (G : MvPolynomial ι ℂ) (z : X) :
    aeval w G z = eval (fun c => w c z) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [Pi.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma polynomial_quotient_representatives (w : ι → X → ℂ) {n : ℕ}
    (v : Fin n → MvPolynomial ι ℂ ⧸ RingHom.ker (aeval (R := ℂ) w))
    (wed_100 : AlgebraicIndependent ℂ v) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ k : ℕ, (k + 1) ^ n ≤
      finrank ℂ ((restrictTotalDegree ι ℂ (n * k * e)).map (aeval w).toLinearMap) := by
  classical
  choose P hP using fun i => Ideal.Quotient.mk_surjective (v i)
  refine ⟨Finset.univ.sup (fun i => (P i).totalDegree) + 1, le_add_self, fun k => ?_⟩
  set e := Finset.univ.sup (fun i => (P i).totalDegree) + 1 with he
  set V := (restrictTotalDegree ι ℂ (n * k * e)).map (aeval w).toLinearMap
  let χ := Ideal.kerLiftAlg (aeval w : MvPolynomial ι ℂ →ₐ[ℂ] X → ℂ)
  let Ψ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] X → ℂ := χ.toLinearMap ∘ₗ (aeval v).toLinearMap
  have hΨ : Function.Injective Ψ :=
    (Ideal.kerLiftAlg_injective _).comp (algebraicIndependent_iff_injective_aeval.mp wed_100)
  let q : (Fin n → Fin (k + 1)) → MvPolynomial (Fin n) ℂ := fun α =>
    monomial (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)) 1
  have hq : LinearIndependent ℂ q := by
    refine (basisMonomials (Fin n) ℂ).linearIndependent.comp _ ?_
    intro α β h
    funext i
    exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)
  have h_loc_3757 : ∀ α, Ψ (q α) = aeval w (∏ i, P i ^ (α i : ℕ)) := by
    intro α
    simp [Ψ, q, χ, aeval_monomial, Finsupp.prod_fintype, map_prod, map_pow, ← hP,
      Ideal.kerLiftAlg_mk]
  have exists_weighted_homogeneous_monic_relation : ∀ α : Fin n → Fin (k + 1), ∀ i, (P i ^ (α i : ℕ)).totalDegree ≤ k * e := by
    intro α i
    calc (P i ^ (α i : ℕ)).totalDegree ≤ (α i : ℕ) * (P i).totalDegree := totalDegree_pow _ _
      _ ≤ k * e := Nat.mul_le_mul (Nat.lt_succ_iff.mp (α i).isLt)
          ((Finset.le_sup (f := fun i => (P i).totalDegree) (Finset.mem_univ i)).trans
            (Nat.le_succ _))
  have hmem : ∀ α, Ψ (q α) ∈ V := by
    intro α
    rw [h_loc_3757]
    refine ⟨∏ i, P i ^ (α i : ℕ), (mem_restrictTotalDegree _ _ _).mpr ?_, rfl⟩
    calc (∏ i, P i ^ (α i : ℕ)).totalDegree ≤ ∑ i, (P i ^ (α i : ℕ)).totalDegree :=
          totalDegree_finsetProd _ _
      _ ≤ ∑ _i : Fin n, k * e := Finset.sum_le_sum fun i _ => exists_weighted_homogeneous_monic_relation α i
      _ = n * k * e := by simp [Finset.sum_const, mul_assoc]
  have hli : LinearIndependent ℂ (fun α => (⟨Ψ (q α), hmem α⟩ : V)) :=
    LinearIndependent.of_comp V.subtype (hq.map' Ψ (LinearMap.ker_eq_bot.mpr hΨ))
  simpa [Fintype.card_fun] using hli.fintype_card_le_finrank

private lemma finrank_finite_sup_le_sum {V : Type} [AddCommGroup V] [Module ℂ V] (s : Finset ℕ)
    (S : ℕ → Submodule ℂ V) (hS : ∀ d, FiniteDimensional ℂ (S d)) :
    FiniteDimensional ℂ ↥(s.sup S) ∧ finrank ℂ ↥(s.sup S) ≤ ∑ d ∈ s, finrank ℂ (S d) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact ⟨inferInstance, by simp⟩
  | insert a s ha ih =>
    obtain ⟨hfd, hle⟩ := ih
    have := hfd
    have := hS a
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by omega)⟩

omit [Fintype ι] in
private lemma bounded_evaluation_mem_homogeneous_sup (w : ι → X → ℂ) (D : ℕ) :
    (restrictTotalDegree ι ℂ D).map (aeval w).toLinearMap ≤
      (Finset.range (D + 1)).sup fun d =>
        (homogeneousSubmodule ι ℂ d).map (aeval w).toLinearMap := by
  rintro _ ⟨p, hp, rfl⟩
  rw [SetLike.mem_coe, mem_restrictTotalDegree] at hp
  have hsum : ∑ d ∈ Finset.range (D + 1), homogeneousComponent d p = p := by
    conv_rhs => rw [← sum_homogeneousComponent p]
    symm
    apply Finset.sum_subset
    · intro d hd
      simp only [Finset.mem_range] at hd ⊢
      omega
    · intro d _ hnd
      simp only [Finset.mem_range, not_lt] at hnd
      exact homogeneousComponent_eq_zero _ _ (by omega)
  rw [← hsum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  exact Finset.le_sup (f := fun d => (homogeneousSubmodule ι ℂ d).map (aeval w).toLinearMap) hd
    ⟨_, (mem_homogeneousSubmodule _ _).mpr (homogeneousComponent_isHomogeneous d p), rfl⟩

private lemma finite_dimensional_homogeneous (d : ℕ) :
    FiniteDimensional ℂ (homogeneousSubmodule ι ℂ d) :=
  Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree ι ℂ d) fun _ hp =>
    (mem_restrictTotalDegree _ _ _).mpr ((mem_homogeneousSubmodule _ _).mp hp).totalDegree_le

end Functions

section Theta

variable {g M : ℕ}

private def twisted_theta_family (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) : Der_100 g M → (Fin g → ℂ) → ℂ :=
  fun c z => ε c * the_102 M τ z (σ c)

private lemma theta_ideal_eq_ker (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ) :
    twisted_theta_relation_ideal ℂ (RingHom.id ℂ) τ M σ ε = RingHom.ker (aeval (twisted_theta_family τ σ ε)) :=
  rfl

private lemma eval_signed_rename (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (x : Der_100 g M → ℂ)
    (G : MvPolynomial (Der_100 g M) ℂ) :
    eval x (aeval (fun c => C (ε c) * X (σ c)) G) = eval (fun c => ε c * x (σ c)) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp_all
  | mul_X p i hp => simp_all

private lemma finite_dimensional_theta_image (hF : model_measure_condition) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ) (hM : 0 < M)
    (hτ : Siegel_1 τ) (d : ℕ) :
    FiniteDimensional ℂ
        ((homogeneousSubmodule _ ℂ d).map (aeval (twisted_theta_family τ σ ε)).toLinearMap) ∧
      finrank ℂ ((homogeneousSubmodule _ ℂ d).map (aeval (twisted_theta_family τ σ ε)).toLinearMap) ≤
        (d * M ^ 2) ^ g + 1 := by
  have := finite_dimensional_homogeneous (ι := Der_100 g M) d
  refine ⟨inferInstance, ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hle : (homogeneousSubmodule _ ℂ 0).map (aeval (twisted_theta_family τ σ ε)).toLinearMap ≤
        Submodule.span ℂ {(1 : (Fin g → ℂ) → ℂ)} := by
      rintro _ ⟨G, hG, rfl⟩
      have hne_106 : G.totalDegree = 0 :=
        Nat.le_zero.mp ((mem_homogeneousSubmodule _ _).mp hG).totalDegree_le
      rw [totalDegree_eq_zero_iff_eq_C.mp hne_106]
      refine Submodule.mem_span_singleton.mpr ⟨G.coeff 0, ?_⟩
      simp [Algebra.smul_def]
    calc _ ≤ finrank ℂ (Submodule.span ℂ {(1 : (Fin g → ℂ) → ℂ)}) := Submodule.finrank_mono hle
      _ ≤ 1 := (finrank_span_le_card ({1} : Set ((Fin g → ℂ) → ℂ))).trans (by simp)
      _ ≤ _ := le_add_self
  · set T := Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
      ∃ G : MvPolynomial (Der_100 g M) ℂ, G.IsHomogeneous d ∧
        f = fun z => eval (theta_coordinates M τ z) G}
    have hle : (homogeneousSubmodule _ ℂ d).map (aeval (twisted_theta_family τ σ ε)).toLinearMap ≤ T := by
      rintro _ ⟨G, hG, rfl⟩
      refine Submodule.subset_span ⟨aeval (fun c => C (ε c) * X (σ c)) G, ?_, ?_⟩
      · simpa using ((mem_homogeneousSubmodule _ _).mp hG).aeval
          (fun c => C (ε c) * X (σ c)) (n := 1) fun c => isHomogeneous_C_mul_X _ _
      · funext z
        show aeval (twisted_theta_family τ σ ε) G z = _
        rw [aeval_function_apply, eval_signed_rename]
        rfl
    have hT : T ≤ (homogeneousSubmodule _ ℂ d).map
        (aeval fun c (z : Fin g → ℂ) => the_102 M τ z c).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro f ⟨G, hG, rfl⟩
      exact ⟨G, (mem_homogeneousSubmodule _ _).mpr hG,
        funext fun z => by
          show aeval (fun c (z : Fin g → ℂ) => the_102 M τ z c) G z = _
          rw [aeval_function_apply]
          rfl⟩
    have : FiniteDimensional ℂ T := Submodule.finiteDimensional_of_le hT
    calc _ ≤ finrank ℂ T := Submodule.finrank_mono hle
      _ ≤ (d * M ^ 2) ^ g := hF g M d τ hM hd hτ
      _ ≤ _ := Nat.le_succ _

private lemma degree_bound_strict_growth (g M e : ℕ) (hM : 1 ≤ M) (he : 1 ≤ e) :
    ((g + 2) * (4 * ((g + 2) * e) ^ (g + 1) * (M ^ 2) ^ g) * e + 1) *
        ((((g + 2) * (4 * ((g + 2) * e) ^ (g + 1) * (M ^ 2) ^ g) * e) * M ^ 2) ^ g + 1) <
      (4 * ((g + 2) * e) ^ (g + 1) * (M ^ 2) ^ g + 1) ^ (g + 2) := by
  set k := 4 * ((g + 2) * e) ^ (g + 1) * (M ^ 2) ^ g with hk
  set D := (g + 2) * k * e with hD
  have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM
  have val_151 : 1 ≤ k := by
    have h1 : 1 ≤ ((g + 2) * e) ^ (g + 1) := Nat.one_le_pow _ _ (by nlinarith)
    have h2 : 1 ≤ (M ^ 2) ^ g := Nat.one_le_pow _ _ hM2
    nlinarith
  have hD1 : 1 ≤ D := by
    have : 1 ≤ (g + 2) * k := by nlinarith
    nlinarith
  have hP : 1 ≤ (D * M ^ 2) ^ g := Nat.one_le_pow _ _ (by nlinarith)
  have h_loc_18474 : D = ((g + 2) * e) * k := by rw [hD]; ring
  clear_value D k
  calc (D + 1) * ((D * M ^ 2) ^ g + 1) ≤ (2 * D) * (2 * (D * M ^ 2) ^ g) :=
        Nat.mul_le_mul (by omega) (by omega)
    _ = 4 * ((g + 2) * e) ^ (g + 1) * (M ^ 2) ^ g * k ^ (g + 1) := by
      rw [h_loc_18474]
      generalize (g + 2) * e = a
      generalize M ^ 2 = m
      rw [mul_pow, mul_pow]
      ring
    _ = k ^ (g + 2) := by rw [← hk]; ring
    _ < (k + 1) ^ (g + 2) := Nat.pow_lt_pow_left (Nat.lt_succ_self k) (by omega)

private lemma not_independent_of_mem_rational_subalgebra (hF : model_measure_condition) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ) (hM : 0 < M)
    (hτ : Siegel_1 τ)
    (v : Fin (g + 2) →
      MvPolynomial (Der_100 g M) ℂ ⧸ twisted_theta_relation_ideal ℂ (RingHom.id ℂ) τ M σ ε) :
    ¬ AlgebraicIndependent ℂ v := by
  intro wed_100
  have h := theta_ideal_eq_ker τ σ ε
  have hv' : AlgebraicIndependent ℂ ((Ideal.quotientEquivAlgOfEq ℂ h).toAlgHom ∘ v) :=
    wed_100.map' (f := (Ideal.quotientEquivAlgOfEq ℂ h).toAlgHom)
      (Ideal.quotientEquivAlgOfEq ℂ h).injective
  obtain ⟨e, he, hk⟩ := polynomial_quotient_representatives (twisted_theta_family τ σ ε) _ hv'
  set k := 4 * ((g + 2) * e) ^ (g + 1) * (M ^ 2) ^ g
  set D := (g + 2) * k * e
  have hS := fun d => (finite_dimensional_theta_image hF τ σ ε hM hτ d).1
  obtain ⟨hfd, hsup⟩ := finrank_finite_sup_le_sum (Finset.range (D + 1))
    (fun d => (homogeneousSubmodule _ ℂ d).map (aeval (twisted_theta_family τ σ ε)).toLinearMap) hS
  have := hfd
  have hsum : ∑ d ∈ Finset.range (D + 1),
      finrank ℂ ((homogeneousSubmodule _ ℂ d).map (aeval (twisted_theta_family τ σ ε)).toLinearMap) ≤
        (D + 1) * ((D * M ^ 2) ^ g + 1) := by
    calc _ ≤ ∑ _d ∈ Finset.range (D + 1), ((D * M ^ 2) ^ g + 1) :=
          Finset.sum_le_sum fun d hd => (finite_dimensional_theta_image hF τ σ ε hM hτ d).2.trans
            (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.mul_le_mul_right _
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))) _) _)
      _ = _ := by simp
  have := (hk k).trans ((Submodule.finrank_mono
    (bounded_evaluation_mem_homogeneous_sup (twisted_theta_family τ σ ε) D)).trans (hsup.trans hsum))
  exact absurd this (not_le.mpr (degree_bound_strict_growth g M e hM he))

end Theta

private lemma local_inverse_of_strict_derivative {ι : Type} [Fintype ι] (R : MvPolynomial ι ℂ)
    (x₀ : ι → ℂ) (h : ∀ᶠ x in nhds x₀, eval x R = 0) : R = 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h
  have hinf : ∀ i, (Metric.ball (x₀ i) r).Infinite := fun i =>
    infinite_of_mem_nhds (x₀ i) (Metric.ball_mem_nhds _ hr)
  choose S hS hcard using fun i => (hinf i).exists_subset_card_eq (R.degreeOf i + 1)
  refine eq_zero_of_eval_zero_at_prod_finset R S (fun i => by rw [hcard i]; omega)
    fun x hx => ?_
  apply hball
  rw [ball_pi _ hr]
  exact Set.mem_univ_pi.mpr fun i => hS i (hx i)


private def option_coordinate_equiv_1 (g : ℕ) : (ℂ × (Fin g → ℂ)) ≃L[ℂ] (Option (Fin g) → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun sh o => o.elim sh.1 sh.2
      invFun := fun x => (x none, fun k => x (some k))
      map_add' := fun a b => by funext o; cases o <;> rfl
      map_smul' := fun c a => by funext o; cases o <;> rfl
      left_inv := fun a => rfl
      right_inv := fun x => by funext o; cases o <;> rfl }

private lemma range_of_basis_extension {g : ℕ} (Φ : (Fin g → ℂ) → Option (Fin g) → ℂ)
    (Φ' : (Fin g → ℂ) →L[ℂ] (Option (Fin g) → ℂ)) (hΦ : HasStrictFDerivAt Φ Φ' 0)
    (h0 : Φ 0 = Pi.single none 1) (h1 : ∀ k, Φ' (Pi.single k 1) = Pi.single (some k) 1) :
    Set.range (fun tendsto_padic_of_pow_dvd_sub : ℂ × (Fin g → ℂ) => tendsto_padic_of_pow_dvd_sub.1 • Φ tendsto_padic_of_pow_dvd_sub.2) ∈
      nhds (Pi.single none 1 : Option (Fin g) → ℂ) := by
  have hsnd : HasStrictFDerivAt (fun tendsto_padic_of_pow_dvd_sub : ℂ × (Fin g → ℂ) => Φ tendsto_padic_of_pow_dvd_sub.2)
      (Φ'.comp (ContinuousLinearMap.snd ℂ ℂ (Fin g → ℂ))) ((1 : ℂ), (0 : Fin g → ℂ)) :=
    hΦ.comp ((1 : ℂ), (0 : Fin g → ℂ)) hasStrictFDerivAt_snd
  have hΨ := (hasStrictFDerivAt_fst (p := ((1 : ℂ), (0 : Fin g → ℂ)))).smul hsnd
  have hD : ((1 : ℂ) • Φ'.comp (ContinuousLinearMap.snd ℂ ℂ (Fin g → ℂ)) +
      (ContinuousLinearMap.fst ℂ ℂ (Fin g → ℂ)).smulRight (Φ 0)) =
      (option_coordinate_equiv_1 g : (ℂ × (Fin g → ℂ)) →L[ℂ] (Option (Fin g) → ℂ)) := by
    apply ContinuousLinearMap.coe_injective
    refine LinearMap.prod_ext ?_ ?_
    · refine LinearMap.ext_ring ?_
      funext o
      cases o <;> simp [h0, option_coordinate_equiv_1]
    · refine LinearMap.pi_ext fun k x => ?_
      have hk : (Pi.single k x : Fin g → ℂ) = x • Pi.single k 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      funext o
      cases o with
      | none => simp [option_coordinate_equiv_1, hk, h1]
      | some j =>
        by_cases hj : j = k
        · subst hj; simp [option_coordinate_equiv_1, hk, h1]
        · simp [option_coordinate_equiv_1, hk, h1, hj]
  have is_unit_of_matrix_base_change : Filter.map (fun tendsto_padic_of_pow_dvd_sub : ℂ × (Fin g → ℂ) => tendsto_padic_of_pow_dvd_sub.1 • Φ tendsto_padic_of_pow_dvd_sub.2)
      (nhds ((1 : ℂ), (0 : Fin g → ℂ))) =
      nhds ((fun tendsto_padic_of_pow_dvd_sub : ℂ × (Fin g → ℂ) => tendsto_padic_of_pow_dvd_sub.1 • Φ tendsto_padic_of_pow_dvd_sub.2) ((1 : ℂ), (0 : Fin g → ℂ))) :=
    (hΨ.congr_fderiv hD).map_nhds_eq_of_equiv
  have com_102 : (fun tendsto_padic_of_pow_dvd_sub : ℂ × (Fin g → ℂ) => tendsto_padic_of_pow_dvd_sub.1 • Φ tendsto_padic_of_pow_dvd_sub.2) ((1 : ℂ), (0 : Fin g → ℂ)) =
      Pi.single none 1 := by simp [h0]
  rw [← com_102]
  rw [← is_unit_of_matrix_base_change]
  exact Filter.range_mem_map


private lemma eval_scaled_variables_2 {κ : Type} (x : κ → ℂ) (R : MvPolynomial κ ℂ) (t : ℂ) :
    Polynomial.eval t (aeval (fun s => Polynomial.C (x s) * Polynomial.X) R) = eval (t • x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Polynomial.eval_mul, hp, Polynomial.eval_C, Polynomial.eval_X,
      eval_X, Pi.smul_apply, smul_eq_mul]
    ring

private def theta_coordinate_term {g : ℕ} (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (j₀ : Fin g) (m : ℕ)
    (z : Fin g → ℂ) : ℂ :=
  Complex.exp (-(Real.pi * Complex.I * (((M : ℂ) * m) ^ 2 * τ j₀ j₀)) -
    2 * Real.pi * Complex.I * ((M : ℂ) * m * z j₀))

private lemma theta_translation_multiplier (hQ : differential_continuity_condition_9) {g M : ℕ} (hM : 0 < M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm) (j₀ : Fin g) (m : ℕ) (z : Fin g → ℂ)
    (c : Der_100 g M) :
    the_102 M τ (z + weierstrass_uniformization_point τ (Pi.single j₀ ((M : ℤ) * m)) 0) c =
      theta_coordinate_term M τ j₀ m z * the_102 M τ z c := by
  have h := hQ g M τ z (Pi.single j₀ ((M : ℤ) * m)) 0 c hτ
  have hP : (fun j => (((Pi.single j₀ ((M : ℤ) * m) : Fin g → ℤ) j : ℤ) : ℂ)) =
      Pi.single j₀ ((M : ℂ) * m) := by
    funext j
    by_cases hj : j = j₀
    · subst hj; simp
    · simp [hj]
  rw [h, hP]
  congr 1
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := Complex.exp_int_mul_two_pi_mul_I (-((m : ℤ) * ((c.2 j₀ : ℕ) : ℤ)))
  rw [theta_coordinate_term, ← mul_one (Complex.exp (_ - _)), ← parabolic_lie_automorphism_exp_of_nilpotent_ad, ← Complex.exp_add]
  congr 1
  simp [single_dotProduct, Matrix.mulVec_single]
  field_simp
  ring

private lemma theta_multiplier_norm_formula {g : ℕ} (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (j₀ : Fin g)
    (m : ℕ) (z : Fin g → ℂ) :
    ‖theta_coordinate_term M τ j₀ m z‖ = Real.exp (Real.pi * ((M : ℝ) * m) ^ 2 * (τ j₀ j₀).im +
      2 * Real.pi * ((M : ℝ) * m) * (z j₀).im) := by
  rw [theta_coordinate_term, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im, pow_two]
  ring

private lemma theta_multiplier_range_infinite {g M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (hτ : Siegel_1 τ) (j₀ : Fin g) (z : Fin g → ℂ) :
    (Set.range fun m : ℕ => theta_coordinate_term M τ j₀ m z).Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := (hfin.image (fun w : ℂ => ‖w‖)).bddAbove
  have ha : 0 < (τ j₀ j₀).im := by
    have := hτ.2.diag_pos (i := j₀)
    simpa [Matrix.map_apply] using this
  set a := Real.pi * (τ j₀ j₀).im with h_arg_1638
  have ha0 : 0 < a := mul_pos Real.pi_pos ha
  set b := 2 * Real.pi * (z j₀).im
  obtain ⟨m, hm⟩ := exists_nat_gt ((|b| + |B| + 1) / a)
  have hm1 : (1 : ℝ) ≤ m := by
    have : 0 < (|b| + |B| + 1) / a := by positivity
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at this)
  have hs : (m : ℝ) ≤ (M : ℝ) * m := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith
  set s := (M : ℝ) * m
  have hle : ‖theta_coordinate_term M τ j₀ m z‖ ≤ B := hB ⟨_, ⟨m, rfl⟩, rfl⟩
  rw [theta_multiplier_norm_formula] at hle
  have eval2_smul_of_is_homogeneous : |b| + |B| + 1 < a * s := by
    have := (div_lt_iff₀ ha0).mp hm
    nlinarith
  have hlo_102 : |B| + 1 ≤ Real.pi * s ^ 2 * (τ j₀ j₀).im + 2 * Real.pi * s * (z j₀).im := by
    have hb : -|b| * s ≤ b * s := by
      have := neg_abs_le b
      nlinarith
    have h1 : (|B| + 1) * 1 ≤ (|B| + 1) * s := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have : Real.pi * s ^ 2 * (τ j₀ j₀).im = a * s * s := by rw [h_arg_1638]; ring
    nlinarith
  have := Real.add_one_le_exp (Real.pi * s ^ 2 * (τ j₀ j₀).im + 2 * Real.pi * s * (z j₀).im)
  have := le_abs_self B
  linarith

private lemma sie_100 (hQ : differential_continuity_condition_9) {g M : ℕ} (hg : 1 ≤ g) (hM : 0 < M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel_1 τ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) {κ : Type} [Fintype κ]
    (L : (Der_100 g M → ℂ) →ₗ[ℂ] (κ → ℂ)) (R : MvPolynomial κ ℂ)
    (hR : ∀ z, eval (L (fun c => ε c * the_102 M τ z (σ c))) R = 0) (z : Fin g → ℂ)
    (t : ℂ) : eval (t • L (fun c => ε c * the_102 M τ z (σ c))) R = 0 := by
  set j₀ : Fin g := ⟨0, hg⟩
  set x := L (fun c => ε c * the_102 M τ z (σ c))
  set P := aeval (fun s => Polynomial.C (x s) * Polynomial.X) R
  have scaled_root_bound : ∀ m : ℕ, P.IsRoot (theta_coordinate_term M τ j₀ m z) := by
    intro m
    rw [Polynomial.IsRoot, eval_scaled_variables_2]
    have wed_100 : (fun c => ε c * the_102 M τ
        (z + weierstrass_uniformization_point τ (Pi.single j₀ ((M : ℤ) * m)) 0) (σ c)) =
        theta_coordinate_term M τ j₀ m z • fun c => ε c * the_102 M τ z (σ c) := by
      funext c
      rw [theta_translation_multiplier hQ hM τ hτ.1]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have := hR (z + weierstrass_uniformization_point τ (Pi.single j₀ ((M : ℤ) * m)) 0)
    rwa [wed_100, map_smul] at this
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    exact (theta_multiplier_range_infinite hM τ hτ j₀ z).mono (by rintro _ ⟨m, rfl⟩; exact scaled_root_bound m)
  rw [← eval_scaled_variables_2]
  change Polynomial.eval t P = 0
  rw [hP, Polynomial.eval_zero]


section valuation_coefficient_bound

variable {g M : ℕ}

private def function_linear_operator (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ) :
    (Der_100 g M → ℂ) →ₗ[ℂ] (Der_100 g M → ℂ) :=
  LinearMap.pi fun c => ε c • LinearMap.proj (σ c)

private lemma weighted_permutation_injective (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (hε : ∀ c, ε c ≠ 0) : Function.Injective (function_linear_operator σ ε) := by
  intro x y h
  funext c
  have := congrFun h (σ.symm c)
  simp only [function_linear_operator, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    Equiv.apply_symm_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ (hε _) this

private lemma transformed_theta_family_independent (hA : matrix_function_bound_1) (hI : smooth_extension_condition)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (hM : 2 ≤ M) (hM2 : 2 ∣ M) (hτ : Siegel_1 τ) (hε : ∀ c, ε c ≠ 0) :
    LinearIndependent ℂ fun s : Option (Fin g) =>
      s.elim (fun c => ε c * the_102 M τ 0 (σ c)) fun j c =>
        fderiv ℂ (fun w => ε c * the_102 M τ w (σ c)) 0 (Pi.single j 1) := by
  have h := (hI g M τ 0 (by omega) hM2 hτ).map' (function_linear_operator σ ε)
    (LinearMap.ker_eq_bot.mpr (weighted_permutation_injective σ ε hε))
  convert h using 1
  funext s
  cases s with
  | none => rfl
  | some j =>
    funext c
    have hd : DifferentiableAt ℂ (fun w => the_102 M τ w (σ c)) 0 :=
      (hA g M τ hτ (σ c) 0 (Set.mem_univ _)).differentiableAt
    simp [function_linear_operator, fderiv_const_mul hd]

private lemma aeval_linear_form_apply {κ : Type} [Fintype κ] (w : κ → (Fin g → ℂ) → ℂ) (a : κ → ℂ)
    (z : Fin g → ℂ) : aeval w (∑ c, C (a c) * X c) z = ∑ c, a c * w c z := by
  simp [aeval_function_apply]

private lemma exists_siegel_vector (hA : matrix_function_bound_1) (hQ : differential_continuity_condition_9)
    (hI : smooth_extension_condition) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ) (hg : 1 ≤ g)
    (hM : 2 ≤ M) (hM2 : 2 ∣ M) (hτ : Siegel_1 τ) (hε : ∀ c, ε c ≠ 0) :
    ∃ v : Fin (g + 1) →
        MvPolynomial (Der_100 g M) ℂ ⧸ twisted_theta_relation_ideal ℂ (RingHom.id ℂ) τ M σ ε,
      AlgebraicIndependent ℂ v := by
  classical
  set pro_100 : Option (Fin g) → Der_100 g M → ℂ := fun s =>
    s.elim (fun c => ε c * the_102 M τ 0 (σ c)) fun j c =>
      fderiv ℂ (fun w => ε c * the_102 M τ w (σ c)) 0 (Pi.single j 1) with extended_function_family
  have hli := transformed_theta_family_independent hA hI τ σ ε hM hM2 hτ hε
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℂ pro_100)
    (LinearMap.ker_eq_bot.mpr hli.fintypeLinearCombination_injective)
  have h_loc_19768 : ∀ s, L (pro_100 s) = Pi.single s 1 := by
    intro s
    have := congrArg (fun f => f (Pi.single s (1 : ℂ))) hL
    simpa using this
  set v : (Fin g → ℂ) → Der_100 g M → ℂ := fun z c => ε c * the_102 M τ z (σ c)
    with wed_100
  have hvc : ∀ c, AnalyticAt ℂ (fun z => ε c * the_102 M τ z (σ c)) 0 := fun c =>
    analyticAt_const.mul (hA g M τ hτ (σ c) 0 (Set.mem_univ _))
  have h_loc_15804 : HasStrictFDerivAt v
      (ContinuousLinearMap.pi fun c => fderiv ℂ (fun z => ε c * the_102 M τ z (σ c)) 0) 0 :=
    hasStrictFDerivAt_pi.mpr fun c => (hvc c).hasStrictFDerivAt
  set CompatibleTorsionAction : (Der_100 g M → ℂ) →L[ℂ] (Option (Fin g) → ℂ) := LinearMap.toContinuousLinearMap L
  have hΦ := CompatibleTorsionAction.hasStrictFDerivAt.comp (0 : Fin g → ℂ) h_loc_15804
  have hnhds := range_of_basis_extension (fun z => L (v z)) _ hΦ (h_loc_19768 none) fun k => by
    have := h_loc_19768 (some k)
    simp only [extended_function_family, Option.elim] at this
    simpa [CompatibleTorsionAction] using this
  set P : Option (Fin g) → MvPolynomial (Der_100 g M) ℂ := fun s =>
    ∑ c, C (L (fun j => if c = j then 1 else 0) s) * X c
  set y : Option (Fin g) →
      MvPolynomial (Der_100 g M) ℂ ⧸ twisted_theta_relation_ideal ℂ (RingHom.id ℂ) τ M σ ε :=
    fun s => Ideal.Quotient.mk _ (P s)
  have h := theta_ideal_eq_ker τ σ ε
  set χ := (Ideal.kerLiftAlg (aeval (R := ℂ) (twisted_theta_family τ σ ε))).comp
    (Ideal.quotientEquivAlgOfEq ℂ h).toAlgHom
  have h_loc_5658 : ∀ s, χ (y s) = fun z => L (v z) s := by
    intro s
    funext z
    simp only [χ, y, AlgHom.comp_apply]
    rw [LinearMap.pi_apply_eq_sum_univ L (v z)]
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [AlgEquiv.coe_toAlgHom, Ideal.quotientEquivAlgOfEq_mk, Ideal.kerLiftAlg_mk]
    rw [aeval_linear_form_apply]
    exact Finset.sum_congr rfl fun _ _ => by simp only [twisted_theta_family]; ring
  have hy : AlgebraicIndependent ℂ y := by
    refine algebraicIndependent_iff.mpr fun R hR => ?_
    have hR' : ∀ z, eval (L (v z)) R = 0 := by
      intro z
      have := congrArg (fun f => f z) (congrArg χ hR)
      simp only [map_zero, Pi.zero_apply] at this
      rw [← this, ← AlgHom.comp_apply, comp_aeval, aeval_function_apply]
      congr 2
      funext s
      simp [h_loc_5658]
    have szp_100 : ∀ t z, eval (t • L (v z)) R = 0 := fun t z =>
      sie_100 hQ hg (by omega) τ hτ σ ε L R hR' z t
    refine local_inverse_of_strict_derivative R _ (Filter.mem_of_superset hnhds ?_)
    rintro _ ⟨⟨t, z⟩, rfl⟩
    exact szp_100 t z
  exact ⟨y ∘ finSuccEquiv g, (algebraicIndependent_equiv (finSuccEquiv g)).mpr hy⟩

end valuation_coefficient_bound

theorem number_field_measure_bound_1 : arithmetic_height_of_smooth_extension := by
  intro hA hQ hI hF g M τ σ ε hg hM hM2 hτ hε
  exact ⟨exists_siegel_vector hA hQ hI τ σ ε hg hM hM2 hτ hε,
    fun v => not_independent_of_mem_rational_subalgebra hF τ σ ε (by omega) hτ v⟩



end w_arith.AbelianHeights_1
