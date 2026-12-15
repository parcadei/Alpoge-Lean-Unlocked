import P.FieldTuple_M62871
import P.ExistsBoundedCounterexampleCondition_M07462
import P.PowCoeffZero_M79437
import P.EvVariable_M03584
import P.MapCoeffProdLinearFactors_M86079
import P.ExistsWittLiftOfSimpleRoot_M27402
import P.MemBinaryWeightFiltrationOfLe_M67784
import P.RecursiveDegreeBoundMono_M56668
import P.PolynomialParametrizationConditionHold_M91036
import P.AevalEsymmMemWittSubmodule_M10468
import P.CoeffAddIterateVerschiebung_M91338

section

noncomputable section

namespace ExplicitBounds_1.PolynomialAlgebra_2

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 Polynomial

variable {γ ι : Type}

theorem comp_eval_nested {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : γ → S)
    (x : ι → S) : f.comp (eval_sum_vars c x) = eval_sum_vars (f ∘ c) (f ∘ x) :=
  MvPolynomial.ringHom_ext
      (fun _ => by simp [eval_sum_vars]) fun i => by cases i <;> simp [eval_sum_vars]

theorem solution_map {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (h : vanishes_on_ideal I c) : vanishes_on_ideal I
        (f ∘ c) :=
  fun g hg => by
    simpa [MvPolynomial.comp_aeval_apply, Function.comp_def] using congrArg f.toIntAlgHom (h g hg)

theorem evaluation_injective_of_omit_coordinate (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {Ω : Type}
    [Field Ω] [Algebra K Ω] {n : ℕ} (hn : 0 < n) (x : WittCoordinateLift p ι Ω)
    (hx : Function.Injective (ev K (fun _ : ι => n) x)) {κ : Type} (e : κ → ι) (θ : ι)
    (he : ∀ l, e l ≠ θ) (c : γ → K) (W : (MvPolynomial (γ ⊕ κ) ℤ)[X]) (hW : W.Monic) :
    W.eval₂ (eval_sum_vars (algebraMap K Ω ∘ c)
        fun l => (x (e l)).coeff 0) ((x θ).coeff 0) ≠ 0 := by
  classical
  let v : ι → Pol_101 K fun _ : ι => n := fun l => MvPolynomial.X ⟨(l, 0), hn⟩
  let h : MvPolynomial (γ ⊕ κ) ℤ →+* Pol_101 K
      fun _ : ι => n := eval_sum_vars (MvPolynomial.C ∘ c) (v ∘ e)
  let φ : Pol_101 K (fun _ : ι => n) →ₐ[K] (Pol_101 K fun _ : ι => n)[X] :=
    MvPolynomial.aeval fun w => if w = ⟨(θ, 0), hn⟩ then X else C (MvPolynomial.X w)
  have hφ : (φ : Pol_101 K (fun _ : ι => n) →+* (Pol_101 K fun _ : ι => n)[X]).comp h = C.comp h := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp [h, eval_sum_vars]) fun i => ?_
    rcases i with g | l
    · simp [h, eval_sum_vars, φ]
    · have eva_108 : (⟨(e l, 0), hn⟩ : RelationTerm fun _ : ι => n) ≠ ⟨(θ, 0), hn⟩ := fun h' =>
        he l (congrArg (fun w : RelationTerm fun _ : ι => n => w.1.1) h')
      simp only [h, eval_sum_vars, RingHom.coe_comp, Function.comp_apply,
          MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr, v]
      exact (MvPolynomial.aeval_X _ _).trans (ite_eq_right_iff.2 fun h' => (eva_108 h').elim)
  have hQ : (φ : Pol_101 K (fun _ : ι => n) →+* (Pol_101 K fun _ : ι => n)[X]) (W.eval₂ h (v θ)) =
      W.map h := by
    have hX : (φ : Pol_101 K (fun _ : ι => n) →+* (Pol_101 K fun _ : ι => n)[X]) (v θ) = X :=
      (MvPolynomial.aeval_X _ _).trans (ite_eq_left_iff.2 fun h' => (h' rfl).elim)
    rw [Polynomial.hom_eval₂, hφ, ← Polynomial.eval₂_map, hX, Polynomial.eval₂_C_X]
  have eva_108 : W.eval₂ h (v θ) ≠ 0 := fun h0 => (hW.map h).ne_zero (by rw [← hQ, h0, map_zero])
  have exi_115 : (ev K (fun _ : ι => n) x : Pol_101 K (fun _ : ι => n) →+* Ω) (W.eval₂ h (v θ)) =
      W.eval₂ (eval_sum_vars (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun _ => by simp [h, eval_sum_vars]) fun i => ?_
      rcases i with g | l
      · simp [h, eval_sum_vars, ev]
      · simp only [h, eval_sum_vars, RingHom.coe_comp, Function.comp_apply,
          MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Sum.elim_inr, v]
        exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  rw [← exi_115]
  exact (map_ne_zero_iff _ hx).2 eva_108

def relation_term_map_some {ζ : Type} (n : ℕ) (v : RelationTerm fun _ : ζ => n) : RelationTerm fun _ : Option ζ => n :=
  ⟨(some v.1.1, v.1.2), v.2⟩

private theorem polynomial_encoding_injective_2 {ζ : Type} (n : ℕ) : Function.Injective (relation_term_map_some (ζ := ζ) n) := by
  rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ h
  cases h
  rfl

theorem rename_lift_relation_mem_weight_filtration (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ}
    {k : ℝ} {R : Pol_101 K fun _ : ζ => n} (hR : R ∈ weight_filtration_1 p _ K 1 k) :
    MvPolynomial.rename (relation_term_map_some n) R ∈ weight_filtration_1 p _ K 1 k := by
  classical
  refine mem_iff_support_weight_le.2 fun b hb => ?_
  rw [MvPolynomial.support_rename_of_injective (polynomial_encoding_injective_2 n), Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine le_of_eq_of_le ?_ (mem_iff_support_weight_le.1 hR a ha)
  rw [finrank_adjoin_le_card_of_galois_labels, finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (polynomial_encoding_injective_2 n)]
  rfl

private theorem prime_pow_mul_ratio_eq_one (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_self (pow_ne_zero _ hp)]

theorem frobenius_pow_mem_weight_filtration (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ}
    (hn : 0 < n) (w : ζ) :
    (MvPolynomial.X ⟨(w, 0), hn⟩ : Pol_101 K fun _ : ζ => n) ^ p ^ (n - 1) ∈ weight_filtration_1 p _ K 1 1 := by
  have h := pow_mem_weight_filtration_4 (variable_mem_weight_filtration_const_two p K (⟨(w, 0), hn⟩ : RelationTerm fun _ : ζ => n)) (p ^ (n - 1))
  simp only [exists_monic_division_degree_bound, zero_add, pow_one] at h
  rwa [prime_pow_mul_ratio_eq_one p hn] at h

theorem coordinate_factor_constant_coeff_ne_zero (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] {N : ℕ}
    (ε : Fin N → WittVector p Ω) (h0 : ∀ i, (ε i).coeff 0 ≠ 0)
    (hinj : Function.Injective fun i => (ε i).coeff 0) (i : Fin N) :
    (coordinate_factor_1 ε i).coeff 0 ≠ 0 := by
  have e : (coordinate_factor_1 ε i).coeff 0 =
      (derivative (∏ j, (X - C ((ε j).coeff 0)))).eval ((ε i).coeff 0) * (ε i).coeff 0 := by
    change WittVector.constantCoeff (coordinate_factor_1 ε i) = _
    rw [coordinate_factor_1, map_mul, ← Polynomial.eval₂_hom, ← Polynomial.eval_map,
      ← Polynomial.derivative_map]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  rw [e]
  refine mul_ne_zero ((Polynomial.separable_prod_X_sub_C_iff.2 hinj).eval₂_derivative_ne_zero
    (RingHom.id Ω) ?_) (h0 i)
  change (∏ j, (X - C ((ε j).coeff 0))).eval ((ε i).coeff 0) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem exists_bounded_polynomial_specialization (N M n k : ℕ) (hn : 0 < n) :
    ∃ E k' : ℕ, 0 < E ∧ k ≤ k' ∧ ∀ (γ σ ν ζ φ : Type) (𝒜 : ParametricPolynomialData γ (σ ⊕ ν) ζ φ)
      (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
      (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.OpenFlagRestriction I → integer_mv_polynomial_size_bound E τ →
      TrivialPolynomialSpecialization 𝒜 M τ ℬ → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) f Q₀,
      vanishes_on_ideal I c → witt_polynomial_atlas_condition 𝒜 p n k c f Q₀ →
      ∃ R' ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k', ℬ.uniform_atlas_condition p n c f Q₀ R' := by
  obtain ⟨E, k₁, hE, trace⟩ := positive_definite_adjoint_identity N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), hE, le_max_left _ _, ?_⟩
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM exists_unique_adic_variable_lift hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine augmented_substitution γ σ (Option ν) _ φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ) hn hℬ.trivial ?_
  intro Ω _ _ _ x β AnalyticActionHypotheses c' hinj hD h_le_452 hβ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω).injective p
  obtain ⟨u, hu, h_loc_14607, hf⟩ :=
    hℬ.values (WittVector p Ω) c' x (WittVector.isUnit_of_coeff_zero_ne_zero _ hD)
  obtain ⟨h_mem_1330, h_arg_703, h_arg_5916⟩ := hf f
  obtain ⟨h_arg_14794, h_arg_11939, h_arg_12291, h_mem_1241⟩ := h_arg_5916 AnalyticActionHypotheses h_le_452
  let cc : WittVector p Ω →+* Ω := WittVector.constantCoeff
  let x' : WittCoordinateLift p (σ ⊕ ν) Ω := x ∘ Sum.map id some
  let χ := eval_sum_vars c' x'
  let ϑ := x (.inr none)
  have h_loc_9611 : cc.comp χ = eval_sum_vars (cc ∘ c') (cc ∘ x') := comp_eval_nested cc c' x'
  have hc0 : vanishes_on_ideal I (cc ∘ c') :=
    solution_map (cc.comp (WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (h_loc_14607.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, h_loc_9611, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval_map]
    by_contra! h
    exact exists_unique_adic_variable_lift Ω (cc ∘ c') (cc ∘ x') a hc0 (by rwa [← h_loc_9611]) h.1 h.2
  obtain ⟨h_arg_11094, h_arg_14598, h_inj_61⟩ := polynomial_specialization_bound_holds p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have exists_weighted_homogeneous_monic_relation : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => h_arg_11094 (finCongr exists_weighted_homogeneous_monic_relation.symm i)
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    h_arg_14598.trans (Fintype.prod_equiv (finCongr exists_weighted_homogeneous_monic_relation) _ _ fun i => rfl)
  have h_inj_150 : Function.Injective fun i => cc (Θ i) := h_inj_61.comp (finCongr exists_weighted_homogeneous_monic_relation.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by simpa [h0] using congrArg cc hu
  have h_ne_zero_73 : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, h_loc_9611,
      show cc ∘ c' = algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω ∘ fun g => (c g).coeff 0 from
        funext fun g => WittVector.map_coeff _ _ _]
    exact evaluation_injective_of_omit_coordinate p (PrimeLocalAnalysis.padic_matrix_set_transform p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have hlt_103 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero h_ne_zero_73 hu0
  obtain ⟨hε, h_loc_16179, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := ExplicitBounds_1.PolynomialSpecialization_15.linear_factor_product_identity Θ ϑ u (by rwa [← hW])
    fun h0 => hlt_103 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω :=
    fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => hlt_103 (by rw [← hε i, map_mul, h0, zero_mul])
  have h_inj_108 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    exact h_inj_150 (sub_right_inj.1 (mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])))
  rw [hW] at h_arg_14794 h_arg_11939 h_arg_12291
  have h_loc_11412 : ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = AnalyticActionHypotheses (.inl j) :=
    fun j => (h_loc_16179 j j.2).trans (h_arg_14794 j).symm
  obtain ⟨R, h_loc_23653, hR⟩ := fibre Ω x' hD0
  set Isr_100 := h_loc_14607.unit
  set h_loc_16508 := h_mem_1330.unit
  have h_loc_17076 : (Isr_100 : WittVector p Ω) = χ 𝒜.D := h_loc_14607.unit_spec
  have h_loc_23535 : (h_loc_16508 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := h_mem_1330.unit_spec
  set satisfies_polynomial_system_1 : Fin 𝒜.W.natDegree → WittCoordinateLift p ζ Ω := fun i w => ↑Isr_100⁻¹ * ((𝒜.z f w).map χ).eval (Θ i)
  set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω :=
    fun i o => o.elim (↑h_loc_16508⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) (satisfies_polynomial_system_1 i)
  have scaled_root_bound : ∀ i, eval_parameter_polynomial c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [eval_parameter_polynomial, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h_loc_5685 : ∀ i w, χ 𝒜.D * satisfies_polynomial_system_1 i w = eval_parameter_polynomial c' x' (Θ i) (𝒜.z f w) := fun i w => by
    rw [← h_loc_17076, Units.mul_inv_cancel_left, Polynomial.eval_map]
    rfl
  have h_loc_5392 : ∀ i, χ 𝒜.D * (↑Isr_100⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = eval_parameter_polynomial c' x' (Θ i) (𝒜.β
      f) :=
    fun i => by
      rw [← h_loc_17076, Units.mul_inv_cancel_left, Polynomial.eval_map]
      rfl
  have hβ' : β = ↑Isr_100⁻¹ * ↑h_loc_16508 := by
    have := h_arg_703 β hβ
    rw [← h_loc_17076, ← h_loc_23535] at this
    rw [← this, Units.inv_mul_cancel_left]
  have h_ne_zero_1056 : cc β ≠ 0 := by rw [hβ']; exact ((Isr_100⁻¹ * h_loc_16508).isUnit.map cc).ne_zero
  have h_loc_19291 : ∀ i, cc (↑Isr_100⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = cc (Z' i none) * cc β := fun i => by
    rw [← map_mul, hβ']
    refine congrArg cc ?_
    change _ = (↑h_loc_16508⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω) * _
    rw [eq_comm, mul_comm, mul_assoc, Units.mul_inv_cancel_left]
  set R' : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Option ζ => n) :=
    MvPolynomial.rename (relation_term_map_some n) R * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1)
  have h_mem_221 : R' ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact mul_mem_weight_filtration_add_2 (rename_lift_relation_mem_weight_filtration p _ h_loc_23653) (frobenius_pow_mem_weight_filtration p _ hn none)
  have exi_115 : ∀ i, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Option ζ => n) (Z' i) R' =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (satisfies_polynomial_system_1 i) R * cc (Z' i none) ^ p ^ (n - 1) := fun i => by
    rw [map_mul, map_pow]
    congr 1
    · exact MvPolynomial.aeval_rename _ _ _
    · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
  have hy : ∀ i, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹ =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Option ζ => n) (Z' i) R' := fun i => by
    have h_integrable_31 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀ =
        cc (↑Isr_100⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) ^ p ^ (n - 1) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (satisfies_polynomial_system_1 i) R :=
      hR (Θ i) _ (satisfies_polynomial_system_1 i) (scaled_root_bound i) (h_loc_5685 i) (h_loc_5392 i)
    rw [exi_115, h_integrable_31, h_loc_19291 i, mul_pow, mul_right_comm (_ ^ _) (cc β ^ _),
      mul_inv_cancel_right₀ (pow_ne_zero _ h_ne_zero_1056), mul_comm]
  have h_loc_15492 : ∀ i w, ε i ^ M * Z' i w = ∑ j, AnalyticActionHypotheses (.inr (.inl (w, j))) * ε i ^ (M - j) := by
    rintro i (_ | w)
    · exact ExplicitBounds_1.PolynomialSpecialization_15.interpolate_after_unit_division h_loc_16508 (ε i) _ _ _
        (parabolic_lie_automorphism_exp_of_nilpotent_ad M ((𝒜.β f).map χ) i (Polynomial.natDegree_map_le.trans (hM f).1)) h_arg_12291
    · exact ExplicitBounds_1.PolynomialSpecialization_15.interpolate_after_unit_division Isr_100 (ε i) _ _ _
        (parabolic_lie_automorphism_exp_of_nilpotent_ad M ((𝒜.z f w).map χ) i (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (h_arg_11939 w)
  have key := trace p (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (Option ζ) Ω AnalyticActionHypotheses ε Z' (fun w j => .inr (.inl (w, j))) R' _
    (coordinate_factor_constant_coeff_ne_zero p ε hε0 h_inj_108) (fun j hj => ⟨.inl ⟨j, hj⟩, h_loc_11412 ⟨j, hj⟩⟩)
    h_loc_15492 h_mem_221 hy
  have hTU : cc (∑ i, coordinate_factor_1 ε i ^ E) * cc (AnalyticActionHypotheses (.inr (.inr ()))) = 1 := by
    rw [← map_mul, ← hτ (WittVector p Ω) ε, funext h_loc_11412, h_mem_1241, map_one]
  have hU : cc (AnalyticActionHypotheses (.inr (.inr ()))) ^ p ^ (n - 1) ∈ witt_evaluation_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) n AnalyticActionHypotheses 1 := by
    have := pow_mem_witt_evaluation_submodule_1
      (witt_coordinate_size_bound (p := p) (PrimeLocalAnalysis.padic_matrix_set_transform p) n AnalyticActionHypotheses (.inr (.inr ())) 0 hn) (p ^ (n - 1))
    rwa [one_mul, zero_add, pow_one, prime_pow_mul_ratio_eq_one p hn] at this
  refine ⟨_, witt_evaluation_submodule_mono p (PrimeLocalAnalysis.padic_matrix_set_transform p) n AnalyticActionHypotheses ?_ (mul_mem_witt_evaluation_submodule hU key), ?_⟩
  · push_cast
    linarith [le_max_right (k : ℝ) (k₁ + 1)]
  · change _ = cc β ^ p ^ (n - 1) * (cc (AnalyticActionHypotheses (.inr (.inr ()))) ^ p ^ (n - 1) *
      (cc (∑ i, coordinate_factor_1 ε i ^ E) ^ p ^ (n - 1) * _))
    rw [← mul_assoc (cc (AnalyticActionHypotheses _) ^ _), ← mul_pow, mul_comm (cc (AnalyticActionHypotheses _)), hTU, one_pow, one_mul,
      mul_comm _ (cc β ^ p ^ (n - 1))⁻¹, mul_inv_cancel_left₀ (pow_ne_zero _ h_ne_zero_1056)]

end ExplicitBounds_1.PolynomialAlgebra_2
