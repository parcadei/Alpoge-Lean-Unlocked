module
public import P.UniformModelCondition_M38986

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory Cardinal

private lemma number_field_card_le_aleph_zero_1 (L : Type) [Field L] [NumberField L] : #L ≤ ℵ₀ := by
  have hinj : Function.Injective (Module.finBasis ℚ L).equivFun :=
    (Module.finBasis ℚ L).equivFun.injective
  have : Countable L := hinj.countable
  exact Cardinal.mk_le_aleph0

private lemma exists_field_equiv_extending_embeddings {L K₁ K₂ : Type} [Field L] [Field K₁] [Field K₂]
    [IsAlgClosed K₁] [IsAlgClosed K₂] (hL : #L ≤ ℵ₀) (hK : ℵ₀ < #K₁) (h_arg_3409 : #K₁ = #K₂)
    (f : L →+* K₁) (g : L →+* K₂) : ∃ φ : K₁ ≃+* K₂, ∀ x, φ (f x) = g x := by
  let : Algebra L K₁ := f.toAlgebra
  let : Algebra L K₂ := g.toAlgebra
  have : FaithfulSMul L K₁ := (faithfulSMul_iff_algebraMap_injective L K₁).mpr f.injective
  have : FaithfulSMul L K₂ := (faithfulSMul_iff_algebraMap_injective L K₂).mpr g.injective
  obtain ⟨t₁, ht₁⟩ := exists_isTranscendenceBasis L K₁
  obtain ⟨t₂, ht₂⟩ := exists_isTranscendenceBasis L K₂
  have c₁ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht₁ hL hK
  have c₂ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht₂ hL
    (h_arg_3409 ▸ hK)
  obtain ⟨e⟩ : Nonempty (t₁ ≃ t₂) := Cardinal.eq.mp (c₁.symm.trans (h_arg_3409.trans c₂))
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht₁
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht₂
  let E : Algebra.adjoin L (Set.range ((↑) : t₁ → K₁)) ≃ₐ[L]
      Algebra.adjoin L (Set.range ((↑) : t₂ → K₂)) :=
    (ht₁.1.aevalEquiv.symm.trans (MvPolynomial.renameEquiv L e)).trans ht₂.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv K₁ K₂ E.toRingEquiv, fun x => ?_⟩
  have h₁ : f x = algebraMap (Algebra.adjoin L (Set.range ((↑) : t₁ → K₁))) K₁
      (algebraMap L _ x) := rfl
  have h₂ : g x = algebraMap (Algebra.adjoin L (Set.range ((↑) : t₂ → K₂))) K₂
      (algebraMap L _ x) := rfl
  rw [h₁, IsAlgClosure.equivOfEquiv_algebraMap, h₂]
  simp

private lemma complex_embeddings_conjugate_1 (L : Type) [Field L] [NumberField L]
    (i s : L →+* ℂ) : ∃ φ : ℂ ≃+* ℂ, ∀ x, φ (i x) = s x :=
  exists_field_equiv_extending_embeddings (number_field_card_le_aleph_zero_1 L)
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum) rfl i s


private lemma algebraic_dependence_of_conjugate_quotient {ι : Type} (φ : ℂ ≃+* ℂ) (J : Ideal (MvPolynomial ι ℂ))
    {k : ℕ} (h : ∀ v : Fin k → MvPolynomial ι ℂ ⧸ J, ¬ AlgebraicIndependent ℂ v) :
    ∀ v : Fin k → MvPolynomial ι ℂ ⧸ J.map (MvPolynomial.map (φ : ℂ →+* ℂ)),
      ¬ AlgebraicIndependent ℂ v := by
  intro v wed_100
  have hcoe : ((MvPolynomial.mapEquiv ι φ : MvPolynomial ι ℂ ≃+* MvPolynomial ι ℂ) :
      MvPolynomial ι ℂ →+* MvPolynomial ι ℂ) = MvPolynomial.map (φ : ℂ →+* ℂ) :=
    RingHom.ext fun _ => rfl
  let Ψ := Ideal.quotientEquiv J (J.map (MvPolynomial.map (φ : ℂ →+* ℂ)))
    (MvPolynomial.mapEquiv ι φ) (by rw [hcoe])
  have hΨ : ∀ p, Ψ (Ideal.Quotient.mk J p) =
      Ideal.Quotient.mk _ (MvPolynomial.map (φ : ℂ →+* ℂ) p) := fun p => by
    simp only [Ψ, Ideal.quotientEquiv_mk]
    rfl
  have key : ∀ p : MvPolynomial (Fin k) ℂ,
      Ψ (aeval (fun n => Ψ.symm (v n)) p) = aeval v (MvPolynomial.map (φ : ℂ →+* ℂ) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, map_C, aeval_C]
      show Ψ (Ideal.Quotient.mk J (C a)) = Ideal.Quotient.mk _ (C (φ a))
      rw [hΨ, map_C]
      rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p n hp => simp only [map_mul, hp, aeval_X, map_X, RingEquiv.apply_symm_apply]
  refine h (fun n => Ψ.symm (v n)) ?_
  rw [algebraicIndependent_iff]
  intro p hp
  have h1 := key p
  rw [hp, map_zero] at h1
  have h2 := (algebraicIndependent_iff.mp wed_100) _ h1.symm
  exact MvPolynomial.map_injective _ φ.injective (by rw [h2, map_zero])

variable {g M : ℕ}

private lemma eval_nested_eq_eval_two {L ι : Type} [Field L] (s : L →+* ℂ)
    (f : ι → (Fin g → ℂ) → ℂ) (p : MvPolynomial ι L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) f p z = eval₂ s (fun c => f c z) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Pi.add_apply, hp, hq, eval₂_add]
  | mul_X p n hp => rw [map_mul, Pi.mul_apply, hp, eval₂Hom_X', eval₂_mul, eval₂_X]

private lemma mem_twisted_theta_ideal_iff {L : Type} [Field L] (s : L →+* ℂ)
    (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (p : MvPolynomial (Der_100 g M) L) :
    p ∈ twisted_theta_relation_ideal L s τ' M σ ε ↔ ∀ z, twisted_theta_evaluation s τ' σ ε p z = 0 := by
  rw [twisted_theta_relation_ideal, RingHom.mem_ker, funext_iff]
  simp only [eval_nested_eq_eval_two, twisted_theta_evaluation, Pi.zero_apply]

private lemma analytic_on_twisted_theta (hA : matrix_function_bound_1) {L : Type} [Field L]
    (s : L →+* ℂ) {τ' : Matrix (Fin g) (Fin g) ℂ} (hτ' : Siegel_1 τ')
    (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ)
    (p : MvPolynomial (Der_100 g M) L) :
    AnalyticOnNhd ℂ (twisted_theta_evaluation s τ' σ ε p) Set.univ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    convert (analyticOnNhd_const (v := s a) : AnalyticOnNhd ℂ (fun _ : Fin g → ℂ => s a) _)
      using 1
    funext z
    simp [twisted_theta_evaluation]
  | add p q hp hq =>
    convert hp.add hq using 1
    funext z
    simp [twisted_theta_evaluation]
  | mul_X p n hp =>
    convert hp.mul ((analyticOnNhd_const (v := ε n)).mul (hA g M τ' hτ' (σ n))) using 1
    funext z
    simp [twisted_theta_evaluation]

private lemma exists_fraction_with_nonzero_denominator {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (A B : MvPolynomial (Der_100 g M) L) :
    ∃ PQ : MvPolynomial (Der_100 g M) L × MvPolynomial (Der_100 g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ A / ρ B = ρ PQ.1 / ρ PQ.2 := by
  by_cases hB : ρ B = 0
  · exact ⟨(0, 1), by simp, by simp [hB]⟩
  · exact ⟨(A, B), hB, rfl⟩

private lemma differential_cover_transform {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (k : F)
    (hk : k ∈ evaluation_field hM ρ) :
    ∃ PQ : MvPolynomial (Der_100 g M) L × MvPolynomial (Der_100 g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 := by
  unfold evaluation_field at hk
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact exists_fraction_with_nonzero_denominator ρ _ _
  | algebraMap x =>
    refine ⟨(C x, 1), by simp, ?_⟩
    rw [map_one, div_one, ← MvPolynomial.algebraMap_eq, ρ.commutes]
  | add x y hx hy ihx ihy =>
    obtain ⟨⟨P, Q⟩, hQ, rfl⟩ := ihx
    obtain ⟨⟨P', Q'⟩, hQ', rfl⟩ := ihy
    dsimp only at hQ hQ' ⊢
    refine ⟨(P * Q' + P' * Q, Q * Q'), by simpa using mul_ne_zero hQ hQ', ?_⟩
    simp only [map_add, map_mul]
    rw [div_add_div _ _ hQ hQ']
    ring
  | inv x hx ih =>
    obtain ⟨⟨P, Q⟩, hQ, rfl⟩ := ih
    rw [inv_div]
    exact exists_fraction_with_nonzero_denominator ρ _ _
  | mul x y hx hy ihx ihy =>
    obtain ⟨⟨P, Q⟩, hQ, rfl⟩ := ihx
    obtain ⟨⟨P', Q'⟩, hQ', rfl⟩ := ihy
    dsimp only at hQ hQ' ⊢
    refine ⟨(P * P', Q * Q'), by simpa using mul_ne_zero hQ hQ', ?_⟩
    simp only [map_mul]
    rw [div_mul_div_comm]

private def project_coefficients {K E ι : Type} [Field K] [Field E] [Algebra K E] (π : E →ₗ[K] K)
    (f : MvPolynomial ι E) : MvPolynomial ι K :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange π π.map_zero (AddMonoidAlgebra.coeff f))

private lemma coeff_linear_projection_2 {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (m : ι →₀ ℕ) :
    (project_coefficients π f).coeff m = π (f.coeff m) :=
  Finsupp.mapRange_apply (hf := π.map_zero) ..

private def project_polynomial_coefficients {K E ι : Type} [Field K] [Field E] [Algebra K E] (π : E →ₗ[K] K) :
    MvPolynomial ι E →+ MvPolynomial ι K where
  toFun := project_coefficients π
  map_zero' := by ext m; simp [coeff_linear_projection_2]
  map_add' f f' := by ext m; simp [coeff_linear_projection_2]

private lemma coeff_map_linear {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (m : ι →₀ ℕ) :
    (project_polynomial_coefficients π f).coeff m = π (f.coeff m) :=
  coeff_linear_projection_2 π f m

private lemma coefficient_projection_mul_variable {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (n : ι) :
    project_polynomial_coefficients π (f * X n) = project_polynomial_coefficients π f * X n := by
  classical
  ext m
  rw [coeff_map_linear, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
  split_ifs <;> simp [coeff_map_linear]

private lemma project_coefficients_mul_map {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (p : MvPolynomial ι K) :
    project_polynomial_coefficients π (f * MvPolynomial.map (algebraMap K E) p) = project_polynomial_coefficients π f * p := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C a =>
    rw [map_C, mul_comm f, mul_comm _ (C a)]
    ext m
    rw [coeff_map_linear, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      coeff_map_linear, ← Algebra.smul_def, map_smul, smul_eq_mul]
  | add p q hp hq =>
    rw [(MvPolynomial.map (algebraMap K E)).map_add, mul_add, (project_polynomial_coefficients π).map_add, hp, hq,
      mul_add]
  | mul_X p n hp =>
    rw [show f * MvPolynomial.map (algebraMap K E) (p * X n) =
      (f * X n) * MvPolynomial.map (algebraMap K E) p by simp; ring, hp, coefficient_projection_mul_variable]
    ring

private lemma coefficient_projection_constant_mul_map {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (a : E) (p : MvPolynomial ι K) :
    project_polynomial_coefficients π (C a * MvPolynomial.map (algebraMap K E) p) = C (π a) * p := by
  classical
  rw [project_coefficients_mul_map]
  congr 1
  ext m
  rw [coeff_map_linear, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp

private lemma coefficient_projection_mem_ideal {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (P : Ideal (MvPolynomial ι K)) {G : MvPolynomial ι E}
    (hG : G ∈ P.map (MvPolynomial.map (algebraMap K E))) : project_polynomial_coefficients π G ∈ P := by
  have key : ∀ f, project_polynomial_coefficients π (f * G) ∈ P := by
    have hG' : G ∈ Ideal.span (MvPolynomial.map (algebraMap K E) '' (P : Set _)) := hG
    clear hG
    induction hG' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      intro f
      rw [project_coefficients_mul_map]
      exact P.mul_mem_left _ hp
    | zero => intro f; simp
    | add x y _ _ hx hy =>
      intro f
      rw [mul_add, map_add]
      exact P.add_mem (hx f) (hy f)
    | smul a x _ hx =>
      intro f
      rw [smul_eq_mul, ← mul_assoc]
      exact hx _
  simpa using key 1

private lemma siegel_number_field_specialization (h_loc_9444 : number_field_measure_condition)
    (h_arg_8683 : uniform_model_arithmetic_height_condition) (h_loc_24024 : map_is_prime_of_embedding_change) (h_loc_5482 : prime_eq_of_equal_transcendence_degree)
    {g M : ℕ} (hg : 1 ≤ g) (hM2 : 2 ≤ M) (h_arg_11216 : 2 ∣ M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) {L : Type} [Field L] [NumberField L] (i : L →+* ℂ)
    (h_arg_1447 : period_relation_ideal_base_change L i τ M) (s : L →+* ℂ) {τ' : Matrix (Fin g) (Fin g) ℂ}
    (hτ' : Siegel_1 τ') (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (hε : ∀ c, ‖ε c‖ = 1)
    (h_loc_6248 : twisted_theta_relation_ideal L s τ' M σ ε = period_relation_ideal L i τ M) :
    Ideal.map (MvPolynomial.map s) (period_relation_ideal L i τ M) =
      twisted_theta_relation_ideal ℂ (RingHom.id ℂ) τ' M σ ε := by
  have h_loc_13446 : period_relation_ideal ℂ (RingHom.id ℂ) τ M =
      twisted_theta_relation_ideal ℂ (RingHom.id ℂ) τ M (Equiv.refl _) 1 := by
    simp [period_relation_ideal, twisted_theta_relation_ideal]
  have h_loc_18344 : Ideal.map (MvPolynomial.map i) (period_relation_ideal L i τ M) =
      period_relation_ideal ℂ (RingHom.id ℂ) τ M := h_arg_1447
  have hε0 : ∀ c, ε c ≠ 0 := fun c h => by simpa [h] using hε c
  have hPi : (Ideal.map (MvPolynomial.map i) (period_relation_ideal L i τ M)).IsPrime := by
    rw [h_loc_18344, h_loc_13446]
    exact h_loc_9444 g M τ _ _ hτ
  have hPs := h_loc_24024 L _ (period_relation_ideal L i τ M) i s hPi
  have hle : Ideal.map (MvPolynomial.map s) (period_relation_ideal L i τ M) ≤
      twisted_theta_relation_ideal ℂ (RingHom.id ℂ) τ' M σ ε := by
    rw [Ideal.map_le_iff_le_comap, ← h_loc_6248]
    intro p hp
    rw [Ideal.mem_comap, mem_twisted_theta_ideal_iff]
    rw [mem_twisted_theta_ideal_iff] at hp
    intro z
    simpa [twisted_theta_evaluation, eval₂_map] using hp z
  obtain ⟨φ, hφ⟩ := complex_embeddings_conjugate_1 L i s
  have hcomp : (MvPolynomial.map (φ : ℂ →+* ℂ)).comp (MvPolynomial.map i) =
      (MvPolynomial.map s : MvPolynomial (Der_100 g M) L →+*
        MvPolynomial (Der_100 g M) ℂ) := by
    have h_loc_2392 : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hφ
    refine RingHom.ext fun p => ?_
    rw [RingHom.comp_apply, MvPolynomial.map_map, h_loc_2392]
  have h_le_8543 : Ideal.map (MvPolynomial.map s) (period_relation_ideal L i τ M) =
      (Ideal.map (MvPolynomial.map i) (period_relation_ideal L i τ M)).map
        (MvPolynomial.map (φ : ℂ →+* ℂ)) := by
    rw [Ideal.map_map, hcomp]
  have h_loc_4955 : ∀ v : Fin (g + 1 + 1) → MvPolynomial (Der_100 g M) ℂ ⧸
      Ideal.map (MvPolynomial.map s) (period_relation_ideal L i τ M), ¬ AlgebraicIndependent ℂ v := by
    rw [h_le_8543]
    apply algebraic_dependence_of_conjugate_quotient
    rw [h_loc_18344, h_loc_13446]
    exact (h_arg_8683 g M τ _ _ hg hM2 h_arg_11216 hτ fun _ => one_ne_zero).2
  exact h_loc_5482 _ _ _ (g + 1) hPs (h_loc_9444 g M τ' σ ε hτ') hle
    (h_arg_8683 g M τ' σ ε hg hM2 h_arg_11216 hτ' hε0).1 h_loc_4955

theorem number_field_measure_property_3 : finite_rank_measure_of_even_level := by
  intro hAn h_loc_622 h_loc_9444 h_arg_8683 h_loc_24024 h_loc_5482 g M hM hg hM2 h_arg_11216 τ hτ L _ _ i y _ h_arg_1447 F _ _ ρ hcone
    s τ' σ ε hτ' hε exists_det_difference_representation n r c hc hae
  classical
  have h_loc_14328 : RingHom.ker ρ = period_relation_ideal L i τ M := hcone
  have h_loc_6248 : twisted_theta_relation_ideal L s τ' M σ ε = period_relation_ideal L i τ M := exists_det_difference_representation.symm.trans h_loc_14328
  have h_loc_14006 := siegel_number_field_specialization h_loc_9444 h_arg_8683 h_loc_24024 h_loc_5482 hg hM2 h_arg_11216 hτ i h_arg_1447 s hτ' σ ε hε h_loc_6248
  have hrep : ∀ j, ∃ PQ : MvPolynomial (Der_100 g M) L × MvPolynomial (Der_100 g M) L,
      ρ PQ.2 ≠ 0 ∧ ((r j : evaluation_field hM ρ) : F) = ρ PQ.1 / ρ PQ.2 :=
    fun j => differential_cover_transform hM ρ _ (r j).2
  obtain ⟨PQ, hPQ, h_loc_22811, h_loc_17422⟩ : ∃ PQ : Fin n → MvPolynomial (Der_100 g M) L ×
      MvPolynomial (Der_100 g M) L, (∀ j, ρ (PQ j).2 ≠ 0) ∧
      (∀ j, ((r j : evaluation_field hM ρ) : F) = ρ (PQ j).1 / ρ (PQ j).2) ∧
      ∀ j z, twisted_period_evaluation s τ' σ ε ρ ((r j : evaluation_field hM ρ) : F) z =
        twisted_theta_evaluation s τ' σ ε (PQ j).1 z / twisted_theta_evaluation s τ' σ ε (PQ j).2 z :=
    ⟨fun j => (hrep j).choose, fun j => (hrep j).choose_spec.1, fun j => (hrep j).choose_spec.2,
      fun j z => by rw [twisted_period_evaluation, dif_pos (hrep j)]⟩
  have h_loc_8003 : ∀ p q z, twisted_theta_evaluation s τ' σ ε (p * q) z =
      twisted_theta_evaluation s τ' σ ε p z * twisted_theta_evaluation s τ' σ ε q z := fun p q z => by
    simp [twisted_theta_evaluation]
  have h_loc_2894 : ∀ (S : Finset (Fin n)) (f : Fin n → MvPolynomial (Der_100 g M) L) z,
      twisted_theta_evaluation s τ' σ ε (∏ j ∈ S, f j) z = ∏ j ∈ S, twisted_theta_evaluation s τ' σ ε (f j) z :=
    fun S f z => map_prod (eval₂Hom s fun c => ε c * the_102 M τ' z (σ c)) f S
  obtain ⟨Q, h_loc_22225⟩ : ∃ Q, Q = ∏ j, (PQ j).2 := ⟨_, rfl⟩
  obtain ⟨A, h_arg_14139⟩ : ∃ A : Fin n → MvPolynomial (Der_100 g M) L,
      A = fun j => (PQ j).1 * ∏ k ∈ Finset.univ.erase j, (PQ k).2 := ⟨_, rfl⟩
  have h_loc_10500 : ρ Q ≠ 0 := by
    rw [h_loc_22225, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hPQ j
  have h_loc_21966 : Q ∉ twisted_theta_relation_ideal L s τ' M σ ε := by
    rw [← exists_det_difference_representation, RingHom.mem_ker]
    exact h_loc_10500
  have hQz : ∃ z, twisted_theta_evaluation s τ' σ ε Q z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h_loc_21966 ((mem_twisted_theta_ideal_iff s τ' σ ε Q).mpr hcon)
  have h_ne_zero_860 : ∀ᵐ z, twisted_theta_evaluation s τ' σ ε Q z ≠ 0 := by
    have h0 := h_loc_622 g _ (analytic_on_twisted_theta hAn s hτ' σ ε Q) hQz
    rw [ae_iff]
    simpa using h0
  obtain ⟨G, h_loc_7129⟩ : ∃ G : MvPolynomial (Der_100 g M) ℂ,
      G = ∑ j, C (c j) * MvPolynomial.map s (A j) := ⟨_, rfl⟩
  have hG : ∀ z, twisted_theta_evaluation (RingHom.id ℂ) τ' σ ε G z =
      ∑ j, c j * twisted_theta_evaluation s τ' σ ε (A j) z := by
    intro z
    simp [h_loc_7129, twisted_theta_evaluation, eval₂_map]
  have h_loc_1857 : ∀ᵐ z, twisted_theta_evaluation (RingHom.id ℂ) τ' σ ε G z = 0 := by
    filter_upwards [h_ne_zero_860, hae] with z coordinate_height_bound_one hz2
    have h_ne_zero_1135 : ∀ j, twisted_theta_evaluation s τ' σ ε (PQ j).2 z ≠ 0 := by
      intro j hj
      apply coordinate_height_bound_one
      rw [h_loc_22225, h_loc_2894]
      exact Finset.prod_eq_zero (Finset.mem_univ j) hj
    have h_loc_5629 : ∀ j, c j * twisted_theta_evaluation s τ' σ ε (A j) z =
        twisted_theta_evaluation s τ' σ ε Q z *
          (c j * twisted_period_evaluation s τ' σ ε ρ ((r j : evaluation_field hM ρ) : F) z) := by
      intro j
      simp only [h_loc_17422, h_arg_14139, h_loc_22225, h_loc_8003, h_loc_2894]
      rw [← Finset.mul_prod_erase Finset.univ (fun k => twisted_theta_evaluation s τ' σ ε (PQ k).2 z)
        (Finset.mem_univ j)]
      field_simp [h_ne_zero_1135 j]
    rw [hG, Finset.sum_congr rfl fun j _ => h_loc_5629 j, ← Finset.mul_sum, hz2, mul_zero]
  have h_loc_20468 : ∀ z, twisted_theta_evaluation (RingHom.id ℂ) τ' σ ε G z = 0 := by
    by_contra hcon
    push Not at hcon
    have h0 := h_loc_622 g _ (analytic_on_twisted_theta hAn (RingHom.id ℂ) hτ' σ ε G) hcon
    have hN : ∀ᵐ z, twisted_theta_evaluation (RingHom.id ℂ) τ' σ ε G z ≠ 0 := by
      rw [ae_iff]
      simpa using h0
    obtain ⟨z, coordinate_height_bound_one, hz2⟩ := (h_loc_1857.and hN).exists
    exact hz2 coordinate_height_bound_one
  have h_loc_5913 : G ∈ Ideal.map (MvPolynomial.map s) (period_relation_ideal L i τ M) := by
    rw [h_loc_14006]
    exact (mem_twisted_theta_ideal_iff _ τ' σ ε G).mpr h_loc_20468
  obtain ⟨j₀, degree_budget⟩ : ∃ j, c j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hc (funext hcon)
  let : Algebra L ℂ := s.toAlgebra
  obtain ⟨π, hπ⟩ : ∃ π : ℂ →ₗ[L] L, π (c j₀) ≠ 0 := by
    let b := Module.Basis.ofVectorSpace L ℂ
    have hb : b.repr (c j₀) ≠ 0 := (LinearEquiv.map_ne_zero_iff b.repr).mpr degree_budget
    obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hb
    exact ⟨b.coord k, by simpa using hk⟩
  have h_loc_10773 := coefficient_projection_mem_ideal π (period_relation_ideal L i τ M) (G := G) h_loc_5913
  have h_loc_24740 : project_polynomial_coefficients π G = ∑ j, C (π (c j)) * A j := by
    rw [h_loc_7129, map_sum]
    exact Finset.sum_congr rfl fun j _ => coefficient_projection_constant_mul_map π (c j) (A j)
  rw [h_loc_24740, ← h_loc_14328, RingHom.mem_ker, map_sum] at h_loc_10773
  have h_loc_3229 : ∀ j, ρ (A j) = ((r j : evaluation_field hM ρ) : F) * ρ Q := by
    intro j
    simp only [h_arg_14139, h_loc_22225, map_mul, map_prod]
    rw [h_loc_22811 j, ← Finset.mul_prod_erase Finset.univ (fun k => ρ (PQ k).2) (Finset.mem_univ j)]
    field_simp [hPQ j]
  have hF : ∑ j, algebraMap L F (π (c j)) * ((r j : evaluation_field hM ρ) : F) = 0 := by
    have h1 : ρ Q * ∑ j, algebraMap L F (π (c j)) * ((r j : evaluation_field hM ρ) : F) = 0 := by
      rw [Finset.mul_sum, ← h_loc_10773]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, h_loc_3229, ← MvPolynomial.algebraMap_eq, ρ.commutes]
      ring
    exact (mul_eq_zero.mp h1).resolve_left h_loc_10500
  refine ⟨fun j => algebraMap L (evaluation_field hM ρ) (π (c j)),
    fun j => isAlgebraic_algebraMap _, ?_, ?_⟩
  · intro h
    exact hπ ((map_eq_zero_iff _ (algebraMap L (evaluation_field hM ρ)).injective).mp
      (congrFun h j₀))
  · apply Subtype.ext
    simpa using hF

end w_arith.AbelianHeights_1
