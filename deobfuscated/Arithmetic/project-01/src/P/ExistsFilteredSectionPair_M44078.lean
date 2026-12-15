import P.IsTermEvalSection_M96616
import P.LieRepresentationOfAdjointGeneration_M89342

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6.rational_matrix_subspace_power_bounds
open MvPolynomial IntermediateField E291425
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {n : ℕ}

def has_normalized_inverse_data (k : Type) [Field k] [Algebra k Ω] (t : Fin n → Ω) (c : Ω) (H : ℕ) : Prop :=
  ∀ O : ValuationSubring Ω, Over k O → O.valuation c ≤ max 1 (sup_coordinate_valuation O t) ^ H

variable {t : Fin n → Ω}

theorem exists_eval_encoding (ht : AlgebraicIndependent k t) (w : Valuation (MvPolynomial (Fin n) k) (WithZero (Multiplicative ℤ)))
    (hw : ∀ P, P ≠ 0 → w P ≠ 0) : ∃ w' : Valuation (fderiv_block_component k t) (WithZero (Multiplicative ℤ)),
      ∀ (P : MvPolynomial (Fin n) k) (a : fderiv_block_component k t), (a : Ω) = aeval t P → w' a = w P := by
  open scoped algebraAdjoinAdjoin in
  · let w₀ := w.comap ht.aevalEquiv.symm.toRingEquiv.toRingHom
    have hS : nonZeroDivisors (weierstrass_invariants_and_torsion_mem k t) ≤ w₀.supp.primeCompl := fun x hx h0 =>
      hw (ht.aevalEquiv.symm x) ((map_ne_zero_iff _ ht.aevalEquiv.symm.injective).2 (nonZeroDivisors.ne_zero hx)) h0
    refine ⟨w₀.extendToLocalization hS (fderiv_block_component k t), fun P a ha => ?_⟩
    have : a = algebraMap (weierstrass_invariants_and_torsion_mem k t) (fderiv_block_component k t) (ht.aevalEquiv P) := Subtype.ext ha
    rw [this, Valuation.extendToLocalization_apply_map_apply]
    exact congrArg w (ht.aevalEquiv.symm_apply_apply P)

theorem mem_valuation_subring_of_normalized_inverse {c : Ω} {H : ℕ} (h : has_normalized_inverse_data k t c H) {O : ValuationSubring Ω} (hO : Over k O) (ht : ∀ i, t i ∈ O) :
    c ∈ O := by
  have h1 : sup_coordinate_valuation O t ≤ 1 := Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (ht i)
  have h2 := h O hO
  rwa [max_eq_left h1, one_pow, O.valuation_le_one_iff] at h2

theorem integral_of_normalized_inverse {c : Ω} {H : ℕ} (h : has_normalized_inverse_data k t c H) : IsIntegral (weierstrass_invariants_and_torsion_mem k t) c := by
  have h1 : c ∈ (integralClosure (Subring.closure ((weierstrass_invariants_and_torsion_mem k t).toSubring : Set Ω)) Ω).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    exact fun V => mem_valuation_subring_of_normalized_inverse h (fun c => V.2 ((weierstrass_invariants_and_torsion_mem k t).algebraMap_mem c))
      fun i => V.2 (Algebra.subset_adjoin (R := k) ⟨i, rfl⟩)
  rw [Subring.closure_eq] at h1
  exact h1

theorem exists_total_degree_valuation (k : Type) [Field k] (n : ℕ) :
    ∃ w : Valuation (MvPolynomial (Fin n) k) (WithZero (Multiplicative ℤ)), (∀ P, P ≠ 0 → w P ≠ 0) ∧
      ∀ (P) (H : ℕ), w P ≤ WithZero.exp (H : ℤ) ↔ P.totalDegree ≤ H := by
  classical
  let f : MvPolynomial (Fin n) k → WithZero (Multiplicative ℤ) := fun P =>
    if P = 0 then 0 else WithZero.exp (P.totalDegree : ℤ)
  have h0 : f 0 = 0 := if_pos rfl
  have h1 : ∀ P, P ≠ 0 → f P = WithZero.exp (P.totalDegree : ℤ) := fun P h => if_neg h
  have h2 : ∀ (P) (H : ℕ), f P ≤ WithZero.exp (H : ℤ) ↔ P.totalDegree ≤ H := fun P H => by
    by_cases h : P = 0
    · simp [h, h0]
    · rw [h1 P h, WithZero.exp_le_exp, Nat.cast_le]
  refine ⟨{ toFun := f
            map_zero' := h0
            map_one' := by rw [h1 1 one_ne_zero]; simp
            map_mul' := fun P Q => ?_
            map_add_le_max' := fun P Q => ?_ }, fun P h => ?_, h2⟩
  · by_cases hP : P = 0
    · rw [hP, zero_mul, h0, zero_mul]
    by_cases hQ : Q = 0
    · rw [hQ, mul_zero, h0, mul_zero]
    rw [h1 _ (mul_ne_zero hP hQ), h1 _ hP, h1 _ hQ, totalDegree_mul_of_isDomain hP hQ, Nat.cast_add, WithZero.exp_add]
  · show f (P + Q) ≤ max (f P) (f Q)
    by_cases hP : P = 0
    · rw [hP, zero_add]; exact le_max_right _ _
    by_cases hQ : Q = 0
    · rw [hQ, add_zero]; exact le_max_left _ _
    rw [h1 _ hP, h1 _ hQ, le_max_iff, h2, h2, ← le_max_iff]
    exact totalDegree_add P Q
  · show f P ≠ 0
    rw [h1 P h]; exact WithZero.exp_ne_zero

theorem valuation_le_iff_restrict {E : IntermediateField k Ω} {O : ValuationSubring Ω} {w : Valuation E (WithZero (Multiplicative ℤ))}
    (h : O.comap (algebraMap E Ω) = w.valuationSubring) (a b : E) :
    O.valuation (a : Ω) ≤ O.valuation (b : Ω) ↔ w a ≤ w b := by
  have h7 := residue_finrank_bound_of_degree (algebraMap E Ω) O a b
  rw [h] at h7
  exact h7.symm.trans (w.isEquiv_valuation_valuationSubring _ _).symm

theorem aeval_mem_block (t : ι → Ω) (P : MvPolynomial ι k) : aeval t P ∈ fderiv_block_component k t :=
  algebra_adjoin_le_adjoin _ _ (aeval_mem_generated_ring t P)

theorem exists_bounded_degree_representative_1 (ht : AlgebraicIndependent k t) {c : Ω} (hc : c ∈ fderiv_block_component k t) {H : ℕ} (h : has_normalized_inverse_data k t c H) :
    ∃ P : MvPolynomial (Fin n) k, P.totalDegree ≤ H ∧ aeval t P = c := by
  haveI := integrally_closed_of_algebraic_independent ht
  obtain ⟨P, rfl⟩ : ∃ P : MvPolynomial (Fin n) k, aeval t P = c := by
    open scoped algebraAdjoinAdjoin in
    obtain ⟨x, hx⟩ := (IsIntegrallyClosed.isIntegral_iff (R := weierstrass_invariants_and_torsion_mem k t) (K := fderiv_block_component k t) (x := ⟨c, hc⟩)).1
      ((isIntegral_algebraMap_iff (B := Ω)).1 (integral_of_normalized_inverse h))
    obtain ⟨P, rfl⟩ := ht.aevalEquiv.surjective x
    exact ⟨P, congrArg Subtype.val hx⟩
  refine ⟨P, ?_, rfl⟩
  obtain ⟨w, h1, h2⟩ := exists_total_degree_valuation k n
  obtain ⟨w', h3⟩ := exists_eval_encoding ht w h1
  obtain ⟨O, hO⟩ := specialization_comparison (algebraMap (fderiv_block_component k t) Ω) w'.valuationSubring
  have h4 : ∀ P Q : MvPolynomial (Fin n) k, O.valuation (aeval t P) ≤ O.valuation (aeval t Q) ↔ w P ≤ w Q :=
    fun P Q => by
      rw [← h3 P ⟨_, aeval_mem_block t P⟩ rfl, ← h3 Q ⟨_, aeval_mem_block t Q⟩ rfl]
      exact valuation_le_iff_restrict hO ⟨_, aeval_mem_block t P⟩ ⟨_, aeval_mem_block t Q⟩
  have h5 : Over k O := fun c => by
    have := (h4 (C c) 1).2 (by rw [map_one]; exact (h2 (C c) 0).2 (by simp))
    rwa [map_one, map_one, algHom_C, O.valuation_le_one_iff] at this
  obtain ⟨Q, abv_100, h7⟩ : ∃ Q : MvPolynomial (Fin n) k, Q.totalDegree ≤ 1 ∧
      max 1 (sup_coordinate_valuation O t) ≤ O.valuation (aeval t Q) := by
    rcases le_or_gt (sup_coordinate_valuation O t) 1 with abv_100 | abv_100
    · exact ⟨1, by simp, by simpa using abv_100⟩
    · obtain ⟨i, -, -⟩ := Finset.lt_sup_iff.1 abv_100
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => O.valuation (t i)
      exact ⟨X j, by simp, by rw [max_eq_right abv_100.le, aeval_X]; exact hj.le⟩
  have h_loc_9582 := (h O h5).trans (pow_le_pow_left' h7 H)
  rw [← map_pow, ← map_pow, h4] at h_loc_9582
  exact (h2 P H).1 (h_loc_9582.trans ((h2 _ H).2 ((totalDegree_pow Q H).trans (by nlinarith))))

theorem valuation_coeff_prod_linear_le (O : ValuationSubring Ω) {M : O.ValueGroup} (hM : 1 ≤ M) (s : Multiset Ω) :
    (∀ r ∈ s, O.valuation r ≤ M) → ∀ j,
      O.valuation ((s.map fun r => Polynomial.X - Polynomial.C r).prod.coeff j) ≤ M ^ s.card := by
  induction s using Multiset.induction_on with
  | empty =>
    intro _ j
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | cons r s ih =>
    intro h j
    have ih' := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, pow_succ']
    refine O.valuation.map_sub_le ?_ ?_
    · cases j with
      | zero => simp
      | succ j => rw [Polynomial.coeff_X_mul]; exact (ih' j).trans (le_mul_of_one_le_left' hM)
    · rw [map_mul]; exact mul_le_mul' (h r (Multiset.mem_cons_self _ _)) (ih' j)

theorem exists_aut_of_mem_minpoly_roots [IsAlgClosed Ω] {E : IntermediateField k Ω} (hE : Algebra.IsAlgebraic E Ω) {a b : Ω}
    (h : b ∈ ((minpoly E a).map (algebraMap E Ω)).roots) : ∃ τ : Ω ≃ₐ[k] Ω, (∀ x ∈ E, τ x = x) ∧ τ a = b := by
  have := (Polynomial.mem_roots'.1 h).2
  rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at this
  exact exists_automorphism_of_minpoly_root E hE this

theorem exists_polynomial_of_conjugate_bound [IsAlgClosed Ω] (ht : AlgebraicIndependent k t) (ha : Algebra.IsAlgebraic (fderiv_block_component k t) Ω) {β : Ω} {H : ℕ}
    (h : ∀ τ : Ω ≃ₐ[k] Ω, (∀ i, τ (t i) = t i) → has_normalized_inverse_data k t (τ β) H) : ∃ χ : Polynomial (MvPolynomial (Fin n) k),
      χ.Monic ∧ (∀ j, (χ.coeff j).totalDegree ≤ H * (minpoly (fderiv_block_component k t) β).natDegree) ∧
      ∀ Q : Polynomial (MvPolynomial (Fin n) k), (is_term_eval_section t Q).eval β = 0 ↔ χ ∣ Q := by
  have hi : IsIntegral (weierstrass_invariants_and_torsion_mem k t) β := integral_of_normalized_inverse (h 1 fun _ => rfl)
  obtain ⟨χ, h1, h2⟩ := mapped_minpoly_identity (integrally_closed_of_algebraic_independent ht) hi
  have hm := (minpoly.monic (integral_of_subalgebra_inclusion hi)).map (algebraMap (fderiv_block_component k t) Ω)
  refine ⟨χ, h1, fun j => ?_, fun Q => ⟨fun hQ => ?_, ?_⟩⟩
  · obtain ⟨P, h3, h4⟩ := exists_bounded_degree_representative_1 ht (aeval_mem_block t (χ.coeff j)) (H := H * (minpoly (fderiv_block_component k t) β).natDegree)
      fun O hO => by
        have h5 : aeval t (χ.coeff j) = (is_term_eval_section t χ).coeff j := (Polynomial.coeff_map _ _).symm
        rw [h5, h2, (IsAlgClosed.splits _).eq_prod_roots_of_monic hm, pow_mul,
          ← Polynomial.natDegree_map (algebraMap (fderiv_block_component k t) Ω), (IsAlgClosed.splits _).natDegree_eq_card_roots]
        refine valuation_coeff_prod_linear_le O (one_le_pow₀ (le_max_left _ _)) _ (fun r hr => ?_) j
        obtain ⟨τ, abv_100, rfl⟩ := exists_aut_of_mem_minpoly_roots ha hr
        exact h τ (fun i => abv_100 _ (mem_derivative_block t i)) O hO
    rwa [← ht h4]
  · let f : MvPolynomial (Fin n) k →+* fderiv_block_component k t :=
      (aeval t : MvPolynomial (Fin n) k →ₐ[k] Ω).toRingHom.codRestrict (fderiv_block_component k t) (aeval_mem_block t)
    have h3 : ∀ Q : Polynomial (MvPolynomial (Fin n) k), (Q.map f).map (algebraMap (fderiv_block_component k t) Ω) = is_term_eval_section t Q :=
      fun Q => Polynomial.map_map _ _ _
    rw [← Polynomial.map_dvd_map f (fun a b hab => ht (congrArg Subtype.val hab)) h1,
      Polynomial.map_injective _ (algebraMap (fderiv_block_component k t) Ω).injective ((h3 χ).trans h2)]
    refine minpoly.dvd _ _ ?_
    rwa [← Polynomial.eval_map_algebraMap, h3]
  · rintro ⟨Q', rfl⟩
    rw [is_term_eval_section, Polynomial.map_mul, Polynomial.eval_mul, ← is_term_eval_section, h2, Polynomial.eval_map_algebraMap, minpoly.aeval, zero_mul]

theorem exists_place_of_nontrivial_valuation {E : Type} [Field E] [Algebra k E] (w : Valuation E (WithZero (Multiplicative ℤ)))
    (hk : ∀ c : k, c ≠ 0 → w (algebraMap k E c) = 1) {a₀ : E} (h0 : a₀ ≠ 0) (h1 : w a₀ ≠ 1) :
    ∃ (v : Place_1 k E) (e : ℕ), e ≠ 0 ∧ ∀ a, v.val a ^ e = w a := by
  let G : AddSubgroup ℤ :=
    { carrier := {m | ∃ a, w a = WithZero.exp m}
      zero_mem' := ⟨1, by simp⟩
      add_mem' := by rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨a * b, by rw [map_mul, ha, hb, WithZero.exp_add]⟩
      neg_mem' := by rintro _ ⟨a, ha⟩; exact ⟨a⁻¹, by rw [map_inv₀, ha, WithZero.exp_neg]⟩ }
  obtain ⟨g, hg⟩ := Int.subgroup_cyclic G
  have hG : ∀ m, (∃ a, w a = WithZero.exp m) ↔ (g.natAbs : ℤ) ∣ m := fun m => by
    show m ∈ G ↔ _
    rw [hg, ← AddSubgroup.zmultiples_eq_closure, Int.mem_zmultiples_iff, Int.natAbs_dvd]
  generalize g.natAbs = e at hG
  have hex : ∀ a, a ≠ 0 → ∃ m : ℤ, WithZero.exp m ^ e = w a := fun a ha => by
    have h2 := WithZero.exp_log ((Valuation.ne_zero_iff w).2 ha)
    obtain ⟨m, hm⟩ := (hG _).1 ⟨a, h2.symm⟩
    exact ⟨m, by rw [← h2, hm, ← WithZero.exp_nsmul, nsmul_eq_mul]⟩
  have he : e ≠ 0 := fun h => by
    obtain ⟨m, hm⟩ := hex a₀ h0
    rw [h, pow_zero] at hm
    exact h1 hm.symm
  have hex' : ∀ a, ∃ x, x ^ e = w a := fun a => by
    by_cases ha : a = 0
    · exact ⟨0, by rw [ha, map_zero, zero_pow he]⟩
    · exact (hex a ha).elim fun m hm => ⟨_, hm⟩
  choose f hf using hex'
  have hle : ∀ x y : WithZero (Multiplicative ℤ), x ^ e ≤ y ^ e ↔ x ≤ y := fun x y =>
    pow_le_pow_iff_left₀ (by simp) (by simp) he
  have hinj : ∀ x y : WithZero (Multiplicative ℤ), x ^ e = y ^ e → x = y := fun x y h =>
    le_antisymm ((hle _ _).1 h.le) ((hle _ _).1 h.ge)
  refine ⟨⟨{ toFun := f
             map_zero' := hinj _ _ (by rw [hf, map_zero, zero_pow he])
             map_one' := hinj _ _ (by rw [hf, map_one, one_pow])
             map_mul' := fun a b => hinj _ _ (by rw [mul_pow, hf, hf, hf, map_mul])
             map_add_le_max' := fun a b => ?_ }, fun x => ?_, fun c hc => hinj _ _ ?_⟩, e, he, hf⟩
  · show f (a + b) ≤ max (f a) (f b)
    rw [le_max_iff, ← hle, ← hle (f (a + b)), hf, hf, hf, ← le_max_iff]
    exact w.map_add a b
  · by_cases hx : x = 0
    · exact ⟨0, by rw [map_zero, hx]⟩
    · obtain ⟨a, ha⟩ := (hG (e * WithZero.log x)).2 (dvd_mul_right _ _)
      refine ⟨a, hinj _ _ ((hf a).trans ?_)⟩
      rw [ha, ← nsmul_eq_mul, WithZero.exp_nsmul, WithZero.exp_log hx]
  · exact (hf _).trans (by rw [hk c hc, one_pow])

theorem valuation_aeval_bound (ht : AlgebraicIndependent k t) {K : Type} [Field K] [Algebra k K] (z : Fin n → K)
    (hz : eval_eq_zero_of_mapped_theta_vanishing k z ≠ ⊥) : ∃ v : Place_1 k (fderiv_block_component k t), ∀ (P : MvPolynomial (Fin n) k) (a : fderiv_block_component k t), (a : Ω) = aeval t P →
      v.val a ≤ 1 ∧ (v.val a < 1 ↔ P ∈ eval_eq_zero_of_mapped_theta_vanishing k z) ∧
      ∀ μ : ℕ, v.domain_vector_condition a μ → MvPolynomial.map (algebraMap k K) P ∈ prime_ideal_matrix_lift z ^ μ := by
  let F := FractionRing (MvPolynomial (Fin n) K)
  let ψ : MvPolynomial (Fin n) k →+* Polynomial F := (Polynomial.mapRingHom (algebraMap _ F)).comp
    ((lie_representation_of_adjoint_generation z).toRingHom.comp (MvPolynomial.map (algebraMap k K)))
  let w := (Polynomial.idealX F).intValuation.comap ψ
  have h1 : ∀ (P) (μ : ℕ), w P ≤ WithZero.exp (-(μ : ℤ)) ↔ MvPolynomial.map (algebraMap k K) P ∈ prime_ideal_matrix_lift z ^ μ :=
    fun P μ => by
      rw [mem_ideal_pow_iff_le_valuation, ← Polynomial.map_dvd_map (algebraMap _ F) (IsFractionRing.injective _ F)
        (Polynomial.monic_X_pow μ), Polynomial.map_pow, Polynomial.map_X, ← Ideal.mem_span_singleton,
        ← Ideal.span_singleton_pow]
      exact (Polynomial.idealX F).intValuation_le_pow_iff_mem (ψ P) μ
  have h2 : ∀ P, w P < 1 ↔ P ∈ eval_eq_zero_of_mapped_theta_vanishing k z := fun P => by
    have h3 := (Polynomial.idealX F).intValuation_le_pow_iff_mem (ψ P) 1
    rw [pow_one, ← IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem] at h3
    refine h3.symm.trans ((h1 P 1).trans ?_)
    rw [pow_one, prime_ideal_matrix_lift, RingHom.mem_ker, eval_map, eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker]; rfl
  have h3 : ∀ P, w P ≤ 1 := fun P => (Polynomial.idealX F).intValuation_le_one _
  obtain ⟨w', h4⟩ := exists_eval_encoding ht w fun P hP => (Polynomial.idealX F).intValuation_ne_zero (ψ P) fun h0 => hP (by
    have h5 : lie_representation_of_adjoint_generation z (MvPolynomial.map (algebraMap k K) P) = 0 :=
      (Polynomial.map_eq_zero_iff (IsFractionRing.injective _ F)).1 h0
    have abv_100 := eval_lift_one z (MvPolynomial.map (algebraMap k K) P)
    rw [h5, Polynomial.eval_zero] at abv_100
    exact MvPolynomial.map_injective _ (algebraMap k K).injective (abv_100.symm.trans (map_zero _).symm))
  obtain ⟨P₀, h5, abv_100⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
  obtain ⟨v, e, he, wed_100⟩ := exists_place_of_nontrivial_valuation (k := k) w' (fun c hc => by
      rw [h4 (C c) _ (algHom_C _ _).symm]
      refine le_antisymm (h3 _) (not_lt.1 fun h => hc ?_)
      simpa [eval_eq_zero_of_mapped_theta_vanishing] using (h2 _).1 h) (a₀ := ⟨_, aeval_mem_block t P₀⟩)
    (fun h => abv_100 (ht ((congrArg Subtype.val h).trans (map_zero _).symm)))
    (by rw [h4 P₀ _ rfl]; exact ((h2 _).2 h5).ne)
  refine ⟨v, fun P a ha => ?_⟩
  have h7 := (wed_100 a).trans (h4 P a ha)
  have h_loc_9582 : v.val a ≤ 1 := (pow_le_one_iff_of_nonneg (by simp) he).1 (h7 ▸ h3 P)
  refine ⟨h_loc_9582, ?_, fun μ h => (h1 P μ).1 (h7 ▸ (pow_le_of_le_one (by simp) h_loc_9582 he).trans h)⟩
  rw [← h2, ← h7, pow_lt_one_iff_of_nonneg (by simp) he]

theorem exists_automorphisms_det_ne_zero (G : Subgroup (Ω ≃ₐ[k] Ω)) {r : ℕ} (a : Fin r → Ω) (ha : LinearIndependent (fixedField G) a) :
    ∃ σ : Fin r → Ω ≃ₐ[k] Ω, (∀ i, σ i ∈ G) ∧ (Matrix.of fun i j => σ i (a j)).det ≠ 0 := by
  classical
  have h1 := FixedPoints.linearIndependent_smul_of_linearIndependent G Ω (s := Finset.univ.image a) (by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact ha.linearIndepOn_id)
  have h2 : LinearIndependent Ω fun j (σ : G) => (σ : Ω ≃ₐ[k] Ω) (a j) :=
    LinearIndependent.comp h1 (fun j => ⟨a j, by simp⟩) fun i j h => ha.injective (congrArg Subtype.val h)
  obtain ⟨κ, s, -, h3, h4⟩ := exists_linearIndependent' Ω (flip fun j (σ : G) => (σ : Ω ≃ₐ[k] Ω) (a j))
  rw [span_flip_eq_top_iff_linearIndependent.2 h2] at h3
  let e : Fin r ≃ κ := (Pi.basisFun Ω (Fin r)).indexEquiv (Module.Basis.mk h4 h3.ge)
  refine ⟨fun i => s (e i), fun i => (s (e i)).2, ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  exact h4.comp e e.injective

theorem valuation_det_le_prod (O : ValuationSubring Ω) {r : ℕ} (A : Matrix (Fin r) (Fin r) Ω) (g : Fin r → O.ValueGroup)
    (h : ∀ i j, O.valuation (A i j) ≤ g j) : O.valuation A.det ≤ ∏ j, g j := by
  rw [Matrix.det_apply']
  refine O.valuation.map_sum_le fun s _ => ?_
  rw [map_mul, map_prod]
  exact (mul_le_mul' ((O.valuation_le_one_iff _).2 (_root_.intCast_mem O _))
    (Finset.prod_le_prod' fun j _ => h _ j)).trans (one_mul _).le

theorem valuation_det_le_mul_prod (Ψ : IntermediateField k Ω) (O O' : ValuationSubring Ω) (hO : ∀ c ∈ Ψ, c ∈ O' ↔ c ∈ O) {r : ℕ} [Fintype ι]
    (a : Fin r → Ω) (b : ι → Ω) (σ : Fin r → Ω ≃ₐ[k] Ω) (hσ : ∀ i, ∀ c ∈ Ψ, σ i c = c)
    (hb : ∀ j, b j ∈ Submodule.span Ψ (Set.range a)) (ha' : ∀ j, a j ∈ O')
    (hi : ∀ c : ι → Ψ, (∀ j, (c j : Ω) ∈ O') → O'.valuation (∑ j, c j * b j) < 1 → ∀ j, O'.valuation (c j : Ω) < 1)
    (γ : O.ValueGroup) (hγ : γ ≤ 1) (ha : ∀ i j, σ i (a j) ∈ O) (h_arg_7242 : ∀ i j, O.valuation (σ i (b j)) ≤ γ) :
    O.valuation (Matrix.of fun i j => σ i (a j)).det ≤ γ ^ Fintype.card ι := by
  classical
  let f : Fin r ⊕ ι → Ω := Sum.elim a b
  let A : (Fin r → Fin r ⊕ ι) → Matrix (Fin r) (Fin r) Ω := fun ψ => Matrix.of fun i j => σ i (f (ψ j))
  let lie_102 : (Fin r → Fin r ⊕ ι) → Finset (Fin r) := fun ψ => Finset.univ.filter fun p => (ψ p).isRight
  haveI : Nonempty (Fin r → Fin r ⊕ ι) := ⟨Sum.inl⟩
  obtain ⟨h_loc_16503, h₀⟩ := Finite.exists_max fun ψ => O.valuation (A ψ).det
  obtain ⟨ψ, h1, h2⟩ := Set.exists_max_image {ψ | ∀ ψ', O.valuation (A ψ').det ≤ O.valuation (A ψ).det}
    (fun ψ => (lie_102 ψ).card) (Set.toFinite _) ⟨h_loc_16503, h₀⟩
  refine (h1 Sum.inl).trans ?_
  by_cases hd : (A ψ).det = 0
  · simp [hd]
  have coefficient_linear_map_3 : ∀ (c : Fin r → Ψ) (i), σ i (∑ p, c p • f (ψ p)) = ∑ p, (c p : Ω) • A ψ i p := fun c i => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    show σ i ((c p : Ω) * f (ψ p)) = (c p : Ω) * σ i (f (ψ p))
    rw [map_mul, hσ i _ (c p).2]
  have hli : LinearIndependent Ψ (f ∘ ψ) := Fintype.linearIndependent_iff.2 fun c hc p => by
    have := Matrix.eq_zero_of_mulVec_eq_zero hd (v := fun p => (c p : Ω)) (funext fun i => by
      have h3 := coefficient_linear_map_3 c i
      rw [show ∑ p, c p • f (ψ p) = 0 from hc, map_zero] at h3
      rw [Pi.zero_apply, h3]
      simp only [Matrix.mulVec, dotProduct, smul_eq_mul, mul_comm])
    exact Subtype.ext (congrFun this p)
  have commuting_matrix_polynomial_relation : Submodule.span Ψ (Set.range (f ∘ ψ)) = Submodule.span Ψ (Set.range a) := by
    haveI := FiniteDimensional.span_of_finite Ψ (Set.finite_range a)
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨p, rfl⟩
      show f (ψ p) ∈ _
      rcases ψ p with j | j
      · exact Submodule.subset_span ⟨j, rfl⟩
      · exact hb j
    · rw [finrank_span_eq_card hli]; exact finrank_range_le_card a
  have hsurj : ∀ j, ∃ p, ψ p = .inr j := fun j => by
    by_contra hj
    push Not at hj
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ψ).1 (commuting_matrix_polynomial_relation ▸ hb j)
    have hc' : ∑ p, c p • f (ψ p) = b j := hc
    have h3 : ∀ p, O.valuation (A (Function.update ψ p (.inr j))).det =
        O.valuation (c p : Ω) * O.valuation (A ψ).det := fun p => by
      rw [← map_mul, ← smul_eq_mul, ← Matrix.det_updateCol_sum (A ψ) p fun p => (c p : Ω)]
      congr 2
      ext i q
      by_cases hq : q = p
      · rw [hq, Matrix.updateCol_self, ← coefficient_linear_map_3, hc']; simp [A, f]
      · rw [Matrix.updateCol_ne hq]; simp [A, hq]
    have hpos : 0 < O.valuation (A ψ).det := (Valuation.pos_iff _).2 hd
    have h4 : ∀ p, O.valuation (c p : Ω) ≤ 1 := fun p => (mul_le_iff_le_one_left hpos).1 (h3 p ▸ h1 _)
    have h5 : ∀ p x, ψ p = .inl x → O'.valuation (c p : Ω) < 1 := fun p x hx => by
      have abv_100 : O.valuation (c p : Ω) < 1 := lt_of_le_of_ne (h4 p) fun h7 => by
        refine absurd (h2 (Function.update ψ p (.inr j)) fun ψ' => by rw [h3, h7, one_mul]; exact h1 ψ')
          (not_le.2 (Finset.card_lt_card ⟨fun q hq => ?_, fun hq => ?_⟩))
        · by_cases h_loc_9582 : q = p
          · simp [lie_102, h_loc_9582]
          · simpa [lie_102, h_loc_9582] using hq
        · have := hq (show p ∈ lie_102 _ by simp [lie_102])
          simp [lie_102, hx] at this
      rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at abv_100 ⊢
      rwa [hO _ (inv_mem (c p).2)]
    have abv_100 := hi (fun j' => (if j' = j then 1 else 0) - ∑ p, if ψ p = .inr j' then c p else 0) (fun j' => by
      push_cast
      refine sub_mem ?_ (sum_mem fun p _ => ?_) <;> split_ifs
      · exact one_mem _
      · exact zero_mem _
      · exact (hO _ (c p).2).2 ((O.valuation_le_one_iff _).1 (h4 p))
      · exact zero_mem _) (by
      have h7 : ∑ j', (((if j' = j then 1 else 0) - ∑ p, if ψ p = .inr j' then c p else 0 : Ψ) : Ω) * b j' =
          ∑ p, ((c p : Ω) * f (ψ p) - ∑ j', if ψ p = .inr j' then (c p : Ω) * b j' else 0) := by
        rw [Finset.sum_sub_distrib, Finset.sum_comm, show ∑ p, (c p : Ω) * f (ψ p) = b j from hc']
        push_cast
        simp [sub_mul, Finset.sum_mul, apply_ite Subtype.val]
      rw [h7]
      refine O'.valuation.map_sum_lt one_ne_zero fun p _ => ?_
      rcases hp : ψ p with x | x
      · simp only [reduceCtorEq, if_false, Finset.sum_const_zero, sub_zero, map_mul]
        exact mul_lt_one_of_lt_of_le (h5 p x hp) ((O'.valuation_le_one_iff _).2 (ha' x))
      · simp [f]) j
    simp [hj] at abv_100
  choose q hq using hsurj
  have h3 : Fintype.card ι ≤ (lie_102 ψ).card := Finset.card_le_card_of_injOn q (fun j _ => by simp [lie_102, hq])
    fun i _ j _ h => Sum.inr_injective ((hq i).symm.trans (h ▸ hq j))
  refine (valuation_det_le_prod O _ (fun p => if (ψ p).isRight then γ else 1) fun i p => ?_).trans ?_
  · show O.valuation (σ i (f (ψ p))) ≤ _
    rcases ψ p with x | x
    · exact (O.valuation_le_one_iff _).2 (ha i x)
    · exact h_arg_7242 i x
  · rw [← Finset.prod_filter, Finset.prod_const]
    exact pow_le_pow_right_of_le_one' hγ h3

theorem residue_independence_iff (Ψ : IntermediateField k Ω) (O : ValuationSubring Ω) (e : O.comap (algebraMap Ψ Ω) →+* O)
    (he : ∀ c, (e c : Ω) = ((c : Ψ) : Ω)) (x : ι → O) : valuation_subring_coordinate_condition O Ψ (fun a => (x a : Ω)) ↔
      AlgebraicIndependent ((IsLocalRing.residue O).comp e).range fun a => IsLocalRing.residue O (x a) := by
  set j := (IsLocalRing.residue O).comp e with hj
  have h1 : ∀ P : MvPolynomial ι (O.comap (algebraMap Ψ Ω)),
      O.valuation (aeval (fun a => (x a : Ω)) (MvPolynomial.map (O.comap (algebraMap Ψ Ω)).subtype P)) < 1 ↔
        aeval (fun a => IsLocalRing.residue O (x a)) (MvPolynomial.map j.rangeRestrict P) = 0 := fun P => by
    have h2 : aeval (fun a => (x a : Ω)) (MvPolynomial.map (O.comap (algebraMap Ψ Ω)).subtype P) =
        O.subtype (eval₂ e x P) := by
      rw [aeval_def, eval₂_map, eval₂_comp_left]
      congr 1
      exact RingHom.ext fun c => (he c).symm
    have h3 : aeval (fun a => IsLocalRing.residue O (x a)) (MvPolynomial.map j.rangeRestrict P) =
        IsLocalRing.residue O (eval₂ e x P) := by
      rw [aeval_def, eval₂_map, eval₂_comp_left]; rfl
    rw [h2, h3, IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff]; rfl
  have h2 : ∀ P : MvPolynomial ι (O.comap (algebraMap Ψ Ω)),
      (∀ α, O.valuation ((MvPolynomial.map (O.comap (algebraMap Ψ Ω)).subtype P).coeff α : Ω) < 1) ↔
        MvPolynomial.map j.rangeRestrict P = 0 := fun P => by
    rw [MvPolynomial.ext_iff]
    refine forall_congr' fun α => ?_
    rw [coeff_map, coeff_map, Subtype.ext_iff]
    show _ ↔ IsLocalRing.residue O (e (P.coeff α)) = 0
    rw [IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, he]; rfl
  rw [algebraicIndependent_iff]
  refine ⟨fun h Q hQ => ?_, fun h P hP hP' => ?_⟩
  · obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective _ j.rangeRestrict_surjective Q
    exact (h2 P).1 (h _ (fun α => by rw [coeff_map]; exact (P.coeff α).2) ((h1 P).2 hQ))
  · obtain ⟨P, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := (O.comap (algebraMap Ψ Ω)).subtype) (x := P)).2
      fun c hc => by
        obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 hc
        exact ⟨⟨_, hP α⟩, rfl⟩
    exact (h2 P).2 (h _ ((h1 P).1 hP'))

theorem exists_independent_subfamily {κ : Type} [Field κ] (R : Subring κ) {m : ℕ} {x : Fin m → κ} (t : Fin n → κ)
    (h1 : AlgebraicIndependent R x) (h : ∀ a, IsIntegral (Algebra.adjoin R (Set.range t)) (x a)) :
    ∃ s : Fin m → Fin n, AlgebraicIndependent R (t ∘ s) := by
  haveI : FaithfulSMul R κ := (faithfulSMul_iff_algebraMap_injective R κ).2 Subtype.val_injective
  have h2 : Set.range x ⊆ (AlgebraicIndependent.matroid R κ).closure (Set.range t) := by
    rintro _ ⟨a, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact (h a).isAlgebraic
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid R κ).exists_isBasis' (Set.range t)
  have h3 := Matroid.Indep.encard_le_eRk_of_subset (M := AlgebraicIndependent.matroid R κ) h1.to_subtype_range h2
  rw [Matroid.eRk_closure_eq, ← hB.encard_eq_eRk] at h3
  obtain ⟨f, hf, hf'⟩ := (Set.finite_range _).exists_injOn_of_encard_le h3
  choose s hs using fun a : Fin m => hB.subset (hf ⟨a, rfl⟩)
  have h4 : AlgebraicIndependent R fun b : B => (b : κ) := hB.indep
  have h5 := h4.comp (fun a : Fin m => ⟨f _, hf ⟨a, rfl⟩⟩) fun a b hab =>
    h1.injective (hf' ⟨a, rfl⟩ ⟨b, rfl⟩ (congrArg Subtype.val hab))
  exact ⟨s, (funext hs : t ∘ s = _) ▸ h5⟩

theorem exists_valuation_compatible_subtuple (Ψ : IntermediateField k Ω) {O : ValuationSubring Ω} (hO : Over k O) (h_mem_1748 : ∀ i, t i ∈ O) {m : ℕ}
    (x : Fin m → Ω) (hx : ∀ a, IsIntegral (weierstrass_invariants_and_torsion_mem k t) (x a)) (h : valuation_subring_coordinate_condition O Ψ x) :
    ∃ s : Fin m → Fin n, valuation_subring_coordinate_condition O Ψ (t ∘ s) := by
  let e : O.comap (algebraMap Ψ Ω) →+* O :=
    ((algebraMap Ψ Ω).comp (O.comap (algebraMap Ψ Ω)).subtype).codRestrict O fun c => c.2
  let R := ((IsLocalRing.residue O).comp e).range
  let h_mem_716 : Fin n → O := fun i => ⟨t i, h_mem_1748 i⟩
  let mem_valuation_subring : Fin m → O := fun a => ⟨x a, mem_valuation_subring_of_integral hO h_mem_1748 (hx a)⟩
  let tb := fun i => IsLocalRing.residue O (h_mem_716 i)
  have h1 : AlgebraicIndependent R fun a => IsLocalRing.residue O (mem_valuation_subring a) := (residue_independence_iff Ψ O e (fun _ => rfl) mem_valuation_subring).1 h
  obtain ⟨s, hs⟩ := exists_independent_subfamily R tb h1 fun a => by
    obtain ⟨p, hp, hp'⟩ := hx a
    let g : weierstrass_invariants_and_torsion_mem k t →+* O := (weierstrass_invariants_and_torsion_mem k t).val.toRingHom.codRestrict O fun c => mem_valuation_subring_of_integral hO h_mem_1748 (integral_over_invariant_ring c.2)
    have hg : ∀ c, ((IsLocalRing.residue O).comp g) c ∈ Algebra.adjoin R (Set.range tb) := by
      rintro ⟨c, hc⟩
      refine Algebra.adjoin_induction (p := fun c hc => ((IsLocalRing.residue O).comp g) ⟨c, hc⟩ ∈
        Algebra.adjoin R (Set.range tb)) ?_ ?_ ?_ ?_ hc
      · rintro _ ⟨i, rfl⟩; exact Algebra.subset_adjoin ⟨i, rfl⟩
      · exact fun c => Subalgebra.algebraMap_mem _ (⟨_, ⟨algebraMap k Ψ c, hO c⟩, rfl⟩ : R)
      · exact fun a b ha hb h1 h2 => (map_add ((IsLocalRing.residue O).comp g) ⟨a, ha⟩ ⟨b, hb⟩).symm ▸ add_mem h1 h2
      · exact fun a b ha hb h1 h2 => (map_mul ((IsLocalRing.residue O).comp g) ⟨a, ha⟩ ⟨b, hb⟩).symm ▸ mul_mem h1 h2
    have h3 : p.eval₂ g (mem_valuation_subring a) = 0 := Subtype.ext ((Polynomial.hom_eval₂ p g O.subtype (mem_valuation_subring a)).trans hp')
    refine ⟨p.map (((IsLocalRing.residue O).comp g).codRestrict _ hg), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact (Polynomial.hom_eval₂ p g (IsLocalRing.residue O) (mem_valuation_subring a)).symm.trans (by rw [h3, map_zero])
  exact ⟨s, (residue_independence_iff Ψ O e (fun _ => rfl) (h_mem_716 ∘ s)).2 hs⟩

theorem valuation_of_integral_polynomial_sum (Ψ : IntermediateField k Ω) {O : ValuationSubring Ω} {m : ℕ} {x : Fin m → Ω} (h : valuation_subring_coordinate_condition O Ψ x)
    (E : ℕ) {η : Ω} (hη : O.valuation η = 1) (c : (Fin m → Fin E) → Ψ) (hc : ∀ α, (c α : Ω) ∈ O)
    (h1 : O.valuation (∑ α, c α * (η * ∏ a, x a ^ (α a : ℕ))) < 1) (α) : O.valuation (c α : Ω) < 1 := by
  classical
  let e : (Fin m → Fin E) → Fin m →₀ ℕ := fun α => Finsupp.equivFunOnFinite.symm fun a => α a
  have he : Function.Injective e := fun α β hab => funext fun a => Fin.ext (DFunLike.congr_fun hab a)
  have h2 := h (∑ β, monomial (e β) (c β)) (fun β => by
    rw [coeff_sum]
    push_cast
    refine sum_mem fun γ _ => ?_
    rw [coeff_monomial]
    split_ifs
    · exact hc γ
    · exact zero_mem _) (by
    rw [← one_mul (O.valuation _), ← hη, ← map_mul, hη, map_sum, Finset.mul_sum]
    convert h1 using 3 with β
    rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, mul_left_comm]
    rfl) (e α)
  simpa [coeff_sum, coeff_monomial, he.eq_iff] using h2

theorem valuation_constant_coeff_le_root {t : ι → Ω} {O : ValuationSubring Ω} (hO : Over k O) (ht : ∀ i, t i ∈ O)
    {Q : Polynomial (MvPolynomial ι k)} {a : Ω} (ha : a ∈ O) (h : (is_term_eval_section t Q).eval a = 0) :
    O.valuation (aeval t (Q.coeff 0)) ≤ O.valuation a := by
  have h1 : (is_term_eval_section t Q.divX).eval a ∈ O := by
    rw [Polynomial.eval_eq_sum_range]
    refine sum_mem fun j _ => mul_mem ?_ (pow_mem ha _)
    rw [is_term_eval_section, Polynomial.coeff_map]
    exact mem_valuation_subring_of_integral hO ht (integral_aeval_of_invariants t _)
  rw [← Q.X_mul_divX_add, is_term_eval_section, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at h
  rw [show aeval t (Q.coeff 0) = _ from eq_neg_of_add_eq_zero_right h, Valuation.map_neg, map_mul]
  exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 h1)

theorem minimal_degree_bound_specialization [IsAlgClosed Ω] (ht : AlgebraicIndependent k t) (ha : Algebra.IsAlgebraic (fderiv_block_component k t) Ω)
    (E : IntermediateField k Ω) (hE : fderiv_block_component k t ≤ E) (a₀ : ℕ) (h₀ : ∀ b ∈ E, (minpoly (fderiv_block_component k t) b).natDegree ≤ a₀) {γ : Ω}
    (hγ : γ ≠ 0) {H : ℕ} (h : ∀ τ : Ω ≃ₐ[k] Ω, (∀ i, τ (t i) = t i) → has_normalized_inverse_data k t (τ γ) H) :
    ∃ (α : ℕ) (Φ : MvPolynomial (Fin n) k), 0 < α ∧ Φ ≠ 0 ∧ Φ.totalDegree ≤ a₀ * α * H ∧
      ∀ (O : ValuationSubring Ω) (ε : O.ValueGroup), Over k O → (∀ i, t i ∈ O) →
        (∀ τ : Ω ≃ₐ[k] Ω, (∀ b ∈ E, τ b = b) → O.valuation (τ γ) ≤ ε) → O.valuation (aeval t Φ) ≤ ε ^ α := by
  have hle_121 := algebraic_of_intermediate_field_le hE ha
  have hi : IsIntegral E γ := (hle_121.isAlgebraic γ).isIntegral
  have hm := (minpoly.monic hi).map (algebraMap E Ω)
  set s := ((minpoly E γ).map (algebraMap E Ω)).roots with hs
  have h1 : s.prod ∈ E := by
    have h2 := (IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic hm
    rw [Polynomial.coeff_map, eq_comm, ← eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))] at h2
    rw [h2]
    exact mul_mem (inv_mem (pow_mem (neg_mem (one_mem E)) _)) (Subtype.property _)
  have h2 : s.prod ≠ 0 := Multiset.prod_ne_zero fun h0 => by
    obtain ⟨τ, -, h3⟩ := exists_aut_of_mem_minpoly_roots hle_121 h0
    exact hγ ((map_eq_zero τ).1 h3)
  have h3 : ∀ (O : ValuationSubring Ω) (ε : O.ValueGroup) (ρ : Ω ≃ₐ[k] Ω),
      (∀ τ : Ω ≃ₐ[k] Ω, (∀ b ∈ E, τ b = b) → O.valuation (ρ (τ γ)) ≤ ε) → O.valuation (ρ s.prod) ≤ ε ^ s.card := by
    intro O ε ρ H
    rw [map_multiset_prod, map_multiset_prod, Multiset.map_map, ← Multiset.card_map (O.valuation ∘ ρ) s]
    refine Multiset.prod_le_pow_card _ _ fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨τ, h4, rfl⟩ := exists_aut_of_mem_minpoly_roots hle_121 hr
    exact H τ h4
  have h4 : ∀ ρ : Ω ≃ₐ[k] Ω, (∀ i, ρ (t i) = t i) → has_normalized_inverse_data k t (ρ s.prod) (H * s.card) := fun ρ hρ O hO => by
    rw [pow_mul]
    exact h3 O _ ρ fun τ hτ => h (τ.trans ρ) (fun i => by
      rw [AlgEquiv.trans_apply, hτ _ (hE (mem_derivative_block t i)), hρ]) O hO
  obtain ⟨χ, h5, abv_100, h7⟩ := exists_polynomial_of_conjugate_bound ht ha h4
  have h_loc_9582 := (h7 χ).2 dvd_rfl
  refine ⟨s.card, χ.coeff 0, ?_, fun h0 => ?_, (abv_100 0).trans ?_, fun O ε hO h_mem_1748 H => ?_⟩
  · rw [hs, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, Polynomial.natDegree_map]
    exact minpoly.natDegree_pos hi
  · obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.2 h0
    have h_ne_zero_368 : Q ≠ 0 := fun h => h5.ne_zero (by rw [hQ, h, mul_zero])
    rw [hQ, is_term_eval_section, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X] at h_loc_9582
    have := Polynomial.natDegree_le_of_dvd ((h7 Q).1 ((mul_eq_zero.1 h_loc_9582).resolve_left h2)) h_ne_zero_368
    rw [hQ, Polynomial.natDegree_X_mul h_ne_zero_368] at this
    omega
  · exact (Nat.mul_le_mul_left _ (h₀ _ h1)).trans (le_of_eq (by ring))
  · exact (valuation_constant_coeff_le_root hO h_mem_1748 (mem_valuation_subring_of_normalized_inverse (h4 1 fun _ => rfl) hO h_mem_1748) h_loc_9582).trans (h3 O ε 1 H)


section sys
variable [IsAlgClosed k] {S : BigradedVariableIdeal k} {y : S.ι → Ω}
omit [IsAlgClosed k] in
theorem aeval_iterate_substitution (i : ℕ) (h : S.R) : ∀ w : S.ι → Ω, aeval w ((bind₁ S.F)^[i] h) = aeval (S.cont_diff_at_complex_linear_apply^[i] w) h := by
  induction i with
  | zero => intro w; rfl
  | succ i ih => intro w; rw [Function.iterate_succ_apply', aeval_bind₁, Function.iterate_succ_apply, ← ih]; rfl

theorem degree_condition_iterate {h : S.R} {H : ℕ} (hh : S.complex_polynomial_ideal_degree_condition h H) (i : ℕ) : S.complex_polynomial_ideal_degree_condition ((bind₁ S.F)^[i] h) (S.d ^ i * H) := by
  intro Ω _ _ y O hO hy
  rw [aeval_iterate_substitution, pow_mul]
  exact (hh Ω _ O hO (iterate_satisfies_evaluation_condition hy i)).trans (le_of_eq (congrArg (· ^ H) (sup_valuation_iterate hy hO i)))

omit [IsAlgClosed k] in
theorem valuation_coordinate_le_max (O : ValuationSubring Ω) (y : S.ι → Ω) (j) :
    O.valuation (y (.inl j)) ≤ max 1 (sup_coordinate_valuation O fun i => y (.inl i)) :=
  le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ j))

theorem exists_bounded_characteristic_polynomial (S : BigradedVariableIdeal k) : ∃ a : ℕ, ∀ (g : S.R) (H : ℕ), S.complex_polynomial_ideal_degree_condition g H →
    ∃ χ : Polynomial (MvPolynomial (Fin S.n) k), (∀ j, (χ.coeff j).totalDegree ≤ a * H) ∧
      ∀ (K : Type) [Field K] [Algebra k K] [IsAlgClosed K] (x : Fin S.n → K) (c : K),
        (is_term_eval_section x χ).eval c = 0 ↔ ∃ w, S.power_series_evaluation_condition w ∧ S.field_range_le_of_ratios_generate w = x ∧ aeval w g = c := by
  obtain ⟨Ω, _, _, _, y, hy, ha⟩ := exists_generic_algebraic_point S
  have hon := evaluation_of_general_position hy
  obtain ⟨a, h0⟩ := exists_uniform_minpoly_degree_bound hon
  refine ⟨a, fun g H hg => ?_⟩
  obtain ⟨χ, -, h2, h3⟩ := exists_polynomial_of_conjugate_bound (algebraic_independent_of_general_position hy) (algebraic_over_coordinate_field (coordinate_is_integral hon) ha) (β := aeval y g) (H := H)
    fun τ hτ O hO => by
      have := hg Ω _ O hO (evaluation_condition_map hon τ)
      rwa [← derivation_aeval_eq_sum, show (fun i => (τ ∘ y) (.inl i)) = S.field_range_le_of_ratios_generate y from funext hτ] at this
  refine ⟨χ, fun j => (h2 j).trans ((Nat.mul_le_mul_left _ (h0 _ (aeval_mem_block y g))).trans (mul_comm _ _).le),
    fun K _ _ _ x c => ⟨fun hc => ?_, ?_⟩⟩
  · let π := Polynomial.eval₂RingHom (aeval (S.field_range_le_of_ratios_generate y) : MvPolynomial (Fin S.n) k →ₐ[k] Ω).toRingHom (aeval y g)
    let π' := Polynomial.eval₂RingHom (aeval x : MvPolynomial (Fin S.n) k →ₐ[k] K).toRingHom c
    have hk : RingHom.ker π.rangeRestrict ≤ RingHom.ker π' := fun Q hQ => by
      obtain ⟨Q', rfl⟩ := (h3 Q).1 ((Polynomial.eval_map _ _).trans (congrArg Subtype.val hQ))
      rw [RingHom.mem_ker, map_mul, show π' χ = 0 from (Polynomial.eval_map _ _).symm.trans hc, zero_mul]
    obtain ⟨O, h4, ξ, h5, -⟩ := exists_residue_map π.range
      (π.rangeRestrict.liftOfSurjective π.rangeRestrict_surjective ⟨π', hk⟩)
    have abv_100 : ∀ (Q) (b : O), (b : Ω) = π Q → ξ b = π' Q := fun Q b hb => by
      rw [show b = ⟨π.rangeRestrict Q, h4 (π.rangeRestrict Q).2⟩ from Subtype.ext hb, h5]
      exact π.rangeRestrict.liftOfRightInverse_comp_apply _ _ ⟨π', hk⟩ Q
    have hO : Over k O := fun c => h4 ⟨Polynomial.C (C c), by simp [π]⟩
    have h_mem_1530 : ∀ j, y j ∈ O := fun j => mem_valuation_subring_of_integral hO
      (fun i => h4 ⟨Polynomial.C (X i), by simp [π]⟩) (coordinate_is_integral hon j)
    let ψ : S.R →+* O := (aeval y : S.R →ₐ[k] Ω).toRingHom.codRestrict O fun P =>
      mem_valuation_subring_of_integral hO h_mem_1530 (integral_aeval_of_invariants y P)
    have h7 : (aeval fun j => ξ (ψ (X j)) : S.R →ₐ[k] K).toRingHom = ξ.comp ψ := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) fun j => aeval_X _ j
      rw [RingHom.comp_apply, abv_100 (Polynomial.C (C c)) _ (by simp [π, ψ])]
      simp [π']
    refine ⟨fun j => ξ (ψ (X j)), fun P hP => (DFunLike.congr_fun h7 P).trans ?_, funext fun i => ?_,
      (DFunLike.congr_fun h7 g).trans ?_⟩
    · rw [RingHom.comp_apply, show ψ P = 0 from Subtype.ext (hon hP), map_zero]
    · exact (abv_100 (Polynomial.C (X i)) _ (by simp [π, ψ, BigradedVariableIdeal.field_range_le_of_ratios_generate])).trans (by simp [π'])
    · exact (abv_100 Polynomial.X _ (by simp [π, ψ])).trans (by simp [π'])
  · have exi_115 : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω),
        aeval y (χ.eval₂ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom g) = (is_term_eval_section (S.field_range_le_of_ratios_generate y) χ).eval (aeval y g) :=
      fun Ω _ _ y => by
        have := Polynomial.hom_eval₂ χ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom (aeval y : S.R →ₐ[k] Ω).toRingHom g
        rw [is_term_eval_section, Polynomial.eval_map]
        refine this.trans ?_
        congr 1
        exact RingHom.ext fun P => aeval_rename _ _ P
    rintro ⟨w, hw, rfl, rfl⟩
    rw [← exi_115]
    refine hw (hy.le ?_)
    exact (exi_115 Ω y).trans ((h3 χ).2 dvd_rfl)

theorem mat_100 (S : BigradedVariableIdeal k) : ∃ a : ℕ, ∀ (K : Type) [Field K] [Algebra k K] [IsAlgClosed K] (z : S.ι → K) (i : ℕ),
    CutOutInWeight_1 (S.field_range_le_of_ratios_generate '' {w | S.power_series_evaluation_condition w ∧ S.cont_diff_at_complex_linear_apply^[i] w = z}) (a * S.d ^ i) := by
  classical
  obtain ⟨a, ha⟩ := exists_bounded_characteristic_polynomial S
  obtain ⟨C₀, hC⟩ := fiber_finite_and_card_le S
  refine ⟨a, fun K _ _ _ z i => (((hC K (S.field_range_le_of_ratios_generate z)).1.biUnion fun w' _ => S.exists_finite_field_parameters i w').image S.field_range_le_of_ratios_generate).subset
    fun x hx => ?_⟩
  haveI := (hC K x).1.to_subtype
  obtain ⟨w, hw⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := fun w : {w | S.power_series_evaluation_condition w ∧ S.field_range_le_of_ratios_generate w = x} =>
      LinearMap.ker (Fintype.linearCombination k fun j => S.field_range_le_of_ratios_generate (S.cont_diff_at_complex_linear_apply^[i] w.1) j - S.field_range_le_of_ratios_generate z j))
    (Set.eq_univ_of_forall fun l => Set.mem_iUnion.2 (by
      let h : S.R := ∑ j, l j • X (.inl j)
      have hh : S.complex_polynomial_ideal_degree_condition h 1 := fun Ω _ _ y O hO _ => by
        rw [pow_one, map_sum]
        refine O.valuation.map_sum_le fun j _ => ?_
        rw [map_smul, aeval_X, Algebra.smul_def, map_mul]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO _))).trans (valuation_coordinate_le_max O y j)
      obtain ⟨χ, h1, h2⟩ := ha _ _ (degree_condition_iterate hh i)
      have h3 : ∀ x' : Fin S.n → K, eval x' (χ.eval₂ (MvPolynomial.map (algebraMap k K)) (C (aeval z h))) =
          (is_term_eval_section x' χ).eval (aeval z h) := fun x' => by
        rw [Polynomial.hom_eval₂, eval_C, is_term_eval_section, Polynomial.eval_map]
        congr 1
        exact RingHom.ext fun P => eval_map _ _ P
      obtain ⟨w, h4, h5, abv_100⟩ := (h2 K x _).1 ((h3 x).symm.trans (hx _ (by
        rw [Polynomial.eval₂_eq_sum_range]
        refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
        rw [← C_pow, totalDegree_C, add_zero, ← mul_one (S.d ^ i)]
        exact le_trans (Finset.sup_mono (support_map_subset _ _)) (h1 j)) (by
        rintro _ ⟨w, ⟨h4, h5⟩, rfl⟩
        rw [h3, h2]
        exact ⟨w, h4, rfl, by rw [aeval_iterate_substitution, h5]⟩)))
      refine ⟨⟨w, h4, h5⟩, ?_⟩
      rw [aeval_iterate_substitution, ← sub_eq_zero] at abv_100
      simpa [h, Fintype.linearCombination_apply, smul_sub, BigradedVariableIdeal.field_range_le_of_ratios_generate] using abv_100))
  refine ⟨w, Set.mem_biUnion (x := S.cont_diff_at_complex_linear_apply^[i] w.1) ⟨iterate_satisfies_evaluation_condition w.2.1 i, funext fun j => ?_⟩ ⟨w.2.1, rfl⟩, w.2.2⟩
  have := Submodule.eq_top_iff'.1 hw (Pi.single j 1)
  rwa [LinearMap.mem_ker, Fintype.linearCombination_apply_single, one_smul, sub_eq_zero] at this

theorem exists_place_of_general_position [IsAlgClosed Ω] (h : S.GeneralPosition_1 y) (ha : Algebra.IsAlgebraic (S.exists_bounded_conjugate_fields y) Ω) {K : Type} [Field K]
    [Algebra k K] {z : S.ι → K} (hz : S.power_series_evaluation_condition z) (hz' : ¬ S.GeneralPosition_1 z) :
    ∃ (O : ValuationSubring Ω) (v : Place_1 k (fderiv_block_component k (S.field_range_le_of_ratios_generate y))), valuation_relation_condition O y (eval_eq_zero_of_mapped_theta_vanishing k z) ∧
      O.comap (algebraMap (fderiv_block_component k (S.field_range_le_of_ratios_generate y)) Ω) = place_valuation_subring v ∧ ∀ (P : MvPolynomial (Fin S.n) k) (μ : ℕ),
        O.valuation (aeval (S.field_range_le_of_ratios_generate y) P) ≤ O.valuation (v.eventually_norm_sub_fderiv_le_second_variable : Ω) ^ μ →
          MvPolynomial.map (algebraMap k K) P ∈ prime_ideal_matrix_lift (S.field_range_le_of_ratios_generate z) ^ μ := by
  have hon := evaluation_of_general_position h
  obtain ⟨O₁, h1⟩ := exists_valuation_relation_1 y (D := eval_eq_zero_of_mapped_theta_vanishing k z) (RingHom.ker_isPrime _) (h.le.trans hz)
  have h2 : valuation_relation_condition O₁ (S.field_range_le_of_ratios_generate y) (eval_eq_zero_of_mapped_theta_vanishing k (S.field_range_le_of_ratios_generate z)) := ⟨h1.1, fun i => h1.2.1 _, fun P => by
    have := h1.2.2 (rename Sum.inl P)
    rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, aeval_rename, aeval_rename] at this
    exact this⟩
  have h3 : eval_eq_zero_of_mapped_theta_vanishing k (S.field_range_le_of_ratios_generate z) ≠ ⊥ := fun h0 => hz' (le_antisymm (fun g hg => ?_) hz)
  swap
  · rw [← h]
    by_contra eva_108
    have hi := integral_over_generated_ring (coordinate_is_integral hon) (integral_aeval_of_invariants y g)
    obtain ⟨p, hp, hp'⟩ := id hi
    obtain ⟨χ, a1, a2⟩ := exists_section_of_polynomial hp
    obtain ⟨Q, a3, le_one_sub_inv_mul⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd χ a1.ne_zero 0
    rw [map_zero, sub_zero] at a3 le_one_sub_inv_mul
    rw [← Polynomial.eval_map, ← a2, a3, is_term_eval_section, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hp'
    have iterate_two_pow_le_ack := (valuation_constant_coeff_le_root h2.1 h2.2.1 (mem_valuation_subring_of_integral h2.1 h2.2.1 hi)
      ((mul_eq_zero.1 hp').resolve_left (pow_ne_zero _ eva_108))).trans_lt ((h1.2.2 g).1 hg)
    rw [← h2.2.2, h0] at iterate_two_pow_le_ack
    exact le_one_sub_inv_mul (Polynomial.X_dvd_iff.2 iterate_two_pow_le_ack)
  obtain ⟨v, wed_100⟩ := valuation_aeval_bound (algebraic_independent_of_general_position h) (S.field_range_le_of_ratios_generate z) h3
  obtain ⟨h_loc_21430, h4⟩ := specialization_comparison (algebraMap (fderiv_block_component k (S.field_range_le_of_ratios_generate y)) Ω) (place_valuation_subring v)
  have h5 : ∀ P : MvPolynomial (Fin S.n) k, aeval (S.field_range_le_of_ratios_generate y) P ∈ h_loc_21430 := fun P => by
    have : (⟨_, aeval_mem_block (S.field_range_le_of_ratios_generate y) P⟩ : fderiv_block_component k (S.field_range_le_of_ratios_generate y)) ∈ place_valuation_subring v := (wed_100 P _ rfl).1
    rw [← h4] at this
    exact this
  have abv_100 : valuation_relation_condition h_loc_21430 (S.field_range_le_of_ratios_generate y) (eval_eq_zero_of_mapped_theta_vanishing k (S.field_range_le_of_ratios_generate z)) := ⟨fun c => by simpa using h5 (C c), fun i => by simpa using h5 (X i),
    fun P => by
      have := valuation_le_iff_restrict h4 1 ⟨_, aeval_mem_block (S.field_range_le_of_ratios_generate y) P⟩
      rw [OneMemClass.coe_one, map_one, map_one] at this
      rw [← (wed_100 P ⟨_, aeval_mem_block (S.field_range_le_of_ratios_generate y) P⟩ rfl).2.1, ← not_le, ← this, not_le]⟩
  obtain ⟨τ, h7, h_loc_9582⟩ := exists_valuation_conjugacy (algebraic_over_coordinate_field (coordinate_is_integral hon) ha) (integrally_closed_of_algebraic_independent (algebraic_independent_of_general_position h)) abv_100 h2
  have h_loc_102 : (h_loc_21430.comap (τ : Ω →+* Ω)).comap (algebraMap (fderiv_block_component k (S.field_range_le_of_ratios_generate y)) Ω) = place_valuation_subring v := by
    rw [← h4]; ext x
    show τ x ∈ h_loc_21430 ↔ (x : Ω) ∈ h_loc_21430
    rw [fixed_of_mem_generated_field h7 x.2]
  refine ⟨h_loc_21430.comap (τ : Ω →+* Ω), v, ⟨fun c => ?_, fun j => ?_, fun P => ?_⟩, h_loc_102, fun P μ hP => ?_⟩
  · show τ (algebraMap k Ω c) ∈ h_loc_21430
    rw [τ.commutes]; exact abv_100.1 c
  · exact mem_valuation_subring_of_integral (O := h_loc_21430) abv_100.1 abv_100.2.1 (integral_adjoin_map h7 (coordinate_is_integral hon j))
  · rw [comap_valuation_lt_one_iff_map_lt_one_1, h1.2.2]
    exact h_loc_9582 _ (integral_over_generated_ring (coordinate_is_integral hon) (integral_aeval_of_invariants y P))
  · refine (wed_100 P ⟨_, aeval_mem_block (S.field_range_le_of_ratios_generate y) P⟩ rfl).2.2 μ ?_
    rw [← map_pow] at hP
    refine ((valuation_le_iff_restrict h_loc_102 ⟨_, aeval_mem_block (S.field_range_le_of_ratios_generate y) P⟩ (v.eventually_norm_sub_fderiv_le_second_variable ^ μ)).1 hP).trans ?_
    simpa [Place_1.domain_vector_condition] using (v.valuation_exponent_spec_1 v.eventually_norm_sub_fderiv_le_second_variable).pow μ

theorem exists_bounded_iterate_product {h : S.R} {H₀ : ℕ} (hh : S.complex_polynomial_ideal_degree_condition h H₀) (i j : ℕ) {m : ℕ} (s : Fin m → Fin S.n) (α : Fin m → ℕ) :
    ∃ g : S.R, S.complex_polynomial_ideal_degree_condition g (H₀ * S.d ^ i * j + ∑ a, α a) ∧
      aeval y g = aeval (S.cont_diff_at_complex_linear_apply^[i] y) h ^ j * ∏ a, S.field_range_le_of_ratios_generate y (s a) ^ α a := by
  refine ⟨(bind₁ S.F)^[i] h ^ j * ∏ a, X (.inl (s a)) ^ α a, fun Ω _ _ y O hO hy => ?_, ?_⟩
  · rw [map_mul, map_mul, map_pow, map_pow, map_prod, map_prod, pow_add, pow_mul, mul_comm H₀,
      ← Finset.prod_pow_eq_pow_sum]
    refine mul_le_mul' (pow_le_pow_left' (degree_condition_iterate hh i Ω y O hO hy) j) (Finset.prod_le_prod' fun a _ => ?_)
    rw [map_pow, map_pow, aeval_X]
    exact pow_le_pow_left' (valuation_coordinate_le_max O y _) _
  · simp [aeval_iterate_substitution, BigradedVariableIdeal.field_range_le_of_ratios_generate]

theorem iterate_invariant_of_fixed_coordinates (h : S.power_series_evaluation_condition y) {r H : ℕ} (φ : Fin r → S.R) (hφ : ∀ j, S.complex_polynomial_ideal_degree_condition (φ j) H) (σ : Fin r → Ω ≃ₐ[k] Ω)
    (hσ : ∀ i, ∃ l, S.cont_diff_at_complex_linear_apply^[l] (σ i ∘ y) = S.cont_diff_at_complex_linear_apply^[l] y) (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ i, τ (S.field_range_le_of_ratios_generate y i) = S.field_range_le_of_ratios_generate y i) :
    has_normalized_inverse_data k (S.field_range_le_of_ratios_generate y) (τ (Matrix.of fun i j => σ i (aeval y (φ j))).det) (r * H) := by
  intro O hO
  rw [AlgEquiv.map_det]
  refine (valuation_det_le_prod O _ (fun _ => max 1 (sup_coordinate_valuation O (S.field_range_le_of_ratios_generate y)) ^ H) fun i j => ?_).trans (by simp [← pow_mul, mul_comm])
  show O.valuation (τ (σ i (aeval y (φ j)))) ≤ _
  obtain ⟨l, hl⟩ := hσ i
  have h1 := evaluation_condition_map (evaluation_condition_map h (σ i)) τ
  have h2 := sup_valuation_iterate h1 hO l
  rw [iterate_comp_automorphism, hl, ← iterate_comp_automorphism, sup_valuation_iterate (evaluation_condition_map h τ) hO l, show S.field_range_le_of_ratios_generate (τ ∘ y) = S.field_range_le_of_ratios_generate y from funext hτ,
    pow_left_inj₀ (by simp) (by simp) (pow_pos (lt_of_lt_of_le two_pos S.two_le) _).ne'] at h2
  rw [derivation_aeval_eq_sum, derivation_aeval_eq_sum, h2]
  exact hφ j Ω _ O hO h1

theorem exists_filtered_section_pair (hS : S.SublatticeShiftAndTailConditions) (Ψ : IntermediateField k Ω) (h : S.GeneralPosition_1 y) {m : ℕ} (hm : trdeg_of_independent_coordinate_polynomials Ψ (Set.range y) = m) :
    ∃ C : ℕ, ∀ H, ∃ (r : ℕ) (φ : Fin r → S.R), r ≤ C * (H + 1) ^ m ∧ (∀ j, S.complex_polynomial_ideal_degree_condition (φ j) H) ∧
      LinearIndependent Ψ (fun j => aeval y (φ j)) ∧ ∀ (g : S.R) (H' : ℕ), S.complex_polynomial_ideal_degree_condition g H' → H' ≤ H →
        aeval y g ∈ Submodule.span Ψ (Set.range fun j => aeval y (φ j)) := by
  obtain ⟨C, hC⟩ := S.finrank_span_aeval_le hS Ψ h hm
  refine ⟨C, fun H => ?_⟩
  obtain ⟨κ, s, -, h1, h2⟩ := exists_linearIndependent' Ψ fun g : {g // S.complex_polynomial_ideal_degree_condition g H} => aeval y g.1
  have h3 : Cardinal.mk κ ≤ (C * (H + 1) ^ m : ℕ) := by
    refine le_trans ?_ (hC H)
    rw [← Cardinal.mk_range_eq _ h2.injective, ← rank_span h2, h1]
    refine Submodule.rank_mono (Submodule.span_mono ?_)
    rintro _ ⟨g, rfl⟩
    exact ⟨g.1, g.2, rfl⟩
  haveI : Finite κ := Cardinal.lt_aleph0_iff_finite.1 (h3.trans_lt Cardinal.natCast_lt_aleph0)
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  rw [Cardinal.mk_congr e, Cardinal.mk_fin, Nat.cast_le] at h3
  refine ⟨r, fun j => (s (e.symm j)).1, h3, fun j => (s (e.symm j)).2, h2.comp e.symm e.symm.injective,
    fun g H' hg hH => ?_⟩
  rw [← e.symm.surjective.range_comp] at h1
  exact h1.ge (Submodule.subset_span ⟨⟨g, fun Ω _ _ y O hO hy =>
    (hg Ω y O hO hy).trans (pow_le_pow_right' (le_max_left _ _) hH)⟩, rfl⟩)

end sys

end
end ValuedFieldExtensions_6.rational_matrix_subspace_power_bounds
