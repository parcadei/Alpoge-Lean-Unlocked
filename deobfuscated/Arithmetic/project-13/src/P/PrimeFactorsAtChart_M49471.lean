import P.ExistsGluedResidueData_M97681
import P.IdealEstimateLinearIndependence_M77753

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module MvPolynomial

section NormalizedMomentBounds
variable {R : Type} [CommRing R] {r : ℕ}

private lemma degree_lt_two_cases_1 {μ : Fin r →₀ ℕ} (h : μ.degree < 2) :
    μ = 0 ∨ ∃ j, μ = Finsupp.single j 1 := by
  rcases eq_or_ne μ 0 with h0 | h0
  · exact Or.inl h0
  right
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 h0
  rw [Finsupp.degree_eq_sum] at h
  refine ⟨j, Finsupp.ext fun i => ?_⟩
  have hj1 : μ j ≤ ∑ k, μ k :=
    Finset.single_le_sum (f := fun k => μ k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rcases eq_or_ne i j with rfl | hij
  · simp only [Finsupp.single_eq_same]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    omega
  · have := Finset.add_le_sum (f := fun k => μ k) (s := Finset.univ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i) (Finset.mem_univ j) hij
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    rw [Finsupp.single_eq_of_ne hij]
    omega

private lemma congruent_mod_square_of_coeff_eq {A B : MvPolynomial (Fin r) R} (h0 : A.coeff 0 = B.coeff 0)
    (h1 : ∀ j, A.coeff (Finsupp.single j 1) = B.coeff (Finsupp.single j 1)) : polynomial_congruence 2 A B := by
  intro μ hμ
  rcases degree_lt_two_cases_1 hμ with rfl | ⟨j, rfl⟩
  · exact h0
  · exact h1 j

private lemma polynomial_congruence.coeff_zero_mem_weight_filtration {A B : MvPolynomial (Fin r) R} (h : polynomial_congruence 2 A B) :
    A.coeff 0 = B.coeff 0 :=
  h 0 (by simp)

private lemma polynomial_congruence.linear_coeff_eq_of_congruent_mod_square {A B : MvPolynomial (Fin r) R} (h : polynomial_congruence 2 A B) (j : Fin r) :
    A.coeff (Finsupp.single j 1) = B.coeff (Finsupp.single j 1) :=
  h _ (by simp [Finsupp.degree_single])

private lemma linear_coefficient_of_variable (i j : Fin r) :
    (X i : MvPolynomial (Fin r) R).coeff (Finsupp.single j 1) = (Pi.single i 1 : Fin r → R) j := by
  rw [coeff_X]
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h, Finsupp.single_left_inj one_ne_zero, Ne.symm h]

end NormalizedMomentBounds

section Taylor
variable {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)

private lemma taylor_coeff_zero_1 (P : MvPolynomial (Fin r) ℤ) :
    (taylor_hom_subst s P).coeff 0 = aeval s P := by
  change constantCoeff (taylor_hom_subst s P) = _
  induction P using MvPolynomial.induction_on with
  | C a => simp [taylor_hom_subst]
  | add p q hp hq => simp only [taylor_hom_subst, map_add] at *; rw [hp, hq]
  | mul_X p i hp => simp only [taylor_hom_subst, map_mul, aeval_X] at *; rw [hp]; simp

private lemma pderiv_taylor_subst (j : Fin r) (P : MvPolynomial (Fin r) ℤ) :
    pderiv j (taylor_hom_subst s P) = taylor_hom_subst s (pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [taylor_hom_subst]
  | add p q hp hq => simp only [taylor_hom_subst, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [taylor_hom_subst, map_mul, aeval_X, Derivation.leibniz, map_add, smul_eq_mul] at *
    rw [hp]
    rcases eq_or_ne j i with rfl | h
    · simp [pderiv_X]
    · simp [pderiv_X, Ne.symm h]

private lemma taylor_linear_coeff_eq_pderiv (j : Fin r) (P : MvPolynomial (Fin r) ℤ) :
    (taylor_hom_subst s P).coeff (Finsupp.single j 1) = aeval s (pderiv j P) := by
  have h := coeff_pderiv (i := j) (taylor_hom_subst s P) 0
  rw [pderiv_taylor_subst, taylor_coeff_zero_1] at h
  simpa using h.symm

private lemma aeval_surjective_of_generators (hs : Function.Surjective (value_1 s)) :
    Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F) := by
  intro x
  obtain ⟨c, rfl⟩ := hs x
  refine ⟨∑ J, C (c J) * ∏ i ∈ J, X i, ?_⟩
  simp [value_1, phased_period_coordinate]

private def prime_factors_at_chart (P : MvPolynomial (Fin r) ℤ) : Fin r → 𝓞 F := fun j => aeval s (pderiv j P)

private lemma prime_factors_at_chart_eq_aeval_pderiv (P : MvPolynomial (Fin r) ℤ) (j : Fin r) :
    prime_factors_at_chart s P j = aeval s (pderiv j P) := rfl

private lemma chart_derivation_add (P Q : MvPolynomial (Fin r) ℤ) : prime_factors_at_chart s (P + Q) = prime_factors_at_chart s P + prime_factors_at_chart s Q := by
  ext j; simp [prime_factors_at_chart]

private lemma chart_evaluation_sub (P Q : MvPolynomial (Fin r) ℤ) : prime_factors_at_chart s (P - Q) = prime_factors_at_chart s P - prime_factors_at_chart s Q := by
  ext j; simp [prime_factors_at_chart]

private lemma chart_derivation_mul (P Q : MvPolynomial (Fin r) ℤ) :
    prime_factors_at_chart s (P * Q) = aeval s P • prime_factors_at_chart s Q + aeval s Q • prime_factors_at_chart s P := by
  ext j; simp [prime_factors_at_chart, Derivation.leibniz]

private lemma gradient_pow (P : MvPolynomial (Fin r) ℤ) (n : ℕ) :
    prime_factors_at_chart s (P ^ n) = ((n : 𝓞 F) * aeval s P ^ (n - 1)) • prime_factors_at_chart s P := by
  ext j; simp [prime_factors_at_chart]; ring

private lemma chart_factors_of_variable (i : Fin r) : prime_factors_at_chart s (X i) = Pi.single i 1 := by
  classical
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp [prime_factors_at_chart, pderiv_X]
  · simp [prime_factors_at_chart, pderiv_X, h, Ne.symm h]

private lemma gradient_variable_sub_const (i : Fin r) (v : ℤ) : prime_factors_at_chart s (X i - C v) = Pi.single i 1 := by
  rw [chart_evaluation_sub, ← chart_factors_of_variable s i]
  ext j; simp [prime_factors_at_chart]

private def integral_lattice_1 : Submodule (𝓞 F) (Fin r → 𝓞 F) :=
  Submodule.span (𝓞 F) {g | ∃ P, aeval s P = 0 ∧ prime_factors_at_chart s P = g}

private lemma exists_relation_with_gradient
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F))
    {g : Fin r → 𝓞 F} (hg : g ∈ integral_lattice_1 s) : ∃ P, aeval s P = 0 ∧ prime_factors_at_chart s P = g := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, by simp, by ext; simp [prime_factors_at_chart]⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, by simp [hP, hQ], chart_derivation_add s P Q⟩
  | smul a x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hs a
    exact ⟨Q * P, by simp [hP], by rw [chart_derivation_mul, hP, zero_smul, add_zero]⟩

end Taylor

section Modules
variable {A : Type} [CommRing A]

private lemma eq_sum_single_coeff {r : ℕ} (x : Fin r → A) : x = ∑ i, x i • Pi.single i 1 := by
  classical
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma top_le_of_single_mem {r : ℕ} {L : Submodule A (Fin r → A)} (h : ∀ i, Pi.single i 1 ∈ L) :
    ⊤ ≤ L := by
  intro x _
  rw [eq_sum_single_coeff x]
  exact L.sum_mem fun i _ => L.smul_mem _ (h i)

private lemma top_le_sup_mul_smul {M : Type} [AddCommGroup M] [Module A M] {K : Submodule A M}
    {I J : Ideal A} (hI : ⊤ ≤ K ⊔ I • ⊤) (blo_104 : ⊤ ≤ K ⊔ J • ⊤) : ⊤ ≤ K ⊔ (I * J) • ⊤ :=
  calc ⊤ ≤ K ⊔ I • ⊤ := hI
    _ ≤ K ⊔ I • (K ⊔ J • ⊤) := sup_le_sup_left (Submodule.smul_mono le_rfl blo_104) _
    _ = K ⊔ (I • K ⊔ (I * J) • ⊤) := by rw [Submodule.smul_sup, Submodule.mul_smul]
    _ ≤ K ⊔ (I * J) • ⊤ :=
      sup_le le_sup_left (sup_le (Submodule.smul_le_right.trans le_sup_left) le_sup_right)

end Modules

section Local
variable {F : Type} [Field F] [NumberField F]

private lemma maximal_le_span_sup_square {P : Ideal (𝓞 F)} [h_loc_542 : P.IsMaximal] (hP : P ≠ ⊥) {θ : 𝓞 F}
    (h_exists_206 : θ ∈ P) (h_loc_6551 : θ ∉ P ^ 2) : P ≤ Ideal.span {θ} ⊔ P ^ 2 := by
  have hprime : Prime P := Ideal.prime_of_isPrime hP h_loc_542.isPrime
  have hdvd : Ideal.span {θ} ⊔ P ^ 2 ∣ P ^ 2 := Ideal.dvd_iff_le.2 le_sup_right
  obtain ⟨i, hi, h_loc_20502⟩ := (dvd_prime_pow hprime 2).1 hdvd
  rw [associated_iff_eq] at h_loc_20502
  have hmem : θ ∈ Ideal.span {θ} ⊔ P ^ 2 := Ideal.mem_sup_left (Ideal.mem_span_singleton_self θ)
  interval_cases i
  · exfalso
    have hle : Ideal.span {θ} ⊔ P ^ 2 ≤ P :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).2 h_exists_206) (Ideal.pow_le_self two_ne_zero)
    rw [h_loc_20502, pow_zero, Ideal.one_eq_top, top_le_iff] at hle
    exact h_loc_542.ne_top hle
  · rw [h_loc_20502, pow_one]
  · rw [h_loc_20502] at hmem
    exact absurd hmem h_loc_6551

variable {r : ℕ} (s : Fin r → 𝓞 F)

private lemma local_span_of_uniformizer
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F)) {i₁ : Fin r} {θ : 𝓞 F}
    {v : ℤ} (hθ : s i₁ = θ + v) {P : Ideal (𝓞 F)} [h_loc_542 : P.IsMaximal] (hP : P ≠ ⊥) (h_exists_206 : θ ∈ P)
    (h_loc_6551 : θ ∉ P ^ 2) :
    ⊤ ≤ ((𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ integral_lattice_1 s) ⊔ P • ⊤ := by
  set K' := ((𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ integral_lattice_1 s) ⊔ P • ⊤ with hK'
  have aeval_smul_of_homogeneous_2 : ∀ a ∈ P, ∀ g : Fin r → 𝓞 F, a • g ∈ K' := fun a ha g =>
    Submodule.mem_sup_right (Submodule.smul_mem_smul ha Submodule.mem_top)
  have inv : ∀ Q Q', aeval s Q = aeval s Q' → prime_factors_at_chart s Q' ∈ K' → prime_factors_at_chart s Q ∈ K' := by
    intro Q Q' h h'
    have hd : prime_factors_at_chart s Q - prime_factors_at_chart s Q' ∈ K' := by
      rw [← chart_evaluation_sub]
      exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span ⟨Q - Q', by simp [h], rfl⟩))
    simpa using K'.add_mem hd h'
  have hsq : ∀ y ∈ P ^ 2, ∀ Q, aeval s Q = y → prime_factors_at_chart s Q ∈ K' := by
    intro y hy
    rw [pow_two] at hy
    refine Submodule.mul_induction_on (C := fun y => ∀ Q, aeval s Q = y → prime_factors_at_chart s Q ∈ K') hy
      ?_ ?_
    · intro a ha b hb Q hQ
      obtain ⟨A, rfl⟩ := hs a
      obtain ⟨B, rfl⟩ := hs b
      refine inv Q (A * B) (by rw [hQ, map_mul]) ?_
      rw [chart_derivation_mul]
      exact K'.add_mem (aeval_smul_of_homogeneous_2 _ ha _) (aeval_smul_of_homogeneous_2 _ hb _)
    · intro x y hx hy Q hQ
      obtain ⟨A, rfl⟩ := hs x
      obtain ⟨B, rfl⟩ := hs y
      refine inv Q (A + B) (by rw [hQ, map_add]) ?_
      rw [chart_derivation_add]
      exact K'.add_mem (hx A rfl) (hy B rfl)
  have h_loc_5400 : aeval s (X i₁ - C v) = θ := by simp [hθ]
  have hP1 : ∀ y ∈ P, ∀ Q, aeval s Q = y → prime_factors_at_chart s Q ∈ K' := by
    intro y hy Q hQ
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (maximal_le_span_sup_square hP h_exists_206 h_loc_6551 hy)
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    obtain ⟨Z, rfl⟩ := hs z
    obtain ⟨B, rfl⟩ := hs b
    refine inv Q (Z * (X i₁ - C v) + B) (by rw [hQ, ← hab, map_add, map_mul, h_loc_5400]) ?_
    rw [chart_derivation_add, chart_derivation_mul, gradient_variable_sub_const, h_loc_5400]
    refine K'.add_mem (K'.add_mem ?_ (aeval_smul_of_homogeneous_2 _ h_exists_206 _)) (hsq _ hb B rfl)
    exact Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have := Ring.HasFiniteQuotients.finiteQuotient hP
  let := Fintype.ofFinite (𝓞 F ⧸ P)
  let : Field (𝓞 F ⧸ P) := Ideal.Quotient.field P
  have hq : ((Fintype.card (𝓞 F ⧸ P) : ℕ) : 𝓞 F) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact FiniteField.cast_card_eq_zero _
  have ten_101 : ∀ x : 𝓞 F, x - x ^ Fintype.card (𝓞 F ⧸ P) ∈ P := by
    intro x
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, FiniteField.pow_card, sub_self]
  have szp_100 : ∀ Q, prime_factors_at_chart s Q ∈ K' := by
    intro Q
    have hsplit : prime_factors_at_chart s Q =
        prime_factors_at_chart s (Q - Q ^ Fintype.card (𝓞 F ⧸ P)) + prime_factors_at_chart s (Q ^ Fintype.card (𝓞 F ⧸ P)) := by
      rw [chart_evaluation_sub, sub_add_cancel]
    rw [hsplit, gradient_pow]
    exact K'.add_mem (hP1 _ (ten_101 (aeval s Q)) _ (by simp)) (aeval_smul_of_homogeneous_2 _ (P.mul_mem_right _ hq) _)
  exact top_le_of_single_mem fun i => chart_factors_of_variable s i ▸ szp_100 (X i)

private lemma lattice_generation_of_local_uniformizers
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F)) {i₁ : Fin r} {θ δ : 𝓞 F}
    {v : ℤ} (hθ : s i₁ = θ + v) (prime_bound_le : δ ≠ 0)
    (h_le_7163 : ∀ P : Ideal (𝓞 F), P.IsMaximal → δ ∈ P → θ ∈ P ∧ θ ∉ P ^ 2)
    (hδ : ∀ i, δ • (Pi.single i 1 : Fin r → 𝓞 F) ∈ integral_lattice_1 s) :
    ⊤ ≤ (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ integral_lattice_1 s := by
  set K := (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ integral_lattice_1 s with hK
  have key : ∀ I : Ideal (𝓞 F), Ideal.span {δ} ≤ I → ⊤ ≤ K ⊔ I • ⊤ := by
    intro I
    refine UniqueFactorizationMonoid.induction_on_prime I ?_ ?_ ?_
    · intro h
      exfalso
      have : δ ∈ (0 : Ideal (𝓞 F)) := h (Ideal.mem_span_singleton_self δ)
      exact prime_bound_le (by simpa using this)
    · intro x hx _
      rw [Ideal.isUnit_iff.1 hx, Submodule.top_smul]
      exact le_sup_right
    · intro a p _ hp ih h
      have hpb : p ≠ ⊥ := hp.ne_zero
      have : p.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hpb
      have h_mem_1783 : δ ∈ p := (h.trans Ideal.mul_le_left) (Ideal.mem_span_singleton_self δ)
      obtain ⟨h1, h2⟩ := h_le_7163 p inferInstance h_mem_1783
      exact top_le_sup_mul_smul (local_span_of_uniformizer s hs hθ hpb h1 h2) (ih (h.trans Ideal.mul_le_right))
  have h_loc_19991 : Ideal.span {δ} • (⊤ : Submodule (𝓞 F) (Fin r → 𝓞 F)) ≤ K := by
    refine Submodule.smul_le.2 fun c hc x _ => ?_
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hc
    refine Submodule.mem_sup_right ?_
    rw [mul_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [eq_sum_single_coeff x, Finset.smul_sum]
    exact Submodule.sum_mem _ fun i _ => by rw [smul_comm]; exact Submodule.smul_mem _ _ (hδ i)
  exact (key _ le_rfl).trans (sup_le le_rfl h_loc_19991)

private lemma infinite_place_apply_le_house_1 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house _ _

private lemma house_le_of_infinite_places_le (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w x).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

private lemma exists_bounded_simultaneous_uniformizer (δ : 𝓞 F) (hδ : δ ≠ 0) :
    ∃ θ : 𝓞 F, house (θ : F) ≤ degree_exponential_bound F * house (δ : F) ^ 2 ∧
      ∀ P : Ideal (𝓞 F), P.IsMaximal → δ ∈ P → θ ∈ P ∧ θ ∉ P ^ 2 := by
  classical
  have hlo_136 : Ideal.span {δ} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hδ
  set S := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {δ})).toFinset with hS
  have hmem : ∀ P : Ideal (𝓞 F), P ∈ S ↔ P.IsPrime ∧ Ideal.span {δ} ≤ P := fun P => by
    rw [hS, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hlo_136]
  have eva_108 : ∀ P ∈ S, P ≠ ⊥ := fun P hP h => hlo_136 (le_bot_iff.1 (h ▸ ((hmem P).1 hP).2))
  have hx : ∀ P : S, ∃ t, t ∈ (P : Ideal (𝓞 F)) ∧ t ∉ (P : Ideal (𝓞 F)) ^ 2 := by
    intro ⟨P, hP⟩
    have := ((hmem P).1 hP).1
    have hlt := Ideal.pow_succ_lt_pow (eva_108 P hP) 1
    rw [pow_one] at hlt
    exact SetLike.exists_of_lt hlt
  choose x hxP hx2 using hx
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id (fun _ => 2)
    (fun P hP => Ideal.prime_of_isPrime (eva_108 P hP) ((hmem P).1 hP).1) (fun _ _ _ _ h => h) x
  obtain ⟨c, hc⟩ := linear_independence_holds F y (δ ^ 2) (pow_ne_zero 2 hδ)
  refine ⟨y - c * δ ^ 2, ?_, fun P h_loc_542 h_le_4311 => ?_⟩
  · have hμ : 0 ≤ degree_exponential_bound F := by unfold degree_exponential_bound; positivity
    have h := house_le_of_infinite_places_le ((y          - c * δ ^ 2 : 𝓞 F) : F) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left (infinite_place_apply_le_house_1 w _) hμ)
    simpa [house_pow] using h
  · have h_loc_14536 : P ∈ S := (hmem P).2 ⟨h_loc_542.isPrime, (Ideal.span_singleton_le_iff_mem _).2 h_le_4311⟩
    have h1 : y - x ⟨P, h_loc_14536⟩ ∈ P ^ 2 := hy P h_loc_14536
    have has_deriv_at_linear_mul_difference : c * δ ^ 2 ∈ P ^ 2 := Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow h_le_4311 2)
    have hdiff : (y - c * δ ^ 2) - x ⟨P, h_loc_14536⟩ ∈ P ^ 2 := by
      have := Ideal.sub_mem _ h1 has_deriv_at_linear_mul_difference
      convert this using 1
      ring
    constructor
    · have := P.add_mem (Ideal.pow_le_self two_ne_zero hdiff) (hxP ⟨P, h_loc_14536⟩)
      simpa using this
    · intro hθ
      exact hx2 ⟨P, h_loc_14536⟩ (by simpa using Ideal.sub_mem _ hθ hdiff)

end Local

theorem exists_integral_taylor_congruences : taylor_substitution_linear_congruence := by
  intro F _ _ δ hδ
  obtain ⟨θ, h_loc_5006, hθ⟩ := exists_bounded_simultaneous_uniformizer δ hδ
  refine ⟨θ, h_loc_5006, fun r s i₁ v hs hsurj h_loc_14253 i => ?_⟩
  have h_surj_27 := aeval_surjective_of_generators s hsurj
  have hN : ∀ i, δ • (Pi.single i 1 : Fin r → 𝓞 F) ∈ integral_lattice_1 s := by
    intro i
    obtain ⟨P, hP⟩ := h_loc_14253 i
    refine Submodule.subset_span ⟨P, ?_, ?_⟩
    · have h := hP.coeff_zero_mem_weight_filtration
      rw [taylor_coeff_zero_1] at h
      simpa using h
    · ext j
      have h := hP.linear_coeff_eq_of_congruent_mod_square j
      rw [taylor_linear_coeff_eq_pderiv] at h
      rw [prime_factors_at_chart_eq_aeval_pderiv, h, coeff_C_mul, linear_coefficient_of_variable]
      simp
  have hi : (Pi.single i 1 : Fin r → 𝓞 F) ∈ (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ integral_lattice_1 s :=
    lattice_generation_of_local_uniformizers s h_surj_27 hs hδ hθ hN Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hi
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain ⟨P, hP0, rfl⟩ := exists_relation_with_gradient s h_surj_27 hz
  refine ⟨a, P, congruent_mod_square_of_coeff_eq ?_ fun j => ?_⟩
  · rw [taylor_coeff_zero_1, hP0]
    simp
  · rw [taylor_linear_coeff_eq_pderiv, coeff_sub, coeff_C_mul, linear_coefficient_of_variable, linear_coefficient_of_variable,
      ← prime_factors_at_chart_eq_aeval_pderiv]
    have h := congrFun hyz j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    linear_combination h

theorem number_field_polynomial_condition_alt : taylor_substitution_linear_congruence := exists_integral_taylor_congruences

end w_arith.AllDegreesForm_1
