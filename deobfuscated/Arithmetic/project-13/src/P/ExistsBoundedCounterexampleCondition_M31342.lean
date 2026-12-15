import P.ExistsUniformModelThreshold_M90124

section

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients

section h_arg_1861

variable {φ B : Type} [CommRing B] (u : φ → ℕ)

private def is_weight_monic_at (P : MvPolynomial φ B) (t : φ →₀ ℕ) : Prop :=
  ∀ γ ∈ (P - monomial t 1).support, weight u γ < weight u t

private lemma support_mul_weight_lt {P Q : MvPolynomial φ B} {m n : ℕ}
    (hP : ∀ γ ∈ P.support, weight u γ ≤ m) (hQ : ∀ γ ∈ Q.support, weight u γ < n) :
    ∀ γ ∈ (P * Q).support, weight u γ < m + n := by
  classical
  intro γ hγ
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hγ)
  rw [map_add]
  exact Nat.add_lt_add_of_le_of_lt (hP x hx) (hQ y hy)

private lemma support_weight_le_1 {P : MvPolynomial φ B} {t : φ →₀ ℕ} (h : is_weight_monic_at u P t) :
    ∀ γ ∈ P.support, weight u γ ≤ weight u t := by
  classical
  intro γ hγ
  have hγ' : γ ∈ (monomial t (1 : B) + (P - monomial t 1)).support := by simpa using hγ
  rcases Finset.mem_union.mp (MvPolynomial.support_add hγ') with h1 | h1
  · rw [Finset.mem_singleton.mp (support_monomial_subset h1)]
  · exact (h γ h1).le

private lemma leading_weight_monomial (t : φ →₀ ℕ) : is_weight_monic_at u (monomial t (1 : B)) t := by
  intro γ hγ
  simp at hγ

private lemma polynomial_exponent_condition_mul {P Q : MvPolynomial φ B} {t s : φ →₀ ℕ} (hP : is_weight_monic_at u P t)
    (hQ : is_weight_monic_at u Q s) :
    is_weight_monic_at u (P * Q) (t + s) := by
  classical
  have hm : monomial (t + s) (1 : B) = monomial t 1 * monomial s 1 := by
    rw [monomial_mul_monomial, one_mul]
  have e : P * Q - monomial (t + s) 1 = monomial t 1 * (Q - monomial s 1) + Q *
      (P - monomial t 1) := by
    rw [hm]; ring
  intro γ hγ
  rw [e] at hγ
  rw [map_add]
  rcases Finset.mem_union.mp (MvPolynomial.support_add hγ) with h | h
  · exact support_mul_weight_lt u
      (fun δ hδ => by rw [Finset.mem_singleton.mp (support_monomial_subset hδ)]) hQ γ h
  · rw [add_comm]
    exact support_mul_weight_lt u (support_weight_le_1 u hQ) hP γ h

private lemma leading_weight_pow {P : MvPolynomial φ B} {t : φ →₀ ℕ} (h : is_weight_monic_at u P t) (k : ℕ) :
    is_weight_monic_at u (P ^ k) (k • t) := by
  induction k with
  | zero => intro γ hγ; simp at hγ
  | succ k ih => rw [pow_succ, succ_nsmul]; exact polynomial_exponent_condition_mul u ih h

private lemma leading_weight_prod_pow (G : φ → MvPolynomial φ B) (t : φ → φ →₀ ℕ) (e : φ → ℕ) (s : Finset φ)
    (h : ∀ v, is_weight_monic_at u (G v) (t v)) : is_weight_monic_at u (∏ v ∈ s, G v ^ e v) (∑ v ∈ s, e v • t v) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro γ hγ; simp at hγ
  | insert v s wed_100 ih =>
    rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100]
    exact polynomial_exponent_condition_mul u (leading_weight_pow u (h v) (e v)) ih

private lemma mem_of_polynomial_criterion {S : Submodule B (MvPolynomial φ B)} {F : MvPolynomial φ B}
    (h : ∀ γ ∈ F.support, monomial γ (1 : B) ∈ S) : F ∈ S := by
  rw [F.as_sum]
  refine Submodule.sum_mem _ fun γ hγ => ?_
  have hγ' : monomial γ (F.coeff γ) = F.coeff γ • monomial γ (1 : B) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hγ']
  exact Submodule.smul_mem _ _ (h γ hγ)

end h_arg_1861

section Box

variable {φ B : Type} [Fintype φ] [CommRing B]

private def substitution_monomial_coeff (G : φ → MvPolynomial φ B) (e β : φ →₀ ℕ) : MvPolynomial φ B :=
  (∏ v, G v ^ e v) * monomial β 1

private def weighted_exponent_transform (a : φ → ℕ) (e β : φ →₀ ℕ) : φ →₀ ℕ :=
  ∑ v, e v • Finsupp.single v (a v) + β

private abbrev polynomial_multi_index_1 (a : φ → ℕ) := {p : (φ →₀ ℕ) × (φ →₀ ℕ) // ∀ v, p.2 v < a v}

private lemma weighted_exponent_transform_apply (a : φ → ℕ) (e β : φ →₀ ℕ) (w : φ) :
    weighted_exponent_transform a e β w = e w * a w + β w := by
  classical
  simp [weighted_exponent_transform, Finsupp.single_apply]

private lemma weighted_exponent_injective {a : φ → ℕ} {e β e' β' : φ →₀ ℕ} (hβ : ∀ v, β v < a v)
    (hβ' : ∀ v, β' v < a v) (h : weighted_exponent_transform a e β = weighted_exponent_transform a e' β') : e = e' ∧ β = β' := by
  have key : ∀ w, e w = e' w ∧ β w = β' w := by
    intro w
    have hw := DFunLike.congr_fun h w
    simp only [weighted_exponent_transform_apply] at hw
    have h1 := hβ w
    have h2 := hβ' w
    have h_loc_21868 : e w = e' w := by
      rcases lt_trichotomy (e w) (e' w) with hl | hl | hl
      · have := Nat.mul_le_mul_right (a w) (Nat.succ_le_of_lt hl)
        rw [Nat.succ_mul] at this
        omega
      · exact hl
      · have := Nat.mul_le_mul_right (a w) (Nat.succ_le_of_lt hl)
        rw [Nat.succ_mul] at this
        omega
    refine ⟨h_loc_21868, ?_⟩
    rw [h_loc_21868] at hw
    omega
  exact ⟨Finsupp.ext fun w => (key w).1, Finsupp.ext fun w => (key w).2⟩

variable (u : φ → ℕ) {a : φ → ℕ} {g : ℕ} {G : φ → MvPolynomial φ B}

private lemma substitution_monomial_leading_term (hG : polynomial_family_weight_condition u a g G) (e β : φ →₀ ℕ) :
    is_weight_monic_at u (substitution_monomial_coeff G e β) (weighted_exponent_transform a e β) := by
  refine polynomial_exponent_condition_mul u (leading_weight_prod_pow u G (fun v => Finsupp.single v (a v)) e Finset.univ fun v => ?_)
    (leading_weight_monomial u β)
  intro γ hγ
  rw [← X_pow_eq_monomial] at hγ
  rw [weight_single, smul_eq_mul, (hG.2 v).1]
  exact (hG.2 v).2 γ hγ

private lemma substitution_coeff_add_single (e β : φ →₀ ℕ) (v : φ) :
    substitution_monomial_coeff G (e + Finsupp.single v 1) β = substitution_monomial_coeff G e β * G v := by
  classical
  have wed_100 : ∏ w, G w ^ (Finsupp.single v 1 : φ →₀ ℕ) w = G v := by
    rw [Finset.prod_eq_single v (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
    simp
  simp only [substitution_monomial_coeff, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, wed_100]
  ring

private lemma substitution_monomial_coeff_mem_span {e : φ →₀ ℕ} (he : e ≠ 0) (β : φ →₀ ℕ) :
    substitution_monomial_coeff G e β ∈ Ideal.span (Set.range G) := by
  obtain ⟨v, wed_100⟩ := DFunLike.ne_iff.mp he
  obtain ⟨c, hc⟩ : G v ∣ ∏ w, G w ^ e w :=
    (dvd_pow_self (G v) wed_100).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ v))
  rw [substitution_monomial_coeff, hc, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨v, rfl⟩)

private lemma mem_span_substitution_monomials (hG : polynomial_family_weight_condition u a g G) (F : MvPolynomial φ B) :
    F ∈ Submodule.span B (Set.range fun p : polynomial_multi_index_1 a => substitution_monomial_coeff G p.1.1 p.1.2) := by
  suffices hm : ∀ n, ∀ γ : φ →₀ ℕ, weight u γ = n →
      monomial γ (1 : B) ∈ Submodule.span B
          (Set.range fun p : polynomial_multi_index_1 a => substitution_monomial_coeff G p.1.1 p.1.2) from
    mem_of_polynomial_criterion fun γ _ => hm _ γ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro γ h_lt_128
  have ha : ∀ v, 0 < a v := fun v => Nat.pos_of_ne_zero fun h0 => by
    have := (hG.2 v).1
    rw [h0, zero_mul] at this
    exact hG.1.ne this
  let e : φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => γ v / a v
  let β : φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => γ v % a v
  have hβ : ∀ v, β v < a v := fun v => by simpa [β] using Nat.mod_lt (γ v) (ha v)
  have htop : weighted_exponent_transform a e β = γ :=
    Finsupp.ext fun v => by simp [weighted_exponent_transform_apply, e, β, Nat.div_add_mod']
  have hmem : substitution_monomial_coeff G e β ∈ Submodule.span B
      (Set.range fun p : polynomial_multi_index_1 a => substitution_monomial_coeff G p.1.1 p.1.2) :=
    Submodule.subset_span ⟨⟨(e, β), hβ⟩, rfl⟩
  have hei_109 : substitution_monomial_coeff G e β - monomial γ 1 ∈
      Submodule.span B (Set.range fun p : polynomial_multi_index_1 a => substitution_monomial_coeff G p.1.1 p.1.2) := by
    refine mem_of_polynomial_criterion fun δ hδ => ?_
    have prime_measure_eq_3 := substitution_monomial_leading_term u hG e β δ (by rwa [htop])
    rw [htop, h_lt_128] at prime_measure_eq_3
    exact ih _ prime_measure_eq_3 δ rfl
  simpa using Submodule.sub_mem _ hmem hei_109

private lemma linear_independent_substitution_monomial_coeff (hG : polynomial_family_weight_condition u a g G) :
    LinearIndependent B fun p : polynomial_multi_index_1 a => substitution_monomial_coeff G p.1.1 p.1.2 := by
  classical
  rw [linearIndependent_iff']
  intro s c hs
  by_contra eva_108
  push Not at eva_108
  obtain ⟨i, his, hci⟩ := eva_108
  obtain ⟨j, hj, hmax⟩ := (s.filter fun i => c i ≠ 0).exists_max_image
    (fun i : polynomial_multi_index_1 a => weight u (weighted_exponent_transform a i.1.1 i.1.2))
        ⟨i, Finset.mem_filter.mpr ⟨his, hci⟩⟩
  obtain ⟨hjs, hcj⟩ := Finset.mem_filter.mp hj
  have hcoeff : ∀ i : polynomial_multi_index_1 a,
      weight u (weighted_exponent_transform a i.1.1 i.1.2) ≤ weight u (weighted_exponent_transform a j.1.1 j.1.2) →
      (substitution_monomial_coeff G i.1.1 i.1.2).coeff (weighted_exponent_transform a j.1.1 j.1.2) = if i = j then 1 else 0 := by
    intro i hi
    have hei_109 : (substitution_monomial_coeff G i.1.1 i.1.2 - monomial (weighted_exponent_transform a i.1.1 i.1.2) 1).coeff
        (weighted_exponent_transform a j.1.1 j.1.2) = 0 := by
      by_contra h0
      exact absurd hi (not_le.mpr (substitution_monomial_leading_term u hG _ _ _
          (MvPolynomial.mem_support_iff.mpr h0)))
    rw [MvPolynomial.coeff_sub, sub_eq_zero, MvPolynomial.coeff_monomial] at hei_109
    rw [hei_109]
    by_cases hij : i = j
    · subst hij
      simp
    · have eva_108 : weighted_exponent_transform a i.1.1 i.1.2 ≠ weighted_exponent_transform a j.1.1 j.1.2 := fun heq => by
        have := weighted_exponent_injective i.2 j.2 heq
        exact hij (Subtype.ext (Prod.ext this.1 this.2))
      simp [hij, eva_108]
  have hc : (∑ i ∈ s, c i • substitution_monomial_coeff G i.1.1 i.1.2).coeff (weighted_exponent_transform a j.1.1 j.1.2) =
      (0 : MvPolynomial φ B).coeff (weighted_exponent_transform a j.1.1 j.1.2) := by rw [hs]
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j] at hc
  · rw [MvPolynomial.coeff_smul, hcoeff j le_rfl] at hc
    simp at hc
    exact hcj hc
  · intro i hi hij
    by_cases hci : c i = 0
    · simp [hci]
    · rw [MvPolynomial.coeff_smul, hcoeff i (hmax i (Finset.mem_filter.mpr ⟨hi, hci⟩))]
      simp [hij]
  · intro h
    exact absurd hjs h

end Box

theorem polynomial_substitution_condition_holds : exists_unique_bounded_remainder := by
  intro φ B _ _ u a g G hG F
  classical
  let b : polynomial_multi_index_1 a → MvPolynomial φ B := fun p => substitution_monomial_coeff G p.1.1 p.1.2
  let s₀ : Set (polynomial_multi_index_1 a) := {p | p.1.1 ≠ 0}
  let I : Ideal (MvPolynomial φ B) := Ideal.span (Set.range G)
  have hdis : Disjoint (Submodule.span B (b '' s₀)) (Submodule.span B (b '' s₀ᶜ)) :=
    (linear_independent_substitution_monomial_coeff u hG).disjoint_span_image disjoint_compl_right
  have hsup : ∀ F, F ∈ Submodule.span B (b '' s₀) ⊔ Submodule.span B (b '' s₀ᶜ) := by
    intro F
    have := mem_span_substitution_monomials u hG F
    rwa [← Set.image_univ, ← Set.union_compl_self s₀, Set.image_union, Submodule.span_union] at this
  have height_bound_scaled_monomial : Submodule.span B (b '' s₀ᶜ) ≤ restrictSupport B {β | ∀ v, β v < a v} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, hp, rfl⟩
    have h0 : p.1.1 = 0 := not_not.mp hp
    show substitution_monomial_coeff G p.1.1 p.1.2 ∈ _
    rw [h0]
    simp only [substitution_monomial_coeff, Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one,
        one_mul]
    rw [SetLike.mem_coe, mem_restrictSupport_iff]
    intro x hx
    rw [Finset.mem_singleton.mp (support_monomial_subset (Finset.mem_coe.mp hx))]
    exact p.2
  have h_loc_4877 : ∀ R : MvPolynomial φ B, (∀ β ∈ R.support, ∀ v, β v < a v) →
      R ∈ Submodule.span B (b '' s₀ᶜ) :=
    fun R hR => mem_of_polynomial_criterion fun γ hγ =>
      Submodule.subset_span ⟨⟨(0, γ), hR γ hγ⟩, not_not.mpr rfl, by simp [b, substitution_monomial_coeff]⟩
  have hle : ∀ x ∈ Submodule.span B (b '' s₀), x ∈ I := by
    intro x hx
    refine (Submodule.span_le (p := I.restrictScalars B)).mpr ?_ hx
    rintro _ ⟨p, hp, rfl⟩
    exact substitution_monomial_coeff_mem_span (G := G) hp p.1.2
  have has_independent_restrictions : ∀ x ∈ I, x ∈ Submodule.span B (b '' s₀) := by
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
    refine Submodule.sum_mem _ fun v _ => ?_
    suffices key : ∀ y ∈ Submodule.span B (Set.range b), y * G v ∈ Submodule.span B (b '' s₀) from
      key _ (mem_span_substitution_monomials u hG (c v))
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, rfl⟩ := hy
      refine Submodule.subset_span ⟨⟨(p.1.1 + Finsupp.single v 1, p.1.2), p.2⟩, ?_, ?_⟩
      · intro h
        have := DFunLike.congr_fun h v
        simp at this
      · exact substitution_coeff_add_single _ _ v
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hsup F)
  refine ⟨z, ⟨fun β hβ => height_bound_scaled_monomial hz (Finset.mem_coe.mpr hβ), ?_⟩, ?_⟩
  · rw [← hyz, add_sub_cancel_right]
    exact hle y hy
  · rintro R ⟨hR, hne_107⟩
    have h_loc_4150 : F - z ∈ I := by rw [← hyz, add_sub_cancel_right]; exact hle y hy
    have h₀ : R - z ∈ Submodule.span B (b '' s₀) := has_independent_restrictions _ (by
      have := I.sub_mem h_loc_4150 hne_107
      rwa [sub_sub_sub_cancel_left] at this)
    have h₁ : R - z ∈ Submodule.span B (b '' s₀ᶜ) := Submodule.sub_mem _ (h_loc_4877 R hR) hz
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp hdis _ h₀ h₁)

end w_arith.MultivariatePolynomialCoefficients

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients

variable {σ φ K : Type} [Field K] {w : σ → ℕ} {u : φ → ℕ}

private lemma support_coeff_mul_decomposition {c d : Polynomial (MvPolynomial σ K)} {i : ℕ}
    {m : σ →₀ ℕ}
    (hm : m ∈ ((c * d).coeff i).support) :
    ∃ j k, ∃ m₁ ∈ (c.coeff j).support, ∃ m₂ ∈ (d.coeff k).support, m = m₁ + m₂ := by
  classical
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  exact ⟨x.1, x.2, m₁, hm₁, m₂, hm₂, rfl⟩

private lemma nested_weight_add {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : nested_weight_condition w u F y) (hF' : nested_weight_condition w u F' y) : nested_weight_condition w u (F + F') y := by
  classical
  intro β i m hm
  have log_height_add_le_of_finrank_le : ((F + F').coeff β).coeff i = (F.coeff β).coeff i + (F'.coeff β).coeff i := by simp
  rw [log_height_add_le_of_finrank_le] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm | hm
  exacts [hF β i m hm, hF' β i m hm]

private lemma nested_weight_neg {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : nested_weight_condition w u F y) : nested_weight_condition w u (-F) y := by
  intro β i m hm
  rw [coeff_neg, Polynomial.coeff_neg, support_neg] at hm
  exact hF β i m hm

private lemma nested_weight_monomial {β : φ →₀ ℕ} {c : Polynomial (MvPolynomial σ K)} {y : ℕ}
    (hc : ∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) :
    nested_weight_condition w u (monomial β c) y := by
  classical
  intro γ i m hm
  rw [coeff_monomial] at hm
  split_ifs at hm with h
  · exact h ▸ hc i m hm
  · simp at hm

private def weighted_polynomial_substitution_condition (w : σ → ℕ) (u a : φ → ℕ)
    (G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (y : ℕ) (F : MvPolynomial φ (Polynomial (MvPolynomial σ K))) : Prop :=
  ∃ R, (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G) ∧ nested_weight_condition w u R y

variable {a : φ → ℕ} {G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}

private lemma weighted_polynomial_zero : weighted_polynomial_substitution_condition w u a G y 0 :=
  ⟨0, by simp, by simp, fun β i m hm => by simp at hm⟩

private lemma weighted_polynomial_substitution_condition.add {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : weighted_polynomial_substitution_condition w u a G y F) (hF' : weighted_polynomial_substitution_condition w u a G y F') :
        weighted_polynomial_substitution_condition w u a G y (F + F') := by
  classical
  obtain ⟨R, hR, hne_107, h_le_1430⟩ := hF
  obtain ⟨R', hR', h_mem_1705, h_loc_11755⟩ := hF'
  refine ⟨R + R', fun β hβ => ?_, ?_, nested_weight_add h_le_1430 h_loc_11755⟩
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with hβ | hβ
    exacts [hR β hβ, hR' β hβ]
  · rw [add_sub_add_comm]
    exact add_mem hne_107 h_mem_1705

private lemma weighted_polynomial_substitution_condition.exi_106 {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : weighted_polynomial_substitution_condition w u a G y F) : weighted_polynomial_substitution_condition w u a G y (-F) := by
  obtain ⟨R, hR, hne_107, h_le_1430⟩ := hF
  refine ⟨-R, fun β hβ => hR β (by rwa [support_neg] at hβ), ?_, nested_weight_neg h_le_1430⟩
  rw [neg_sub_neg, ← neg_sub]
  exact neg_mem hne_107

private lemma weighted_polynomial_substitution_condition.weighted_polynomial_of_support {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF' : weighted_polynomial_substitution_condition w u a G y F') (h : F - F' ∈ Ideal.span (Set.range G)) :
        weighted_polynomial_substitution_condition w u a G y F := by
  obtain ⟨R, hR, hne_107, h_le_1430⟩ := hF'
  refine ⟨R, hR, ?_, h_le_1430⟩
  rw [← sub_add_sub_cancel F F' R]
  exact add_mem h hne_107

private lemma weighted_polynomial_condition_sum {ι : Type} (s : Finset ι)
    (F : ι → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (hF : ∀ i ∈ s, weighted_polynomial_substitution_condition w u a G y (F i)) : weighted_polynomial_substitution_condition w u a G y (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => weighted_polynomial_substitution_condition.add) weighted_polynomial_zero hF

private lemma weighted_monomial_support_bound {g : ℕ} (hG : polynomial_family_weight_condition u a g G)
    (h_le_422 : ∀ v, nested_weight_condition w u (G v) g)
    (n : ℕ) : ∀ (β : φ →₀ ℕ) (c : Polynomial (MvPolynomial σ K)), weight u β = n →
      (∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) →
          weighted_polynomial_substitution_condition w u a G y (monomial β c) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro β c h_loc_13390 hc
  by_cases height_bound_scaled_monomial : ∀ v, β v < a v
  · refine ⟨monomial β c, fun γ hγ => ?_, by simp, nested_weight_monomial hc⟩
    rw [Finset.mem_singleton.mp (support_monomial_subset hγ)]
    exact height_bound_scaled_monomial
  push Not at height_bound_scaled_monomial
  obtain ⟨v, wed_100⟩ := height_bound_scaled_monomial
  obtain ⟨hav, hei_109⟩ := hG.2 v
  set β' := β - Finsupp.single v (a v)
  have hβ : β = β' + Finsupp.single v (a v) :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr wed_100)).symm
  have h_loc_21954 : weight u β = weight u β' + g := by
    rw [hβ, map_add, weight_single, smul_eq_mul, hav]
  set H := G v - X v ^ a v
  have hsplit : monomial β c = monomial β' c * G v - ∑ γ ∈ H.support,
      monomial (β' + γ) (c * H.coeff γ) := by
    simp_rw [← monomial_mul_monomial, ← Finset.mul_sum, ← as_sum, H, mul_sub, X_pow_eq_monomial,
        monomial_mul_monomial, mul_one,
      ← hβ, sub_sub_cancel]
  have hsum : weighted_polynomial_substitution_condition w u a G y (∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ)) := by
    refine weighted_polynomial_condition_sum _ _ fun γ hγ => ?_
    have h_le_1456 := hei_109 γ hγ
    have eva_108 : Finsupp.single v (a v) ≠ γ := by
      rintro rfl
      rw [weight_single, smul_eq_mul, hav] at h_le_1456
      exact lt_irrefl _ h_le_1456
    have h_loc_12326 : H.coeff γ = (G v).coeff γ := by
      simp [H, coeff_X_pow, eva_108]
    refine ih _ ?_ _ _ rfl fun i m hm => ?_
    · rw [← h_loc_13390, map_add, h_loc_21954]
      omega
    obtain ⟨j, k, m₁, hm₁, m₂, hm₂, rfl⟩ := support_coeff_mul_decomposition hm
    have h₁ := hc j m₁ hm₁
    have h₂ := h_le_422 v γ k m₂ (h_loc_12326 ▸ hm₂)
    rw [map_add, map_add]
    omega
  rw [hsplit]
  refine hsum.exi_106.weighted_polynomial_of_support ?_
  rw [sub_neg_eq_add, sub_add_cancel]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)

theorem weighted_polynomial_property : exists_weighted_bounded_remainder := by
  intro σ φ K _ _ w u a g y G F hG h_le_422 hF
  classical
  rw [as_sum F]
  exact weighted_polynomial_condition_sum _ _ fun β _ => weighted_monomial_support_bound hG h_le_422 _ β _ rfl fun i m hm =>
      hF β i m hm

end w_arith.MultivariatePolynomialCoefficients

end

end
