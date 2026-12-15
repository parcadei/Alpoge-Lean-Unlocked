module
public import P.BoundedIntegralPolynomialData_M76093

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.EffectiveForm_1

variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K]

private def coordinate_relation_term (i : ι) : RelationTerm fun _ : ι => 2 := ⟨(i, 0), Nat.two_pos⟩

private theorem coordinate_relation_term_injective : Function.Injective (coordinate_relation_term (ι := ι)) := fun i j h => by
  simpa [coordinate_relation_term] using congrArg (fun v : RelationTerm fun _ : ι => 2 => v.1.1) h

variable (K) in
private def quadratic_variable_substitution {σ : Type} (f : σ → ι) : MvPolynomial σ ℤ →+* Pol_101 K fun _ : ι => 2 :=
  (aeval fun s => (X (coordinate_relation_term (f s)) : Pol_101 K fun _ : ι => 2)).toRingHom

private theorem single_coordinate_weight_eq_div (i : ι) (k : ℕ) :
    finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single (coordinate_relation_term i) k) = k / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single]
  simp only [exists_monic_division_degree_bound, coordinate_relation_term, Pi.one_apply, one_mul, nsmul_eq_mul, zero_add, pow_one]
  field_simp

private theorem weight_rename_of_proportional {σ : Type} (f : σ → ι) (n : σ →₀ ℕ) :
    finrank_adjoin_le_card_of_galois_labels p 1 (n.mapDomain fun s => coordinate_relation_term (f s)) = n.degree / p := by
  induction n using Finsupp.induction_linear with
  | zero => simp [finrank_adjoin_le_card_of_galois_labels]
  | add n n' hn hn' => rw [Finsupp.mapDomain_add, support_partial_degree_add, hn, hn', map_add]; push_cast; ring
  | single s k => rw [Finsupp.mapDomain_single, single_coordinate_weight_eq_div, Finsupp.degree_single]

omit [Fact p.Prime] in
private theorem quadratic_substitution_eq_rename {σ : Type} (f : σ → ι) (c : MvPolynomial σ ℤ) :
    quadratic_variable_substitution K f c = rename (fun s => coordinate_relation_term (f s)) (map (Int.castRingHom K) c) := by
  induction c using MvPolynomial.induction_on with
  | C n => simp [quadratic_variable_substitution]
  | add c c' hc hc' => rw [map_add, hc, hc', map_add, map_add]
  | mul_X c s hc => rw [map_mul, map_mul, map_mul, hc]; simp [quadratic_variable_substitution]

private theorem substitution_mem_weight_filtration_1 {σ : Type} {f : σ → ι} (hf : Function.Injective f)
    (c : MvPolynomial σ ℤ) : quadratic_variable_substitution K f c ∈ weight_filtration_1 p _ K 1 (c.totalDegree / p) := by
  classical
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [quadratic_substitution_eq_rename, support_rename_of_injective (f := fun s => coordinate_relation_term (f s))
    (coordinate_relation_term_injective.comp hf)] at ha
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 ha
  rw [weight_rename_of_proportional]
  gcongr
  exact_mod_cast le_totalDegree (support_map_subset _ _ hn)

private theorem coeff_zero_witt_lift (f : MvPolynomial ι ℤ) :
    (aeval_witt_coordinates p K f).coeff 0 = quadratic_variable_substitution K id f := by
  have h := DFunLike.congr_fun
    (comp_aeval (R := ℤ) (exists_universal_support_polynomial p (fun _ : ι => 2) K)
      (WittVector.constantCoeff (p := p)).toIntAlgHom) f
  refine (WittVector.constantCoeff_apply _).symm.trans (h.trans ?_)
  simp [quadratic_variable_substitution, exists_universal_support_polynomial, coordinate_relation_term, WittVector.constantCoeff_apply]
  rfl

private theorem eval_witt_coordinate_minor (𝒟 : PolynomialEliminationData ι) (l : {l // l ∉ 𝒟.T}) :
    (aeval_witt_coordinates p K (𝒟.rel l)).coeff 0 =
      (𝒟.ν l).eval₂ (quadratic_variable_substitution K Subtype.val) (X (coordinate_relation_term l.1)) := by
  rw [coeff_zero_witt_lift, PolynomialEliminationData.rel, eval_nested_polynomial, Polynomial.hom_eval₂]
  congr 1
  · exact MvPolynomial.ringHom_ext (fun n => by simp [quadratic_variable_substitution]) fun i => by simp [quadratic_variable_substitution]
  · simp [quadratic_variable_substitution]

private theorem lead_pow_eq_prod_leading_coeff [Fintype ι] [DecidableEq ι] (𝒟 : PolynomialEliminationData ι) (g : ℕ) :
    padic_polynomial_hom p K 𝒟.lead ^ g = ∏ l, quadratic_variable_substitution K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) := by
  rw [padic_polynomial_hom, coeff_zero_witt_lift, PolynomialEliminationData.lead, map_prod, ← pow_mul, ← Finset.prod_pow,
    mul_comm p g]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [quadratic_variable_substitution, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
  rfl

private theorem substitution_support_restriction {σ : Type} {f : σ → ι} (hf : Function.Injective f)
    (u : ι) (m : Mat_100 fun _ : ι => 2) (ν : Polynomial (MvPolynomial σ ℤ)) :
    monomial m (1 : K) * ν.eval₂ (quadratic_variable_substitution K f) (X (coordinate_relation_term u)) ∈ restrictSupport K
      {a | ∃ i, ∃ n ∈ (ν.coeff i).support,
        a = m + n.mapDomain (fun s => coordinate_relation_term (f s)) + Finsupp.single (coordinate_relation_term u) i} := by
  classical
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mem_restrictSupport_iff]
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul _ _ ha)
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hc)
  rw [quadratic_substitution_eq_rename, support_rename_of_injective (f := fun s => coordinate_relation_term (f s))
    (coordinate_relation_term_injective.comp hf)] at hc₁
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hc₁
  rw [X_pow_eq_monomial] at hc₂
  rw [Finset.mem_singleton.1 (support_monomial_subset hb),
    Finset.mem_singleton.1 (support_monomial_subset hc₂)]
  exact ⟨i, n, support_map_subset _ _ hn, by rw [add_assoc]⟩

private theorem weight_of_substituted_monomial {σ : Type} (f : σ → ι) (u : ι) (m : Mat_100 fun _ : ι => 2)
    (n : σ →₀ ℕ) (i : ℕ) {D : ℝ} {b : ℕ} (hm : finrank_adjoin_le_card_of_galois_labels p 1 m ≤ D) (hn : n.degree + i ≤ b * p) :
    finrank_adjoin_le_card_of_galois_labels p 1 (m.erase (coordinate_relation_term u) + n.mapDomain (fun s => coordinate_relation_term (f s)) +
      Finsupp.single (coordinate_relation_term u) i) ≤ D + b := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hsplit := congrArg (finrank_adjoin_le_card_of_galois_labels p 1) (Finsupp.single_add_erase (coordinate_relation_term u) m)
  rw [support_partial_degree_add, single_coordinate_weight_eq_div] at hsplit
  have hk : (0 : ℝ) ≤ m (coordinate_relation_term u) / p := by positivity
  have hn' : ((n.degree : ℝ) + i) / p ≤ b := by
    rw [div_le_iff₀ hp]
    exact_mod_cast hn
  rw [support_partial_degree_add, support_partial_degree_add, weight_rename_of_proportional, single_coordinate_weight_eq_div, add_assoc, ← add_div]
  linarith

private def replace {σ : Type} (f : σ → ι) (u : ι) (B : Pol_101 K fun _ : ι => 2)
    (P : ℕ → Polynomial (MvPolynomial σ ℤ)) : Pol_101 K fun _ : ι => 2 :=
  ∑ m ∈ B.support, B.coeff m • (monomial (m.erase (coordinate_relation_term u)) (1 : K) *
    (P (m (coordinate_relation_term u))).eval₂ (quadratic_variable_substitution K f) (X (coordinate_relation_term u)))

private theorem replace_mem_restrict_support {σ : Type} {f : σ → ι} (hf : Function.Injective f) (u : ι)
    (B : Pol_101 K fun _ : ι => 2) (P : ℕ → Polynomial (MvPolynomial σ ℤ)) :
    replace f u B P ∈ restrictSupport K {a | ∃ m ∈ B.support, ∃ i,
      ∃ n ∈ ((P (m (coordinate_relation_term u))).coeff i).support, a = m.erase (coordinate_relation_term u) +
        n.mapDomain (fun s => coordinate_relation_term (f s)) + Finsupp.single (coordinate_relation_term u) i} :=
  Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (restrictSupport_mono K
    (by rintro _ ⟨i, n, hn, ha⟩; exact ⟨m, hm, i, n, hn, ha⟩) (substitution_support_restriction hf u _ _))

private theorem replace_mem_weight_filtration {σ : Type} {f : σ → ι} (hf : Function.Injective f) (u : ι)
    {B : Pol_101 K fun _ : ι => 2} {P : ℕ → Polynomial (MvPolynomial σ ℤ)} {D : ℝ} {b : ℕ}
    (hB : B ∈ weight_filtration_1 p _ K 1 D) (hP : ∀ m ∈ B.support, ∀ i,
      ∀ n ∈ ((P (m (coordinate_relation_term u))).coeff i).support, n.degree + i ≤ b * p) :
    replace f u B P ∈ weight_filtration_1 p _ K 1 (D + b) := by
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  obtain ⟨m, hm, i, n, hn, rfl⟩ := (mem_restrictSupport_iff K).1 (replace_mem_restrict_support hf u B P) ha
  exact weight_of_substituted_monomial f u m n i (mem_iff_support_weight_le.1 hB m hm) (hP m hm i n hn)

private theorem mem_weight_filtration_mono_2 {γ γ' : ℝ} (h : γ ≤ γ') :
    weight_filtration_1 p (fun _ : ι => 2) K 1 γ ≤ weight_filtration_1 p _ K 1 γ' :=
  fun _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

private theorem mul_weight_filtration_mono {H : Submodule K (Pol_101 K fun _ : ι => 2)} {γ γ' : ℝ} (h : γ ≤ γ') :
    H * weight_filtration_1 p _ K 1 γ ≤ H * weight_filtration_1 p _ K 1 γ' :=
  mul_le_mul' le_rfl (mem_weight_filtration_mono_2 h)

private theorem mul_mem_mul_weight_filtration {H : Submodule K (Pol_101 K fun _ : ι => 2)} {x y : Pol_101 K fun _ : ι => 2}
    {γ γ' : ℝ} (hx : x ∈ H * weight_filtration_1 p _ K 1 γ) (hy : y ∈ weight_filtration_1 p _ K 1 γ') :
    x * y ∈ H * weight_filtration_1 p _ K 1 (γ + γ') := by
  refine Submodule.mul_induction_on hx (fun h hh d hd => ?_) fun u u' hu hu' => ?_
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul hh (mul_mem_weight_filtration_add_2 hd hy)
  · rw [add_mul]
    exact add_mem hu hu'

private theorem polynomial_bound_of_tensor_height (ten_101 : multivariate_polynomial_condition_95) {σ : Type} {f : σ → ι}
    (hf : Function.Injective f) (u : ι) (hu : ∀ s, f s ≠ u) {g : ℕ}
    {ν : Polynomial (MvPolynomial σ ℤ)} (hν : height_polynomial_bound g ν) (hN : 0 < ν.natDegree) {D : ℝ}
    {B : Pol_101 K fun _ : ι => 2} (hB : B ∈ weight_filtration_1 p _ K 1 D)
    (he : ∀ m ∈ B.support, m (coordinate_relation_term u) ≤ g * p) :
    ∃ Q R : Pol_101 K fun _ : ι => 2, quadratic_variable_substitution K f ν.leadingCoeff ^ (g * p) * B =
      Q * ν.eval₂ (quadratic_variable_substitution K f) (X (coordinate_relation_term u)) + R ∧ Q ∈ weight_filtration_1 p _ K 1 (D + (g * (g + 2) : ℕ)) ∧
      R ∈ weight_filtration_1 p _ K 1 (D + (g * (g + 2) : ℕ)) ∧ ∀ a ∈ R.support, a (coordinate_relation_term u) < ν.natDegree ∧
        ∃ m ∈ B.support, ∀ w, w ≠ u → (∀ s, f s ≠ w) → a (coordinate_relation_term w) = m (coordinate_relation_term w) := by
  classical
  have height_ratio_le : ∀ j, ∃ q r : Polynomial (MvPolynomial σ ℤ), j ≤ g * p →
      Polynomial.C ν.leadingCoeff ^ (g * p) * Polynomial.X ^ j = q * ν + r ∧
        r.natDegree < ν.natDegree ∧ q.natDegree ≤ j ∧
        ∀ k, Bounded_1 (g * p * (g + 1)) (q.coeff k) ∧ Bounded_1 (g * p * (g + 1)) (r.coeff k) := by
    intro j
    by_cases hj : j ≤ g * p
    · obtain ⟨q, r, h₁, h₂, h₃, h₄, -⟩ := ten_101 σ g (g * p) j ν hν hN hj
      exact ⟨q, r, fun _ => ⟨h₁, h₂, h₃, h₄⟩⟩
    · exact ⟨0, 0, fun h => absurd h hj⟩
  choose q r hqr using height_ratio_le
  have hgp : g ≤ g * p := Nat.le_mul_of_pos_right g (Fact.out : p.Prime).pos
  have hsize : g * p * (g + 1) + g * p = g * (g + 2) * p := by ring
  have eva_108 : ∀ (P : Polynomial (MvPolynomial σ ℤ)) i n, n ∈ (P.coeff i).support →
      i ≤ P.natDegree := fun P i n hn =>
    Polynomial.le_natDegree_of_ne_zero fun h0 => by simp [h0] at hn
  have h_loc_16179 : ∀ (P : Polynomial (MvPolynomial σ ℤ)) i n, n ∈ (P.coeff i).support →
      Bounded_1 (g * p * (g + 1)) (P.coeff i) → n.degree ≤ g * p * (g + 1) := fun P i n hn hb =>
    (le_totalDegree hn).trans hb.1
  refine ⟨replace f u B q, replace f u B r, ?_, replace_mem_weight_filtration hf u hB fun m hm i n hn => ?_,
    replace_mem_weight_filtration hf u hB fun m hm i n hn => ?_, fun a ha => ?_⟩
  · conv_lhs => rw [as_sum B]
    rw [replace, replace, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : monomial m (B.coeff m) = C (B.coeff m) * monomial
        (m.erase (coordinate_relation_term u) + Finsupp.single (coordinate_relation_term u) (m (coordinate_relation_term u))) 1 := by
      rw [C_mul_monomial, mul_one, add_comm, Finsupp.single_add_erase]
    have key := congrArg (Polynomial.eval₂ (quadratic_variable_substitution K f) (X (coordinate_relation_term u))) (hqr _ (he m hm)).1
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_C, Polynomial.eval₂_X] at key
    rw [hm', monomial_add_single, smul_eq_C_mul, smul_eq_C_mul]
    linear_combination (C (B.coeff m) * monomial (m.erase (coordinate_relation_term u)) (1 : K)) * key
  · have h₁ := h_loc_16179 _ i n hn ((hqr _ (he m hm)).2.2.2 i).1
    have h₂ := (eva_108 _ i n hn).trans (hqr _ (he m hm)).2.2.1
    linarith [he m hm]
  · have h₁ := h_loc_16179 _ i n hn ((hqr _ (he m hm)).2.2.2 i).2
    have h₂ := (eva_108 _ i n hn).trans_lt (hqr _ (he m hm)).2.1
    linarith [hν.1]
  · obtain ⟨m, hm, i, n, hn, rfl⟩ := (mem_restrictSupport_iff K).1 (replace_mem_restrict_support hf u B r) ha
    have hrange : ∀ w, (∀ s, f s ≠ w) → coordinate_relation_term w ∉ Set.range fun s => coordinate_relation_term (f s) :=
      fun w hw ⟨s, hs⟩ => hw s (coordinate_relation_term_injective hs)
    refine ⟨?_, m, hm, fun w hw hwf => ?_⟩
    · have hi := (eva_108 _ i n hn).trans_lt (hqr _ (he m hm)).2.1
      simpa [Finsupp.mapDomain_of_notMem_range _ _ (hrange u hu)] using hi
    · have hvw : coordinate_relation_term u ≠ coordinate_relation_term w := fun h => hw (coordinate_relation_term_injective h).symm
      simp [Finsupp.erase_ne hvw.symm, Finsupp.mapDomain_of_notMem_range _ _ (hrange w hwf), hvw]

private theorem integral_scaling_avoid_primes [Fintype ι] [DecidableEq ι] (ten_101 : multivariate_polynomial_condition_95) (𝒟 : PolynomialEliminationData ι)
    {g : ℕ} (h_loc_11149 : 𝒟.Sized_1 g) {A : Pol_101 K fun _ : ι => 2} (hA : A ∈ weight_filtration_1 p _ K 1 g)
    (s : Finset {l // l ∉ 𝒟.T}) : ∃ r : Pol_101 K fun _ : ι => 2,
      r ∈ weight_filtration_1 p _ K 1 (g + s.card * (g * (g + 2)) : ℕ) ∧
      (∀ a ∈ r.support, ∀ l, (l ∈ s → a (coordinate_relation_term l.1) < (𝒟.ν l).natDegree) ∧
        (l ∉ s → a (coordinate_relation_term l.1) ≤ g * p)) ∧
      (∏ l ∈ s, quadratic_variable_substitution K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p)) * A - r ∈
        Submodule.span K (Set.range fun l => (aeval_witt_coordinates p K (𝒟.rel l)).coeff 0) *
          weight_filtration_1 p _ K 1 (g + s.card * (g * (g + 2)) : ℕ) := by
  classical
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨A, by simpa using hA, fun a ha l => ⟨fun h => absurd h (Finset.notMem_empty _),
      fun _ => ?_⟩, by simp⟩
    have hsplit := congrArg (finrank_adjoin_le_card_of_galois_labels p 1) (Finsupp.single_add_erase (coordinate_relation_term l.1) a)
    rw [support_partial_degree_add, single_coordinate_weight_eq_div] at hsplit
    have h₀ := degree_nonneg_of_effective (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one)
      (a.erase (coordinate_relation_term l.1))
    have hle : (a (coordinate_relation_term l.1) : ℝ) / p ≤ g := by linarith [mem_iff_support_weight_le.1 hA a ha]
    rw [div_le_iff₀ hp] at hle
    exact_mod_cast hle
  | insert l s hl ih =>
    obtain ⟨r, hr, parabolic_lie_automorphism_exp_of_nilpotent_ad, hmem⟩ := ih
    have hT : ∀ (w : {l // l ∉ 𝒟.T}) (t : 𝒟.T), (t : ι) ≠ w := fun w t h => w.2 (h ▸ t.2)
    obtain ⟨Q, R, hQR, hQ, hR, hRs⟩ := polynomial_bound_of_tensor_height ten_101 Subtype.val_injective l.1 (hT l)
      (h_loc_11149.bounded l) (h_loc_11149.pos l) hr fun m hm => (parabolic_lie_automorphism_exp_of_nilpotent_ad m hm l).2 hl
    have hbound : ((g + s.card * (g * (g + 2)) : ℕ) : ℝ) + (g * (g + 2) : ℕ) =
        (g + (insert l s).card * (g * (g + 2)) : ℕ) := by
      rw [Finset.card_insert_of_notMem hl]
      push_cast
      ring
    refine ⟨R, hbound ▸ hR, fun a ha l' => ?_, ?_⟩
    · obtain ⟨hlt, m, hm, hmw⟩ := hRs a ha
      by_cases h : l' = l
      · subst h
        exact ⟨fun _ => hlt, fun h' => absurd (Finset.mem_insert_self _ _) h'⟩
      · rw [hmw l'.1 (fun h' => h (Subtype.ext h')) (hT l'), Finset.mem_insert]
        simpa [h] using parabolic_lie_automorphism_exp_of_nilpotent_ad m hm l'
    · have hρ : (𝒟.ν l).eval₂ (quadratic_variable_substitution K Subtype.val) (X (coordinate_relation_term l.1)) ∈
          Submodule.span K (Set.range fun l => (aeval_witt_coordinates p K (𝒟.rel l)).coeff 0) :=
        Submodule.subset_span ⟨l, eval_witt_coordinate_minor 𝒟 l⟩
      have hlc : quadratic_variable_substitution K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) ∈
          weight_filtration_1 p _ K 1 (g * (g + 2) : ℕ) := by
        refine mem_weight_filtration_mono_2 ?_ (pow_mem_weight_filtration_4 (substitution_mem_weight_filtration_1 Subtype.val_injective _) _)
        have hd : ((𝒟.ν l).leadingCoeff.totalDegree : ℝ) ≤ g :=
          by exact_mod_cast ((h_loc_11149.bounded l).2 _).1
        have hgp := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ g * p)
        rw [mul_div_assoc', div_le_iff₀ hp]
        push_cast
        nlinarith
      rw [Finset.prod_insert hl, ← hbound]
      rw [show quadratic_variable_substitution K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) *
          (∏ l ∈ s, quadratic_variable_substitution K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p)) * A - R =
          ((∏ l ∈ s, quadratic_variable_substitution K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p)) * A - r) *
            quadratic_variable_substitution K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) +
          (𝒟.ν l).eval₂ (quadratic_variable_substitution K Subtype.val) (X (coordinate_relation_term l.1)) * Q by linear_combination hQR]
      exact add_mem (mul_mem_mul_weight_filtration hmem hlc)
        (mul_weight_filtration_mono (by simp) (Submodule.mul_mem_mul hρ hQ))

private theorem le_lift_of_le_iterate {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    g + g * (g * (g + 2)) ≤ G' g := by
  have homogeneous_component_eq_self_1 : ∀ b, b ≤ G b := fun b =>
    (Nat.le_self_pow (by omega) (b + 2)).trans' (by omega) |>.trans (hG.1.2 b)
  have h_loc_11490 : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih => exact fun b => (homogeneous_component_eq_self_1 b).trans (by rw [Function.iterate_succ_apply]; exact ih _)
  have ten_101 : g + g * (g * (g + 2)) ≤ (g + 2) ^ (g + 2) := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp
    · calc g + g * (g * (g + 2)) ≤ (g + 2) ^ 3 := by nlinarith
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc g + g * (g * (g + 2)) ≤ G g := ten_101.trans (hG.1.2 g)
    _ ≤ G^[98] (G g) := h_loc_11490 98 _
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hG.2 g

theorem number_field_valuation_bound_34 : bound_on_number_field_valuations := by
  classical
  intro _ ten_101 G G' hG _ ι _ _ 𝒟 g h_loc_11149 p _ K _ _ A hA
  obtain ⟨r, hr, parabolic_lie_automorphism_exp_of_nilpotent_ad, hmem⟩ := integral_scaling_avoid_primes ten_101 𝒟 h_loc_11149 hA Finset.univ
  refine ⟨r, fun l => (degreeOf_lt_iff (h_loc_11149.pos l)).2 fun a ha =>
    (parabolic_lie_automorphism_exp_of_nilpotent_ad a ha l).1 (Finset.mem_univ _), ?_⟩
  rw [lead_pow_eq_prod_leading_coeff]
  refine mul_weight_filtration_mono ?_ hmem
  have hcard : (Finset.univ : Finset {l // l ∉ 𝒟.T}).card ≤ g :=
    (Fintype.card_subtype_le _).trans h_loc_11149.card_le
  have := (Nat.add_le_add_left (Nat.mul_le_mul_right (g * (g + 2)) hcard) g).trans (le_lift_of_le_iterate hG g)
  exact_mod_cast this

end w_arith.scalar_extension_condition_1.EffectiveForm_1
