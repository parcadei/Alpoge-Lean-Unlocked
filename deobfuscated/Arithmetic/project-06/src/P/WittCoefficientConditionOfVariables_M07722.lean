module
public import P.PolynomialExpressionBoundMapOfMonomial_M56476
public import P.WeightedPolynomialFiltration_M61130

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2
open w_arith.exists_symplectic_action_with_shift.Core (MonicPlaneModel)
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)
open w_arith.V.CoprimeSumHypotheses.mv_polynomial_relation_lifting_condition

private lemma polynomial_atlas_lift (hL : polynomial_family_hypothesis_2) (hI : polynomial_relation_condition_13) {p : ℕ} [Fact p.Prime] {m : ℕ}
    {K ι μ : Type} [Field K] [CharP K p] [Fintype ι] [Fintype μ] (Q : AnalyticCoordinateData K (m + 1) ι) (D : ℕ)
    (e : ι → ℤ) (ε N : ℕ) (R : Pol_101 K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : WittCoordinateLift p ι A) (u : WittVector p A) (t : ι →
        A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) → (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^
          ε) →
      (∀ l, MonicPlaneModel (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
            R)
    (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : WittCoordinateLift p ι Ω) (u : WittVector p Ω)
    (y : Option ι → μ → Ω) (I : Mat_100 fun _ : μ => m + 1)
    (hx : ∀ l, (x l).coeff 0 ≠ 0) (hu : u.coeff 0 ≠ 0) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hy : ε ≠ 0 → ∀ a, y none a = 0)
    (hA : UniformSectionFrameBounds p m (adjoint_span_index p m I) (shift p m x Q)) :
    u.coeff 0 ^ (N * p ^ m) * (polynomial_expression_bound_map_of_monomials p m (fun l a => (x l).coeff 0 *
        (y (some l) a + e l * y none a / u.coeff 0)) (weighted_sum_on_count_fibre p m (adjoint_span_index p m I) (shift p m x
            Q))).coeff I =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        (ev K _ (witt_coordinate_lift_succ p m (adjoint_span_index p m I) u u' (fun l => (t l).coeff 0) y) R).coeff I := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set w := adjoint_span_index p m I with hw
  obtain ⟨x', coefficient_linear_map_3, hx0, hrel⟩ := witt_coordinate_unit_lift (m := m) hL e x u' u y w hu hxu
  obtain ⟨h_loc_23078, shear_error_le_max⟩ := hI p m K Ω ι μ Q x _ x' w hA coefficient_linear_map_3
  set mk := Ideal.Quotient.mk (truncated_witt_ideal p m μ Ω w) with uniform_intermediate_valuation_condition_1
  set U := witt_polynomial_lift_2 m u (y none) with hU
  set U' : WittCoordinateLift p ι (Pol_101 Ω fun _ : μ => m + 1) := fun l => witt_polynomial_lift_2 m (u' l) fun a => (u' l).coeff 0 * y
      (some l) a
    with hU'
  set T : ι → Pol_101 Ω fun _ : μ => m + 1 := fun l => weighted_polynomial_atlas m w ((t l).coeff 0) (y (some l)) with hT
  have h_loc_10578 : U.coeff 0 = C (u.coeff 0) + truncated_linear_form m (y none) := witt_lift_coeff_zero m u _
  have hcU : constantCoeff (U.coeff 0) = u.coeff 0 := by
    rw [h_loc_10578, map_add, constant_coeff_truncated_linear_form, constantCoeff_C, add_zero]
  have h_loc_14729 : (Ideal.Quotient.mkₐ K (truncated_witt_ideal p m μ Ω w)).toRingHom = mk := RingHom.ext fun _ =>
      rfl
  have key := hR ((Pol_101 Ω fun _ : μ => m + 1) ⧸ truncated_witt_ideal p m μ Ω w) (WittCoordinateLift.map mk x') (WittCoordinateLift.map mk U')
    (WittVector.map mk U) (fun l => mk (T l))
    (fun l => by
      rw [WittCoordinateLift.map, WittVector.map_coeff]
      exact is_unit_mod_witt_bound (by rw [hx0]; exact hx l))
    (by
      rw [WittVector.map_coeff]
      exact is_unit_mod_witt_bound (by rw [hcU]; exact hu))
    (fun l => by
      have h0 : (t l).coeff 0 * (u' l).coeff 0 = u.coeff 0 ^ ε := by
        have := congrArg (fun z => WittVector.constantCoeff z) (ht l)
        simp only [map_mul, map_pow, WittVector.constantCoeff_apply] at this
        exact this
      have h_loc_218 : (U' l).coeff 0 = C ((u' l).coeff 0) * (1 + truncated_linear_form m (y (some l))) := by
        rw [hU', witt_lift_coeff_zero, truncated_linear_form_mul]; ring
      rw [WittCoordinateLift.map, WittVector.map_coeff, WittVector.map_coeff, ← map_mul, ← map_pow, h_loc_218, hT]
      simp only [weighted_polynomial_atlas]
      have hg : C ((t l).coeff 0) * (∑ i ∈ Finset.range (w + 1), (-truncated_linear_form m (y (some l))) ^ i) *
          (C ((u' l).coeff 0) * (1 + truncated_linear_form m (y (some l)))) =
          C (u.coeff 0 ^ ε) - C (u.coeff 0 ^ ε) * (-truncated_linear_form m (y (some l))) ^ (w + 1) := by
        rw [← h0, map_mul]
        have := mul_neg_geom_sum (-truncated_linear_form m (y (some l))) (w + 1)
        rw [sub_neg_eq_add] at this
        linear_combination (C ((t l).coeff 0) * C ((u' l).coeff 0)) * this
      rw [hg, map_sub, map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr
        (pow_mem_truncated_witt_ideal (by rw [map_neg, constant_coeff_truncated_linear_form, neg_zero]) w), mul_zero,
            sub_zero]
      rcases eq_or_ne ε 0 with h | h
      · simp [h]
      · rw [h_loc_10578, show y none = fun _ => 0 from funext (hy h)]
        simp [truncated_linear_form, map_pow])
    (fun l => by
      have := hrel l
      simpa only [map_mul, map_pow, WittCoordinateLift.map] using this)
  have hL' : mk (U.coeff 0 ^ (N * p ^ m) * ev K _ x' Q) =
      mk ((∏ l, (x' l).coeff 0) ^ (D * p ^ m) * ev K _ (witt_coordinate_lift_succ p m w u u' (fun l => (t l).coeff
          0) y) R) := by
    have e1 : ev K _ (WittCoordinateLift.map mk x') Q = mk (ev K _ x' Q) := by
      rw [← h_loc_14729, ← eval_frobenius_scaling]; rfl
    have e2 : ev K _ (Sum.elim (fun o : Option ι => o.elim (WittVector.map mk U) (WittCoordinateLift.map mk U'))
        fun l => WittVector.teichmuller p (mk (T l))) R =
        mk (ev K _ (witt_coordinate_lift_succ p m w u u' (fun l => (t l).coeff 0) y) R) := by
      refine Eq.trans (congrArg (fun z => ev K (fun _ : Option ι ⊕ ι => m + 1) z R) (funext fun z
          => ?_))
        (eval_frobenius_scaling (Ideal.Quotient.mkₐ K (truncated_witt_ideal p m μ Ω w)) _ R).symm
      rw [h_loc_14729]
      rcases z with (_ | l) | l
      · rfl
      · rfl
      · change WittVector.teichmuller p _ = WittVector.map _ (WittVector.teichmuller p _)
        rw [WittVector.map_teichmuller]
    rw [e1, e2] at key
    simpa only [map_mul, map_pow, map_prod, WittCoordinateLift.map, WittVector.map_coeff] using key
  have hb : constantCoeff ((∏ l, (x' l).coeff 0) ^ (D * p ^ m)) ≠ 0 := by
    rw [map_pow, map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun l _ => by rw [hx0]; exact hx l)
  have hc := truncated_ideal_cancel_constant h_loc_23078 hL' hb rfl
  rw [map_pow, hcU, map_pow, map_prod] at hc
  simp only [hx0] at hc
  rw [← hc, ← shear_error_le_max]
  simp only [weighted_sum_on_count_fibre, coeff_weightedHomogeneousComponent]
  split_ifs with h
  · rfl
  · exact (h rfl).elim

private def adjoint_span_bound_1 (p : ℕ) {ζ : Type} {dep : ζ → ℕ} (a : Mat_100 dep) : ℕ :=
  Finsupp.weight (fun v : RelationTerm dep => p ^ v.1.2) a

private def graded_atlas_locus (p : ℕ) {ζ : Type} (dep : ζ → ℕ) (K : Type) [CommRing K] (γ : ℤ) : Set (Pol_101 K dep)
    :=
  {x | ∀ a ∈ x.support, (adjoint_span_bound_1 p a : ℤ) ≤ γ}

private lemma graded_atlas_mul {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x y : Pol_101 K dep} (hx : x ∈ graded_atlas_locus p dep K γ) (hy : y ∈ graded_atlas_locus p dep K δ) :
    x * y ∈ graded_atlas_locus p dep K (γ + δ) := by
  classical
  intro a ha
  obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul x y ha)
  have e₁ := hx a₁ h₁
  have e₂ := hy a₂ h₂
  unfold adjoint_span_bound_1 at e₁ e₂ ⊢
  rw [map_add, Nat.cast_add]
  omega

private lemma mem_filtration_of_le_2 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x : Pol_101 K dep} (hx : x ∈ graded_atlas_locus p dep K γ) (h : γ ≤ δ) : x ∈ graded_atlas_locus p dep K δ :=
  fun a ha => (hx a ha).trans h

private lemma variable_mem_graded_locus {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (v : RelationTerm dep) :
    X v ∈ graded_atlas_locus p dep K (p ^ v.1.2 : ℕ) := by
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [adjoint_span_bound_1, Finsupp.weight_apply, Finsupp.sum_single_index]

private def witt_coefficient_filtration (p m : ℕ) (ζ μ K : Type) [Field K] :
    MultivariatePolynomial_2.Mri_100 (Pol_101 (Pol_101 K fun _ : ζ => m + 1) fun _ : μ => m + 1) where
  F γ :=
    { carrier := {P | ∀ b, P.coeff b ∈ graded_atlas_locus p (fun _ : ζ => m + 1) K (γ + adjoint_span_bound_1 p b)}
      add_mem' := fun {P Q} hP hQ b a ha => by
        classical
        rw [show (P + Q).coeff b = P.coeff b + Q.coeff b by simp] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        · exact hP b a h
        · exact hQ b a h
      zero_mem' := fun b a ha => by simp at ha
      neg_mem' := fun {P} hP b a ha => by
        rw [coeff_neg, support_neg] at ha
        exact hP b a ha }
  one := fun b a ha => by
    classical
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [support_one, Finset.mem_singleton] at ha
      subst ha
      simp [adjoint_span_bound_1]
    · simp at ha
  mul := fun {x y P Q} hP hQ b a ha => by
    classical
    rw [coeff_mul] at ha
    obtain ⟨⟨b₁, b₂⟩, hb, ha'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
    have h := graded_atlas_mul (hP b₁) (hQ b₂) a ha'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have : adjoint_span_bound_1 p b = adjoint_span_bound_1 p b₁ + adjoint_span_bound_1 p b₂ := by rw [← hb]; unfold adjoint_span_bound_1; rw [map_add]
    rw [this, Nat.cast_add]
    linarith

private lemma polynomial_filtration_monotone_2 (p m : ℕ) (ζ μ K : Type) [Field K] : Monotone (witt_coefficient_filtration p m ζ μ K).F :=
  fun _ _ h _ hP b => mem_filtration_of_le_2 (hP b) (by linarith)

private lemma constant_mem_witt_coefficient_filtration {p m : ℕ} {ζ μ K : Type} [Field K] {γ : ℤ} {c : Pol_101 K fun _ : ζ => m + 1}
    (hc : c ∈ graded_atlas_locus p _ K γ) : (C c : Pol_101 _ fun _ : μ => m + 1) ∈ (witt_coefficient_filtration p m ζ μ K).F γ := by
  classical
  intro b a ha
  rw [coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simpa [adjoint_span_bound_1] using hc a ha
  · simp at ha

private lemma variable_mem_witt_filtration {p m : ℕ} {ζ μ K : Type} [Field K] (v : RelationTerm fun _ : μ => m + 1) :
    (X v : Pol_101 (Pol_101 K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈
      (witt_coefficient_filtration p m ζ μ K).F (-(p ^ v.1.2 : ℕ) : ℤ) := by
  classical
  intro b a ha
  rw [coeff_X] at ha
  split_ifs at ha with h
  · subst h
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simp [adjoint_span_bound_1, Finsupp.weight_apply, Finsupp.sum_single_index]
  · simp at ha

private lemma witt_coefficient_condition_sum {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : MultivariatePolynomial_2.Mri_100 S} {γ : ℤ} {m : ℕ}
    {α : Type} (s : Finset α) (f : α → WittVector p S) (h : ∀ i ∈ s, MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (f i)) :
    MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j _; simp [(Φ.F _).zero_mem]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun i hi' => h i (Finset.mem_insert_of_mem
        hi'))

private lemma witt_coefficient_condition_of_variables {p : ℕ} {m : ℕ} {ζ μ K : Type} [Field K] (k : μ) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p m ζ μ K) (-1) m (exists_universal_support_polynomial p (fun _ : μ => m + 1) (Pol_101 K fun _ : ζ => m + 1) k) := by
  intro j hj
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  have := variable_mem_witt_filtration (p := p) (ζ := ζ) (K := K) (⟨(k, j), Nat.lt_succ_of_le hj⟩ : RelationTerm fun _ : μ
      => m + 1)
  simpa using this

private lemma graded_coeff_bound {p : ℕ} [Fact p.Prime] {m : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    (a : WittVector p (Pol_101 K fun _ : ζ => m + 1)) (c : μ → Pol_101 K fun _ : ζ => m + 1)
    (ha : ∀ j ≤ m, a.coeff j ∈ graded_atlas_locus p _ K (p ^ j : ℕ)) (hc : ∀ k, c k ∈ graded_atlas_locus p _ K 2) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p m ζ μ K) 1 m (witt_polynomial_lift_2 m a c) := by
  unfold witt_polynomial_lift_2
  refine MultivariatePolynomial_2.witt_coefficient_condition.add ?_ (witt_coefficient_condition_sum _ _ fun k _ => ?_)
  · intro j hj
    rw [WittVector.map_coeff]
    have := constant_mem_witt_coefficient_filtration (μ := μ) (ha j hj)
    simpa using this
  · have h := (MultivariatePolynomial_2.witt_coefficient_condition.witt_weight_bound_teichmuller (m := m) (p := p) (constant_mem_witt_coefficient_filtration (μ := μ) (hc k))).mul (witt_coefficient_condition_of_variables (p :=
      p) (ζ := ζ) (K := K) k)
    norm_num at h
    exact h

private lemma filtration_pow_mem {S : Type} [CommRing S] (Φ : MultivariatePolynomial_2.Mri_100 S) {x : S} (hx : x ∈ Φ.F 0) (n : ℕ) :
    x ^ n ∈ Φ.F 0 := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ]; simpa using Φ.mul ih hx

private lemma weighted_atlas_mem_filtration {p m w : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    {t : Pol_101 K fun _ : ζ => m + 1} {c : μ → Pol_101 K fun _ : ζ => m + 1} (ht : t ∈ graded_atlas_locus p _ K 1)
    (hc : ∀ k, c k ∈ graded_atlas_locus p _ K 1) : weighted_polynomial_atlas m w t c ∈ (witt_coefficient_filtration p m ζ μ K).F 1 := by
  unfold weighted_polynomial_atlas
  have hL : truncated_linear_form m c ∈ (witt_coefficient_filtration p m ζ μ K).F 0 := by
    unfold truncated_linear_form
    refine AddSubgroup.sum_mem _ fun k _ => ?_
    have := (witt_coefficient_filtration p m ζ μ K).mul (constant_mem_witt_coefficient_filtration (μ := μ) (hc k))
      (variable_mem_witt_filtration (p := p) (ζ := ζ) (K := K) (⟨(k, 0), Nat.succ_pos m⟩ : RelationTerm fun _ : μ => m + 1))
    simpa using this
  have hs : ∑ i ∈ Finset.range (w + 1), (-truncated_linear_form m c) ^ i ∈ (witt_coefficient_filtration p m ζ μ K).F 0 :=
    AddSubgroup.sum_mem _ fun i _ => filtration_pow_mem _ (AddSubgroup.neg_mem _ hL) i
  simpa using (witt_coefficient_filtration p m ζ μ K).mul (constant_mem_witt_coefficient_filtration (μ := μ) ht) hs

private lemma universal_support_coeff_mem {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) (j : ℕ) (hj : j ≤ m) :
    (exists_universal_support_polynomial p (fun _ : ζ => m + 1) K v).coeff j ∈ graded_atlas_locus p (fun _ : ζ => m + 1) K (p ^ j : ℕ) := by
  have h := variable_mem_graded_locus (p := p) (K := K) (dep := fun _ : ζ => m + 1) ⟨(v, j), Nat.lt_succ_of_le hj⟩
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  exact h

private lemma universal_constant_coeff_mem {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) :
    (exists_universal_support_polynomial p (fun _ : ζ => m + 1) K v).coeff 0 ∈ graded_atlas_locus p (fun _ : ζ => m + 1) K 1 := by
  simpa using universal_support_coeff_mem (p := p) (K := K) v 0 (Nat.zero_le m)

private lemma scaled_weight_eq_weights {p m : ℕ} [Fact p.Prime] {ζ : Type} (a : Mat_100 fun _ : ζ => m + 1) :
    finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ m = adjoint_span_bound_1 p a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [finrank_adjoin_le_card_of_galois_labels, adjoint_span_bound_1, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [exists_monic_division_degree_bound, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

private lemma weight_eq_adjoint_span_bound {p : ℕ} {ζ : Type} {dep : ζ → ℕ} (a : Mat_100 dep) :
    Finsupp.weight (fun v : RelationTerm dep => ((p ^ v.1.2 : ℕ) : ℤ)) a = (adjoint_span_bound_1 p a : ℤ) := by
  simp only [adjoint_span_bound_1, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_mul]

private lemma rational_adjoint_filtration_bound {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι μ : Type} [Field K]
    [Fintype μ] (k θ : ℕ) (R : Pol_101 K fun _ : Option ι ⊕ ι => m + 1)
    (hR : R ∈ weight_filtration_1 p (fun _ : Option ι ⊕ ι => m + 1) K 1 k) (I : Mat_100 fun _ : μ => m + 1)
    (hI : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ θ) :
    let univ := exists_universal_support_polynomial p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K
    (ev K _ (witt_coordinate_lift_succ p m (adjoint_span_index p m I) (univ (.inl (.inl none))) (fun l => univ (.inl (.inl
        (some l))))
      (fun l => (univ (.inl (.inr l))).coeff 0) (fun o a => (univ (.inr (o, a))).coeff 0)) R).coeff
          I ∈
      weight_filtration_1 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ) := by
  intro univ
  have hΦ := polynomial_filtration_monotone_2 p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K
  set Φ := witt_coefficient_filtration p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K with h_arg_2180
  have hargs : ∀ z, MultivariatePolynomial_2.witt_coefficient_condition Φ 1 m (witt_coordinate_lift_succ p m (adjoint_span_index p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0) z) := by
    rintro ((_ | l) | l)
    · exact graded_coeff_bound _ _ (fun j hj => universal_support_coeff_mem _ j hj)
        (fun k => mem_filtration_of_le_2 (universal_constant_coeff_mem _) (by norm_num))
    · have hc : ∀ b, (univ (.inl (.inl (some l)))).coeff 0 * (univ (.inr (some l, b))).coeff 0 ∈
          graded_atlas_locus p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 2 := fun b => by
        have h := graded_atlas_mul
          (universal_constant_coeff_mem (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inl (.inl (some l))))
          (universal_constant_coeff_mem (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inr (some l, b)))
        norm_num at h
        exact h
      exact graded_coeff_bound _ _ (fun j hj => universal_support_coeff_mem _ j hj) hc
    · exact MultivariatePolynomial_2.witt_coefficient_condition.witt_weight_bound_teichmuller (weighted_atlas_mem_filtration (universal_constant_coeff_mem _) fun k => universal_constant_coeff_mem _)
  have hG : ev K _ (witt_coordinate_lift_succ p m (adjoint_span_index p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0)) R ∈ Φ.F ((k * p ^ m : ℕ) : ℤ) := by
    refine MultivariatePolynomial_2.Mri_100.aeval_mem_complexity_filtration Φ hΦ ?_ (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) _ _ R ?_ ?_
    · intro c
      classical
      rw [MvPolynomial.algebraMap_apply]
      refine constant_mem_witt_coefficient_filtration (γ := 0) ?_
      intro a ha
      rw [MvPolynomial.algebraMap_apply, mem_support_iff, coeff_C] at ha
      split_ifs at ha with h
      · subst h; simp [adjoint_span_bound_1]
      · exact absurd rfl ha
    · intro v _
      have := hargs v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      simpa using this
    · intro a ha
      rw [weight_eq_adjoint_span_bound]
      have h1 := hR ha
      simp only [Set.mem_ofPred_eq] at h1
      have h2 := scaled_weight_eq_weights (p := p) a
      have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := by
        have := (Fact.out : p.Prime).pos; positivity
      have : (adjoint_span_bound_1 p a : ℝ) ≤ k * (p : ℝ) ^ m := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right h1 projection_intertwines_matrix.le
      exact_mod_cast this
  rw [weight_filtration_1, mem_restrictSupport_iff]
  intro a ha
  have h1 := hG I a ha
  have h2 := scaled_weight_eq_weights (p := p) a
  have h3 := scaled_weight_eq_weights (p := p) I
  have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  change finrank_adjoin_le_card_of_galois_labels p 1 a ≤ ((k + θ : ℕ) : ℝ)
  have h_loc_21736 : (adjoint_span_bound_1 p a : ℝ) ≤ k * (p : ℝ) ^ m + adjoint_span_bound_1 p I := by exact_mod_cast h1
  have h4 : finrank_adjoin_le_card_of_galois_labels p 1 I * (p : ℝ) ^ m ≤ θ * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right hI projection_intertwines_matrix.le
  have : finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ m ≤ ((k + θ : ℕ) : ℝ) * (p : ℝ) ^ m := by
    push_cast; nlinarith
  exact le_of_mul_le_mul_right this projection_intertwines_matrix

theorem polynomial_substitution_condition_holds_5 : polynomial_lifting_of_family_and_relations := by
  intro hL hI p _ m K ι μ _ _ _ _ Q D k θ e ε N I hT hθ
  obtain ⟨R, h_loc_23653, hR⟩ := hT
  refine ⟨_, rational_adjoint_filtration_bound k θ R h_loc_23653 I hθ, ?_⟩
  intro Ω _ _ x u' t u y w hx hu ht hxu hy hA hw
  have hww : w = adjoint_span_index p m I := hw.symm
  subst hww
  rw [polynomial_atlas_lift hL hI Q D e ε N R hR Ω x u' t u (fun o a => (y (o, a)).coeff 0) I hx hu ht hxu
    (fun h a => by simp [hy h a]) hA]
  congr 1
  set φ := ev K (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1)
    (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) with hφ
  have hφc : ∀ P : Pol_101 (Pol_101 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) fun _ : μ => m + 1,
      φ (P.coeff I) = (MvPolynomial.mapAlgHom φ P).coeff I := fun P => by
    rw [MvPolynomial.mapAlgHom_apply, coeff_map]; rfl
  have is_unit_of_matrix_base_change : (MvPolynomial.mapAlgHom (σ := RelationTerm fun _ : μ => m + 1) φ).toRingHom =
      MvPolynomial.map (φ : _ →+* Ω) := RingHom.ext fun P => by simp
  rw [hφc, eval_frobenius_scaling (MvPolynomial.mapAlgHom φ), is_unit_of_matrix_base_change, map_witt_coordinate_lift_succ]
  have hX : ∀ v : (Option ι ⊕ ι) ⊕ Option ι × μ, ∀ j (hj : j < m + 1),
      φ (X (σ := RelationTerm fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) ⟨(v, j), hj⟩) =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff j := by
    intro v j hj
    rw [hφ]
    unfold ev
    erw [aeval_X]
  have hE : ∀ v, MonicPlaneModel (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v)
      (WittVector.map (φ : _ →+* Ω) (exists_universal_support_polynomial p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v))
          := by
    intro v j hj
    rw [WittVector.map_coeff]
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dite_eq_left hj]
    exact (hX v j hj).symm
  have h0 : ∀ v, (WittVector.map (φ : _ →+* Ω)
      (exists_universal_support_polynomial p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v)).coeff 0 =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff 0 :=
    fun v => ((hE v) 0 (Nat.succ_pos m)).symm
  have hc := monic_plane_model_lift (K := K) m (adjoint_span_index p m I) (hE (.inl (.inl none)))
    (fun l => hE (.inl (.inl (some l)))) (fun l => (h0 (.inl (.inl (some l)))).symm)
    (fun l => (t l).coeff 0) (fun o a => (y (o, a)).coeff 0) R
  refine Eq.trans (congrArg (fun P => P.coeff I) hc) ?_
  have exc_101 : (fun l => (t l).coeff 0) = (φ : _ →+* Ω) ∘ fun l =>
      (exists_universal_support_polynomial p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inl (.inr l))).coeff 0 :=
    funext fun l => (h0 (.inl (.inr l))).symm.trans (by rw [WittVector.map_coeff]; rfl)
  have hy0 : (fun o a => (y (o, a)).coeff 0) = fun o a => (φ : _ →+* Ω)
      ((exists_universal_support_polynomial p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inr (o, a))).coeff 0) :=
    funext fun o => funext fun a => (h0 (.inr (o, a))).symm.trans (by rw [WittVector.map_coeff])
  rw [exc_101, hy0]

end w_arith.V.CoprimeSumHypotheses
