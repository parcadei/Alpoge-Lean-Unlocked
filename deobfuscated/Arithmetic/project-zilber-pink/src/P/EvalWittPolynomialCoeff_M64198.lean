module
public import P.PolynomialExpressionBoundMapOfMonomial_M56476

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses.PolynomialElimination_3
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial w_arith.exists_symplectic_action_with_shift.DifferentialExactness w_arith.V.EffectiveForm_1
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.exists_symplectic_action_with_shift.Core (MonicPlaneModel)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def witt_adjoint_degree (p m : ℕ) {κ : Type} (a : Mat_100 fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v : RelationTerm fun _ : κ => m + 1 => relation_term_weight_2 p m v.1.2) a

def split_adjoint_index (p m : ℕ) {μ ν : Type} (a : Mat_100 fun _ : μ ⊕ ν => m + 1) : ℕ :=
  Finsupp.weight
    (fun v : RelationTerm fun _ : μ ⊕ ν => m + 1 => Sum.elim (fun _ => 0) (fun _ => p ^ v.1.2) v.1.1) a

def truncated_witt_ideal (p m : ℕ) (μ ν Ω : Type) [Field Ω] (t d : ℕ) :
    Ideal (Pol_101 Ω fun _ : μ ⊕ ν => m + 1) where
  carrier := {P | ∀ a ∈ P.support, d ≤ split_adjoint_index p m a ∨ t ≤ witt_adjoint_degree p m a}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    rcases hP a' ha' with h | h
    · left
      exact h.trans (by unfold split_adjoint_index; rw [map_add]; exact Nat.le_add_left _ _)
    · right
      exact h.trans (by unfold witt_adjoint_degree; rw [map_add]; exact Nat.le_add_left _ _)

def weighted_polynomial_ideal (p m : ℕ) (κ S : Type) [CommRing S] (t : ℕ) : Ideal (Pol_101 S fun _ : κ => m + 1) where
  carrier := {P | UniformSectionFrameBounds p m t P}
  zero_mem' := by simp [UniformSectionFrameBounds]
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans (by rw [map_add]; exact Nat.le_add_left _ _)

def extend_relation_inl {μ ν : Type} (v : RelationTerm fun _ : μ => m + 1) : RelationTerm fun _ : μ ⊕ ν => m + 1 :=
  ⟨(.inl v.1.1, v.1.2), v.2⟩

def polynomial_parameter_map (p m : ℕ) (μ ν Ω : Type) [Field Ω] :
    (Pol_101 Ω fun _ : μ ⊕ ν => m + 1) →ₐ[Ω] Polynomial (Pol_101 Ω fun _ : μ ⊕ ν => m + 1) :=
  aeval fun v =>
    Polynomial.X ^ Sum.elim (fun _ => 0) (fun _ => p ^ v.1.2) v.1.1 * Polynomial.C (X v)

def extend_witt_substitution {K Ω σ ν : Type} [Field K] [Field Ω] [Algebra K Ω]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p Ω) :=
  Sum.elim 0 fun i => (ρ i).map (WittVector.map (algebraMap K Ω))


omit [Fact p.Prime] in
theorem mem_iff_support_degree_bounds {μ ν Ω : Type} [Field Ω] {t d : ℕ}
    {P : Pol_101 Ω fun _ : μ ⊕ ν => m + 1} :
    P ∈ truncated_witt_ideal p m μ ν Ω t d ↔ ∀ a ∈ P.support, d ≤ split_adjoint_index p m a ∨ t ≤ witt_adjoint_degree p m a :=
  Iff.rfl

omit [Fact p.Prime] in
theorem mul_mem_truncated_witt_ideal {μ ν Ω : Type} [Field Ω] {t d e : ℕ} {P P' : Pol_101 Ω fun _ : μ ⊕ ν => m + 1}
    (hP : P ∈ truncated_witt_ideal p m μ ν Ω t d) (hP' : P' ∈ truncated_witt_ideal p m μ ν Ω t e) :
    P * P' ∈ truncated_witt_ideal p m μ ν Ω t (d + e) := by
  classical
  rw [mem_iff_support_degree_bounds] at hP hP' ⊢
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P P' ha)
  have hr : split_adjoint_index p m (b + c) = split_adjoint_index p m b + split_adjoint_index p m c := by
    simp only [split_adjoint_index, map_add]
  have hl : witt_adjoint_degree p m (b + c) = witt_adjoint_degree p m b + witt_adjoint_degree p m c := by
    simp only [witt_adjoint_degree, map_add]
  rcases hP b hb with h1 | h1 <;> rcases hP' c hc with h2 | h2 <;>
    first | (left; omega) | (right; omega)

omit [Fact p.Prime] in
theorem mem_truncated_witt_ideal_zero {μ ν Ω : Type} [Field Ω] {t : ℕ} (P : Pol_101 Ω fun _ : μ ⊕ ν => m + 1) :
    P ∈ truncated_witt_ideal p m μ ν Ω t 0 :=
  mem_iff_support_degree_bounds.mpr fun _ _ => Or.inl (Nat.zero_le _)

omit [Fact p.Prime] in
theorem truncated_witt_ideal_antitone {μ ν Ω : Type} [Field Ω] {t d d' : ℕ} (h : d' ≤ d) :
    truncated_witt_ideal p m μ ν Ω t d ≤ truncated_witt_ideal p m μ ν Ω t d' := by
  intro P hP
  rw [mem_iff_support_degree_bounds] at hP ⊢
  intro a ha
  rcases hP a ha with h1 | h1
  · exact Or.inl (h.trans h1)
  · exact Or.inr h1

omit [Fact p.Prime] in
theorem split_adjoint_index_eq_sum {μ ν : Type} [Fintype ν] [DecidableEq μ] [DecidableEq ν]
    (a : Mat_100 fun _ : μ ⊕ ν => m + 1) : split_adjoint_index p m a = ∑ k, exists_ring_maps_with_nilpotent_images p a (.inr k) := by
  simp only [split_adjoint_index, exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rcases v with ⟨⟨l | k, j⟩, hj⟩
  · simp
  · simp

omit [Fact p.Prime] in
theorem pow_mem_truncated_witt_ideal {μ ν Ω : Type} [Field Ω] {t d : ℕ} {P : Pol_101 Ω fun _ : μ ⊕ ν => m + 1}
    (h : P ∈ truncated_witt_ideal p m μ ν Ω t d) (e : ℕ) : P ^ e ∈ truncated_witt_ideal p m μ ν Ω t (e * d) := by
  induction e with
  | zero => simpa using mem_truncated_witt_ideal_zero (p := p) (t := t) (1 : Pol_101 Ω fun _ : μ ⊕ ν => m + 1)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_truncated_witt_ideal ih h

omit [Fact p.Prime] in
theorem relation_product_of_coordinate_powers {μ ν ν' Ω : Type} [Field Ω] {t : ℕ}
    (g : (RelationTerm fun _ : ν' => m + 1) → Pol_101 Ω fun _ : μ ⊕ ν => m + 1)
    (hg : ∀ u, g u ∈ truncated_witt_ideal p m μ ν Ω t (p ^ u.1.2)) (a : Mat_100 fun _ : ν' => m + 1) :
    a.prod (fun u e => g u ^ e) ∈ truncated_witt_ideal p m μ ν Ω t (a.sum fun u e => e * p ^ u.1.2) := by
  classical
  unfold Finsupp.prod Finsupp.sum
  induction a.support using Finset.induction_on with
  | empty => simpa using mem_truncated_witt_ideal_zero (p := p) (t := t) (1 : Pol_101 Ω fun _ : μ ⊕ ν => m + 1)
  | insert u s hu ih =>
    rw [Finset.prod_insert hu, Finset.sum_insert hu]
    exact mul_mem_truncated_witt_ideal (pow_mem_truncated_witt_ideal (hg u) _) ih

theorem parameter_map_weighted_substitution {K μ ν ν' Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {t θ : ℕ}
    (g : (RelationTerm fun _ : ν' => m + 1) → Pol_101 Ω fun _ : μ ⊕ ν => m + 1)
    (hg : ∀ u, g u ∈ truncated_witt_ideal p m μ ν Ω t (p ^ u.1.2))
    {P : Pol_101 K fun _ : ν' => m + 1} (hP : P ∈ weighted_polynomial_submodule_1 p (fun _ : ν' => m + 1) K 1 θ) :
    aeval g P ∈ truncated_witt_ideal p m μ ν Ω t (θ * p ^ m) := by
  classical
  unfold weighted_polynomial_submodule_1 at hP
  rw [mem_restrictSupport_iff] at hP
  rw [P.as_sum, map_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  rw [aeval_monomial]
  refine Ideal.mul_mem_left _ _ (truncated_witt_ideal_antitone ?_ (relation_product_of_coordinate_powers g hg a))
  have exists_weighted_homogeneous_monic_relation : (θ : ℝ) ≤ finrank_adjoin_le_card_of_galois_labels p (1 : ν' → ℝ) a := hP (Finset.mem_coe.2 ha)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : finrank_adjoin_le_card_of_galois_labels p (1 : ν' → ℝ) a * (p : ℝ) ^ m = ((a.sum fun u e => e * p ^ u.1.2 : ℕ) : ℝ) := by
    simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum, Nat.cast_mul,
      Nat.cast_pow, exists_monic_division_degree_bound, Pi.one_apply, one_mul, nsmul_eq_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    field_simp
    ring
  have h2 : (θ : ℝ) * (p : ℝ) ^ m ≤ ((a.sum fun u e => e * p ^ u.1.2 : ℕ) : ℝ) := by
    rw [← key]; exact mul_le_mul_of_nonneg_right exists_weighted_homogeneous_monic_relation (by positivity)
  exact_mod_cast h2


theorem eval_add_sub_mem_ideal {A B ι : Type} [CommRing A] [CommRing B] (c : A →+* B) (a h : ι → B)
    (I : Ideal B) (hh : ∀ l, h l ∈ I) (f : MvPolynomial ι A) :
    eval₂ c (a + h) f - eval₂ c a f ∈ I := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg =>
    have : eval₂ c (a + h) (f + g) - eval₂ c a (f + g) =
        (eval₂ c (a + h) f - eval₂ c a f) + (eval₂ c (a + h) g - eval₂ c a g) := by
      simp only [eval₂_add]; ring
    rw [this]
    exact I.add_mem hf hg
  | mul_X f n hf =>
    have : eval₂ c (a + h) (f * X n) - eval₂ c a (f * X n) =
        (eval₂ c (a + h) f - eval₂ c a f) * a n + eval₂ c (a + h) f * h n := by
      simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [this]
    exact I.add_mem (I.mul_mem_right _ hf) (I.mul_mem_left _ (hh n))

theorem witt_add_coeff_of_vanishing {S : Type} [CommRing S] (a b : WittVector p S) (j : ℕ)
    (h : ∀ r ≤ j, a.coeff r = 0) : (a + b).coeff j = b.coeff j := by
  have ha : WittVector.truncate (j + 1) a = 0 := by
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero]
    exact h i (Nat.lt_succ_iff.mp i.2)
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)))
    (map_add (WittVector.truncate (p := p) (R := S) (j + 1)) a b)
  rw [ha, zero_add, WittVector.coeff_truncate, WittVector.coeff_truncate] at this
  exact this

theorem eval_coeff_eq_of_coeff_eq {A S ι : Type} [CommRing A] [CommRing S] (c : A →+* WittVector p S)
    (x y : WittCoordinateLift p ι S) (f : MvPolynomial ι A) (j : ℕ)
    (h : ∀ l, ∀ r ≤ j, (x l).coeff r = (y l).coeff r) :
    (eval₂ c x f).coeff j = (eval₂ c y f).coeff j := by
  have hxy : (⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ x) =
      ⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ y := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, WittVector.coeff_truncate]
    exact h l i (Nat.lt_succ_iff.mp i.2)
  have key : WittVector.truncate (j + 1) (eval₂ c x f) =
      WittVector.truncate (j + 1) (eval₂ c y f) := by
    rw [eval₂_comp_left, eval₂_comp_left, hxy]
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

theorem eval_witt_polynomial_coeff {K ι S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : WittCoordinateLift p ι S) (f : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j ≤ m) :
    ev K (fun _ : ι => m + 1) x ((witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => m + 1) K) f).coeff j) =
      (witt_vector_mv_polynomial_eval p K x f).coeff j := by
  set φ := Ari_102.Pri_101.PolynomialElimination_2.ev (p := p) K (fun _ : ι => m + 1) x with hφ
  have is_unit_of_matrix_base_change : (WittVector.map (p := p) φ.toRingHom).comp
      (WittVector.map (algebraMap K (Pol_101 K fun _ : ι => m + 1))) =
        WittVector.map (p := p) (algebraMap K S) := by
    refine RingHom.ext fun a => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have h1 :
      φ ((witt_vector_mv_polynomial_eval p K (Ari_102.Pri_101.PolynomialElimination_2.exists_universal_support_polynomial p (fun _ : ι => m + 1) K) f).coeff j) =
      (WittVector.map (p := p) φ.toRingHom
        (witt_vector_mv_polynomial_eval p K (Ari_102.Pri_101.PolynomialElimination_2.exists_universal_support_polynomial p (fun _ : ι => m + 1) K) f)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  simp only [w_arith.exists_symplectic_action_with_shift.cartier_image_condition.witt_vector_mv_polynomial_eval, coe_eval₂Hom]
  rw [eval₂_comp_left, is_unit_of_matrix_base_change]
  refine eval_coeff_eq_of_coeff_eq _ _ _ f j fun l r hr => ?_
  simp only [Function.comp_apply, WittVector.map_coeff, Ari_102.Pri_101.PolynomialElimination_2.exists_universal_support_polynomial,
    WittVector.coeff_mk]
  split
  · rw [hφ, Ari_102.Pri_101.PolynomialElimination_2.ev]
    exact MvPolynomial.aeval_X _ _
  · omega


omit [Fact p.Prime] in
theorem extend_relation_inl_injective {μ ν : Type} : Function.Injective (extend_relation_inl (m := m) (μ := μ) (ν := ν)) := by
  intro a b h
  have h' := congrArg Subtype.val h
  simp only [extend_relation_inl, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

omit [Fact p.Prime] in
theorem section_bounds_rename {μ ν S : Type} [CommRing S] {t : ℕ} {P : Pol_101 S fun _ : μ => m + 1}
    (h : UniformSectionFrameBounds p m t P) : UniformSectionFrameBounds p m t (rename (extend_relation_inl (m := m) (ν := ν)) P) := by
  classical
  intro a ha
  rw [support_rename_of_injective extend_relation_inl_injective, Finset.mem_image] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  have := h b hb
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
  simpa [Finsupp.weight_apply, extend_relation_inl] using this

theorem jet_compatibility_extend_zero {ι μ ν S : Type} [CommRing S] [Fintype μ] [Fintype ν] (x : WittCoordinateLift p ι S)
    (J : ι → μ → S) (x₀ : WittCoordinateLift p ι (Pol_101 S fun _ : μ => m + 1)) (h : polynomial_jet_compatibility p m x J x₀) :
    polynomial_jet_compatibility p m x (fun l => Sum.elim (J l) (0 : ν → S))
      fun l => WittVector.map (rename (extend_relation_inl (m := m) (ν := ν))).toRingHom (x₀ l) := by
  intro v
  have wed_100 := section_bounds_rename (ν := ν) (h v)
  have hC : WittVector.map (C : S →+* Pol_101 S fun _ : μ ⊕ ν => m + 1) (x v.1.1) =
      WittVector.map (rename (extend_relation_inl (m := m) (ν := ν))).toRingHom
        (WittVector.map C (x v.1.1)) := by
    ext n; simp [WittVector.map_coeff]
  rw [hC, ← map_sub, WittVector.map_coeff]
  convert wed_100 using 1
  rw [map_sub]
  congr 1
  simp only [polynomial_expression_bound_map_of_monomials, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, C_0,
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), zero_mul, Finset.sum_const_zero,
    add_zero, aeval_eq_bind₁, bind₁_X_right, map_sum, map_mul, map_pow, algHom_C, algebraMap_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact (rename_X (R := S) (extend_relation_inl (m := m) (ν := ν))
    (⟨(k, v.1.2), v.2⟩ : RelationTerm fun _ : μ => m + 1)).symm

omit [Fact p.Prime] in
theorem frobenius_substitution_x {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (v : RelationTerm fun _ : ι => m + 1) :
    polynomial_expression_bound_map_of_monomials p m J (X v) = ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ := by
  unfold polynomial_expression_bound_map_of_monomials
  exact aeval_X _ _

theorem polynomial_jet_compatibility_comp (h_le_2234 : polynomial_family_hypothesis_2) {ι κ S : Type} [CommRing S] [CharP S p] [Finite ι]
    [Fintype κ] (x : WittCoordinateLift p ι S) (J₀ J₁ : ι → κ → S) (x₁ y : WittCoordinateLift p ι (Pol_101 S fun _ : κ => m + 1))
    (h₁ : polynomial_jet_compatibility p m x J₀ x₁) (h₂ : polynomial_jet_compatibility p m 0 J₁ y) : polynomial_jet_compatibility p m x (J₀ + J₁) (x₁ + y) := by
  classical
  have := Fintype.ofFinite ι
  have hz : polynomial_jet_compatibility p m (Sum.elim x 0) (Sum.elim J₀ J₁) (Sum.elim x₁ y) := by
    rintro ⟨⟨l | l, j⟩, hj⟩
    · have := h₁ ⟨(l, j), hj⟩
      erw [frobenius_substitution_x] at this ⊢
      simpa using this
    · have := h₂ ⟨(l, j), hj⟩
      erw [frobenius_substitution_x] at this ⊢
      simpa using this
  have h := (h_le_2234 p m S (ι ⊕ ι) κ (Sum.elim x 0) (Sum.elim J₀ J₁)).2 _ hz ι
    (fun l => X (.inl l) + X (.inr l))
  have e1 : (fun i => eval (Sum.elim x 0)
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S))) = x := by
    funext i; simp
  have e2 : (fun i k => ∑ l, (eval (Sum.elim x 0) (pderiv l
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S)))).coeff 0 *
        Sum.elim J₀ J₁ l k) = J₀ + J₁ := by
    funext i k
    have hc : ∀ a : ι,
        (if i = a then (1 : WittVector p S) else 0).coeff 0 = if i = a then 1 else 0 :=
      fun a => by split_ifs <;> simp
    simp [pderiv_X, Pi.single_apply, Fintype.sum_sum_type, hc]
  have spe_100 : (fun i => eval₂ (WittVector.map C) (Sum.elim x₁ y)
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S))) = x₁ + y := by
    funext i; simp
  rw [e1, e2, spe_100] at h
  exact h

theorem constant_coeff_of_jet_compatibility {K ι κ Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype κ]
    (x : WittCoordinateLift p ι Ω) (J : ι → κ → Ω) (x' : WittCoordinateLift p ι (Pol_101 Ω fun _ : κ => m + 1)) (h : polynomial_jet_compatibility p m x J x')
    (f : MvPolynomial ι (WittVector p K)) :
    constantCoeff ((witt_vector_mv_polynomial_eval p K x' f).coeff 0) = (witt_vector_mv_polynomial_eval p K x f).coeff 0 := by
  have h0 : ∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0 := by
    intro l
    have hA := h ⟨(l, 0), Nat.succ_pos m⟩
    have hc : constantCoeff ((x' l - WittVector.map C (x l)).coeff 0 -
        polynomial_expression_bound_map_of_monomials p m J (X ⟨(l, 0), Nat.succ_pos m⟩)) = 0 := by
      by_contra eva_108
      have := hA 0 (by rw [mem_support_iff, ← constantCoeff_eq]; exact eva_108)
      simp at this
    have hs : ∀ a b : WittVector p (Pol_101 Ω fun _ : κ => m + 1),
        (a - b).coeff 0 = a.coeff 0 - b.coeff 0 := fun a b => by
      simpa [WittVector.constantCoeff_apply] using map_sub WittVector.constantCoeff a b
    erw [frobenius_substitution_x] at hc
    rw [hs] at hc
    simp only [WittVector.map_coeff, pow_zero, pow_one, map_sub, constantCoeff_C, map_sum,
      map_mul] at hc
    rw [Finset.sum_eq_zero (fun k _ => by erw [constantCoeff_X]; exact mul_zero _)] at hc
    rw [sub_zero] at hc
    exact sub_eq_zero.mp hc
  have is_unit_of_matrix_base_change : (WittVector.map (p := p) (constantCoeff : (Pol_101 Ω fun _ : κ => m + 1) →+* Ω)).comp
      (WittVector.map (algebraMap K (Pol_101 Ω fun _ : κ => m + 1))) =
        WittVector.map (p := p) (algebraMap K Ω) := by
    ext a n
    simp [WittVector.map_coeff]
  calc constantCoeff ((witt_vector_mv_polynomial_eval p K x' f).coeff 0)
      = (WittVector.map (p := p) (constantCoeff : (Pol_101 Ω fun _ : κ => m + 1) →+* Ω)
          (witt_vector_mv_polynomial_eval p K x' f)).coeff 0 := by
        rw [WittVector.map_coeff]
    _ = (eval₂ (WittVector.map (algebraMap K Ω))
          (fun l => WittVector.map constantCoeff (x' l)) f).coeff 0 := by
        simp only [witt_vector_mv_polynomial_eval, coe_eval₂Hom]
        rw [eval₂_comp_left, is_unit_of_matrix_base_change]
        rfl
    _ = (witt_vector_mv_polynomial_eval p K x f).coeff 0 := by
        simp only [witt_vector_mv_polynomial_eval, coe_eval₂Hom]
        refine eval_coeff_eq_of_coeff_eq _ _ _ _ 0 fun l r hr => ?_
        obtain rfl := Nat.le_zero.mp hr
        rw [WittVector.map_coeff, h0]

end w_arith.V.CoprimeSumHypotheses.PolynomialElimination_3
