import P.PolynomialExpressionBoundMapOfMonomial_M31974

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2

section h_arg_8620
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R]

omit hp in
private theorem witt_init_coeff_1 (x : WittVector p R) (n i : ℕ) :
    (WittVector.init n x).coeff i = if i < n then x.coeff i else 0 := by
  simp [WittVector.init, WittVector.select, WittVector.coeff_mk]

private theorem iterate_verschiebung_add (a b : WittVector p R) (n : ℕ) :
    WittVector.verschiebung^[n] (a + b) =
      WittVector.verschiebung^[n] a + WittVector.verschiebung^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_add, ih]

private def witt_shift (n : ℕ) (x : WittVector p R) : WittVector p R :=
  WittVector.mk p fun i => x.coeff (i + n)

private theorem eq_init_add_iterate_verschiebung (x : WittVector p R) (n : ℕ) :
    x = WittVector.init n x + WittVector.verschiebung^[n] (witt_shift n x) := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · rw [witt_init_coeff_1]
    split_ifs with h
    · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ h, add_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + n := ⟨i - n, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff, zero_add, witt_shift, WittVector.coeff_mk]
  · intro k
    rw [witt_init_coeff_1]
    split_ifs with h
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero _ h)
    · exact Or.inl rfl

private theorem coeff_add_iterate_verschiebung_1 (x γ : WittVector p R) (n : ℕ) :
    (x + WittVector.verschiebung^[n] γ).coeff n = x.coeff n + γ.coeff 0 := by
  conv_lhs => rw [eq_init_add_iterate_verschiebung x n]
  rw [add_assoc, ← iterate_verschiebung_add, WittVector.coeff_add_of_disjoint]
  · simp only [witt_init_coeff_1, lt_irrefl, ↓reduceIte, zero_add]
    have := WittVector.iterate_verschiebung_coeff (witt_shift n x + γ) n 0
    rw [zero_add] at this
    rw [this, WittVector.add_coeff_zero, witt_shift, WittVector.coeff_mk, zero_add]
  · intro k
    rw [witt_init_coeff_1]
    split_ifs with h
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero _ h)
    · exact Or.inl rfl

private theorem coeff_add_eq_sum_add_carry (a b : WittVector p R) (n : ℕ) :
    (a + b).coeff n = a.coeff n + b.coeff n +
      (WittVector.init n a + WittVector.init n b).coeff n := by
  have hV := iterate_verschiebung_add (witt_shift n a) (witt_shift n b) n
  have e : a + b = (WittVector.init n a + WittVector.init n b) +
      WittVector.verschiebung^[n] (witt_shift n a + witt_shift n b) := by
    conv_lhs => rw [eq_init_add_iterate_verschiebung a n, eq_init_add_iterate_verschiebung b n]
    rw [hV]; ring
  rw [e, coeff_add_iterate_verschiebung_1, WittVector.add_coeff_zero, witt_shift, witt_shift,
    WittVector.coeff_mk, WittVector.coeff_mk, zero_add]
  ring

private theorem witt_add_coeff_eq_init (a b : WittVector p R) (n : ℕ) :
    (a + b).coeff n = (WittVector.init (n + 1) a + WittVector.init (n + 1) b).coeff n := by
  have h := congrArg (fun z => WittVector.coeff z n) (WittVector.init_add a b (n + 1))
  simp only [witt_init_coeff_1, Nat.lt_succ_self, ↓reduceIte] at h
  exact h

private theorem mul_coeff_eq_init_mul_init (a b : WittVector p R) (n : ℕ) :
    (a * b).coeff n = (WittVector.init (n + 1) a * WittVector.init (n + 1) b).coeff n := by
  have h := congrArg (fun z => WittVector.coeff z n) (WittVector.init_mul a b (n + 1))
  simp only [witt_init_coeff_1, Nat.lt_succ_self, ↓reduceIte] at h
  exact h

variable [CharP R p]

private theorem teichmuller_mul_coeff (t : R) (g : WittVector p R) (n : ℕ) :
    (WittVector.teichmuller p t * g).coeff n = t ^ p ^ n * g.coeff n := by
  induction n generalizing t g with
  | zero => simp [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
  | succ n ih =>
    have hg := eq_init_add_iterate_verschiebung g 1
    have h1 : WittVector.init 1 g = WittVector.teichmuller p (g.coeff 0) := by
      ext i
      rw [witt_init_coeff_1]
      rcases i with _ | i
      · simp [WittVector.teichmuller_coeff_zero]
      · simp only [show ¬ (i + 1 < 1) by omega, ↓reduceIte]
        rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega)]
    have hF : WittVector.frobenius (WittVector.teichmuller p t) =
        WittVector.teichmuller p (t ^ p) := by
      ext i
      rw [WittVector.coeff_frobenius_charP]
      rcases i with _ | i
      · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
      · rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega),
          WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega), zero_pow hp.out.ne_zero]
    have key : WittVector.teichmuller p t * g = WittVector.teichmuller p (t * g.coeff 0) +
        WittVector.verschiebung (WittVector.teichmuller p (t ^ p) * witt_shift 1 g) := by
      conv_lhs => rw [hg, h1]
      rw [mul_add, ← map_mul, Function.iterate_one, mul_comm (WittVector.teichmuller p t),
        ← WittVector.verschiebung_mul_frobenius, hF, mul_comm (witt_shift 1 g)]
    rw [key, WittVector.coeff_add_of_disjoint, WittVector.teichmuller_coeff_pos p _ (n + 1)
      (by omega), zero_add, WittVector.verschiebung_coeff_succ, ih, witt_shift,
      WittVector.coeff_mk, ← pow_mul, ← pow_succ']
    intro k
    rcases k with _ | k
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos p _ (k + 1) (by omega))

end h_arg_8620

section Weights
variable {p : ℕ} {m : ℕ} {ι S : Type} [CommRing S]

private theorem frame_bound_zero (P : Pol_101 S fun _ : ι => m + 1) : UniformSectionFrameBounds p m 0 P :=
  fun _ _ => Nat.zero_le _

private theorem UniformSectionFrameBounds.mono {e e' : ℕ} {P : Pol_101 S fun _ : ι => m + 1} (h : e' ≤ e)
    (hP : UniformSectionFrameBounds p m e P) : UniformSectionFrameBounds p m e' P :=
  fun a ha => h.trans (hP a ha)

private theorem uniform_section_bounds_zero (e : ℕ) : UniformSectionFrameBounds p m e (0 : Pol_101 S fun _ : ι => m + 1) := by
  simp [UniformSectionFrameBounds]

private theorem UniformSectionFrameBounds.add {e : ℕ} {P Q : Pol_101 S fun _ : ι => m + 1} (hP : UniformSectionFrameBounds p m e P)
    (hQ : UniformSectionFrameBounds p m e Q) : UniformSectionFrameBounds p m e (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (support_add ha) with h | h
  · exact hP a h
  · exact hQ a h

private theorem UniformSectionFrameBounds.mul {e e' : ℕ} {P Q : Pol_101 S fun _ : ι => m + 1} (hP : UniformSectionFrameBounds p m e P)
    (hQ : UniformSectionFrameBounds p m e' Q) : UniformSectionFrameBounds p m (e + e') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [map_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)

private theorem UniformSectionFrameBounds.pow {e : ℕ} {P : Pol_101 S fun _ : ι => m + 1} (hP : UniformSectionFrameBounds p m e P) (n : ℕ) :
    UniformSectionFrameBounds p m (n * e) (P ^ n) := by
  induction n with
  | zero => simpa using frame_bound_zero (p := p) (1 : Pol_101 S fun _ : ι => m + 1)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hP

private theorem UniformSectionFrameBounds.height_one_mul_of_valuation_le_one {e : ℕ} (Q : Pol_101 S fun _ : ι => m + 1) {P : Pol_101 S fun _ : ι => m + 1}
    (hP : UniformSectionFrameBounds p m e P) : UniformSectionFrameBounds p m e (Q * P) := by
  simpa using (frame_bound_zero (p := p) Q).mul hP

private theorem UniformSectionFrameBounds.weighted_homogeneous_pair_rule {e : ℕ} {P : Pol_101 S fun _ : ι => m + 1} (hP : UniformSectionFrameBounds p m e P)
    (Q : Pol_101 S fun _ : ι => m + 1) : UniformSectionFrameBounds p m e (P * Q) := by
  simpa using hP.mul (frame_bound_zero (p := p) Q)

private theorem uniform_section_bounds_sum {α : Type} {e : ℕ} (s : Finset α) (f : α → Pol_101 S fun _ : ι => m + 1)
    (h : ∀ i ∈ s, UniformSectionFrameBounds p m e (f i)) : UniformSectionFrameBounds p m e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using uniform_section_bounds_zero (p := p) (m := m) (ι := ι) (S := S) e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem variable_multi_index_bound (v : RelationTerm fun _ : ι => m + 1) :
    UniformSectionFrameBounds p m (relation_term_weight_2 p m v.1.2) (X v : Pol_101 S fun _ : ι => m + 1) := by
  intro a ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [Finsupp.weight_apply]

variable (p m) in
private def eval_weighted_homogeneous_scale : (Pol_101 S fun _ : ι => m + 1) →ₐ[S] Polynomial (Pol_101 S fun _ : ι => m + 1) :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ relation_term_weight_2 p m v.1.2

private theorem weighted_monomial_substitution (u : RelationTerm (fun _ : ι => m + 1) →₀ ℕ) (a : S) :
    eval_weighted_homogeneous_scale p m (monomial u a) = Polynomial.C (monomial u a) *
      Polynomial.X ^ Finsupp.weight (fun v => relation_term_weight_2 p m v.1.2) u := by
  rw [eval_weighted_homogeneous_scale, aeval_monomial, monomial_eq]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    Finsupp.weight_apply, Finsupp.sum, map_mul, map_prod, map_pow, smul_eq_mul]
  rw [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, mul_assoc]
  congr 3
  exact Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _

private theorem exists_bounded_scaled_coeff (P : Pol_101 S fun _ : ι => m + 1) (d : ℕ) :
    (eval_weighted_homogeneous_scale p m P).coeff d = weightedHomogeneousComponent (fun v => relation_term_weight_2 p m v.1.2) d P := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [weighted_monomial_substitution, Polynomial.coeff_C_mul_X_pow, weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial _ _ _ rfl))]
  | add P Q hP hQ => rw [map_add, Polynomial.coeff_add, hP, hQ, map_add]

private theorem pow_dvd_weighted_eval (e : ℕ) (P : Pol_101 S fun _ : ι => m + 1) :
    UniformSectionFrameBounds p m e P ↔ (Polynomial.X : Polynomial (Pol_101 S fun _ : ι => m + 1)) ^ e ∣ eval_weighted_homogeneous_scale p m P := by
  classical
  rw [Polynomial.X_pow_dvd_iff]
  simp_rw [exists_bounded_scaled_coeff]
  constructor
  · intro h d hd
    ext a
    rw [coeff_weightedHomogeneousComponent]
    split_ifs with ha
    · by_contra eva_108
      exact absurd (h a (mem_support_iff.2 (by simpa using eva_108))) (by omega)
    · simp
  · intro h a ha
    by_contra hlt
    have h0 := congrArg (fun P : Pol_101 S (fun _ : ι => m + 1) => P.coeff a) (h _ (Nat.lt_of_not_le hlt))
    simp only [coeff_weightedHomogeneousComponent, ite_true] at h0
    exact (mem_support_iff.1 ha) (by simpa using h0)

end Weights

section Taylor
private theorem eval_taylor_remainder_mem_ideal_sq {A B ι : Type} [CommRing A] [CommRing B] [Fintype ι] (f : A →+* B)
    (x δ : ι → B) (I : Ideal B) (hδ : ∀ l, δ l ∈ I) (F : MvPolynomial ι A) :
    eval₂ f (x + δ) F - eval₂ f x F - ∑ l, eval₂ f x (pderiv l F) * δ l ∈ I * I := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    have e : eval₂ f (x + δ) (P + Q) - eval₂ f x (P + Q) - ∑ l, eval₂ f x (pderiv l (P + Q)) * δ l
        = (eval₂ f (x + δ) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * δ l) +
          (eval₂ f (x + δ) Q - eval₂ f x Q - ∑ l, eval₂ f x (pderiv l Q) * δ l) := by
      simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [e]; exact Ideal.add_mem _ hP hQ
  | mul_X P n hP =>
    set T := eval₂ f (x + δ) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * δ l with hT
    have hsum : ∑ l, eval₂ f x (pderiv l (P * X n)) * δ l =
        (∑ l, eval₂ f x (pderiv l P) * δ l) * x n + eval₂ f x P * δ n := by
      have h1 : ∀ l, eval₂ f x (pderiv l (P * X n)) * δ l =
          eval₂ f x (pderiv l P) * δ l * x n +
            eval₂ f x P * (eval₂ f x (pderiv l (X n)) * δ l) := by
        intro l; rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X]; ring
      simp only [h1, Finset.sum_add_distrib, Finset.sum_mul, ← Finset.mul_sum]
      congr 2
      rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; rw [pderiv_X_of_ne (Ne.symm hb)]; simp
      · simp
    have e : eval₂ f (x + δ) (P * X n) - eval₂ f x (P * X n) -
        ∑ l, eval₂ f x (pderiv l (P * X n)) * δ l =
          T * x n + (eval₂ f (x + δ) P - eval₂ f x P) * δ n := by
      rw [hsum, hT]; simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hP) (Ideal.mul_mem_mul ?_ (hδ n))
    have hs : ∑ l, eval₂ f x (pderiv l P) * δ l ∈ I :=
      Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hδ l)
    have : eval₂ f (x + δ) P - eval₂ f x P = T + ∑ l, eval₂ f x (pderiv l P) * δ l := by
      rw [hT]; ring
    rw [this]; exact Ideal.add_mem _ (Ideal.mul_le_right hP) hs

end Taylor

section Main

variable {p : ℕ} [hp : Fact p.Prime] {m : ℕ} {S κ : Type} [CommRing S] [CharP S p]

private def ApproximateInvariantBounds (c : ℕ) (h : WittVector p (Pol_101 S fun _ : κ => m + 1)) : Prop :=
  ∀ i, UniformSectionFrameBounds p m (c * p ^ i) (h.coeff i)

private theorem approximate_bounds_iff_teichmuller_dvd (c : ℕ) (h : WittVector p (Pol_101 S fun _ : κ => m + 1)) :
    ApproximateInvariantBounds c h ↔ ∃ g, WittVector.map (eval_weighted_homogeneous_scale p m).toRingHom h =
      WittVector.teichmuller p (Polynomial.X ^ c) * g := by
  constructor
  · intro hh
    choose g hg using fun i => (pow_dvd_weighted_eval _ _).1 (hh i)
    refine ⟨WittVector.mk p g, ?_⟩
    ext n
    rw [WittVector.map_coeff, teichmuller_mul_coeff, WittVector.coeff_mk]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hg n, pow_mul]
  · rintro ⟨g, hg⟩ i
    rw [pow_dvd_weighted_eval]
    have hc := congrArg (fun y => y.coeff i) hg
    simp only [WittVector.map_coeff, teichmuller_mul_coeff, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hc
    rw [hc, ← pow_mul]
    exact dvd_mul_right _ _

private theorem ApproximateInvariantBounds.add {c : ℕ} {a b : WittVector p (Pol_101 S fun _ : κ => m + 1)} (ha : ApproximateInvariantBounds c a)
    (hb : ApproximateInvariantBounds c b) : ApproximateInvariantBounds c (a + b) := by
  obtain ⟨g, hg⟩ := (approximate_bounds_iff_teichmuller_dvd c a).1 ha
  obtain ⟨g', hg'⟩ := (approximate_bounds_iff_teichmuller_dvd c b).1 hb
  exact (approximate_bounds_iff_teichmuller_dvd c _).2 ⟨g + g', by rw [map_add, hg, hg', mul_add]⟩

private theorem ApproximateInvariantBounds.height_one_mul_of_valuation_le_one {c : ℕ} {a : WittVector p (Pol_101 S fun _ : κ => m + 1)} (ha : ApproximateInvariantBounds c a)
    (y : WittVector p (Pol_101 S fun _ : κ => m + 1)) : ApproximateInvariantBounds c (y * a) := by
  obtain ⟨g, hg⟩ := (approximate_bounds_iff_teichmuller_dvd c a).1 ha
  exact (approximate_bounds_iff_teichmuller_dvd c _).2 ⟨WittVector.map (eval_weighted_homogeneous_scale p m).toRingHom y * g, by rw [map_mul, hg]; ring⟩

private theorem ApproximateInvariantBounds.mul {c d : ℕ} {a b : WittVector p (Pol_101 S fun _ : κ => m + 1)} (ha : ApproximateInvariantBounds c a)
    (hb : ApproximateInvariantBounds d b) : ApproximateInvariantBounds (c + d) (a * b) := by
  obtain ⟨g, hg⟩ := (approximate_bounds_iff_teichmuller_dvd c a).1 ha
  obtain ⟨g', hg'⟩ := (approximate_bounds_iff_teichmuller_dvd d b).1 hb
  refine (approximate_bounds_iff_teichmuller_dvd _ _).2 ⟨g * g', ?_⟩
  rw [map_mul, hg, hg', pow_add, map_mul]
  ring

omit [CharP S p] hp in
private theorem approximate_bounds_init_of_coeff {c n : ℕ} {x : WittVector p (Pol_101 S fun _ : κ => m + 1)}
    (h : ∀ i < n, UniformSectionFrameBounds p m (c * p ^ i) (x.coeff i)) : ApproximateInvariantBounds c (WittVector.init n x) := by
  intro i
  rw [witt_init_coeff_1]
  split_ifs with hi
  · exact h i hi
  · exact uniform_section_bounds_zero _

omit [CharP S p] hp in
private theorem le_multi_index_weight {i n : ℕ} (h : i ≤ n) : (m + 1 - n) * p ^ i ≤ relation_term_weight_2 p m i := by
  rw [relation_term_weight_2, mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

omit [CharP S p] hp in
private theorem multi_index_weight_eq (n : ℕ) : relation_term_weight_2 p m n = (m + 1 - n) * p ^ n := by
  rw [relation_term_weight_2, mul_comm]

omit [CharP S p] hp in
private theorem scaled_power_le_multi_index_weight {i j : ℕ} (h : i < j) : (m + 2 - j) * p ^ i ≤ relation_term_weight_2 p m i :=
  le_trans (Nat.mul_le_mul_right _ (by omega : m + 2 - j ≤ m + 1 - (j - 1)))
    (le_multi_index_weight (n := j - 1) (by omega))

omit [CharP S p] in
private theorem multi_index_weight_bound {j : ℕ} (hj : j ≤ m) :
    relation_term_weight_2 p m j + 1 ≤ (m + 2 - j) * p ^ j := by
  have h1 : m + 2 - j = (m + 1 - j) + 1 := by omega
  have h2 := Nat.one_le_pow j p hp.out.pos
  rw [h1, add_mul, one_mul, relation_term_weight_2, mul_comm]
  omega

omit [CharP S p] in
private theorem multi_index_weight_succ_le {j : ℕ} (hj : j ≤ m) :
    relation_term_weight_2 p m j + 1 ≤ ((m + 1 - j) + (m + 1 - j)) * p ^ j :=
  (multi_index_weight_bound hj).trans (Nat.mul_le_mul_right _ (by omega))

variable (p m S κ) in
private def first_order_pair_hom : Ideal (WittVector p (Pol_101 S fun _ : κ => m + 1)) where
  carrier := {h | ∀ i, UniformSectionFrameBounds p m (relation_term_weight_2 p m i) (h.coeff i)}
  add_mem' {a b} ha hb n := by
    rw [witt_add_coeff_eq_init]
    have hs := (approximate_bounds_init_of_coeff (c := m + 1 - n) (n := n + 1) (x := a)
      fun i hi => (ha i).mono (le_multi_index_weight (n := n) (by omega))).add
      (approximate_bounds_init_of_coeff (c := m + 1 - n) (n := n + 1) (x := b)
        fun i hi => (hb i).mono (le_multi_index_weight (n := n) (by omega)))
    exact (hs n).mono (multi_index_weight_eq n).le
  zero_mem' n := by rw [WittVector.zero_coeff]; exact uniform_section_bounds_zero _
  smul_mem' y a ha n := by
    rw [smul_eq_mul, mul_coeff_eq_init_mul_init]
    have hs := (approximate_bounds_init_of_coeff (c := m + 1 - n) (n := n + 1) (x := a)
      fun i hi => (ha i).mono (le_multi_index_weight (n := n) (by omega))).height_one_mul_of_valuation_le_one
        (WittVector.init (n + 1) y)
    exact (hs n).mono (multi_index_weight_eq n).le

private theorem mem_first_order_of_frame_bounds {a : WittVector p (Pol_101 S fun _ : κ => m + 1)}
    (ha : ∀ j ≤ m, UniformSectionFrameBounds p m (relation_term_weight_2 p m j + 1) (a.coeff j)) : a ∈ first_order_pair_hom p m S κ := by
  intro i
  by_cases hi : i ≤ m
  · exact (ha i hi).mono (Nat.le_succ _)
  · rw [multi_index_weight_eq, show m + 1 - i = 0 by omega, zero_mul]; exact frame_bound_zero _

private theorem witt_add_carry_bounds {a b : WittVector p (Pol_101 S fun _ : κ => m + 1)}
    (ha : a ∈ first_order_pair_hom p m S κ) (hb : b ∈ first_order_pair_hom p m S κ) {j : ℕ} (hj : j ≤ m) :
    UniformSectionFrameBounds p m (relation_term_weight_2 p m j + 1) ((WittVector.init j a + WittVector.init j b).coeff j) := by
  have hl := fun i (hi : i < j) => scaled_power_le_multi_index_weight (p := p) (m := m) hi
  have hs := (approximate_bounds_init_of_coeff (c := m + 2 - j) (n := j) (x := a) fun i hi => (ha i).mono (hl i hi)).add
    (approximate_bounds_init_of_coeff fun i hi => (hb i).mono (hl i hi))
  exact (hs j).mono (multi_index_weight_bound hj)

private theorem first_order_pair_estimate {a b : WittVector p (Pol_101 S fun _ : κ => m + 1)}
    (ha : a ∈ first_order_pair_hom p m S κ) (hb : b ∈ first_order_pair_hom p m S κ) {j : ℕ} (hj : j ≤ m) :
    UniformSectionFrameBounds p m (relation_term_weight_2 p m j + 1) ((a + b).coeff j - (a.coeff j + b.coeff j)) := by
  rw [coeff_add_eq_sum_add_carry, add_sub_cancel_left]
  exact witt_add_carry_bounds ha hb hj

variable (p m S κ) in
private def witt_polynomial_ideal : Ideal (WittVector p (Pol_101 S fun _ : κ => m + 1)) where
  carrier := {h | ∀ j ≤ m, UniformSectionFrameBounds p m (relation_term_weight_2 p m j + 1) (h.coeff j)}
  add_mem' {a b} ha hb j hj := by
    rw [coeff_add_eq_sum_add_carry]
    exact ((ha j hj).add (hb j hj)).add (witt_add_carry_bounds (mem_first_order_of_frame_bounds ha) (mem_first_order_of_frame_bounds hb) hj)
  zero_mem' j _ := by rw [WittVector.zero_coeff]; exact uniform_section_bounds_zero _
  smul_mem' y a ha j hj := by
    have ha' := mem_first_order_of_frame_bounds ha
    rw [smul_eq_mul, eq_init_add_iterate_verschiebung a j, mul_add, mul_comm y (WittVector.verschiebung^[j] _),
      WittVector.iterate_verschiebung_mul_left, coeff_add_iterate_verschiebung_1, WittVector.mul_coeff_zero]
    have hl := fun i (hi : i < j) => scaled_power_le_multi_index_weight (p := p) (m := m) hi
    have hs := (approximate_bounds_init_of_coeff (c := m + 2 - j) (n := j) (x := a)
      fun i hi => (ha' i).mono (hl i hi)).height_one_mul_of_valuation_le_one y
    refine ((hs j).mono (multi_index_weight_bound hj)).add (UniformSectionFrameBounds.weighted_homogeneous_pair_rule ?_ _)
    simpa [witt_shift] using ha j hj

private theorem witt_mul_coeff_remainder_bound (A : WittVector p (Pol_101 S fun _ : κ => m + 1))
    {δ : WittVector p (Pol_101 S fun _ : κ => m + 1)} (hδ : δ ∈ first_order_pair_hom p m S κ) {j : ℕ} (hj : j ≤ m) :
    UniformSectionFrameBounds p m (relation_term_weight_2 p m j + 1) ((A * δ).coeff j - A.coeff 0 ^ p ^ j * δ.coeff j) := by
  have hA : A * δ = WittVector.init 1 A * δ + WittVector.verschiebung^[1] (witt_shift 1 A) * δ := by
    rw [← add_mul, ← eq_init_add_iterate_verschiebung]
  have hT : WittVector.init 1 A = WittVector.teichmuller p (A.coeff 0) := by
    ext i
    rw [witt_init_coeff_1]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [WittVector.teichmuller_coeff_zero]
    · rw [ite_eq_right_iff.2 (by omega), WittVector.teichmuller_coeff_pos _ _ _ hi]
  have h1 := first_order_pair_estimate ((first_order_pair_hom p m S κ).mul_mem_left (WittVector.init 1 A) hδ)
    ((first_order_pair_hom p m S κ).mul_mem_left (WittVector.verschiebung^[1] (witt_shift 1 A)) hδ) hj
  rw [← hA, hT, teichmuller_mul_coeff] at h1
  have h2 : UniformSectionFrameBounds p m (relation_term_weight_2 p m j + 1)
      ((WittVector.verschiebung^[1] (witt_shift 1 A) * δ).coeff j) := by
    rw [WittVector.iterate_verschiebung_mul_left]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ (by omega)]
      exact uniform_section_bounds_zero _
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff, mul_coeff_eq_init_mul_init]
      have hF : ApproximateInvariantBounds (p * (m + 1 - j'))
          (WittVector.init (j' + 1) (WittVector.frobenius^[1] δ)) := by
        refine approximate_bounds_init_of_coeff fun i hi => ?_
        rw [WittVector.iterate_frobenius_coeff]
        refine ((hδ i).pow (p ^ 1)).mono ?_
        simp only [multi_index_weight_eq, pow_one]
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      have hs := hF.height_one_mul_of_valuation_le_one (WittVector.init (j' + 1) (witt_shift 1 A))
      refine (hs j').mono ?_
      have h2 := Nat.one_le_pow (j' + 1) p hp.out.pos
      have h3 : m + 1 - j' = (m + 1 - (j' + 1)) + 1 := by omega
      rw [multi_index_weight_eq, show p * (m + 1 - j') * p ^ j' = (m + 1 - j') * p ^ (j' + 1) by ring, h3,
        add_mul, one_mul]
      omega
  convert h1.add h2 using 1
  ring

private theorem first_order_mul_mem_witt_ideal {a b : WittVector p (Pol_101 S fun _ : κ => m + 1)}
    (ha : a ∈ first_order_pair_hom p m S κ) (hb : b ∈ first_order_pair_hom p m S κ) : a * b ∈ witt_polynomial_ideal p m S κ := by
  intro j hj
  rw [mul_coeff_eq_init_mul_init]
  have hs := (approximate_bounds_init_of_coeff (c := m + 1 - j) (n := j + 1) (x := a)
      fun i hi => (ha i).mono (le_multi_index_weight (n := j) (by omega))).mul
    (approximate_bounds_init_of_coeff (c := m + 1 - j) (n := j + 1) (x := b)
      fun i hi => (hb i).mono (le_multi_index_weight (n := j) (by omega)))
  exact (hs j).mono (multi_index_weight_succ_le hj)

private theorem witt_sum_carry_bounds {α : Type} (s : Finset α)
    (u : α → WittVector p (Pol_101 S fun _ : κ => m + 1))
    (hu : ∀ a, u a ∈ first_order_pair_hom p m S κ) {j : ℕ} (hj : j ≤ m) :
    UniformSectionFrameBounds p m (relation_term_weight_2 p m j + 1) ((∑ a ∈ s, u a).coeff j - ∑ a ∈ s, (u a).coeff j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using uniform_section_bounds_zero (p := p) (m := m) (S := S) (ι := κ) _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h := first_order_pair_estimate (b := ∑ b ∈ s, u b) (hu a) (Ideal.sum_mem _ fun b _ => hu b) hj
    convert h.add ih using 1
    ring

end Main

theorem polynomial_family_hypothesis_holds_1 : polynomial_family_hypothesis_2 := by
  intro p _ m S ι κ _ _ _ _ x J
  have h_loc_7581 : ∀ {ι' : Type} (J' : ι' → κ → S) (l : ι') (j : ℕ) (hj : j < m + 1),
      polynomial_expression_bound_map_of_monomials p m J' (X ⟨(l, j), hj⟩) = ∑ k, C (J' l k ^ p ^ j) * X ⟨(k, j), hj⟩ :=
    fun _ _ _ _ => aeval_X _ _
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨l, j⟩, hj⟩
    have hjm : j ≤ m := by simp only at hj; omega
    dsimp only
    rw [add_sub_cancel_left]
    have hu : ∀ k, WittVector.teichmuller p (C (J l k)) * exists_universal_support_polynomial p (fun _ : κ => m + 1) S k ∈
        first_order_pair_hom p m S κ := by
      intro k i
      rw [teichmuller_mul_coeff]
      simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
      split_ifs with hi
      · exact UniformSectionFrameBounds.height_one_mul_of_valuation_le_one _ (variable_multi_index_bound (p := p) ⟨(k, i), hi⟩)
      · rw [mul_zero]; exact uniform_section_bounds_zero _
    have hc : ∀ k, (WittVector.teichmuller p (C (J l k)) * exists_universal_support_polynomial p (fun _ : κ => m + 1) S k).coeff j =
        C (J l k ^ p ^ j) * X ⟨(k, j), hj⟩ := fun k => by
      rw [teichmuller_mul_coeff]; simp [exists_universal_support_polynomial, WittVector.coeff_mk, hjm, map_pow]
    rw [h_loc_7581, ← Finset.sum_congr rfl fun k _ => hc k]
    exact witt_sum_carry_bounds _ _ hu hjm
  · intro x' hx' μ f
    rintro ⟨⟨i, j⟩, hj⟩
    have hjm : j ≤ m := by simp only at hj; omega
    dsimp only
    set δ : ι → WittVector p (Pol_101 S fun _ : κ => m + 1) := fun l => x' l - WittVector.map C (x l)
    have hδ : ∀ l, δ l ∈ first_order_pair_hom p m S κ := by
      intro l i'
      by_cases hi : i' < m + 1
      · have h := hx' ⟨(l, i'), hi⟩
        have hL : UniformSectionFrameBounds p m (relation_term_weight_2 p m i') (polynomial_expression_bound_map_of_monomials p m J (X ⟨(l, i'), hi⟩)) := by
          rw [h_loc_7581]
          exact uniform_section_bounds_sum _ _ fun k _ => UniformSectionFrameBounds.height_one_mul_of_valuation_le_one _ (variable_multi_index_bound (p := p) ⟨(k, i'), hi⟩)
        have h2 := (h.mono (Nat.le_succ _)).add hL
        simpa [δ] using h2
      · rw [multi_index_weight_eq, show m + 1 - i' = 0 by omega, zero_mul]; exact frame_bound_zero _
    have h_loc_954 : x' = (fun l => WittVector.map C (x l)) + δ := funext fun l => by simp [δ]
    have exi_115 : ∀ G : MvPolynomial ι (WittVector p S),
        eval₂ (WittVector.map (C : S →+* Pol_101 S fun _ : κ => m + 1))
          (fun l => WittVector.map C (x l)) G =
          WittVector.map C (eval x G) := fun G => by
      rw [show eval x G = eval₂ (RingHom.id _) x G from rfl, eval₂_comp_left]
      simp [Function.comp_def]
    have hT := eval_taylor_remainder_mem_ideal_sq (WittVector.map C) (fun l => WittVector.map C (x l)) δ
      (first_order_pair_hom p m S κ) hδ (f i)
    rw [← h_loc_954] at hT
    simp only [exi_115] at hT
    have polynomial_relation_iff := Ideal.mul_le.2 (fun a ha b hb => first_order_mul_mem_witt_ideal ha hb) hT
    set A : ι → WittVector p (Pol_101 S fun _ : κ => m + 1) :=
      fun l => WittVector.map C (eval x (pderiv l (f i))) with h_arg_14139
    set E := eval₂ (WittVector.map C) x' (f i) - WittVector.map C (eval x (f i)) - ∑ l, A l * δ l
      with h_loc_18443
    have h_loc_2605 : ∑ l, A l * δ l ∈ first_order_pair_hom p m S κ :=
      Ideal.sum_mem _ fun l _ => (first_order_pair_hom p m S κ).mul_mem_left _ (hδ l)
    have n1 := first_order_pair_estimate h_loc_2605 (mem_first_order_of_frame_bounds polynomial_relation_iff) hjm
    have power_growth_estimate_of_le_pow := polynomial_relation_iff j hjm
    have polynomial_bound_by_sixth_power := witt_sum_carry_bounds Finset.univ (fun l => A l * δ l)
      (fun l => (first_order_pair_hom p m S κ).mul_mem_left _ (hδ l)) hjm
    have eight_mul_sq_le_add_three_cube := fun l => witt_mul_coeff_remainder_bound (A l) (hδ l) hjm
    have mixed_sum_le_cube := fun l => UniformSectionFrameBounds.height_one_mul_of_valuation_le_one ((A l).coeff 0 ^ p ^ j) (hx' ⟨(l, j), hj⟩)
    have hfin :
        polynomial_expression_bound_map_of_monomials p m (fun i k => ∑ l, (eval x (pderiv l (f i))).coeff 0 * J l k) (X ⟨(i, j), hj⟩) =
        ∑ l, (A l).coeff 0 ^ p ^ j * polynomial_expression_bound_map_of_monomials p m J (X ⟨(l, j), hj⟩) := by
      rw [h_loc_7581]
      simp only [h_loc_7581, h_arg_14139, WittVector.map_coeff]
      simp_rw [sum_pow_char_pow, mul_pow, map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [map_mul, map_pow]; ring
    have hD : eval₂ (WittVector.map C) x' (f i) - WittVector.map C (eval x (f i)) =
        ∑ l, A l * δ l + E := by rw [h_loc_18443]; ring
    rw [hD, hfin]
    convert (((n1.add power_growth_estimate_of_le_pow).add polynomial_bound_by_sixth_power).add (uniform_section_bounds_sum Finset.univ _ fun l _ => eight_mul_sq_le_add_three_cube l)).add
      (uniform_section_bounds_sum Finset.univ _ fun l _ => mixed_sum_le_cube l) using 1
    simp only [mul_sub, Finset.sum_sub_distrib, δ]; ring

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
