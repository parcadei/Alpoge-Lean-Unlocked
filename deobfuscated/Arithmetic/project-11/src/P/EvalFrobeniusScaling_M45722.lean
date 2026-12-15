import P.PolynomialExpressionBoundMapOfMonomial_M31974

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2

section UniformSectionFrameBounds
variable {p : ℕ} {m : ℕ} {κ S : Type} [CommRing S]

private lemma UniformSectionFrameBounds.mul {a b : ℕ} {P P' : Pol_101 S fun _ : κ => m + 1} (hP : UniformSectionFrameBounds p m a P)
    (hP' : UniformSectionFrameBounds p m b P') : UniformSectionFrameBounds p m (a + b) (P * P') := by
  classical
  intro c hc
  obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' hc)
  rw [map_add]
  exact Nat.add_le_add (hP c₁ h₁) (hP' c₂ h₂)

private lemma UniformSectionFrameBounds.pow {a : ℕ} {P : Pol_101 S fun _ : κ => m + 1} (hP : UniformSectionFrameBounds p m a P) (n : ℕ) :
    UniformSectionFrameBounds p m (n * a) (P ^ n) := by
  induction n with
  | zero => intro c hc; simp
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hP

end UniformSectionFrameBounds

namespace mv_polynomial_relation_lifting_condition

section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {κ S : Type} [CommRing S]

def adjoint_span_index (p : ℕ) (m : ℕ) {κ : Type} (a : Mat_100 fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v : RelationTerm fun _ : κ => m + 1 => relation_term_weight_2 p m v.1.2) a

def truncated_witt_ideal (p : ℕ) (m : ℕ) (κ S : Type) [CommRing S] (w : ℕ) :
    Ideal (Pol_101 S fun _ : κ => m + 1) :=
  Ideal.span ((fun a => monomial a (1 : S)) '' {a | w < adjoint_span_index p m a})

lemma multi_index_weight_pos (v : RelationTerm fun _ : κ => m + 1) : 0 < relation_term_weight_2 p m v.1.2 := by
  have wed_100 := v.2
  unfold relation_term_weight_2
  exact Nat.mul_pos (pow_pos (Nat.Prime.pos Fact.out) _) (by simp at wed_100; omega)

lemma adjoint_span_index_pos {a : Mat_100 fun _ : κ => m + 1} (ha : a ≠ 0) : 0 < adjoint_span_index p m a := by
  obtain ⟨v, wed_100⟩ := Finsupp.ne_iff.mp ha
  unfold adjoint_span_index
  rw [Finsupp.weight_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun v => a v • relation_term_weight_2 p m v.1.2)
    (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr wed_100))
  exact Nat.mul_pos (Nat.pos_of_ne_zero wed_100) (multi_index_weight_pos v)

omit [Fact p.Prime] in
lemma mem_truncated_witt_ideal_iff {w : ℕ} {P : Pol_101 S fun _ : κ => m + 1} :
    P ∈ truncated_witt_ideal p m κ S w ↔ ∀ a ∈ P.support, w < adjoint_span_index p m a := by
  unfold truncated_witt_ideal
  rw [mem_ideal_span_monomial_image]
  refine ⟨fun h a ha => ?_, fun h a ha => ⟨a, h a ha, le_rfl⟩⟩
  obtain ⟨b, hb, hba⟩ := h a ha
  refine lt_of_lt_of_le hb ?_
  unfold adjoint_span_index
  rw [← tsub_add_cancel_of_le hba, map_add]
  exact Nat.le_add_left _ _

omit [Fact p.Prime] in
lemma coeff_zero_of_index_le {w : ℕ} {P : Pol_101 S fun _ : κ => m + 1}
    (hP : P ∈ truncated_witt_ideal p m κ S w) {I : Mat_100 fun _ : κ => m + 1} (hI : adjoint_span_index p m I ≤ w) :
    P.coeff I = 0 := by
  by_contra h
  exact absurd (mem_truncated_witt_ideal_iff.mp hP I (mem_support_iff.mpr h)) (not_lt.mpr hI)

lemma frame_bound_of_constant_zero {P : Pol_101 S fun _ : κ => m + 1} (hP : constantCoeff P = 0) :
    UniformSectionFrameBounds p m 1 P := by
  intro a ha
  have : a ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp ha) (by rw [← constantCoeff_eq]; exact hP)
  exact adjoint_span_index_pos this

lemma pow_mem_truncated_witt_ideal {P : Pol_101 S fun _ : κ => m + 1} (hP : constantCoeff P = 0) (w : ℕ) :
    P ^ (w + 1) ∈ truncated_witt_ideal p m κ S w := by
  rw [mem_truncated_witt_ideal_iff]
  intro a ha
  have := (frame_bound_of_constant_zero (p := p) (m := m) hP).pow (w + 1) a ha
  unfold adjoint_span_index
  omega

lemma coeff_mul_of_maximal_weight {w : ℕ} {F : Pol_101 S fun _ : κ => m + 1} (hF : UniformSectionFrameBounds p m w F)
    (c : Pol_101 S fun _ : κ => m + 1) {I : Mat_100 fun _ : κ => m + 1} (hI : adjoint_span_index p m I = w) :
    (c * F).coeff I = constantCoeff c * F.coeff I := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, I)]
  · simp [constantCoeff_eq]
  · rintro ⟨α, β⟩ hab eva_108
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hα : α ≠ 0 := by
      rintro rfl
      exact eva_108 (by simp at hab; simp [hab])
    have hβ : F.coeff β = 0 := by
      by_contra h
      have h1 := hF β (mem_support_iff.mpr h)
      have h2 := adjoint_span_index_pos (p := p) (m := m) hα
      have h3 : adjoint_span_index p m I = adjoint_span_index p m α + adjoint_span_index p m β := by
        rw [← hab]; unfold adjoint_span_index; rw [map_add]
      unfold adjoint_span_index at h1 h2 h3 hI
      omega
    rw [hβ, mul_zero]
  · intro h; exact absurd (by simp) h

end Weights

section Cancel
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {κ Ω : Type} [Field Ω]

lemma is_unit_mod_witt_bound {w : ℕ} {b : Pol_101 Ω fun _ : κ => m + 1}
    (hb : constantCoeff b ≠ 0) : IsUnit (Ideal.Quotient.mk (truncated_witt_ideal p m κ Ω w) b) := by
  have hu : IsUnit (Ideal.Quotient.mk (truncated_witt_ideal p m κ Ω w) (C (constantCoeff b))) :=
    (isUnit_iff_ne_zero.mpr hb).map ((Ideal.Quotient.mk _).comp C)
  have hn : IsNilpotent (Ideal.Quotient.mk (truncated_witt_ideal p m κ Ω w) (b - C (constantCoeff b))) :=
    ⟨w + 1, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact pow_mem_truncated_witt_ideal (by simp) w⟩
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [← map_add, add_sub_cancel] at this

lemma truncated_ideal_cancel_constant {w : ℕ} {F G a b : Pol_101 Ω fun _ : κ => m + 1} (hF : UniformSectionFrameBounds p m w F)
    (h : Ideal.Quotient.mk (truncated_witt_ideal p m κ Ω w) (a * F) =
      Ideal.Quotient.mk (truncated_witt_ideal p m κ Ω w) (b * G))
    (hb : constantCoeff b ≠ 0) {I : Mat_100 fun _ : κ => m + 1} (hI : adjoint_span_index p m I = w) :
    constantCoeff a * F.coeff I = constantCoeff b * G.coeff I := by
  set mk := Ideal.Quotient.mk (truncated_witt_ideal p m κ Ω w)
  obtain ⟨b', hb'⟩ : ∃ b', mk (b * b') = 1 := by
    obtain ⟨v, wed_100⟩ := (is_unit_mod_witt_bound (p := p) (w := w) hb).exists_right_inv
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective v
    exact ⟨b', by rw [map_mul, wed_100]⟩
  have hG : mk G = mk ((b' * a) * F) := by
    calc mk G = mk (b * b') * mk G := by rw [hb', one_mul]
    _ = mk b' * mk (b * G) := by simp only [map_mul]; ring
    _ = mk b' * mk (a * F) := by rw [h]
    _ = mk ((b' * a) * F) := by simp only [map_mul]; ring
  have hcoeff : G.coeff I = ((b' * a) * F).coeff I := by
    have h1 := coeff_zero_of_index_le (Ideal.Quotient.eq.mp hG) (le_of_eq hI)
    rwa [coeff_sub, sub_eq_zero] at h1
  have hconst : constantCoeff b * constantCoeff b' = 1 := by
    have h1 : constantCoeff (b * b' - 1) = 0 := by
      rw [constantCoeff_eq]
      exact coeff_zero_of_index_le (Ideal.Quotient.eq.mp (hb'.trans (map_one mk).symm))
        (by simp [adjoint_span_index])
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h1
    exact h1
  rw [hcoeff, coeff_mul_of_maximal_weight hF _ hI, map_mul]
  linear_combination (-(constantCoeff a * F.coeff I)) * hconst

end Cancel

section Witt
variable {p : ℕ} [Fact p.Prime]

lemma dvd_cleared_substitution {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    IntegralPolynomialModel.witt_congruent n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    ext j
    simp only [WittVector.coeff_truncate]
    exact h j j.2
  · intro h j hj
    have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, hj⟩ z) h
    simpa only [WittVector.coeff_truncate] using this

omit [Fact p.Prime] in
lemma ev_eq_of_truncate_eq {K ι S : Type} [CommRing K] [CommRing S] [Algebra K S] {m : ℕ}
    {x x' : WittCoordinateLift p ι S} (h : ∀ l, IntegralPolynomialModel.witt_congruent (m + 1) (x l) (x' l)) (Q : Pol_101 K
        fun _ : ι => m + 1) :
    ev K (fun _ : ι => m + 1) x Q = ev K _ x' Q := by
  unfold ev
  exact congrArg (fun g => aeval g Q) (funext fun v => h v.1.1 v.1.2 v.2)

lemma eval_frobenius_scaling {K ι S S' : Type} [CommRing K] [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] {dep : ι → ℕ} (f : S →ₐ[K] S') (x : WittCoordinateLift p ι S) (Q : Pol_101 K dep) :
    f (ev K dep x Q) = ev K dep (WittCoordinateLift.map f.toRingHom x) Q := by
  unfold ev WittCoordinateLift.map
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 1

def witt_polynomial_lift_2 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S) (c : μ → S) :
    WittVector p (Pol_101 S fun _ : μ => m + 1) :=
  WittVector.map C a + ∑ k, WittVector.teichmuller p (C (c k)) * exists_universal_support_polynomial p (fun _ : μ => m + 1) S k

def truncated_linear_form (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    Pol_101 S fun _ : μ => m + 1 :=
  ∑ k, C (c k) * X (σ := RelationTerm fun _ : μ => m + 1) ⟨(k, 0), Nat.succ_pos m⟩

lemma constant_coeff_truncated_linear_form (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    constantCoeff (truncated_linear_form m c) = 0 := by
  unfold truncated_linear_form
  rw [map_sum]
  exact Finset.sum_eq_zero fun k _ => by erw [map_mul, constantCoeff_X, mul_zero]

def weighted_polynomial_atlas (m w : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (t : S) (c : μ → S) :
    Pol_101 S fun _ : μ => m + 1 :=
  C t * ∑ i ∈ Finset.range (w + 1), (-truncated_linear_form m c) ^ i

lemma map_truncated_linear_form (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (c : μ → S) : MvPolynomial.map f (truncated_linear_form m c) = truncated_linear_form m (f ∘ c) := by
  simp only [truncated_linear_form, map_sum, map_mul, map_C, Function.comp_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg _ (map_X f _)

lemma map_weighted_polynomial_atlas (m w : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (t : S) (c : μ → S) :
    MvPolynomial.map f (weighted_polynomial_atlas m w t c) = weighted_polynomial_atlas m w (f t) (f ∘ c) := by
  unfold weighted_polynomial_atlas
  simp only [map_mul, map_C, map_sum, map_pow, map_neg, map_truncated_linear_form]

variable (p) in
def witt_coordinate_lift_succ (m w : ℕ) {ι μ S : Type} [Fintype μ] [CommRing S] (u : WittVector p S)
    (u' : ι → WittVector p S) (t : ι → S) (y : Option ι → μ → S) :
    WittCoordinateLift p (Option ι ⊕ ι) (Pol_101 S fun _ : μ => m + 1) :=
  Sum.elim (fun o => o.elim (witt_polynomial_lift_2 m u (y none))
      fun l => witt_polynomial_lift_2 m (u' l) fun a => (u' l).coeff 0 * y (some l) a)
    fun l => WittVector.teichmuller p (weighted_polynomial_atlas m w (t l) (y (some l)))

lemma map_universal_witt_polynomial_1 {μ S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (dep : μ → ℕ)
    (k : μ) :
    WittVector.map (MvPolynomial.map f) (exists_universal_support_polynomial p dep S k) = exists_universal_support_polynomial p dep S' k := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs with h
  · exact map_X f _
  · exact map_zero _

lemma map_witt_polynomial_lift (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (a : WittVector p S) (c : μ → S) :
    WittVector.map (MvPolynomial.map f) (witt_polynomial_lift_2 m a c) = witt_polynomial_lift_2 m (WittVector.map f a) (f ∘ c) := by
  unfold witt_polynomial_lift_2
  simp only [map_add, map_sum, map_mul, WittVector.map_teichmuller, map_C, map_universal_witt_polynomial_1, Function.comp]
  congr 1
  ext j
  simp [WittVector.map_coeff]

lemma map_witt_coordinate_lift_succ (m w : ℕ) {ι μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S)
    (y : Option ι → μ → S) :
    WittCoordinateLift.map (MvPolynomial.map f) (witt_coordinate_lift_succ p m w u u' t y) =
      witt_coordinate_lift_succ p m w (WittVector.map f u) (fun l => WittVector.map f (u' l)) (f ∘ t)
        (fun o a => f (y o a)) := by
  funext z
  rcases z with (_ | l) | l
  · simp [WittCoordinateLift.map, witt_coordinate_lift_succ, map_witt_polynomial_lift]; rfl
  · simp [WittCoordinateLift.map, witt_coordinate_lift_succ, map_witt_polynomial_lift, WittVector.map_coeff, Function.comp_def]
  · change WittVector.map _ (WittVector.teichmuller p _) = WittVector.teichmuller p _
    rw [WittVector.map_teichmuller, map_weighted_polynomial_atlas]
    rfl

lemma witt_lift_congruent (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] {a a' : WittVector p S}
    (h : IntegralPolynomialModel.witt_congruent (m + 1) a a') (c : μ → S) : IntegralPolynomialModel.witt_congruent (m + 1) (witt_polynomial_lift_2 m a c)
        (witt_polynomial_lift_2 m a' c) := by
  have hC : IntegralPolynomialModel.witt_congruent (m + 1) (WittVector.map (C : S →+* Pol_101 S fun _ : μ => m + 1) a)
      (WittVector.map C a') :=
    fun j hj => by simp [WittVector.map_coeff, h j hj]
  rw [dvd_cleared_substitution] at hC ⊢
  unfold witt_polynomial_lift_2
  rw [map_add, map_add, hC]

lemma monic_plane_model_lift {K : Type} [CommRing K] (m w : ℕ) {ι μ S : Type} [Fintype μ]
    [CommRing S] [Algebra K S] {u v : WittVector p S} {u' v' : ι → WittVector p S}
    (hu : IntegralPolynomialModel.witt_congruent (m + 1) u v)
    (hu' : ∀ l, IntegralPolynomialModel.witt_congruent (m + 1) (u' l) (v' l)) (h0 : ∀ l, (u' l).coeff 0 = (v' l).coeff 0)
        (t : ι → S)
    (y : Option ι → μ → S) (R : Pol_101 K fun _ : Option ι ⊕ ι => m + 1) :
    ev K _ (witt_coordinate_lift_succ p m w u u' t y) R = ev K _ (witt_coordinate_lift_succ p m w v v' t y) R := by
  apply ev_eq_of_truncate_eq
  rintro ((_ | l) | l)
  · exact witt_lift_congruent m hu _
  · simp only [witt_coordinate_lift_succ, Sum.elim_inl, Option.elim, h0]
    exact witt_lift_congruent m (hu' l) _
  · exact fun _ _ => rfl

lemma witt_lift_coeff_zero (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S)
    (c : μ → S) : (witt_polynomial_lift_2 m a c).coeff 0 = C (a.coeff 0) + truncated_linear_form m c := by
  have h := congrArg (fun z => WittVector.constantCoeff z) (rfl : witt_polynomial_lift_2 m a c = witt_polynomial_lift_2 m a c)
  simp only [witt_polynomial_lift_2, ← WittVector.constantCoeff_apply, map_add, map_sum, map_mul] at h ⊢
  simp [WittVector.constantCoeff_apply, WittVector.map_coeff, exists_universal_support_polynomial, truncated_linear_form]

end Witt

end mv_polynomial_relation_lifting_condition

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
