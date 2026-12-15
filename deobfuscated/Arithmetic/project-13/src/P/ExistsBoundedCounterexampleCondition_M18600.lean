import P.PolynomialExpressionBoundMapOfMonomial_M25788
import P.CoordinateRelationTerm_M23031

section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses.polynomial_substitution_condition_2
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V.EffectiveForm_1
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.exists_symplectic_action_with_shift.Core (MonicPlaneModel)

section Weight
variable {p : ℕ} {m : ℕ} {ι S : Type} [CommRing S]

theorem uniform_section_bounds_at_zero (P : Pol_101 S fun _ : ι => m + 1) : UniformSectionFrameBounds p m 0 P :=
  fun _ _ => Nat.zero_le _

theorem UniformSectionFrameBounds.mono {w w' : ℕ} {P : Pol_101 S fun _ : ι => m + 1} (h : w ≤ w')
    (hP : UniformSectionFrameBounds p m w' P) : UniformSectionFrameBounds p m w P :=
  fun a ha => h.trans (hP a ha)

theorem UniformSectionFrameBounds.add {w : ℕ} {P Q : Pol_101 S fun _ : ι => m + 1} (hP : UniformSectionFrameBounds p m w P)
    (hQ : UniformSectionFrameBounds p m w Q) : UniformSectionFrameBounds p m w (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (MvPolynomial.support_add ha) with h | h
  exacts [hP a h, hQ a h]

theorem UniformSectionFrameBounds.mul {w w' : ℕ} {P Q : Pol_101 S fun _ : ι => m + 1} (hP : UniformSectionFrameBounds p m w P)
    (hQ : UniformSectionFrameBounds p m w' Q) : UniformSectionFrameBounds p m (w + w') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P Q ha)
  rw [map_add]
  exact add_le_add (hP b hb) (hQ c hc)

theorem UniformSectionFrameBounds.exi_106 {w : ℕ} {P : Pol_101 S fun _ : ι => m + 1} (hP : UniformSectionFrameBounds p m w P) :
    UniformSectionFrameBounds p m w (-P) := by
  intro a ha
  exact hP a (by simpa using ha)

def weighted_polynomial_ideal (w : ℕ) : Ideal (Pol_101 S fun _ : ι => m + 1) where
  carrier := {P | UniformSectionFrameBounds p m w P}
  add_mem' := UniformSectionFrameBounds.add
  zero_mem' := fun a ha => by simp at ha
  smul_mem' c P hP := by
    simpa using UniformSectionFrameBounds.mul (uniform_section_bounds_at_zero (p := p) c) hP

theorem one_le_weight_of_ne_zero_1 [Fact p.Prime] {a : RelationTerm (fun _ : ι => m + 1) →₀ ℕ} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (fun v : RelationTerm (fun _ : ι => m + 1) => relation_term_weight_2 p m v.1.2) a := by
  obtain ⟨v, wed_100⟩ := Finsupp.ne_iff.1 ha
  have hw : 1 ≤ relation_term_weight_2 p m v.1.2 := by
    have : v.1.2 < m + 1 := v.2
    unfold relation_term_weight_2
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
      (by omega))
  have := Finsupp.le_weight (fun v : RelationTerm (fun _ : ι => m + 1) => relation_term_weight_2 p m v.1.2)
    (s := v) (by omega) a
  have hv' : a v ≠ 0 := by simpa using wed_100
  omega

theorem frame_bound_of_constant_zero [Fact p.Prime] {P : Pol_101 S fun _ : ι => m + 1}
    (h : constantCoeff P = 0) : UniformSectionFrameBounds p m 1 P := by
  intro a ha
  refine one_le_weight_of_ne_zero_1 (p := p) fun h0 => ?_
  subst h0
  exact (MvPolynomial.mem_support_iff.1 ha) (by simpa [constantCoeff_eq] using h)

theorem constant_coeff_eq_zero {w : ℕ} (hw : 0 < w) {P : Pol_101 S fun _ : ι => m + 1}
    (hP : UniformSectionFrameBounds p m w P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra h
  have := hP 0 (MvPolynomial.mem_support_iff.2 h)
  simp at this
  omega

end Weight

section Unit
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {ι Ω : Type} [Field Ω]

theorem UniformSectionFrameBounds.cancel_nonzero_differentiable_factor {t : ℕ} {s q : Pol_101 Ω fun _ : ι => m + 1} (hs : constantCoeff s ≠ 0)
    (h : UniformSectionFrameBounds p m t (s * q)) : UniformSectionFrameBounds p m t q := by
  set c := constantCoeff s
  set n := s - C c
  have hn : UniformSectionFrameBounds p m 1 n := frame_bound_of_constant_zero (by simp [n, c])
  have hq : q = C c⁻¹ * (s * q) - C c⁻¹ * (n * q) := by
    simp only [n]
    rw [← mul_sub, sub_mul, sub_sub_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hs, C_1, one_mul]
  suffices ∀ k ≤ t, UniformSectionFrameBounds p m k q from this t le_rfl
  intro k
  induction k with
  | zero => exact fun _ => uniform_section_bounds_at_zero q
  | succ k ih =>
    intro hk
    have h1 : UniformSectionFrameBounds p m (k + 1) (C c⁻¹ * (s * q)) := by
      simpa using UniformSectionFrameBounds.mul (uniform_section_bounds_at_zero (p := p) (C c⁻¹)) (UniformSectionFrameBounds.mono hk h)
    have h2 : UniformSectionFrameBounds p m (k + 1) (C c⁻¹ * (n * q)) := by
      have := UniformSectionFrameBounds.mul (uniform_section_bounds_at_zero (p := p) (C c⁻¹)) (UniformSectionFrameBounds.mul hn (ih (by omega)))
      simpa [add_comm] using this
    rw [hq, sub_eq_add_neg]
    exact UniformSectionFrameBounds.add h1 (UniformSectionFrameBounds.exi_106 h2)

end Unit

section Local
variable {Ω V : Type} [Field Ω]

theorem sub_eval_mem_span (a : V → Ω) (q : MvPolynomial V Ω) :
    q - C (eval a q) ∈ Ideal.span (Set.range fun w => X w - C (a w)) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add q r hq hr =>
    rw [map_add, C_add, add_sub_add_comm]
    exact Ideal.add_mem _ hq hr
  | mul_X q v hq =>
    have e : q * X v - C (eval a (q * X v)) =
        (q - C (eval a q)) * X v + C (eval a q) * (X v - C (a v)) := by
      simp only [map_mul, eval_X]
      ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hq)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩))

theorem exists_local_multiplier_of_jacobian_ne_zero [Fintype V] [DecidableEq V] (E : V → MvPolynomial V Ω)
    (a : V → Ω) (hE : ∀ v, eval a (E v) = 0)
    (dif_105 : (Matrix.of fun v w => eval a (pderiv w (E v))).det ≠ 0) :
    ∃ s, eval a s ≠ 0 ∧ ∀ q, eval a q = 0 → s * q ∈ Ideal.span (Set.range E) := by
  set D : V → MvPolynomial V Ω := fun w => X w - C (a w)
  have hD : ∀ q, eval a q = 0 → q ∈ Ideal.span (Set.range D) := fun q hq => by
    simpa [hq] using sub_eval_mem_span a q
  choose G hG using fun v => (Ideal.mem_span_range_iff_exists_fun).1 (hD (E v) (hE v))
  have h_le_2568 : ∀ v u, eval a (pderiv u (E v)) = eval a (G v u) := by
    intro v u
    rw [← hG v, map_sum, map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, D, map_sub, pderiv_X, pderiv_C,
      sub_zero, eval_X, eval_C, sub_self]
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hw
      simp [hw.symm]
    · simp
  refine ⟨(Matrix.of G).det, ?_, fun q hq => ?_⟩
  · rw [RingHom.map_det]
    convert dif_105 using 2
    ext v w
    simp [h_le_2568]
  · have hDE : ∀ w, (Matrix.of G).det * D w ∈ Ideal.span (Set.range E) := by
      intro w
      have e : (Matrix.of G).det * D w =
          ∑ v, (Matrix.of G).adjugate w v * E v := by
        have h1 : (Matrix.of G).adjugate.mulVec ((Matrix.of G).mulVec D) =
            (Matrix.of G).det • D := by
          rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
        have h2 := congrFun h1 w
        have h3 : (Matrix.of G).mulVec D = E := by
          funext v
          simp [Matrix.mulVec, dotProduct, hG v]
        rw [h3] at h2
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
        exact h2.symm
      rw [e]
      exact Ideal.sum_mem _ fun v _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (hD q hq)
    rw [← hc, Finset.mul_sum]
    refine Ideal.sum_mem _ fun w _ => ?_
    rw [mul_left_comm]
    exact Ideal.mul_mem_left _ _ (hDE w)

end Local

section Eval
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι : Type} [Field K]

theorem eval_witt_polynomial_coeff {S : Type} [CommRing S] [Algebra K S] (x : WittCoordinateLift p ι S)
    (F : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < m + 1) :
    ev K (fun _ : ι => m + 1) x ((witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => m + 1) K) F).coeff j) =
      (witt_vector_mv_polynomial_eval p K x F).coeff j := by
  set witt_period_evaluation := (ev K (fun _ : ι => m + 1) x).toRingHom
  have h1 : ev K (fun _ : ι => m + 1) x ((witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => m + 1) K) F).coeff j) =
      (WittVector.map witt_period_evaluation (witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => m + 1) K) F)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  have hf : ((WittVector.truncate (p := p) (m + 1)).comp (WittVector.map witt_period_evaluation)).comp
      (WittVector.map (algebraMap K (Pol_101 K fun _ : ι => m + 1))) =
      (WittVector.truncate (p := p) (m + 1)).comp (WittVector.map (algebraMap K S)) := by
    refine RingHom.ext fun w => TruncatedWittVector.ext fun i => ?_
    simp only [RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff]
    exact (ev K (fun _ : ι => m + 1) x).commutes _
  have hg : (WittVector.truncate (p := p) (m + 1)).comp (WittVector.map witt_period_evaluation) ∘
      exists_universal_support_polynomial p (fun _ : ι => m + 1) K = (WittVector.truncate (p := p) (m + 1)) ∘ x := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, RingHom.comp_apply, WittVector.coeff_truncate,
      WittVector.map_coeff, exists_universal_support_polynomial, WittVector.coeff_mk, dite_eq_left i.2]
    exact aeval_X _ _
  have key : WittVector.truncate (p := p) (m + 1) (WittVector.map witt_period_evaluation
      (witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => m + 1) K) F)) =
      WittVector.truncate (m + 1) (witt_vector_mv_polynomial_eval p K x F) := by
    simp only [witt_vector_mv_polynomial_eval, coe_eval₂Hom]
    rw [← RingHom.comp_apply, MvPolynomial.eval₂_comp_left, hf, hg, MvPolynomial.eval₂_comp_left]
  have := congrArg (fun w => w.coeff (⟨j, hj⟩ : Fin (m + 1))) key
  simpa only [WittVector.coeff_truncate] using this

theorem constant_coeff_of_compatible {Ω κ : Type} [CommRing Ω] [Fintype κ] {x : WittCoordinateLift p ι Ω}
    {J : ι → κ → Ω} {x' : WittCoordinateLift p ι (Pol_101 Ω fun _ : κ => m + 1)} (h : polynomial_jet_compatibility p m x J x') (l : ι) {j : ℕ}
    (hj : j < m + 1) : constantCoeff ((x' l).coeff j) = (x l).coeff j := by
  set d := x' l - WittVector.map C (x l)
  have hd : ∀ j < m + 1, constantCoeff (d.coeff j) = 0 := by
    intro j hj
    have h0 := constant_coeff_eq_zero (Nat.succ_pos _) (h ⟨(l, j), hj⟩)
    rw [map_sub, sub_eq_zero] at h0
    rw [h0, polynomial_expression_bound_map_of_monomials]
    erw [aeval_X]
    simp only [map_sum, map_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    erw [constantCoeff_X]
    exact mul_zero _
  have hx : WittVector.map constantCoeff (x' l) =
      x l + WittVector.map (constantCoeff : (Pol_101 Ω fun _ : κ => m + 1) →+* Ω) d := by
    have e : x' l = WittVector.map C (x l) + d := by simp [d]
    rw [e, map_add]
    congr 1
    ext n
    simp [WittVector.map_coeff]
  have ht : WittVector.truncate (m + 1) (WittVector.map constantCoeff (x' l)) =
      WittVector.truncate (m + 1) (x l) := by
    have h0 : WittVector.truncate (m + 1)
        (WittVector.map (constantCoeff : (Pol_101 Ω fun _ : κ => m + 1) →+* Ω) d) = 0 := by
      refine TruncatedWittVector.ext fun i => ?_
      rw [WittVector.coeff_truncate, WittVector.map_coeff, hd i i.2]
      simp
    rw [hx, map_add, h0, add_zero]
  have := congrArg (fun w => w.coeff (⟨j, hj⟩ : Fin (m + 1))) ht
  simpa only [WittVector.coeff_truncate, WittVector.map_coeff] using this

theorem constant_coeff_analytic_eval {Ω κ : Type} [CommRing Ω] [Algebra K Ω] [Fintype κ]
    {x : WittCoordinateLift p ι Ω} {J : ι → κ → Ω} {x' : WittCoordinateLift p ι (Pol_101 Ω fun _ : κ => m + 1)} (h : polynomial_jet_compatibility p m x J x')
    (f : AnalyticCoordinateData K (m + 1) ι) :
    constantCoeff (ev K (fun _ : ι => m + 1) x' f) = ev K (fun _ : ι => m + 1) x f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [ev, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a v ha =>
    simp only [map_mul, ha]
    congr 1
    simp only [ev, aeval_X]
    exact constant_coeff_of_compatible h v.1.1 v.2

end Eval

end w_arith.V.CoprimeSumHypotheses.polynomial_substitution_condition_2

end

end

section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V.EffectiveForm_1
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)

private theorem eval_coordinate_increment {R S σ : Type} [CommRing R] [CommRing S]
    [DecidableEq σ] (f : R →+* S) (x : σ → S) (l : σ) {d : S} (hd : d * d = 0)
    (F : MvPolynomial σ R) :
    eval₂ f (fun v => x v + if v = l then d else 0) F =
      eval₂ f x F + d * eval₂ f x (pderiv l F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [eval₂_add, map_add, ha, hb]; ring
  | mul_X a v ha =>
    simp only [eval₂_mul, eval₂_X, ha, Derivation.leibniz, smul_eq_mul, eval₂_add, pderiv_X]
    by_cases h : v = l
    · subst h
      simp only [ite_true, Pi.single_eq_same, eval₂_one, mul_one]
      linear_combination (eval₂ f x (pderiv v a)) * hd
    · simp only [h, ite_false, Pi.single_apply, eval₂_zero, mul_zero, add_zero]
      ring

private theorem iterate_verschiebung_add {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (c e : WittVector p R) (j : ℕ) :
    WittVector.verschiebung^[j] (c + e) =
      WittVector.verschiebung^[j] c + WittVector.verschiebung^[j] e := by
  induction j with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private theorem coeff_add_iterate_verschiebung {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (z w : WittVector p R) (j : ℕ) :
    (∀ k < j, (z + WittVector.verschiebung^[j] w).coeff k = z.coeff k) ∧
      (z + WittVector.verschiebung^[j] w).coeff j = z.coeff j + w.coeff 0 := by
  classical
  set a : WittVector p R := WittVector.mk p fun k => if k < j then z.coeff k else 0
  set b : WittVector p R := WittVector.mk p fun k => z.coeff (k + j)
  have hdis : ∀ c : WittVector p R, ∀ n,
      a.coeff n = 0 ∨ (WittVector.verschiebung^[j] c).coeff n = 0 := by
    intro c n
    by_cases hn : n < j
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero c hn)
    · left; simp [a, hn]
  have hcoeff : ∀ c : WittVector p R, ∀ n, (a + WittVector.verschiebung^[j] c).coeff n =
      a.coeff n + (WittVector.verschiebung^[j] c).coeff n :=
    fun c n => WittVector.coeff_add_of_disjoint n _ _ (hdis c)
  have hz : z = a + WittVector.verschiebung^[j] b := by
    ext n
    rw [hcoeff]
    by_cases hn : n < j
    · simp [a, hn, WittVector.iterate_verschiebung_coeff_eq_zero b hn]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + j := ⟨n - j, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff]
      simp [a, b, hn]
  have hsum : z + WittVector.verschiebung^[j] w = a + WittVector.verschiebung^[j] (b + w) := by
    rw [iterate_verschiebung_add, ← add_assoc, ← hz]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hsum, hcoeff, WittVector.iterate_verschiebung_coeff_eq_zero _ hk]
    conv_rhs => rw [hz, hcoeff, WittVector.iterate_verschiebung_coeff_eq_zero _ hk]
  · rw [hsum, hcoeff]
    have h0 := WittVector.iterate_verschiebung_coeff (b + w) j 0
    rw [zero_add] at h0
    rw [h0, WittVector.add_coeff_zero]
    simp [a, b]

private theorem witt_eval_coeff_zero {p : ℕ} [Fact p.Prime] {K Ω ι : Type} [Field K] [Field Ω]
    [Algebra K Ω] (x : WittCoordinateLift p ι Ω) (G : MvPolynomial ι (WittVector p K)) :
    (witt_vector_mv_polynomial_eval p K x G).coeff 0 =
      aeval (fun l => (x l).coeff 0) (G.map WittVector.constantCoeff) := by
  have h1 : (witt_vector_mv_polynomial_eval p K x G).coeff 0 = WittVector.constantCoeff (witt_vector_mv_polynomial_eval p K x G) := rfl
  rw [h1, witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_comp_left, aeval_def, eval₂_map]
  congr 1

theorem polynomial_system_condition_holds_1 : polynomial_system_condition_3 := by
  intro p _ m K Ω ι _ _ _ _ ρ x i l j hj
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP (DualNumber Ω) p :=
    charP_of_injective_ringHom (f := TrivSqZeroExt.inlHom Ω Ω) TrivSqZeroExt.inl_injective p
  set h_loc_25129 : Ω →ₐ[K] DualNumber Ω := TrivSqZeroExt.inlAlgHom K Ω Ω with h_loc_22390
  set F := ρ i with hF
  set v0 : RelationTerm (fun _ : ι => m + 1) := ⟨(l, j), hj⟩ with height_cons_one_le_sum
  set P := theta_function_transform (m := m) ρ i j with hP
  set b : RelationTerm (fun _ : ι => m + 1) → Ω := fun v => (x v.1.1).coeff v.1.2 with hb
  set x' : WittCoordinateLift p ι (DualNumber Ω) := fun l' => WittVector.map (h_loc_25129 : Ω →+* DualNumber Ω) (x l')
  set d : WittVector p (DualNumber Ω) :=
    WittVector.verschiebung^[j] (WittVector.teichmuller p DualNumber.eps) with hd
  set y : WittCoordinateLift p ι (DualNumber Ω) := fun l' => x' l' + if l' = l then d else 0 with hy
  set y2 : WittCoordinateLift p ι (DualNumber Ω) := fun l' => WittVector.mk p fun k =>
    h_loc_25129 ((x l').coeff k) + if l' = l ∧ k = j then DualNumber.eps else 0 with hy2
  have hι : ∀ Q : Pol_101 K (fun _ : ι => m + 1), aeval (fun v => h_loc_25129 (b v)) Q = h_loc_25129 (aeval b Q) := by
    intro Q
    rw [← AlgHom.comp_apply, comp_aeval]
  have h1 : ev K (fun _ : ι => m + 1) y2 P =
      h_loc_25129 (ev K (fun _ : ι => m + 1) x P) +
        DualNumber.eps * h_loc_25129 (ev K (fun _ : ι => m + 1) x (pderiv v0 P)) := by
    have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun v : RelationTerm (fun _ : ι => m + 1) => (y2 v.1.1).coeff v.1.2) =
        fun v => h_loc_25129 (b v) + if v = v0 then DualNumber.eps else 0 := by
      funext v
      have hiff : v = v0 ↔ (v.1.1 = l ∧ v.1.2 = j) := by
        constructor
        · rintro rfl
          simp [height_cons_one_le_sum]
        · rintro ⟨e1, e2⟩
          exact Subtype.ext (Prod.ext e1 e2)
      simp only [hy2, WittVector.coeff_mk, hb]
      by_cases h : v.1.1 = l ∧ v.1.2 = j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 h))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
          ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.1 h))]
    have e1 : ev K (fun _ : ι => m + 1) y2 P =
        eval₂ (algebraMap K (DualNumber Ω)) (fun v => h_loc_25129 (b v) + if v = v0 then DualNumber.eps
          else 0) P := by
      rw [← exists_ad_nilpotent_eigenvector_of_row_pairings]; rfl
    rw [e1, eval_coordinate_increment _ _ _ DualNumber.eps_mul_eps, ← aeval_def, ← aeval_def,
      hι, hι]
    rfl
  have h2 : ev K (fun _ : ι => m + 1) y2 P = (witt_vector_mv_polynomial_eval p K y2 F).coeff j :=
    polynomial_substitution_condition_2.eval_witt_polynomial_coeff y2 F hj
  have ht : ∀ l', WittVector.truncate (j + 1) (y2 l') = WittVector.truncate (j + 1) (y l') := by
    intro l'
    refine TruncatedWittVector.ext fun k => ?_
    simp only [WittVector.coeff_truncate, hy2, hy, WittVector.coeff_mk]
    by_cases hl : l' = l
    · subst hl
      have hc := coeff_add_iterate_verschiebung (x' l') (WittVector.teichmuller p DualNumber.eps) j
      simp only [ite_true, true_and]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 k.2) with hk | hk
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.ne_of_lt hk)), add_zero, hc.1 _ hk]
        simp [x', WittVector.map_coeff]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hk), hk, hc.2, WittVector.teichmuller_coeff_zero]
        simp [x', WittVector.map_coeff]
    · simp [hl, x', WittVector.map_coeff]
  have h3 : (witt_vector_mv_polynomial_eval p K y2 F).coeff j = (witt_vector_mv_polynomial_eval p K y F).coeff j := by
    have key : WittVector.truncate (j + 1) (witt_vector_mv_polynomial_eval p K y2 F) =
        WittVector.truncate (j + 1) (witt_vector_mv_polynomial_eval p K y F) := by
      simp only [witt_vector_mv_polynomial_eval, coe_eval₂Hom]
      rw [eval₂_comp_left, eval₂_comp_left]
      congr 1
      funext l'
      exact ht l'
    have := congrArg (fun w => w.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
    simpa only [WittVector.coeff_truncate] using this
  have h_diff_20 : d * d = 0 := by
    rw [hd, WittVector.iterate_verschiebung_mul, ← iterate_map_mul, ← map_mul,
      DualNumber.eps_mul_eps, WittVector.teichmuller_zero, iterate_map_zero, iterate_map_zero]
  have h4 : witt_vector_mv_polynomial_eval p K y F = witt_vector_mv_polynomial_eval p K x' F + d * witt_vector_mv_polynomial_eval p K x' (pderiv l F) := by
    simp only [witt_vector_mv_polynomial_eval, coe_eval₂Hom]
    exact eval_coordinate_increment _ x' l h_diff_20 F
  have h5 : ∀ G, witt_vector_mv_polynomial_eval p K x' G =
      WittVector.map (h_loc_25129 : Ω →+* DualNumber Ω) (witt_vector_mv_polynomial_eval p K x G) := by
    intro G
    simp only [witt_vector_mv_polynomial_eval, coe_eval₂Hom]
    rw [eval₂_comp_left]
    congr 1
  set eventually_zero_of_wronskian_eq_zero := witt_vector_mv_polynomial_eval p K x F
  set singleton_height_bound_iff := witt_vector_mv_polynomial_eval p K x (pderiv l F)
  have abv_100 : (witt_vector_mv_polynomial_eval p K y F).coeff j =
      h_loc_25129 (eventually_zero_of_wronskian_eq_zero.coeff j) + DualNumber.eps * h_loc_25129 (singleton_height_bound_iff.coeff 0 ^ p ^ j) := by
    rw [h4, h5, h5, hd, WittVector.iterate_verschiebung_mul_left,
      (coeff_add_iterate_verschiebung _ _ j).2, WittVector.mul_coeff_zero,
      WittVector.teichmuller_coeff_zero, WittVector.iterate_frobenius_coeff,
      WittVector.map_coeff, WittVector.map_coeff, map_pow]
    rfl
  have h7 := congrArg TrivSqZeroExt.snd (h1.symm.trans (h2.trans (h3.trans abv_100)))
  simp only [h_loc_22390, TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, DualNumber.fst_eps,
    DualNumber.snd_eps] at h7
  simp only [smul_eq_mul, mul_zero, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul,
    zero_add, MulOpposite.op_pow, MulOpposite.unop_pow] at h7
  rw [pderiv_map, ← witt_eval_coeff_zero]
  exact h7

end w_arith.V.CoprimeSumHypotheses

end

end
