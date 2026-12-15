import P.TrdegOfIndependentCoordinatePolynomial_M72208
import P.EvalSmulOfHomogeneousTernary_M50732
import P.ExistsNonzeroMaximalMinor_M68165
import P.EvalSmulOfHomogeneousTernary_M82021
import P.ExistsBihomogeneousCoordinates_M23913

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K MvPolynomial

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : SeparatingFormFamily g k C Γ}
  {F F' F'' G G' : V (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

private theorem Pro_100.homogeneous_tangent_relation [Fintype ι] (h : Pro_100 f Λ) (hp : plane_point_data.complex_coordinate_condition_1 f) :
    ∃ e : Option (Fin g) → ι, ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n →
      (∀ z, eval (f z ∘ e) Q = 0) → Q = 0 := by
  refine plane_point_data.homogeneous_tangent_relation (fun z => Matrix.of fun b j => j.elim (f z b) fun i => fderiv ℂ f z (Pi.single i 1) b) hp
    (fun n Q hQ Q₀ z j => ?_) fun z => exists_nonzero_maximal_minor fun v wed_100 => ?_
  · obtain _ | i := j
    · have e := aeval_along_affine_line (x := fun s : ℝ => (1 + s : ℂ) • f z) (x' := f z) (t := 0)
        (fun b => by simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_add 1).mul_const (f z b)) Q
      simp only [eval_smul_of_homogeneous_ternary hQ, Q₀, mul_zero] at e
      simpa using e.unique (hasDerivAt_const _ _)
    · have d := has_deriv_at_translated_line_1 h.differentiable z 0 (Pi.single i 1)
      rw [← Complex.ofReal_zero] at d
      have e := aeval_along_affine_line (fun b => (hasDerivAt_pi.1 d b).comp_ofReal) Q
      simp only [Q₀] at e
      simpa using e.unique (hasDerivAt_const _ _)
  · have hb : v none • f z + fderiv ℂ f z (fun i => v (some i)) = 0 := by
      rw [← wed_100, ← Finset.univ_sum_single fun i => v (some i), map_sum]
      funext b
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Matrix.of_apply, Option.elim, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_comm (f z b)]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [← mul_one (v (some i)), ← smul_eq_mul, Pi.single_smul, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        mul_one, mul_comm]
    have h1 := h.projective_derivative_injective z _ (-v none) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hb)
    rw [h1, map_zero, add_zero] at hb
    funext j
    obtain _ | i := j
    · exact (smul_eq_zero.1 hb).resolve_right (h.ne_zero z)
    · exact congrFun h1 i

private theorem SeparatingFormFamily.IntegralProjectiveFamily.homogeneous_vanishing_iff [Fintype ι] (h : X.IntegralProjectiveFamily ψ f Λ) {κ : Type}
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) {Q : MvPolynomial κ ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    (∀ z, eval (L (f z)) Q = 0) ↔ ∀ x, eval (L fun i => ψ i x) Q = 0 := by
  obtain ⟨P, hP⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
  have e : ∀ a, eval (L (f (P a))) Q = 0 ↔ eval (L fun i => ψ i (16 • a)) Q = 0 := fun a => by
    obtain ⟨c, c₀, hc⟩ := h.value a
    rw [hP, hc, map_smul, eval_smul_of_homogeneous_ternary hQ, mul_eq_zero_iff_left (pow_ne_zero n c₀)]
  refine ⟨fun H x => ?_, fun H z => ?_⟩
  · have := (e ((16 : ℝ)⁻¹ • x)).1 (H _)
    rwa [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_inv_smul₀ (by norm_num)] at this
  · obtain ⟨a, rfl⟩ := P.surjective z
    exact (e a).2 (H _)

private theorem SeparatingFormFamily.TranslationInvariantForms.weighted_frame_of_homogeneous_eval [Fintype ι] (s : X.TranslationInvariantForms ψ) {κ : Type} (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    {Q : MvPolynomial κ ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    Wei_100 (16 * k) X.Ω n fun x => eval (L fun i => ψ i x) Q := by
  classical
  refine Wei_100.eval (w := 1) (fun v => ?_) hQ
  have e : (fun x => L (fun i => ψ i x) v) = ∑ i, (fun _ => L (fun j => if i = j then 1 else 0) v) * ψ i := by
    funext x
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [mul_comm]
  rw [e]
  exact Finset.sum_induction _ _ (fun _ _ => Wei_100.add) Wei_100.exists_bounded_local_ideal_expansion fun i _ =>
    (Wei_100.const _).mul (s.isTheta i).weighted_frame_of_homogeneous_eval

theorem SeparatingFormFamily.IntegralProjectiveFamily.exists_auxiliary_of_orbit_approximation [Fintype ι] (h : X.IntegralProjectiveFamily ψ f Λ) (s : X.TranslationInvariantForms ψ) {y : ι → ℂ} (y₀ : y ≠ 0)
    (off : ∀ z (c : ℂ), y ≠ c • f z) : ∃ Q : MvPolynomial ι ℂ, Q.IsHomogeneous (polynomial_level_bound g (16 * k)) ∧
      (∀ x, eval (fun i => ψ i x) Q = 0) ∧ eval y Q ≠ 0 := by
  have N₀ : 16 * k ≠ 0 := mul_ne_zero (by norm_num) X.ne_zero
  have hN : Even (16 * k) := Even.mul_right (by norm_num) k
  have T : DualLieFrames.T.ProjectiveLatticeEmbedding (RingHom.id ℂ) Λ f := ⟨h.embeds.differentiable, h.embeds.ne_zero, h.embeds.fibre,
    h.embeds.projective_derivative_injective, h.embeds.compact, fun z _ _ _ => ⟨1, f z, (one_smul _ _).symm⟩⟩
  obtain ⟨P, d, hP, zero, ne⟩ : ∃ (P : MvPolynomial ι ℂ) (d : ℕ), P.IsHomogeneous d ∧ (∀ z, eval (f z) P = 0) ∧
      eval y P ≠ 0 := by
    by_contra! H
    obtain ⟨z, c, hz⟩ := T.ofl_100 y₀ H
    exact off z c hz
  obtain ⟨e, free⟩ := h.embeds.homogeneous_tangent_relation fun τ _ H hH => by
    have := Fintype.ofFinite τ
    choose n hn using fun t => (hH t).1
    have h_le_7456 : (∏ t, H t).IsHomogeneous (∑ t, n t) := IsHomogeneous.prod _ _ _ fun t _ => hn t
    obtain ⟨x, hx⟩ := Function.ne_iff.1 (Wei_100.product_ne_zero X.exi_130 Finset.univ
      (fun t _ => s.weighted_frame_of_homogeneous_eval LinearMap.id (hn t)) fun t _ => Function.ne_iff.2
        (not_forall.1 fun H₀ => not_forall.2 (hH t).2 ((h.homogeneous_vanishing_iff LinearMap.id (hn t)).2 H₀)))
    obtain ⟨z, hz⟩ := not_forall.1 fun H₀ => hx (by simpa using (h.homogeneous_vanishing_iff LinearMap.id h_le_7456).1 H₀ x)
    rw [map_prod] at hz
    exact ⟨z, fun t => Finset.prod_ne_zero_iff.1 hz t (Finset.mem_univ t)⟩
  obtain ⟨Q, hQ, Q₀, Q₁⟩ := homogeneous_vanishing_criterion_2 (p := f) (r := polynomial_level_bound g (16 * k)) 0 (fun Q Q' H => by
    by_contra! H'
    obtain ⟨z, _, c, _, _, hz⟩ := T.minimal_relation_of_independent_eval H'.1 H'.2
    exact hz (H z c)) free (fun L => by
    obtain ⟨R, hR, hi⟩ := plane_point_data.exists_independent_homogeneous_family (κ := Option (Fin g)) (((g + 1) * (16 * k) ^ 2) ^ g)
    rw [Fintype.card_option, Fintype.card_fin] at hR
    obtain ⟨Q, Q₀, hQ, Q₁⟩ := plane_point_data.exists_vanishing_of_eval_dependent (fun x => L fun i => ψ i x) hR hi fun hi => by
      have e := Wei_100.elliptic_relation_descent X.exi_130 hN N₀ (by positivity) (fun u => s.weighted_frame_of_homogeneous_eval L (hR u)) hi
      rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm,
        mul_pow _ (_ ^ g), ← pow_succ'] at e
      exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero)
    exact ⟨Q, Q₀, hQ, (h.homogeneous_vanishing_iff L hQ).2 Q₁⟩) hP zero ne
  exact ⟨Q, hQ, (h.homogeneous_vanishing_iff LinearMap.id hQ).1 Q₀, Q₁⟩

end NumberFieldEmbeddings_1
