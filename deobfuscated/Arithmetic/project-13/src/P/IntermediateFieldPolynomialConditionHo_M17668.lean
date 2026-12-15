import P.CommonFormallyEtaleHypersurfaceChart_M47699

section

noncomputable section
namespace w_arith.V.ParametricPolynomialPresentation
open MvPolynomial
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)

def witt_constraint_polynomials {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def combined_variable_assignment {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) :
    (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def nested_polynomial_relation {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → eval_polynomial_mv_polynomial c x ϑ a = 0 → ∀ k, eval_nested_mv_polynomial c x (a.coeff k) = 0

def intermediate_field_polynomial_condition_57 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    (γ ι : Type) (c : γ → K)
  (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x →
      ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S),
    graded_configuration_bound (witt_constraint_polynomials c) c' → ∀ f, eval_nested_mv_polynomial c x f = 0 → eval_nested_mv_polynomial c' x' f = 0

def field_elimination_condition : Prop := ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S]
    (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))
  (c : γ → K) (x : ι → K)
  (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S), W.Monic → nested_polynomial_relation c x ϑ W →
  eval_polynomial_mv_polynomial c x ϑ W = 0 → (∀ f, eval_nested_mv_polynomial c x dl * v f = eval_polynomial_mv_polynomial c x ϑ (el f)) →
  (∀ f, eval_nested_mv_polynomial c x f = 0 → eval_nested_mv_polynomial c' x' f = 0) → IsUnit (eval_nested_mv_polynomial c' x' dl) → eval_polynomial_mv_polynomial c' x' Θ W = 0 →
  (∀ f, eval_nested_mv_polynomial c' x' dl * v' f = eval_polynomial_mv_polynomial c' x' Θ (el f)) →
    graded_configuration_bound (witt_constraint_polynomials (combined_variable_assignment c x ϑ v)) (combined_variable_assignment c' x' Θ v')

end w_arith.V.ParametricPolynomialPresentation

end

end

section

noncomputable section
namespace w_arith.V.ParametricPolynomialPresentation
open MvPolynomial

theorem integer_polynomial_hom_ext {σ A : Type} [CommRing A] {f g : MvPolynomial σ ℤ →+* A}
    (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) r) h

def split_variables_alg_hom (γ ι : Type) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial ι
    (MvPolynomial γ ℤ) :=
  aeval (Sum.elim (fun g => C (X g)) X)

theorem eval_eq_iterated_eval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_nested_mv_polynomial c x f = (split_variables_alg_hom γ ι f).eval₂
        (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x := by
  have h : eval_nested_mv_polynomial c x = (eval₂Hom (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x).comp
      (split_variables_alg_hom γ ι).toRingHom := by
    apply integer_polynomial_hom_ext
    intro i
    cases i <;> simp [eval_nested_mv_polynomial, split_variables_alg_hom]
  exact RingHom.congr_fun h f

theorem intermediate_field_polynomial_condition_holds_10 : intermediate_field_polynomial_condition_57 := by
  unfold intermediate_field_polynomial_condition_57
  intro K _ _ κ γ ι c x hc hx S _ c' x' h_exists_135 f hf
  set F := split_variables_alg_hom γ ι f with hF
  let φ : MvPolynomial γ ℤ →ₐ[ℤ] κ := aeval fun g => ⟨c g, hc g⟩
  have hcomp : (algebraMap κ K).comp φ.toRingHom =
      (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K).toRingHom := by
    apply integer_polynomial_hom_ext
    intro g
    simp [φ]
  have h0 : aeval x (map φ.toRingHom F) = 0 := by
    rw [aeval_def, eval₂_map, hcomp, hF, ← eval_eq_iterated_eval]
    exact hf
  have is_unit_of_matrix_base_change : map φ.toRingHom F = 0 := algebraicIndependent_iff.mp hx _ h0
  have hcoeff : ∀ m, aeval c (F.coeff m) = 0 := by
    intro m
    have h1 : φ.toRingHom (F.coeff m) = 0 := by
      have := congrArg (fun p => p.coeff m) is_unit_of_matrix_base_change
      simpa [coeff_map] using this
    have h2 := RingHom.congr_fun hcomp (F.coeff m)
    rw [RingHom.comp_apply, h1, map_zero] at h2
    exact h2.symm
  rw [eval_eq_iterated_eval, eval₂_eq_eval_map, ← hF]
  have house_zero_2 : map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom F = 0 := by
    ext m
    rw [coeff_map]
    simpa using h_exists_135 _ (RingHom.mem_ker.mpr (hcoeff m))
  rw [house_zero_2, map_zero]

end w_arith.V.ParametricPolynomialPresentation

end

end

section

noncomputable section
namespace w_arith.V.ParametricPolynomialPresentation
open MvPolynomial

variable {γ ι Φ : Type} (dl : MvPolynomial (γ ⊕ ι) ℤ) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))

def admissible_auxiliary_polynomial (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : Prop :=
  ∃ (N : ℕ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
      ∀ (S : Type) [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S), (∀ f, eval_nested_mv_polynomial c x dl * v f = eval_polynomial_mv_polynomial c x Θ (el f)) →
      eval_nested_mv_polynomial c x dl ^ N * aeval (combined_variable_assignment c x Θ v) g = eval_polynomial_mv_polynomial c x Θ a

theorem admissible_auxiliary_constant (n : ℤ) : admissible_auxiliary_polynomial dl el (C n) :=
  ⟨0, Polynomial.C (C n), fun S _ c x Θ v _ => by rw [eval_polynomial_mv_polynomial, Polynomial.eval₂_C]; simp [eval_nested_mv_polynomial]⟩

theorem admissible_auxiliary_variable (n : (γ ⊕ ι) ⊕ Option Φ) : admissible_auxiliary_polynomial dl el (X n) := by
  rcases n with m | _ | f
  · exact ⟨0, Polynomial.C (X m), fun S _ c x Θ v _ => by simp [combined_variable_assignment, eval_polynomial_mv_polynomial, eval_nested_mv_polynomial]⟩
  · exact ⟨0, Polynomial.X, fun S _ c x Θ v _ => by simp [combined_variable_assignment, eval_polynomial_mv_polynomial]⟩
  · exact ⟨1, el f, fun S _ c x Θ v wed_100 => by simpa [combined_variable_assignment] using wed_100 f⟩

theorem admissible_auxiliary_add {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : admissible_auxiliary_polynomial dl el g)
    (hh : admissible_auxiliary_polynomial dl el h) :
    admissible_auxiliary_polynomial dl el (g + h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, Polynomial.C (dl ^ M) * a + Polynomial.C (dl ^ N) * b, fun S _ c x Θ v wed_100 => ?_⟩
  have h1 := ha S c x Θ v wed_100
  have h2 := hb S c x Θ v wed_100
  simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, map_pow,
    map_add] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem admissible_auxiliary_mul {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : admissible_auxiliary_polynomial dl el g)
    (hh : admissible_auxiliary_polynomial dl el h) :
    admissible_auxiliary_polynomial dl el (g * h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, a * b, fun S _ c x Θ v wed_100 => ?_⟩
  have h1 := ha S c x Θ v wed_100
  have h2 := hb S c x Θ v wed_100
  simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_mul, map_mul] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem admissible_auxiliary_polynomial_all (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : admissible_auxiliary_polynomial dl el g :=
  MvPolynomial.induction_on g (admissible_auxiliary_constant dl el) (fun _ _ => admissible_auxiliary_add dl el)
    (fun _ n hp => admissible_auxiliary_mul dl el hp (admissible_auxiliary_variable dl el n))

theorem eval_eq_eval_mod_by_monic {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hW : eval_polynomial_mv_polynomial c x Θ W = 0) :
    eval_polynomial_mv_polynomial c x Θ (a %ₘ W) = eval_polynomial_mv_polynomial c x Θ a := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div a W]
  simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hW ⊢
  rw [hW, zero_mul, add_zero]

theorem eval_nested_eq_zero_of_coeff {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (r : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hr : ∀ k, eval_nested_mv_polynomial c x (r.coeff k) = 0) :
        eval_polynomial_mv_polynomial c x Θ r = 0 := by
  have is_unit_of_matrix_base_change : r.map (eval_nested_mv_polynomial c x) = 0 := Polynomial.ext fun k => by simp [Polynomial.coeff_map, hr k]
  rw [eval_polynomial_mv_polynomial, ← Polynomial.eval_map, is_unit_of_matrix_base_change, Polynomial.eval_zero]

theorem multivariate_polynomial_comparison_1 : field_elimination_condition := by
  unfold field_elimination_condition graded_configuration_bound
  intro K S γ ι Φ _ _ dl W el c x ϑ v c' x' Θ v' hW stable_subspace_of_commuting_span theta_pos_1 wed_100 hrel hunit hΘ hv' g hg
  rw [witt_constraint_polynomials, RingHom.mem_ker] at hg
  obtain ⟨N, a, ha⟩ := admissible_auxiliary_polynomial_all dl el g
  have hK := ha K c x ϑ v wed_100
  have hS := ha S c' x' Θ v' hv'
  rw [hg, mul_zero] at hK
  have hr : eval_polynomial_mv_polynomial c x ϑ (a %ₘ W) = 0 := (eval_eq_eval_mod_by_monic c x ϑ a W theta_pos_1).trans hK.symm
  have h_loc_16179 := stable_subspace_of_commuting_span (a %ₘ W) (Polynomial.degree_modByMonic_lt a hW) hr
  have hr' : eval_polynomial_mv_polynomial c' x' Θ (a %ₘ W) = 0 := eval_nested_eq_zero_of_coeff c' x' Θ _ fun k => hrel _ (h_loc_16179 k)
  rw [eval_eq_eval_mod_by_monic c' x' Θ a W hΘ, ← hS] at hr'
  exact ((hunit.pow N).mul_right_eq_zero).mp hr'

end w_arith.V.ParametricPolynomialPresentation

end

end
