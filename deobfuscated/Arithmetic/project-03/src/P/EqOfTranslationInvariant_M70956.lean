import P.SpecializesToEndomorphismPolynomial_M76195
import P.EvalSmulOfHomogeneousTernary_M33113

namespace ArithmeticAnalysis

open MvPolynomial

private theorem eq_of_translation_invariant {σ : Type} [Fintype σ] {H : Set (σ → ℂ)} {a b : MvPowerSeries σ ℂ}
    {F : (σ → ℂ) → ℂ} (ha : has_fourier_expansion_2 H a F) (hb : has_fourier_expansion_2 H b F) (hH : IsOpen H) (eva_108 : H.Nonempty)
    (hs : ∀ ξ ∈ H, ∀ t : ℝ, (fun j => ξ j + t) ∈ H) : a = b := by
  refine sub_eq_zero.1 (has_fourier_expansion_2.integral_frame_root_estimate (fun ξ hξ => ?_) hH eva_108 hs)
  simpa only [map_sub, sub_mul, sub_self] using (ha ξ hξ).sub (hb ξ hξ)

theorem System.fourier_expansion_linear_relation {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} (X : System σ ι S B)
    (eva_108 : X.domain.Nonempty) {o : S} {a : ι → MvPowerSeries σ ℂ}
    (ha : ∀ i, has_fourier_expansion_2 X.domain (a i) fun ξ => X.value o ξ i)
    (lin : ∀ s i, ∃ (c : ℂ) (j : ι), ∀ ξ ∈ X.domain, X.value o ξ i = c * X.value s ξ j)
    {G : MvPolynomial ι ℂ} {k : ℕ} (hG : G.IsHomogeneous k) : (∀ q ∈ X.con_100, eval q G = 0) ↔
      ∀ d : σ →₀ ℕ, d.degree ≤ B ^ 3 * k → MvPowerSeries.coeff d (aeval a G) = 0 := by
  have hs : ∀ η ∈ X.domain, ∀ t : ℝ, (fun j => η j + t) ∈ X.domain := fun η hη t => X.sub_add_mem_lattice_of_weierstrass_eq η hη t (by simp)
  refine ⟨fun h d _ => ?_, fun h => ?_⟩
  · rw [has_fourier_expansion_2.integral_frame_root_estimate (a := aeval a G) (fun η hη => ?_) X.isOpen eva_108 hs, map_zero]
    simpa only [h _ ⟨o, η, hη, 1, one_ne_zero, (one_smul _ _).symm⟩] using has_fourier_expansion_2.aeval ha G η hη
  classical
  choose c j e using lin
  let P : S → MvPolynomial ι ℂ := fun s => aeval (fun i => C (c s i) * MvPolynomial.X (j s i)) G
  have hP (s) : (P s).IsHomogeneous k := by
    simpa only [one_mul] using hG.aeval (fun i => C (c s i) * MvPolynomial.X (j s i)) fun i => (isHomogeneous_X ℂ (j s i)).C_mul (c s i)
  have h₁ (s) : ∀ ξ ∈ X.domain, eval (X.value s ξ) (P s) = eval (X.value o ξ) G := fun ξ hξ => by
    have := aeval_bind₁ (X.value s ξ) (fun i => C (c s i) * MvPolynomial.X (j s i)) G
    simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply, ← e s _ ξ hξ] at this
    exact this
  have h₂ (s) : aeval (X.specializes_to_endomorphism_polynomial s) (P s) = aeval a G := by
    refine eq_of_translation_invariant (has_fourier_expansion_2.aeval (X.endomorphism_polynomial_evaluation s) (P s)) (fun ξ hξ => ?_) X.isOpen eva_108 hs
    simpa only [h₁ s ξ hξ] using has_fourier_expansion_2.aeval ha G ξ hξ
  have h₃ := X.hom_103 (IsHomogeneous.prod Finset.univ P (fun _ => k) fun s _ => hP s) fun s d hd => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), map_mul, h₂, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [h p.1 (le_trans ?_ (hd.trans ?_)), zero_mul]
    · rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, map_add]
      exact Nat.le_add_right _ _
    · rw [Finset.sum_const, smul_eq_mul, pow_succ B 2, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ X.finite_and_card_torsion_phase_le)
  obtain ⟨h_loc_13854, h₀⟩ := eva_108
  have h₄ := X.polynomial_window_estimate ⟨_, o, h_loc_13854, h₀, 1, one_ne_zero, rfl⟩ h₃ o
  rw [map_prod, Finset.prod_eq_zero_iff] at h₄
  obtain ⟨s, -, h₄⟩ := h₄
  rintro _ ⟨t, ξ, hξ, b, -, rfl⟩
  obtain ⟨η, hη, b', -, e₁⟩ := X.conjugate t o ξ hξ
  obtain ⟨ζ, hζ, b'', -, e₂⟩ := X.conjugate s o η hη
  have h₅ := has_fourier_expansion_2.aeval (X.endomorphism_polynomial_evaluation o) (P s) ζ hζ
  simp only [h₄, map_zero, zero_mul] at h₅
  rw [e₁, smul_smul, eval_smul_of_homogeneous_ternary hG, ← h₁ s η hη, e₂, eval_smul_of_homogeneous_ternary (hP s),
    h₅.unique hasSum_zero, mul_zero, mul_zero]

theorem eval_eq_zero_of_coeff_vanish {K σ ι : Type} [Field K] (s : K →+* ℂ) {a : ι → MvPowerSeries σ K} {y : ι → K}
    {k n : ℕ} (h : ∀ H : MvPolynomial ι K, H.IsHomogeneous k →
      (∀ d : σ →₀ ℕ, d.degree ≤ n → MvPowerSeries.coeff d (aeval a H) = 0) → eval y H = 0)
    {G : MvPolynomial ι ℂ} (hG : G.IsHomogeneous k) (hd : ∀ d : σ →₀ ℕ, d.degree ≤ n →
      MvPowerSeries.coeff d (aeval (fun i => MvPowerSeries.map s (a i)) G) = 0) : eval (s ∘ y) G = 0 := by
  let _ := s.toAlgebra
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have key (z : ℂ) (x : K) : φ (z * s x) = φ z * x := by
    rw [mul_comm, mul_comm (φ z)]
    exact φ.map_smul x z
  have := h (∑ m ∈ G.support, monomial m (φ (G.coeff m))) (.sum _ _ _ fun m hm => isHomogeneous_monomial _
    (by_contra fun n => mem_support_iff.1 hm (hG.coeff_eq_zero n))) fun d hn => by
      have := congrArg φ (hd d hn)
      rw [G.as_sum] at this
      simp only [map_sum, aeval_monomial, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        MvPowerSeries.coeff_C_mul, Finsupp.prod, ← map_pow, ← map_prod, MvPowerSeries.coeff_map, key, map_zero] at this ⊢
      exact this
  rw [G.as_sum]
  simpa only [map_sum, eval_monomial, Finsupp.prod, Function.comp, ← map_pow, ← map_prod, key] using this

end ArithmeticAnalysis
