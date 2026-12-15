module
public import P.ScaledBallMeanLeIntegral_M36968
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1

namespace IntegralSpecialization

section Bounded
variable {σ : Type}

theorem bounded_of_lift {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

theorem bounded_zero_1 (g : ℕ) : Bounded_1 g (0 : MvPolynomial σ ℤ) := (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.1

theorem degree_coeff_bound_variable (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) := (bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0).2.2.1 i

theorem bounded_int_const {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded_1 g (C m : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.1 m hm

theorem mv_polynomial_mul_bounded_add {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) :
    Bounded_1 (g + g') (P * Q) := (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_pow_1 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (k : ℕ) : Bounded_1 (k * g) (P ^ k) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem bounded_det_2 {τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ} (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded_1 g (M i j)) : Bounded_1 (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem bounded_of_option_height_bound_1 {g : ℕ} (R : MvPolynomial (Option σ) ℤ)
    (h : height_polynomial_bound g (optionEquivLeft ℤ σ R)) : Bounded_1 (2 * g + 1) R :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 R h

theorem aeval_option_elim {K : Type} [CommRing K] (y : σ → K) (x : K) (R : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim x y) R = (optionEquivLeft ℤ σ R).eval₂ (aeval (R := ℤ) y).toRingHom x := by
  induction R using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem monic_root_height_bound {K : Type} [CommRing K] {g : ℕ} (y : σ → K)
    (q : Polynomial (MvPolynomial σ ℤ)) (hq : q.Monic) (hb : height_polynomial_bound g q) {x : K}
    (hx : q.eval₂ (aeval (R := ℤ) y).toRingHom x = 0) : Alg_102 (2 * g + 1) y x :=
  ⟨(optionEquivLeft ℤ σ).symm q, by simpa using hq.ne_zero,
    bounded_of_option_height_bound_1 _ (by simpa using hb), by rw [aeval_option_elim, AlgEquiv.apply_symm_apply]; exact hx⟩

theorem alg_of_size_mono {K : Type} [CommRing K] {y : σ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : Alg_102 a y x) : Alg_102 b y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, bounded_of_lift h hb, he⟩

end Bounded

theorem sylvester_entry_is_coefficient {R : Type} [Semiring R] (f h : Polynomial R) (m n : ℕ) (i j : Fin (m + n)) :
    Polynomial.sylvester f h m n i j = 0 ∨ (∃ k, Polynomial.sylvester f h m n i j = f.coeff k) ∨
      ∃ k, Polynomial.sylvester f h m n i j = h.coeff k := by
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inl rfl
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inl rfl

end IntegralSpecialization

open IntegralSpecialization

variable {E : FinitelyIndexedField} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace ProjectiveImageCriterion
variable (M : ProjectiveImageCriterion g w)

theorem order_scale_bounded : Bounded_1 (8 * g ^ 2) M.scaled_ball_mean_le_integral := by
  classical
  have hn : M.minimal.natDegree ≤ g := M.size.2.2.2.2.2.1.1
  have hc : ∀ k, Bounded_1 g (M.minimal.coeff k) := M.size.2.2.2.2.2.1.2
  have hentry : ∀ i j, Bounded_1 (2 * g) (Polynomial.sylvester M.minimal (Polynomial.derivative M.minimal)
      M.minimal.natDegree (M.minimal.natDegree - 1) i j) := by
    intro i j
    rcases sylvester_entry_is_coefficient M.minimal (Polynomial.derivative M.minimal) _ _ i j with h | ⟨k, h⟩ | ⟨k, h⟩ <;> rw [h]
    · exact bounded_zero_1 _
    · exact bounded_of_lift (by omega) (hc k)
    · rw [Polynomial.coeff_derivative]
      by_cases hk : k + 1 ≤ M.minimal.natDegree
      · have hcast : ((k : MvPolynomial (Fin M.dim) ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by
          rw [map_natCast, Nat.cast_succ]
        rw [hcast, two_mul]
        refine mv_polynomial_mul_bounded_add (hc _) (bounded_int_const _ ?_)
        rw [Int.natAbs_natCast]
        exact (hk.trans hn).trans Nat.lt_two_pow_self.le
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        exact bounded_zero_1 _
  have dif_105 := bounded_det_2 _ hentry
  rw [Fintype.card_fin] at dif_105
  refine bounded_of_lift ?_ dif_105
  calc (M.minimal.natDegree + (M.minimal.natDegree - 1)) * (2 * g + (M.minimal.natDegree + (M.minimal.natDegree - 1)))
      ≤ (2 * g) * (2 * g + 2 * g) := Nat.mul_le_mul (by omega) (by omega)
    _ = 8 * g ^ 2 := by ring

theorem algebraic_size_of_model_element : Alg_102 (2 * g + 1) M.multiindex_weight M.distinguished_field_element :=
  monic_root_height_bound _ M.minimal M.mapped_monic M.size.2.2.2.2.2.1
    ((M.polynomial_evaluation_identity_1 M.minimal M.prim).mp ((M.polynomial_tower_condition_2 _).mpr dvd_rfl))

theorem algebraic_size_lead_mul_coordinate (l : ι) : Alg_102 (2 * g + 1) M.multiindex_weight ((M.lead : E.K) * w l) := by
  refine monic_root_height_bound _ (M.eqn l) (M.equation_monic l) (M.size.2.2.2.2.1 l).1 ?_
  have := (M.polynomial_evaluation_identity_1 (M.eqn l) _).mp (M.integral_polynomial_eq l)
  simpa [nsmul_eq_mul] using this

variable (G : ℕ → ℕ)

theorem algebraic_size_of_generator_pow (hR : Pol_100.is_adapted_family G) {i : ℕ} (hi : i ≤ 2 * g + 1) :
    Alg_102 (G (2 * g + 1)) M.multiindex_weight (M.distinguished_field_element ^ i) := by
  have hq : Quo_100 (2 * g + 1) (fun _ : Unit => M.distinguished_field_element) (M.distinguished_field_element ^ i) := by
    refine ⟨X () ^ i, 1, bounded_of_lift (by simpa using hi) (bounded_pow_1 (degree_coeff_bound_variable ()) i), ?_, by simp,
      by simp only [map_one, one_mul, map_pow, aeval_X]⟩
    rw [← C_1]
    exact bounded_int_const 1 Nat.one_le_two_pow
  exact (hR M.canonical_indexed_field (2 * g + 1) Unit).1 (fun _ => M.distinguished_field_element) _ (fun _ => M.algebraic_size_of_model_element) hq

theorem weight_size_bound (hA : Pol_100.integral_subfield_condition_1 G) (hG : Num_100 G) (l : ι) :
    Alg_102 (G (G (G (2 * g + 1)))) M.multiindex_weight (w l) := by
  have h1 := M.algebraic_size_lead_mul_coordinate l
  have hlead : Alg_102 (G (2 * g + 1)) M.multiindex_weight ((M.lead : ℤ) : E.K) :=
    (hA M.canonical_indexed_field (2 * g + 1) _ _ h1 h1).2.2.2.2.2 M.lead (by
      rw [Int.natAbs_natCast]; exact (M.size.2.1.trans (by omega)).trans Nat.lt_two_pow_self.le)
  have hinv := (hA M.canonical_indexed_field (G (2 * g + 1)) _ _ hlead hlead).2.2.2.1
  have h_loc_21736 := alg_of_size_mono ((hG.weight_lt_of_boundary_bound _).le.trans (hG.weight_lt_of_boundary_bound _).le) h1
  have height_bound_prod := (hA M.canonical_indexed_field (G (G (2 * g + 1))) _ _ hinv h_loc_21736).2.1
  have eva_108 : ((M.lead : ℤ) : E.K) ≠ 0 := by exact_mod_cast M.one_pos_1.ne'
  have heq : ((M.lead : ℤ) : E.K)⁻¹ * ((M.lead : E.K) * w l) = w l := by
    rw [Int.cast_natCast] at eva_108 ⊢; rw [← mul_assoc, inv_mul_cancel₀ eva_108, one_mul]
  have h2 : Alg_102 (G (G (G (2 * g + 1)))) M.multiindex_weight (((M.lead : ℤ) : E.K)⁻¹ * ((M.lead : E.K) * w l)) :=
    height_bound_prod
  rwa [heq] at h2

end ProjectiveImageCriterion
end w_arith.number_field_absolute_value_condition_33
