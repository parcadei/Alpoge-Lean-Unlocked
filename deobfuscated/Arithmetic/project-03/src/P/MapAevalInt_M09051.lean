module
public import P.BoundedPolynomialPresentation_M34677
public import P.MapAevalInt_M35336

public section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)

variable {p : ℕ}

private theorem map_aeval_int {A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A]
    (f : A →+* B) {L : Type} (y : L → A) (F : MvPolynomial L ℤ) :
    f (aeval y F) = aeval (fun l => f (y l)) F := by
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

private theorem prime_mul_binomial_correction [hp : Fact p.Prime] {R : Type} [CommRing R] (a b : R) :
    (p : R) * ∑ i ∈ Finset.Ico 1 p, ((-((p.choose i : ℤ) / p) : ℤ) : R) * (a ^ i * b ^ (p - i)) =
      a ^ p + b ^ p - (a + b) ^ p := by
  have h_loc_5629 : ∀ i ∈ Finset.Ico 1 p, (p : R) * (((-((p.choose i : ℤ) / p) : ℤ) : R) *
      (a ^ i * b ^ (p - i))) = -(a ^ i * b ^ (p - i) * p.choose i) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hd : (p : ℤ) ∣ p.choose i := by
      exact_mod_cast hp.out.dvd_choose_self (by omega) hi.2
    have hc : (p : R) * (((p.choose i : ℤ) / p : ℤ) : R) = p.choose i := by
      exact_mod_cast congrArg (Int.cast (R := R)) (Int.mul_ediv_cancel' hd)
    rw [Int.cast_neg]
    linear_combination (-(a ^ i * b ^ (p - i))) * hc
  rw [Finset.mul_sum, Finset.sum_congr rfl h_loc_5629, add_pow, Finset.sum_range_succ,
    Finset.sum_range_eq_add_Ico _ hp.out.pos, Finset.sum_neg_distrib]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.sub_self, Nat.choose_self,
    Nat.cast_one, one_mul, mul_one]
  ring

private theorem prime_ne_zero_mv_polynomial [hp : Fact p.Prime] {σ : Type} : (p : MvPolynomial σ ℤ) ≠ 0 :=
  Nat.cast_ne_zero.2 hp.out.ne_zero

private theorem witt_add_coeff_one [Fact p.Prime] {R : Type} [CommRing R] (a b : WittVector p R) :
    (a + b).coeff 1 = a.coeff 1 + b.coeff 1 + ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : R) * (a.coeff 0 ^ i * b.coeff 0 ^ (p - i)) := by
  have h : WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) + ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : MvPolynomial (Fin 2 × ℕ) ℤ) *
        (X (0, 0) ^ i * X (1, 0) ^ (p - i)) := by
    have hW := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
    change bind₁ (WittVector.wittAdd p) _ = _ at hW
    simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
      rename_X, WittVector.wittAdd_zero, map_natCast] at hW
    apply mul_left_cancel₀ (prime_ne_zero_mv_polynomial (p := p))
    rw [mul_add, prime_mul_binomial_correction]
    linear_combination hW
  rw [WittVector.add_coeff, h]
  simp [WittVector.peval, Function.uncurry]

private theorem witt_mul_coeff_one [Fact p.Prime] {R : Type} [CommRing R] (a b : WittVector p R) :
    (a * b).coeff 1 = a.coeff 0 ^ p * b.coeff 1 + a.coeff 1 * b.coeff 0 ^ p +
      p * (a.coeff 1 * b.coeff 1) := by
  have h : WittVector.wittMul p 1 = X (0, 0) ^ p * X (1, 1) + X (0, 1) * X (1, 0) ^ p +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * (X (0, 1) * X (1, 1)) := by
    have hW := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
    change bind₁ (WittVector.wittMul p) _ = _ at hW
    simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
      rename_X, WittVector.wittMul_zero, map_natCast] at hW
    apply mul_left_cancel₀ (prime_ne_zero_mv_polynomial (p := p))
    linear_combination hW
  rw [WittVector.mul_coeff, h]
  simp [WittVector.peval, Function.uncurry]

section LevelOne
variable {Q : Type} [CommRing Q] {J : Ideal Q}

private theorem mixed_pow_eq_zero_of_ideal_pow_eq_bot (blo_104 : J ^ p = ⊥) {a b : Q} (ha : a ∈ J) (hb : b ∈ J) {i : ℕ}
    (hi : i ≤ p) : a ^ i * b ^ (p - i) = 0 := by
  have h := Ideal.mul_mem_mul (Ideal.pow_mem_pow ha i) (Ideal.pow_mem_pow hb (p - i))
  rwa [← pow_add, Nat.add_sub_cancel' hi, blo_104, Ideal.mem_bot] at h

variable [Fact p.Prime]

variable (J) in
private def weight_sublevel_set (blo_104 : J ^ p = ⊥) : Ideal (WittVector p Q) where
  carrier := {w | w.coeff 0 ∈ J ∧ w.coeff 1 = 0}
  add_mem' := by
    rintro a b ⟨ha₀, ha₁⟩ ⟨hb₀, hb₁⟩
    refine ⟨by rw [WittVector.add_coeff_zero]; exact add_mem ha₀ hb₀, ?_⟩
    rw [witt_add_coeff_one, ha₁, hb₁, zero_add, zero_add]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [mixed_pow_eq_zero_of_ideal_pow_eq_bot blo_104 ha₀ hb₀ (Finset.mem_Ico.1 hi).2.le, mul_zero]
  zero_mem' := by simp
  smul_mem' := by
    rintro c w ⟨h₀, h₁⟩
    refine ⟨by rw [smul_eq_mul, WittVector.mul_coeff_zero]; exact J.mul_mem_left _ h₀, ?_⟩
    have hw : w.coeff 0 ^ p = 0 := by
      simpa using mixed_pow_eq_zero_of_ideal_pow_eq_bot blo_104 h₀ h₀ le_rfl
    rw [smul_eq_mul, witt_mul_coeff_one, h₁, hw]
    ring

private theorem aeval_add_sub_mem_ideal (blo_104 : J ^ p = ⊥) {L : Type} (F : MvPolynomial L ℤ)
    (a e : L → WittVector p Q) (he : ∀ l, e l ∈ weight_sublevel_set J blo_104) :
    aeval (fun l => a l + e l) F - aeval a F ∈ weight_sublevel_set J blo_104 := by
  refine Ideal.Quotient.eq.1 ?_
  rw [map_aeval_int, map_aeval_int]
  congr 2 with l
  exact Ideal.Quotient.eq.2 (by simpa using he l)

end LevelOne

private theorem add_coeff_eq_of_first_two_eq [Fact p.Prime] {Q : Type} [CommRing Q] (u : WittVector p Q)
    {d t : WittVector p Q} (h₀ : d.coeff 0 = t.coeff 0) (h₁ : d.coeff 1 = t.coeff 1) {j : ℕ}
    (hj : j < 2) : (u + d).coeff j = (u + t).coeff j := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rw [WittVector.add_coeff_zero, WittVector.add_coeff_zero, h₀]
  · rw [witt_add_coeff_one, witt_add_coeff_one, h₀, h₁]

theorem polynomial_substitution_condition_19 : witt_coeff_sub_mem_coordinate_ideal := by
  intro ι κ _ _ c p _ S K _ _ i j hj
  let u := exists_universal_support_polynomial p (fun _ : ι ⊕ Option κ => 2) K
  let φ : MvPolynomial (ι ⊕ Option κ) ℤ →+* AnalyticCoordinateData K 2 (ι ⊕ Option κ) :=
    WittVector.constantCoeff.comp (aeval u).toRingHom
  have hφ : ∀ g, φ g = (aeval_witt_coordinates p K g).coeff 0 := fun _ => rfl
  let x : WittCoordinateLift p ι (AnalyticCoordinateData K 2 (ι ⊕ Option κ)) := fun l =>
    u (.inl l) + WittVector.teichmuller p (φ (S.η l))
  have hshift : ∀ j < 2, S.shift K ((aeval_witt_coordinates p K (S.ρ i)).coeff j) =
      (aeval x (S.ρ i)).coeff j := fun j hj =>
    (polynomial_section_principle p K ι (S.ρ i)).2.2 _ x j hj
  set Y := Ideal.span (Set.range fun i : κ => (X (.inr (some i)) : MvPolynomial (ι ⊕ Option κ) ℤ))
  have hY : Y.map φ = Ideal.span (Set.range fun i : κ =>
      (aeval_witt_coordinates p K (X (.inr (some i)) : MvPolynomial (ι ⊕ Option κ) ℤ)).coeff 0) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have is_unit_of_matrix_base_change : (Y ^ p ⊔ Ideal.span {X (.inr none) * rename .inl S.Δ - 1}).map φ =
      S.analytic_coordinate_ideal K := by
    rw [Ideal.map_sup, Ideal.map_pow, hY, Ideal.map_span, Set.image_singleton]
    rfl
  have h₀ : (aeval x (S.ρ i)).coeff 0 - ((aeval_witt_coordinates p K (rename .inl (S.ρ i))).coeff 0 -
      φ (X (.inr (some i)))) ∈ S.analytic_coordinate_ideal K := by
    rw [← is_unit_of_matrix_base_change]
    convert Ideal.mem_map_of_mem φ (S.translated_relation_sub_mem i) using 1
    rw [map_sub, map_sub, map_aeval_int φ, ← hφ, ← WittVector.constantCoeff_apply,
      map_aeval_int]
    refine congrArg₂ (· - ·) (congrArg (fun y => aeval y (S.ρ i)) (funext fun l => ?_)) rfl
    rw [map_add, map_add, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, hφ (X _), aeval_witt_coordinates, aeval_X]
  have hη : ∀ l, φ (S.η l) ∈ Y.map φ := fun l => by
    refine Ideal.mem_map_of_mem φ ?_
    rw [show Y = Ideal.span (X '' Set.range fun i : κ => (.inr (some i) : ι ⊕ Option κ)) by
      rw [← Set.range_comp]; rfl]
    refine mem_ideal_span_X_image.2 fun m hm => ?_
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (Nat.one_le_iff_ne_zero.1 (S.support l m hm).1)
    exact ⟨_, ⟨k, rfl⟩, hk⟩
  let π := Ideal.Quotient.mk (S.analytic_coordinate_ideal K)
  have blo_104 : ((Y.map φ).map π) ^ p = ⊥ := by
    rw [← Ideal.map_pow, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker, ← is_unit_of_matrix_base_change]
    exact Ideal.map_mono le_sup_left
  let a : ι → WittVector p _ := fun l => WittVector.map π (u (.inl l))
  let e : ι → WittVector p _ := fun l => WittVector.teichmuller p (π (φ (S.η l)))
  have he : ∀ l, e l ∈ weight_sublevel_set _ blo_104 := fun l =>
    ⟨by rw [WittVector.teichmuller_coeff_zero]; exact Ideal.mem_map_of_mem π (hη l),
      WittVector.teichmuller_coeff_pos p _ 1 one_pos⟩
  have hA : WittVector.map π (aeval x (S.ρ i)) = aeval (fun l => a l + e l) (S.ρ i) := by
    rw [map_aeval_int]
    simp only [x, map_add, WittVector.map_teichmuller, a, e]
  have hU : WittVector.map π (aeval_witt_coordinates p K (rename .inl (S.ρ i))) = aeval a (S.ρ i) := by
    rw [aeval_witt_coordinates, aeval_rename, map_aeval_int]
    rfl
  have hd := aeval_add_sub_mem_ideal blo_104 (S.ρ i) a e he
  refine Ideal.Quotient.eq.1 ?_
  rw [hshift j hj, ← WittVector.map_coeff, ← WittVector.map_coeff, map_add, hA, hU,
    WittVector.map_teichmuller,
    ← add_sub_cancel (aeval a (S.ρ i)) (aeval (fun l => a l + e l) (S.ρ i))]
  refine add_coeff_eq_of_first_two_eq _ ?_ (hd.2.trans (WittVector.teichmuller_coeff_pos p _ 1 one_pos).symm) hj
  rw [← hA, ← hU, ← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
    WittVector.constantCoeff_apply, WittVector.map_coeff, WittVector.map_coeff,
    WittVector.teichmuller_coeff_zero, ← map_sub]
  rw [hφ] at h₀
  exact Ideal.Quotient.eq.2 (by convert h₀ using 1; ring)

end w_arith.scalar_extension_condition_1.EffectiveForm_1
