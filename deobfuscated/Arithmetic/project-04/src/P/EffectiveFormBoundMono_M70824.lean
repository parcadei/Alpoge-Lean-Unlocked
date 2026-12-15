import P.ResidueBasisLifts_M39371
import P.Place_M37035
import P.BombieriLangHeightConjectureHolds_M88644

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone.PolynomialInterpolation_1
open MvPolynomial w_arith.V.EffectiveForm_1

variable {n : ℕ}

private abbrev reconstruction_field (X : Mie_100 n) : FinitelyIndexedField := ⟨X.K, Fin n, X.τ, X.basis.1⟩

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P := (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

private theorem bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  have := (bombieri_lang_height_conjecture_holds_1 σ σ g g 1 1).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using this

private theorem degree_coeff_bound_variable {σ : Type} (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 (X i) (X i)).2.2.1 i

private theorem bounded_zero_1 {σ : Type} (g : ℕ) : Bounded_1 g (0 : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.1

private theorem mv_polynomial_mul_bounded_add {σ : Type} {g g' : ℕ} {P R : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (hR : Bounded_1 g' R) : Bounded_1 (g + g') (P * R) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P R).2.2.2.2.2.2.1 hP hR

private theorem bounded_pow_1 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (k : ℕ) :
    Bounded_1 (k * g) (P ^ k) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem bounded_var_pow {σ : Type} (i : σ) (k : ℕ) : Bounded_1 k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using bounded_pow_1 (degree_coeff_bound_variable i) k

private theorem degree_height_aeval_le {σ τ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, Bounded_1 g' (f i)) : Bounded_1 (g + g * g') (aeval f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem alg_111 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono h hB, hz⟩

private theorem alg_of_size_normalized_eval {G : ℕ → ℕ} (h_loc_7044 : Pol_100.EquivariantRadialContraction G) {X : Mie_100 n} {ι : Type} {g : ℕ}
    (w : ι → X.K) (hw : ∀ l, Alg_102 g X.τ (w l)) {P : MvPolynomial ι ℤ} (hP : Bounded_1 g P) :
    Alg_102 (G g) X.τ (aeval w P) :=
  (h_loc_7044.2.1 (reconstruction_field X) g ι).1 w (aeval w P) hw ⟨P, 1, hP, bounded_of_variable_or_constant g, by simp, by rw [map_one]; exact one_mul (aeval w P : X.K)⟩

private theorem alg_of_size_inv_1 {G : ℕ → ℕ} (h_loc_7044 : Pol_100.EquivariantRadialContraction G) {X : Mie_100 n} {g : ℕ} {a : X.K}
    (ha : Alg_102 g X.τ a) : Alg_102 (G g) X.τ a⁻¹ :=
  (h_loc_7044.1 (reconstruction_field X) g a a ha ha).2.2.2.1

private theorem weighted_pow_eq_aeval (Q : System) {K : Type} [Field K] (x : Fin Q.N → K) (p : Fin Q.N) :
    Q.pow x p = aeval x (if 0 < Q.wt p then (X p ^ (Q.W / (Q.wt p).toNat) : MvPolynomial (Fin Q.N) ℤ) else 0) := by
  unfold System.pow; split_ifs <;> simp

theorem algebraic_size_pow {G : ℕ → ℕ} (h_loc_7044 : Pol_100.EquivariantRadialContraction G) {Q : System} {X : Mie_100 n}
    {x : Fin Q.N → X.K} {s : ℕ} (hW : Q.W ≤ s) (hx : ∀ p, Alg_102 s X.τ (x p)) (p : Fin Q.N) :
    Alg_102 (G s) X.τ (Q.pow x p) := by
  rw [weighted_pow_eq_aeval]
  refine alg_of_size_normalized_eval h_loc_7044 x hx ?_
  split_ifs
  · exact effective_form_bound_mono ((Nat.div_le_self _ _).trans hW) (bounded_var_pow p _)
  · exact bounded_zero_1 s

theorem alg_size_pow_bound {G : ℕ → ℕ} (h_loc_7044 : Pol_100.EquivariantRadialContraction G) {Q : System} {X : Mie_100 n}
    {x : Fin Q.N → X.K} {a : X.K} {s : ℕ} (hW : Q.W ≤ s) (hx : ∀ p, Alg_102 s X.τ (x p))
    (ha : Alg_102 s X.τ a) (p : Fin Q.N) (e : ℕ) :
    Alg_102 (G (s + Q.W + e)) X.τ (Q.pow x p * a ^ e) := by
  let w : Option (Fin Q.N) → X.K := fun o => o.elim a x
  have hw : ∀ l, Alg_102 (s + Q.W + e) X.τ (w l) := by
    rintro (_ | q)
    · exact alg_111 (by omega) ha
    · exact alg_111 (by omega) (hx q)
  have key : Q.pow x p * a ^ e = aeval w ((if 0 < Q.wt p then
      (MvPolynomial.X (some p) ^ (Q.W / (Q.wt p).toNat) : MvPolynomial (Option (Fin Q.N)) ℤ) else 0) *
      MvPolynomial.X none ^ e) := by
    unfold System.pow; split_ifs <;> simp [w]
  rw [key]
  refine alg_of_size_normalized_eval h_loc_7044 w hw (effective_form_bound_mono ?_ (mv_polynomial_mul_bounded_add (g := Q.W) ?_ (bounded_var_pow none e)))
  · omega
  · split_ifs
    · exact effective_form_bound_mono (Nat.div_le_self _ _) (bounded_var_pow _ _)
    · exact bounded_zero_1 _

private theorem nat_abs_weight_le {Q : System} (hL : Q.EquivariantRadialContraction) (p : Fin Q.N) : (Q.wt p).natAbs ≤ Q.W := by
  by_cases h : Q.wt p = 0
  · simp [h]
  · have hd := hL.weights.2.1 p h
    exact Nat.le_of_dvd hL.weights.1 (Int.natAbs_dvd_natAbs.2 hd |>.trans (by simp))

private def system_coordinate_polynomial (Q : System) (p : Fin Q.N) : MvPolynomial (Fin Q.N ⊕ Bool) ℤ :=
  MvPolynomial.X (Sum.inl p) * if 0 ≤ Q.wt p then MvPolynomial.X (Sum.inr false) ^ (Q.wt p).toNat
    else MvPolynomial.X (Sum.inr true) ^ (-Q.wt p).toNat

private theorem eval_weighted_scale_inverse (Q : System) {K : Type} [Field K] (z : Fin Q.N → K) (a : K) (p : Fin Q.N) :
    aeval (Sum.elim z fun b => if b then a else a⁻¹) (system_coordinate_polynomial Q p) = Q.eval_weighted_homogeneous_scale a⁻¹ z p := by
  unfold system_coordinate_polynomial System.eval_weighted_homogeneous_scale
  split_ifs with h
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h
    simp [hk, mul_comm]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -Q.wt p by omega)
    have hw : Q.wt p = -(k : ℤ) := by omega
    simp [hw, mul_comm]

private theorem bounded_weighted_polynomial {Q : System} (hL : Q.EquivariantRadialContraction) {s : ℕ} (hW : Q.W ≤ s) (p : Fin Q.N) :
    Bounded_1 (1 + s) (system_coordinate_polynomial Q p) := by
  have hp := nat_abs_weight_le hL p
  unfold system_coordinate_polynomial
  refine mv_polynomial_mul_bounded_add (degree_coeff_bound_variable _) ?_
  split_ifs
  · exact effective_form_bound_mono (by omega) (bounded_var_pow _ _)
  · exact effective_form_bound_mono (by omega) (bounded_var_pow _ _)

theorem polynomial_size_specialization {G : ℕ → ℕ} (hG : Num_100 G) (h_loc_7044 : Pol_100.EquivariantRadialContraction G) {Q : System} {X : Mie_100 n}
    {z : Fin Q.N → X.K} {a : X.K} {s : ℕ} (hL : Q.EquivariantRadialContraction) (hQ : Q.Pol_100 s) (hz : ∀ p, Alg_102 s X.τ (z p))
    (ha : Alg_102 s X.τ a) :
    (∀ p, Alg_102 (G^[4] s) X.τ (Q.eval_weighted_homogeneous_scale a⁻¹ z p)) ∧
      ∀ S l, Alg_102 (G^[4] s) X.τ (aeval (Q.eval_weighted_homogeneous_scale a⁻¹ z) (Q.δ S l))⁻¹ := by
  have homogeneous_component_eq_self_1 : ∀ b, b + 2 ≤ G b := fun b =>
    le_trans (Nat.le_self_pow (by omega) _) (hG.2 b)
  have hsG : s + 2 ≤ G s := homogeneous_component_eq_self_1 s
  have hW : Q.W ≤ s := by have := hQ.1; omega
  let w : Fin Q.N ⊕ Bool → X.K := Sum.elim z fun b => if b then a else a⁻¹
  have hw : ∀ l, Alg_102 (G s) X.τ (w l) := by
    rintro (q | _ | _)
    · exact alg_111 (by omega) (hz q)
    · exact alg_of_size_inv_1 h_loc_7044 ha
    · exact alg_111 (by omega) ha
  have height_linear_forms_le : ∀ b, b ≤ G b := fun b => by have := homogeneous_component_eq_self_1 b; omega
  have neg_three_quarters_lt_im : G^[3] s ≤ G^[4] s := by
    rw [Function.iterate_succ_apply']; exact height_linear_forms_le _
  have h_loc_19667 : G^[2] s ≤ G^[4] s := by
    refine le_trans ?_ neg_three_quarters_lt_im; rw [Function.iterate_succ_apply' G 2]; exact height_linear_forms_le _
  have eval_weighted_homogeneous_smul_1 : ∀ p, Alg_102 (G^[2] s) X.τ (Q.eval_weighted_homogeneous_scale a⁻¹ z p) := fun p => by
    rw [← eval_weighted_scale_inverse]
    exact alg_of_size_normalized_eval h_loc_7044 w hw (effective_form_bound_mono (by omega) (bounded_weighted_polynomial hL hW p))
  refine ⟨fun p => alg_111 h_loc_19667 (eval_weighted_homogeneous_smul_1 p), fun S l => ?_⟩
  have hB : Bounded_1 (s + s * (1 + s)) (aeval (system_coordinate_polynomial Q) (Q.δ S l)) :=
    degree_height_aeval_le ((hQ.2 l).2 S).2 _ (bounded_weighted_polynomial hL hW)
  have hle : s + s * (1 + s) ≤ G s := by
    have h1 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 s
    nlinarith
  have com_102 : aeval (Q.eval_weighted_homogeneous_scale a⁻¹ z) (Q.δ S l) = aeval w (aeval (system_coordinate_polynomial Q) (Q.δ S l)) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rw [show (fun i => aeval w (system_coordinate_polynomial Q i)) = Q.eval_weighted_homogeneous_scale a⁻¹ z from funext (eval_weighted_scale_inverse Q z a)]
  rw [com_102]
  exact alg_111 neg_three_quarters_lt_im (alg_of_size_inv_1 h_loc_7044 (alg_of_size_normalized_eval h_loc_7044 w hw (effective_form_bound_mono hle hB)))

end w_arith.PolynomialLinearAlgebra_1.Cone.PolynomialInterpolation_1
