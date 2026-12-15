module
public import P.Value_M88451

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.local_bound_of_relation_and_growth

open MvPolynomial w_arith.V.EffectiveForm_1

def clear {σ : Type} {m : ℕ} (f : MvPolynomial σ ℤ) (p : σ → Polynomial (MvPolynomial (Fin m) ℤ))
    (Δ : MvPolynomial (Fin m) ℤ) (d : ℕ) : Polynomial (MvPolynomial (Fin m) ℤ) :=
  ∑ a ∈ f.support, ((f.coeff a : ℤ) : Polynomial (MvPolynomial (Fin m) ℤ)) * (∏ i ∈ a.support, p i ^ a i) *
    Polynomial.C Δ ^ (d - a.sum fun _ e => e)

def clear_substitution_denominators {m : ℕ} (Q g : Polynomial (MvPolynomial (Fin m) ℤ)) (Δ : MvPolynomial (Fin m) ℤ) (d : ℕ) :
    Polynomial (MvPolynomial (Fin m) ℤ) :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.C (Q.coeff i) * g ^ i * Polynomial.C Δ ^ (d - i)

section Clear
variable {S : Type} [CommRing S] {m : ℕ}

theorem eval_cleared_polynomial {σ : Type} (f : MvPolynomial σ ℤ) (p : σ → Polynomial (MvPolynomial (Fin m) ℤ))
    (Δ : MvPolynomial (Fin m) ℤ) {d : ℕ} (hd : f.totalDegree ≤ d) (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S)
    (D : Sˣ) (hD : ψ Δ = D) :
    (clear f p Δ d).eval₂ ψ y = D ^ d * aeval (fun i => (D⁻¹ : Sˣ).1 * (p i).eval₂ ψ y) f := by
  rw [clear, Polynomial.eval₂_finset_sum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hk : (a.sum fun _ e => e) ≤ d := (le_totalDegree ha).trans hd
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
  have hu : ((D : S) * (D⁻¹ : Sˣ).1) ^ (a.sum fun _ e => e) = 1 := by rw [Units.mul_inv, one_pow]
  have hc : ∀ c : ℤ, (c : Polynomial (MvPolynomial (Fin m) ℤ)).eval₂ ψ y = c := fun c => by
    rw [← Polynomial.coe_eval₂RingHom, map_intCast]
  simp only [Polynomial.eval₂_mul, hc, Polynomial.eval₂_finset_prod, Polynomial.eval₂_pow,
    Polynomial.eval₂_C, hD, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, algebraMap_int_eq,
    eq_intCast]
  rw [he, Nat.add_sub_cancel_left, pow_add]
  change _ = _ * (_ * ((D⁻¹ : Sˣ).1 ^ (a.sum fun _ e => e) * _))
  linear_combination (-((f.coeff a : S) * (∏ i ∈ a.support, (p i).eval₂ ψ y ^ a i) * (D : S) ^ e)) * hu

theorem eval_clear_substitution_denominators (Q g : Polynomial (MvPolynomial (Fin m) ℤ)) (Δ : MvPolynomial (Fin m) ℤ) {d : ℕ}
    (hd : Q.natDegree ≤ d) (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S) (D : Sˣ) (hD : ψ Δ = D) :
    (clear_substitution_denominators Q g Δ d).eval₂ ψ y = D ^ d * Q.eval₂ ψ ((D⁻¹ : Sˣ).1 * g.eval₂ ψ y) := by
  rw [clear_substitution_denominators, Polynomial.eval₂_finset_sum, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hk : i ≤ d := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hd
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
  have hu : ((D : S) * (D⁻¹ : Sˣ).1) ^ i = 1 := by rw [Units.mul_inv, one_pow]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, hD]
  rw [he, Nat.add_sub_cancel_left, pow_add, mul_pow]
  linear_combination (-(ψ (Q.coeff i) * g.eval₂ ψ y ^ i * (D : S) ^ e)) * hu

end Clear

theorem eval_homogeneous_tensor_poly {ι α β : Type} {m : ℕ} {S : Type} [CommRing S] (ρ : ℕ) (θ : α → ι) (u : β → ι)
    (p : Option ι → Polynomial (MvPolynomial (Fin m) ℤ)) (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S)
    (q : β × α × α) : (exists_homogeneous_tensor_poly ρ θ u p q).eval₂ ψ y = exists_homogeneous_tensor_poly ρ θ u (fun o => (p o).eval₂ ψ y) q := by
  simp [exists_homogeneous_tensor_poly, Polynomial.eval₂_mul, Polynomial.eval₂_pow]

theorem homogeneous_tensor_poly_smul {ι α β : Type} {S : Type} [CommRing S] (ρ : ℕ) (θ : α → ι) (u : β → ι) (c : S)
    (x : Option ι → S) (q : β × α × α) : exists_homogeneous_tensor_poly ρ θ u (fun o => c * x o) q = c ^ (ρ + 3) * exists_homogeneous_tensor_poly ρ θ u x q := by
  simp only [exists_homogeneous_tensor_poly]; ring

section Model
variable {ι α β γ K L : Type} [Fintype α] [Fintype β] [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} {T : L}

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (hg : g ≤ g') : Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem height_polynomial_bound_mono {σ : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (h : height_polynomial_bound g P)
    (hg : g ≤ g') : height_polynomial_bound g' P :=
  ⟨h.1.trans hg, fun k => effective_form_bound_mono (h.2 k) hg⟩

theorem ProjectiveImageCriterion.eval_derivation_minor_ne_zero (M : ProjectiveImageCriterion s ρ w θ u v T n) : aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w)) M.Δ ≠ 0 := by
  intro h0
  apply M.ne_zero.2.2.1
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [map_zero]
  apply M.indep
  rw [map_zero, ← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap, h0]

theorem ProjectiveImageCriterion.projective_relation_specializes (M : ProjectiveImageCriterion s ρ w θ u v T n) {P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)}
    (hP : P.eval₂ (aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w))).toRingHom M.y = 0) {S : Type} [CommRing S]
    (t : Fin (n + 2) → S) (y : S) (hF : M.F.eval₂ (aeval t).toRingHom y = 0) :
    P.eval₂ (aeval t).toRingHom y = 0 := by
  obtain ⟨Q, rfl⟩ := (M.minimal P).1 hP
  rw [Polynomial.eval₂_mul, hF, zero_mul]

theorem eval_int_cast {S : Type} [CommRing S] {m : ℕ} (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S) (c : ℤ) :
    (c : Polynomial (MvPolynomial (Fin m) ℤ)).eval₂ ψ y = c := by
  rw [← Polynomial.coe_eval₂RingHom, map_intCast]

theorem ProjectiveImageCriterion.nonempty_auxiliary_polynomial_data_of_le (M : ProjectiveImageCriterion s ρ w θ u v T n)
    (hΔ : M.Δ.coeff (Finsupp.single 0 M.Δ.totalDegree) ≠ 0) {s₁ s' : ℕ} (c : The_100 s₁ M) (hs : s ≤ s') (hs₁ : s₁ ≤ s') :
    Nonempty (AuxiliaryPolynomialData s' ρ w θ u v n) := by
  classical
  let lie_word_valuation_family : Lˣ := Units.mk0 _ M.eval_derivation_minor_ne_zero
  have hDL : (aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w))).toRingHom M.Δ = lie_word_valuation_family := rfl
  have hinv : ∀ a : L, (lie_word_valuation_family⁻¹ : Lˣ).1 * (aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w)) M.Δ * a) = a := fun a => by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ M.eval_derivation_minor_ne_zero]
  have height_ratio_le : ∀ a : L, (lie_word_valuation_family⁻¹ : Lˣ).1 * a = a / aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w)) M.Δ := fun a => by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_inv_mul]
  have hnum : ∀ o, (lie_word_valuation_family⁻¹ : Lˣ).1 * (M.num o).eval₂ (aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w))).toRingHom M.y = derivation_minor_term T w o := fun o => by
    rw [M.count_eq_sum_card, hinv]
  obtain ⟨hs1, hF, h_le_6942, h_loc_17708, hℓ, hoff, -, -, -, -⟩ := M.size
  refine ⟨{
    wt := M.wt
    F := M.F
    Δ := M.Δ
    num := M.num
    ℓ := M.ℓ
    lead := M.lead
    N := M.N
    exists_finite_bihomogeneous_relations := M.exists_finite_bihomogeneous_relations
    eqn := M.eqn
    base := M.base
    product := M.product
    rel := c.rel
    res := c.res
    off := M.off
    size := ⟨hs1.trans hs, height_polynomial_bound_mono hF hs, effective_form_bound_mono h_le_6942 hs, fun o => height_polynomial_bound_mono (h_loc_17708 o) hs,
      fun j q => (hℓ j q).trans hs, effective_form_bound_mono c.size hs₁, effective_form_bound_mono hoff hs⟩
    ne_zero := ⟨M.ne_zero.1, M.ne_zero.2.1, hΔ, c.ne_zero, M.ne_zero.2.2.2⟩
    monic := M.monic
    homogeneous := M.homogeneous
    separable := M.separable
    point := ?_
    smooth := c.smooth
    exists_theta_mem_mul_with_smul_identity := M.exists_theta_mem_mul_with_smul_identity }⟩
  obtain ⟨i, j, a, k, ha⟩ := M.unit
  refine ⟨i, j, fun S _ t y D hD h_lt_369 => ?_⟩
  intro x z
  have h_mem_2232 : (aeval t).toRingHom M.Δ = D := hD
  have hu : (D : S) * (D⁻¹ : Sˣ).1 = 1 := Units.mul_inv D
  have hX : ∀ sec_103, (aeval t).toRingHom (X sec_103 : MvPolynomial (Fin (n + 2)) ℤ) = t sec_103 := fun sec_103 => aeval_X t sec_103
  have h_le_3843 : ∀ sec_103, (aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w))).toRingHom (X sec_103 : MvPolynomial (Fin (n + 2)) ℤ) = filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w) sec_103 := fun sec_103 => aeval_X _ sec_103
  have h_loc_17728 : (aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w))).toRingHom M.Δ = aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w)) M.Δ := rfl
  have tr : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ), P.eval₂ (aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w))).toRingHom M.y = 0 →
      P.eval₂ (aeval t).toRingHom y = 0 := fun P hP => M.projective_relation_specializes hP t y h_lt_369
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    have hL := eval_cleared_polynomial f (fun i => M.num (some i)) M.Δ le_rfl (aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w))).toRingHom M.y lie_word_valuation_family hDL
    have hx : (fun i => (lie_word_valuation_family⁻¹ : Lˣ).1 * (M.num (some i)).eval₂ (aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w))).toRingHom M.y) =
        algebraMap K L ∘ w := funext fun i => hnum _
    rw [hx, MvPolynomial.aeval_algebraMap_apply, hf, map_zero, mul_zero] at hL
    have hS := eval_cleared_polynomial f (fun i => M.num (some i)) M.Δ le_rfl (aeval t).toRingHom y D h_mem_2232
    rw [tr _ hL] at hS
    exact ((D.isUnit.pow _).mul_right_eq_zero).mp hS.symm
  · have hL : (a * M.num none * M.num (some (u i)) * M.num (some (v j)) -
        Polynomial.C M.Δ ^ (k + 3)).eval₂ (aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w))).toRingHom M.y = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, M.count_eq_sum_card, h_loc_17728]
      linear_combination (aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w)) M.Δ) ^ 3 * ha
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, h_mem_2232] at hS
    have hu' : ((D : S) * (D⁻¹ : Sˣ).1) ^ (k + 3) = 1 := by rw [hu, one_pow]
    have h1 : x none * x (some (u i)) * x (some (v j)) * (a.eval₂ (aeval t).toRingHom y * (D⁻¹ : Sˣ).1 ^ k) = 1 := by
      simp only [x]
      linear_combination (D⁻¹ : Sˣ).1 ^ (k + 3) * hS + hu'
    exact ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  · intro sec_103
    have hL : ((∑ q, ((M.ℓ sec_103 q : ℤ) : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) * exists_homogeneous_tensor_poly ρ θ u M.num q) -
        Polynomial.C (M.Δ ^ (ρ + 3) * X sec_103)).eval₂ (aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w))).toRingHom M.y = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, eval_int_cast,
        Polynomial.eval₂_C, eval_homogeneous_tensor_poly, M.count_eq_sum_card, homogeneous_tensor_poly_smul]
      simp only [map_mul, map_pow, h_loc_17728, h_le_3843]
      simp only [filtered_piece_le_homogeneous_image]
      rw [sub_eq_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, eval_int_cast,
      Polynomial.eval₂_C, Polynomial.eval₂_pow, eval_homogeneous_tensor_poly, map_mul, map_pow, h_mem_2232, hX] at hS
    have hsum : (∑ q, (M.ℓ sec_103 q : S) * exists_homogeneous_tensor_poly ρ θ u x q) = (D⁻¹ : Sˣ).1 ^ (ρ + 3) *
        ∑ q, (M.ℓ sec_103 q : S) * exists_homogeneous_tensor_poly ρ θ u (fun o => (M.num o).eval₂ (aeval t).toRingHom y) q := by
      simp only [x, homogeneous_tensor_poly_smul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    have h2 : (∑ q, (M.ℓ sec_103 q : S) * exists_homogeneous_tensor_poly ρ θ u (fun o => (M.num o).eval₂ (aeval t).toRingHom y) q) =
        (D : S) ^ (ρ + 3) * t sec_103 := sub_eq_zero.mp hS
    rw [hsum, h2, ← mul_assoc, ← mul_pow, mul_comm ((D⁻¹ : Sˣ).1), hu, one_pow, one_mul]
  · funext sec_103
    have hL : (M.exists_finite_bihomogeneous_relations (M.base sec_103) - Polynomial.C (M.Δ * X sec_103)).eval₂ (aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w))).toRingHom M.y = 0 := by
      rw [Polynomial.eval₂_sub, M.integral_polynomial_condition_79.1 sec_103, Polynomial.eval₂_C]
      simp only [map_mul, h_loc_17728, h_le_3843, sub_self]
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, map_mul, h_mem_2232, hX] at hS
    show (D⁻¹ : Sˣ).1 * _ = t sec_103
    linear_combination (D⁻¹ : Sˣ).1 * hS + t sec_103 * hu
  · intro q
    have hL : (Polynomial.C (M.Δ ^ (ρ + 2)) * M.exists_finite_bihomogeneous_relations (M.product q) -
        (M.lead : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) * exists_homogeneous_tensor_poly ρ θ u M.num q).eval₂
          (aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w))).toRingHom M.y = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, M.integral_polynomial_condition_79.2 q,
        Polynomial.eval₂_natCast, eval_homogeneous_tensor_poly, M.count_eq_sum_card, homogeneous_tensor_poly_smul]
      simp only [map_pow, h_loc_17728]
      ring
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_natCast,
      Polynomial.eval₂_pow, eval_homogeneous_tensor_poly, map_pow, h_mem_2232] at hS
    have hu' : ((D⁻¹ : Sˣ).1 * (D : S)) ^ (ρ + 2) = 1 := by rw [Units.inv_mul, one_pow]
    simp only [z, x, homogeneous_tensor_poly_smul]
    linear_combination (-((D⁻¹ : Sˣ).1 * (M.exists_finite_bihomogeneous_relations (M.product q)).eval₂ (aeval t).toRingHom y)) * hu' +
      (D⁻¹ : Sˣ).1 ^ (ρ + 3) * hS
  · intro r
    have hL := eval_cleared_polynomial (c.rel r) M.exists_finite_bihomogeneous_relations M.Δ le_rfl (aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w))).toRingHom M.y lie_word_valuation_family hDL
    have wed_100 : (fun k => (lie_word_valuation_family⁻¹ : Lˣ).1 * (M.exists_finite_bihomogeneous_relations k).eval₂ (aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w))).toRingHom M.y) = M.value_1 :=
      funext fun k => height_ratio_le _
    rw [wed_100, c.frobenius_lift_approximation r, mul_zero] at hL
    have hS := eval_cleared_polynomial (c.rel r) M.exists_finite_bihomogeneous_relations M.Δ le_rfl (aeval t).toRingHom y D h_mem_2232
    rw [tr _ hL] at hS
    exact ((D.isUnit.pow _).mul_right_eq_zero).mp hS.symm
  · intro transfer_of_algebraic_independent_images
    have hL := eval_clear_substitution_denominators (M.eqn transfer_of_algebraic_independent_images) (M.exists_finite_bihomogeneous_relations transfer_of_algebraic_independent_images) M.Δ le_rfl (aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w))).toRingHom M.y lie_word_valuation_family hDL
    rw [height_ratio_le, M.integral_polynomial_eq transfer_of_algebraic_independent_images, mul_zero] at hL
    have hS := eval_clear_substitution_denominators (M.eqn transfer_of_algebraic_independent_images) (M.exists_finite_bihomogeneous_relations transfer_of_algebraic_independent_images) M.Δ le_rfl (aeval t).toRingHom y D h_mem_2232
    rw [tr _ hL] at hS
    exact ((D.isUnit.pow _).mul_right_eq_zero).mp hS.symm

theorem invariant_siegel_family_mono_2 {E : FinitelyIndexedField} {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : E.Inv_100 g w) (hg : g ≤ g') :
    E.Inv_100 g' w := by
  refine ⟨h.1.trans hg, h.2.1.trans hg, fun l => ?_⟩
  obtain ⟨H, hH, hb, hz⟩ := h.2.2 l
  exact ⟨H, hH, effective_form_bound_mono hb hg, hz⟩

theorem local_valuation_bound_of_elimination (cone : framed_cone_existence) (model : integral_extension_condition_10) (shape : integral_extension_condition_53)
    (cert : substitution_of_integral_polynomial_tests) : local_bound_of_relation_and_growth := by
  intro h_arg_13044 G G' blo_104 hT E s ρ ι α β γ _ _ _ _ w θ u v T map_product_le_add_degree_1 hcard hy ha hu wed_100
  have hG : Num_100 G := blo_104.1
  obtain ⟨L, _, _, _, X, n, hX, ⟨C⟩⟩ := cone G hG hT E s ρ ι α β w θ u T map_product_le_add_degree_1 hcard hy ha hu
  have hs₀ : s ≤ G^[99 ^ 2] s := hG.le_iterate_of_growth _ _
  obtain ⟨M⟩ := model G hG hT E (G^[99 ^ 2] s) ρ n ι α β γ L w θ u v X (invariant_siegel_family_mono_2 map_product_le_add_degree_1 hs₀)
    (hcard.trans hs₀) hu wed_100 hX C
  obtain ⟨M', h_loc_8965⟩ := shape G hG _ ρ n ι α β γ E.K L w θ u v X M
  obtain ⟨c⟩ := cert h_arg_13044 G hG hT _ ρ n ι α β γ E.K L w θ u v X M' h_loc_8965
  have hb : ∀ m ≤ 4 * 99 ^ 2, G^[m] s ≤ G' s := fun m hm =>
    (hG.iterate_le_size_add_mul hm le_rfl).trans ((hG.iterate_le_jump_2 (le_trans (by norm_num)
      ((hG.third_iterate_lower_bound s).trans (hG.iterate_le_size_add_mul (by norm_num) le_rfl)))).trans (by simpa using blo_104.2 s))
  have h4 : G^[99 ^ 2] (G^[99 ^ 2] (G^[99 ^ 2] (G^[99 ^ 2] s))) = G^[4 * 99 ^ 2] s := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
    ring_nf
  have h3 : G^[99 ^ 2] (G^[99 ^ 2] (G^[99 ^ 2] s)) = G^[3 * 99 ^ 2] s := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    ring_nf
  exact ⟨n, M'.nonempty_auxiliary_polynomial_data_of_le h_loc_8965 c (h3.trans_le (hb _ (by norm_num))) (h4.trans_le (hb _ le_rfl))⟩

end Model

end w_arith.AbelianHeights_1.GradedOperatorExpansion.local_bound_of_relation_and_growth
