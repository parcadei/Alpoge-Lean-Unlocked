module
public import P.PairedThetaEvaluation_M38560

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

private def square_matrix_of_polynomial {R : Type*} [CommRing R] (F : Polynomial R) (N : ℕ) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => if (j : ℕ) + 1 = N then -F.coeff i else if (i : ℕ) = j + 1 then 1 else 0

private theorem map_companion_matrix {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : Polynomial R) (N : ℕ) : (square_matrix_of_polynomial F N).map φ = square_matrix_of_polynomial (F.map φ) N := by
  ext i j
  simp only [square_matrix_of_polynomial, Matrix.map_apply, Matrix.of_apply, Polynomial.coeff_map]
  split_ifs <;> simp

private theorem trace_map_pow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {N : ℕ}
    (M : Matrix (Fin N) (Fin N) R) (m : ℕ) : (M.map φ ^ m).trace = φ ((M ^ m).trace) := by
  rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply, Matrix.trace, Matrix.trace,
    map_sum]
  rfl

private def polynomial_moment {R : Type*} [CommRing R] (F : Polynomial R) (N : ℕ) : R :=
  (Matrix.of fun i j : Fin N => (square_matrix_of_polynomial F N ^ ((i : ℕ) + j)).trace).det

private theorem map_trace_discriminant {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : Polynomial R) (N : ℕ) : φ (polynomial_moment F N) = polynomial_moment (F.map φ) N := by
  rw [polynomial_moment, RingHom.map_det, polynomial_moment]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
    ← map_companion_matrix, trace_map_pow]

private theorem vandermonde_diagonalizes_companion {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (v : Fin N → ℂ) (wed_100 : ∀ k, G.eval (v k) = 0) :
    Matrix.vandermonde v * square_matrix_of_polynomial G N = Matrix.diagonal v * Matrix.vandermonde v := by
  ext k j
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply]
  simp only [Matrix.vandermonde_apply, square_matrix_of_polynomial, Matrix.of_apply]
  split_ifs with hj
  · have exi_115 := wed_100 k
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hG.coeff_natDegree, hN,
      ← Fin.sum_univ_eq_sum_range (fun i => G.coeff i * v k ^ i)] at exi_115
    have hs : ∑ i : Fin N, v k ^ (i : ℕ) * -G.coeff i =
        -∑ i : Fin N, G.coeff i * v k ^ (i : ℕ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, ← pow_succ', hj]
    linear_combination -exi_115
  · have h_le_4657 : (j : ℕ) + 1 < N := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ)     + 1, h_le_4657⟩]
    · simp [pow_succ']
    · intro b _ hb
      have hb' : (b : ℕ) ≠ j + 1 := fun   h => hb (Fin.ext h)
      simp [hb']
    · intro h
      exact absurd (Finset.mem_univ _)    h

private theorem trace_companion_pow_eq_power_sum {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (v : Fin N → ℂ) (wed_100 : ∀ k, G.eval (v k) = 0)
    (hinj : Function.Injective v) (m : ℕ) :
    (square_matrix_of_polynomial G N ^ m).trace = ∑ k, v k ^ m := by
  set V := Matrix.vandermonde v
  have dif_105 : IsUnit V.det := isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hinj)
  have ten_101 : V * square_matrix_of_polynomial G N ^ m = Matrix.diagonal v ^ m * V := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, vandermonde_diagonalizes_companion hG hN v wed_100,
        ← mul_assoc, ← pow_succ]
  have hC : square_matrix_of_polynomial G N ^ m = V⁻¹ * (Matrix.diagonal v ^ m * V) := by
    rw [← ten_101, ← mul_assoc, Matrix.nonsing_inv_mul _ dif_105, one_mul]
  rw [hC, Matrix.trace_mul_comm, mul_assoc, Matrix.mul_nonsing_inv _ dif_105, mul_one,
    Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

private theorem trace_discriminant_ne_zero_of_separable {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (hsep : G.Separable) : polynomial_moment G N ≠ 0 := by
  classical
  have hcard : G.roots.toFinset.card = N := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), ← hN]
    exact (IsAlgClosed.splits G).natDegree_eq_card_roots.symm
  let e := G.roots.toFinset.equivFin
  let v : Fin N → ℂ := fun k => (e.symm (Fin.cast hcard.symm k) : ℂ)
  have hinj : Function.Injective v := by
    intro a b hab
    have := Subtype.ext hab
    simpa using this
  have wed_100 : ∀ k, G.eval (v k) = 0 := by
    intro k
    have hk := (e.symm (Fin.cast hcard.symm k)).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hG.ne_zero] at hk
    exact hk
  have h_loc_21243 : (Matrix.of fun i j : Fin N => (square_matrix_of_polynomial G N ^ ((i : ℕ) + j)).trace) =
      (Matrix.vandermonde v).transpose * Matrix.vandermonde v := by
    ext i j
    rw [Matrix.vandermonde_transpose_mul_vandermonde, Matrix.of_apply,
      trace_companion_pow_eq_power_sum hG hN v wed_100 hinj]
  have hV := Matrix.det_vandermonde_ne_zero_iff.2 hinj
  rw [polynomial_moment, h_loc_21243, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero hV hV


section Represents

variable {ι : Type} {d : ℕ}

private theorem chart_pair_evaluation_eq_eval (H : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : chart_pair_evaluation H s y = H.eval₂ (MvPolynomial.eval s) y := by
  rw [chart_pair_evaluation, Polynomial.eval_map]

private theorem eval_coordinate_substitution_1 (𝒢 : SeparatingPolynomialData_1 ι d) (x : ι → ℂ) (c : MvPolynomial (Fin d) ℂ) :
    eval x (aeval 𝒢.coord c) = eval (𝒢.exists_embedding_tensor_retraction x) c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]
    rfl

private theorem vanishing_of_degree_lt_separable_fiber {F H : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (hF : F.Monic) (hD : D ≠ 0)
    (hsep : ∀ s, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    (exists_weighted_homogeneous_monic_relation : H.natDegree < F.natDegree)
    (hH : ∀ s, eval s D ≠ 0 → ∀ y, chart_pair_evaluation F s y = 0 → chart_pair_evaluation H s y = 0) : H = 0 := by
  classical
  refine Polynomial.ext fun j => ?_
  rw [Polynomial.coeff_zero]
  have hmul : D * H.coeff j = 0 := by
    apply MvPolynomial.funext
    intro s
    rw [map_mul, map_zero]
    by_cases hs : eval s D = 0
    · rw [hs, zero_mul]
    have h_measurable_43 : (F.map (MvPolynomial.eval s)).Monic := hF.map _
    have hcard : (F.map (MvPolynomial.eval s)).roots.toFinset.card = F.natDegree := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (hsep s hs)),
        ← hF.natDegree_map (MvPolynomial.eval s)]
      exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
    have house_zero_2 : H.map (MvPolynomial.eval s) = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
        (F.map (MvPolynomial.eval s)).roots.toFinset
      · intro y hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots h_measurable_43.ne_zero, Polynomial.IsRoot.def] at hy
        exact hH s hs y hy
      · rw [hcard]
        exact Polynomial.natDegree_map_le.trans_lt exists_weighted_homogeneous_monic_relation
    have := congrArg (fun p => Polynomial.coeff p j) house_zero_2
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    rw [this, mul_zero]
  exact (mul_eq_zero.1 hmul).resolve_left hD

variable {L : Type*} [Field L] [Algebra (MvPolynomial (Fin d) ℂ) L]

private def is_etale_polynomial_presentation (P : Ideal (MvPolynomial ι ℂ)) (𝒢 : SeparatingPolynomialData_1 ι d) (ℓ z : L)
    (v : (ι → ℂ) → ℂ) : Prop :=
  ∃ (H : Polynomial (MvPolynomial (Fin d) ℂ)) (m : ℕ),
    z * algebraMap _ L 𝒢.scaled_ball_mean_le_integral ^ m = Polynomial.aeval ℓ H ∧
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0 →
      chart_pair_evaluation H (𝒢.exists_embedding_tensor_retraction x) (eval x 𝒢.sep) = eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ^ m * v x

variable {P : Ideal (MvPolynomial ι ℂ)} {𝒢 : SeparatingPolynomialData_1 ι d} {ℓ : L}

private theorem is_etale_polynomial_presentation.congr {z z' : L} {v v' : (ι → ℂ) → ℂ} (hz : is_etale_polynomial_presentation P 𝒢 ℓ z v)
    (he : z = z') (wed_100 : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0 → v x = v' x) :
    is_etale_polynomial_presentation P 𝒢 ℓ z' v' := by
  obtain ⟨H, m, e, p⟩ := hz
  exact ⟨H, m, he ▸ e, fun x hx hD => by rw [p x hx hD, wed_100 x hx hD]⟩

private theorem is_etale_polynomial_presentation.add {z₁ z₂ : L} {v₁ v₂ : (ι → ℂ) → ℂ}
    (h₁ : is_etale_polynomial_presentation P 𝒢 ℓ z₁ v₁) (h₂ : is_etale_polynomial_presentation P 𝒢 ℓ z₂ v₂) :
    is_etale_polynomial_presentation P 𝒢 ℓ (z₁ + z₂) (fun x => v₁ x + v₂ x) := by
  obtain ⟨H₁, m₁, e₁, p₁⟩ := h₁
  obtain ⟨H₂, m₂, e₂, p₂⟩ := h₂
  refine ⟨H₁ * Polynomial.C (𝒢.scaled_ball_mean_le_integral ^ m₂) + H₂ * Polynomial.C (𝒢.scaled_ball_mean_le_integral ^ m₁), m₁ + m₂, ?_, ?_⟩
  · simp only [map_add, map_mul, Polynomial.aeval_C, map_pow, ← e₁, ← e₂]
    ring
  · intro x hx hD
    have q₁ := p₁ x hx hD
    have q₂ := p₂ x hx hD
    simp only [chart_pair_evaluation_eq_eval, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, map_pow] at q₁ q₂ ⊢
    rw [q₁, q₂]
    ring

private theorem is_etale_polynomial_presentation.mul {z₁ z₂ : L} {v₁ v₂ : (ι → ℂ) → ℂ}
    (h₁ : is_etale_polynomial_presentation P 𝒢 ℓ z₁ v₁) (h₂ : is_etale_polynomial_presentation P 𝒢 ℓ z₂ v₂) :
    is_etale_polynomial_presentation P 𝒢 ℓ (z₁ * z₂) (fun x => v₁ x * v₂ x) := by
  obtain ⟨H₁, m₁, e₁, p₁⟩ := h₁
  obtain ⟨H₂, m₂, e₂, p₂⟩ := h₂
  refine ⟨H₁ * H₂, m₁ + m₂, ?_, ?_⟩
  · rw [map_mul, ← e₁, ← e₂]
    ring
  · intro x hx hD
    have q₁ := p₁ x hx hD
    have q₂ := p₂ x hx hD
    simp only [chart_pair_evaluation_eq_eval, Polynomial.eval₂_mul] at q₁ q₂ ⊢
    rw [q₁, q₂]
    ring

private theorem is_etale_polynomial_presentation.exi_106 {z : L} {v : (ι → ℂ) → ℂ} (h : is_etale_polynomial_presentation P 𝒢 ℓ z v) :
    is_etale_polynomial_presentation P 𝒢 ℓ (-z) (fun x => -v x) := by
  obtain ⟨H, m, e, p⟩ := h
  refine ⟨-H, m, by rw [map_neg, ← e]; ring, fun x hx hD => ?_⟩
  have q := p x hx hD
  simp only [chart_pair_evaluation_eq_eval, Polynomial.eval₂_neg] at q ⊢
  rw [q]
  ring

private theorem is_etale_polynomial_presentation.etale_presentation_eval (c : MvPolynomial (Fin d) ℂ) :
    is_etale_polynomial_presentation P 𝒢 ℓ (algebraMap _ L c) (fun x => eval (𝒢.exists_embedding_tensor_retraction x) c) :=
  ⟨Polynomial.C c, 0, by simp, fun x _ _ => by simp [chart_pair_evaluation_eq_eval]⟩

private theorem is_etale_polynomial_presentation.aeval {z : L} {v : (ι → ℂ) → ℂ} (hz : is_etale_polynomial_presentation P 𝒢 ℓ z v)
    (E : Polynomial (MvPolynomial (Fin d) ℂ)) :
    is_etale_polynomial_presentation P 𝒢 ℓ (Polynomial.aeval z E) (fun x => chart_pair_evaluation E (𝒢.exists_embedding_tensor_retraction x) (v x)) := by
  refine Polynomial.induction_on E (fun a => ?_) (fun p q hp hq => ?_) (fun n a ih => ?_)
  · exact (is_etale_polynomial_presentation.etale_presentation_eval a).congr (by simp) (fun x _ _ => by simp [chart_pair_evaluation_eq_eval])
  · exact (hp.add hq).congr (by simp) (fun x _ _ => by simp [chart_pair_evaluation_eq_eval])
  · exact (ih.mul hz).congr (by simp [pow_succ, mul_assoc])
      (fun x _ _ => by simp [chart_pair_evaluation_eq_eval, pow_succ, mul_assoc])

private theorem is_etale_polynomial_presentation.integral_frame_root_estimate {h : MvPolynomial ι ℂ} (hpres : 𝒢.BoundedIntegralFrame P h)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ) L))
    (scaled_root_bound : Polynomial.aeval ℓ 𝒢.eqn = 0) {z : L} {v : (ι → ℂ) → ℂ}
    (hz : is_etale_polynomial_presentation P 𝒢 ℓ z v)
    (wed_100 : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0 → v x = 0) : z = 0 := by
  obtain ⟨h_monic_17, hirr, hD0, -, -, hF, -, hlift, hsep⟩ := hpres
  obtain ⟨H, m, e, p⟩ := hz
  have exists_weighted_homogeneous_monic_relation : 𝒢.eqn ≠ 1 := fun h1 => hirr.not_isUnit (by rw [h1]; exact isUnit_one)
  have hr : H %ₘ 𝒢.eqn = 0 := by
    refine vanishing_of_degree_lt_separable_fiber h_monic_17 hD0 hsep
      (Polynomial.natDegree_modByMonic_lt H h_monic_17 exists_weighted_homogeneous_monic_relation) fun s hs y hy => ?_
    obtain ⟨x, hx, hcx, hsx⟩ := hlift s y hs hy
    have hne_103 : eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0 := hcx ▸ hs
    have hH := p x hx hne_103
    rw [wed_100 x hx hne_103, mul_zero, hcx, hsx] at hH
    rw [Polynomial.modByMonic_eq_sub_mul_div H 𝒢.eqn]
    simp only [chart_pair_evaluation_eq_eval, Polynomial.eval₂_sub, Polynomial.eval₂_mul] at hH hy ⊢
    rw [hH, hy]
    ring
  have hH : Polynomial.aeval ℓ H = 0 := by
    rw [← Polynomial.modByMonic_add_div H 𝒢.eqn, hr, map_add, map_mul, scaled_root_bound]
    simp
  rw [hH] at e
  exact (mul_eq_zero.1 e).resolve_right (pow_ne_zero _ ((map_ne_zero_iff _ hinj).2 hD0))

private theorem is_etale_polynomial_presentation.etale_chart_vanishing
    (hF : ∀ x ∈ zeroLocus ℂ P, chart_pair_evaluation 𝒢.eqn (𝒢.exists_embedding_tensor_retraction x) (eval x 𝒢.sep) = 0)
    (exists_det_difference_representation : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.aeval ℓ H = 0 → 𝒢.eqn ∣ H)
    {z : L} {v : (ι → ℂ) → ℂ} (hz : is_etale_polynomial_presentation P 𝒢 ℓ z v) (h0 : z = 0) :
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0 → v x = 0 := by
  obtain ⟨H, m, e, p⟩ := hz
  rw [h0, zero_mul] at e
  obtain ⟨Q, rfl⟩ := exists_det_difference_representation H e.symm
  intro x hx hD
  have q := p x hx hD
  have h_ne_zero_818 := hF x hx
  rw [chart_pair_evaluation_eq_eval] at h_ne_zero_818
  rw [chart_pair_evaluation_eq_eval, Polynomial.eval₂_mul, h_ne_zero_818, zero_mul] at q
  exact (mul_eq_zero.1 q.symm).resolve_left (pow_ne_zero _ hD)

private theorem is_etale_polynomial_presentation.etale_presentation_unique
    (hF : ∀ x ∈ zeroLocus ℂ P, chart_pair_evaluation 𝒢.eqn (𝒢.exists_embedding_tensor_retraction x) (eval x 𝒢.sep) = 0)
    (exists_det_difference_representation : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.aeval ℓ H = 0 → 𝒢.eqn ∣ H)
    {z : L} {v v' : (ι → ℂ) → ℂ} (hz : is_etale_polynomial_presentation P 𝒢 ℓ z v) (hz' : is_etale_polynomial_presentation P 𝒢 ℓ z v') :
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0 → v x = v' x := by
  intro x hx hD
  have := (hz.add hz'.exi_106).etale_chart_vanishing hF exists_det_difference_representation (add_neg_cancel z) x hx hD
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this)

private def open_polynomial_morphism (𝒢 : SeparatingPolynomialData_1 ι d) (ℓ : L) : MvPolynomial ι ℂ →+* L :=
  eval₂Hom ((algebraMap (MvPolynomial (Fin d) ℂ) L).comp MvPolynomial.C)
    fun i => Polynomial.aeval ℓ (𝒢.auxiliary_variable_polynomial_transform i) * (algebraMap _ L 𝒢.scaled_ball_mean_le_integral)⁻¹

private theorem separating_chart_evaluation (hD : algebraMap _ L 𝒢.scaled_ball_mean_le_integral ≠ 0)
    (hnum : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0 → ∀ i,
      eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral * x i = chart_pair_evaluation (𝒢.auxiliary_variable_polynomial_transform i) (𝒢.exists_embedding_tensor_retraction x) (eval x 𝒢.sep))
    (f : MvPolynomial ι ℂ) : is_etale_polynomial_presentation P 𝒢 ℓ (open_polynomial_morphism 𝒢 ℓ f) (fun x => eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    exact (is_etale_polynomial_presentation.etale_presentation_eval (MvPolynomial.C a)).congr (by simp [open_polynomial_morphism])
      (fun x _ _ => by simp)
  | add p q hp hq => exact (hp.add hq).congr (by simp) (fun x _ _ => by simp)
  | mul_X p i hp =>
    have hX : is_etale_polynomial_presentation P 𝒢 ℓ (open_polynomial_morphism 𝒢 ℓ (X i)) (fun x => x i) :=
      ⟨𝒢.auxiliary_variable_polynomial_transform i, 1, by simp [open_polynomial_morphism, hD], fun x hx hne_103 => by
        rw [pow_one]; exact (hnum x hx hne_103 i).symm⟩
    exact (hp.mul hX).congr (by simp) (fun x _ _ => by simp)

end Represents


private theorem eval_chart_pair {ι : Type} {d : ℕ} (𝒢 : SeparatingPolynomialData_1 ι d) (x : ι → ℂ)
    (H : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (H.eval₂ (aeval 𝒢.coord).toRingHom 𝒢.sep) =
      chart_pair_evaluation H (𝒢.exists_embedding_tensor_retraction x) (eval x 𝒢.sep) := by
  have hc : (MvPolynomial.eval x).comp (aeval 𝒢.coord).toRingHom =
      MvPolynomial.eval (𝒢.exists_embedding_tensor_retraction x) :=
    RingHom.ext fun c => eval_coordinate_substitution_1 𝒢 x c
  rw [chart_pair_evaluation_eq_eval, Polynomial.hom_eval₂, hc]

private theorem map_homogenized_sum_eq_eval {R k : Type*} [CommRing R] [Field k] (φ : R →+* k)
    (q : Polynomial R) (a b : R) (hb : φ b ≠ 0) :
    φ (∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * a ^ j * b ^ (q.natDegree - j)) =
      φ b ^ q.natDegree * (q.map φ).eval (φ a / φ b) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h_le_4657 : j ≤ q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have ten_101 : φ b ^ q.natDegree = φ b ^ (q.natDegree - j) * φ b ^ j := by
    rw [← pow_add, Nat.sub_add_cancel h_le_4657]
  rw [map_mul, map_mul, map_pow, map_pow, div_pow, ten_101]
  field_simp

private theorem separating_chart_fraction_field {ι : Type} [Fintype ι]
    {P : Ideal (MvPolynomial ι ℂ)} {h : MvPolynomial ι ℂ} {d : ℕ} {𝒢 : SeparatingPolynomialData_1 ι d}
    (hP : P.IsPrime) (hpres : 𝒢.BoundedIntegralFrame P h)
    {K L : Type*} [Field K] [Algebra (MvPolynomial (Fin d) ℂ) K]
    [IsFractionRing (MvPolynomial (Fin d) ℂ) K] [Field L] [Algebra K L]
    [Algebra (MvPolynomial (Fin d) ℂ) L] [IsScalarTower (MvPolynomial (Fin d) ℂ) K L]
    [Algebra.IsSeparable K L] (pb : PowerBasis K L)
    (stable_subspace_of_commuting_span : minpoly K pb.gen = 𝒢.eqn.map (algebraMap (MvPolynomial (Fin d) ℂ) K))
    {q : Polynomial (MvPolynomial ι ℂ)} {w : (ι → ℂ) → ℂ} {A B : MvPolynomial ι ℂ}
    (hq : q.Monic)
    (hqw : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0 →
      (q.map (MvPolynomial.eval x)).eval (w x) = 0) (hB : B ∉ P)
    (hBA : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0 → eval x B * w x = eval x A) :
    ∃ (A' : MvPolynomial ι ℂ) (k : ℕ), ∀ x ∈ zeroLocus ℂ P, eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0 →
      eval x B ≠ 0 → eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ^ k * w x = eval x A' := by
  have : Module.Finite K L := pb.finite
  have h_exists_133 := hpres
  obtain ⟨h_monic_17, -, hD0, hind, hint, hF, hnum, -, hsep⟩ := h_exists_133
  have h_ne_zero_1059 : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0 → ∀ i,
      eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral * x i = chart_pair_evaluation (𝒢.auxiliary_variable_polynomial_transform i) (𝒢.exists_embedding_tensor_retraction x) (eval x 𝒢.sep) :=
    fun x hx hD => (hnum x hx hD).2
  have h_inj_110 := IsFractionRing.injective (MvPolynomial (Fin d) ℂ) K
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ) L) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin d) ℂ) K L]
    exact (algebraMap K L).injective.comp h_inj_110
  have hDL : algebraMap (MvPolynomial (Fin d) ℂ) L 𝒢.scaled_ball_mean_le_integral ≠ 0 := (map_ne_zero_iff _ hinj).2 hD0
  have scaled_root_bound : Polynomial.aeval pb.gen 𝒢.eqn = 0 := by
    rw [← Polynomial.aeval_map_algebraMap K, ← stable_subspace_of_commuting_span, minpoly.aeval]
  have exists_det_difference_representation : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ),
      Polynomial.aeval pb.gen H = 0 → 𝒢.eqn ∣ H := by
    intro H hH
    have h1 : 𝒢.eqn.map (algebraMap _ K) ∣ H.map (algebraMap _ K) := by
      rw [← stable_subspace_of_commuting_span]
      exact minpoly.dvd K pb.gen (by rw [Polynomial.aeval_map_algebraMap]; exact hH)
    have h2 : (H %ₘ 𝒢.eqn).map (algebraMap _ K) = 0 := by
      rw [Polynomial.map_modByMonic _ h_monic_17]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd (h_monic_17.map _)).2 h1
    exact (Polynomial.modByMonic_eq_zero_iff_dvd h_monic_17).1
      (Polynomial.map_injective _ h_inj_110 (by rw [h2, Polynomial.map_zero]))
  have rep : ∀ f, is_etale_polynomial_presentation P 𝒢 pb.gen (open_polynomial_morphism 𝒢 pb.gen f) (fun x => eval x f) :=
    separating_chart_evaluation hDL h_ne_zero_1059
  have h_ne_zero_136 : open_polynomial_morphism 𝒢 pb.gen B ≠ 0 := by
    intro h0
    have h_mem_816 := (rep B).etale_chart_vanishing hF exists_det_difference_representation h0
    have := hP
    have hmem : B * aeval 𝒢.coord 𝒢.scaled_ball_mean_le_integral ∈ P := by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P,
        MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      show eval x (B * aeval 𝒢.coord 𝒢.scaled_ball_mean_le_integral) = 0
      rw [map_mul, eval_coordinate_substitution_1]
      by_cases hD : eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral = 0
      · rw [hD, mul_zero]
      · rw [h_mem_816 x hx hD, zero_mul]
    rcases hP.mem_or_mem hmem with h1 | h1
    · exact hB h1
    · exact hind 𝒢.scaled_ball_mean_le_integral hD0 h1
  have h_loc_20158 : ∀ f, IsIntegral (MvPolynomial (Fin d) ℂ) (open_polynomial_morphism 𝒢 pb.gen f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have hC : open_polynomial_morphism 𝒢 pb.gen (MvPolynomial.C a) =
          algebraMap (MvPolynomial (Fin d) ℂ) L (MvPolynomial.C a) := by
        simp [open_polynomial_morphism]
      rw [hC]
      exact isIntegral_algebraMap
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul ?_
      obtain ⟨E, h_loc_3361, hE⟩ := hint i
      refine ⟨E, h_loc_3361, ?_⟩
      rw [← Polynomial.aeval_def]
      exact ((rep (X i)).aeval E).integral_frame_root_estimate hpres hinj scaled_root_bound (fun x hx _ => by simpa using hE x hx)
  set z := open_polynomial_morphism 𝒢 pb.gen A / open_polynomial_morphism 𝒢 pb.gen B with hz
  have hzint : IsIntegral (MvPolynomial (Fin d) ℂ) z := by
    have hgB := (rep ((∑ j ∈ Finset.range (q.natDegree + 1),
        q.coeff j * A ^ j * B ^ (q.natDegree - j)) * B)).integral_frame_root_estimate hpres hinj scaled_root_bound
      fun x hx hD => by
        show eval x (_ * B) = 0
        by_cases h_loc_11024 : eval x B = 0
        · rw [map_mul, h_loc_11024, mul_zero]
        · rw [map_mul, map_homogenized_sum_eq_eval (MvPolynomial.eval x) q A B h_loc_11024]
          have hw : eval x A / eval x B = w x := by
            rw [← hBA x hx hD]
            field_simp
          rw [hw, hqw x hx hD, mul_zero, zero_mul]
    rw [map_mul] at hgB
    have hg := (mul_eq_zero.1 hgB).resolve_right h_ne_zero_136
    rw [map_homogenized_sum_eq_eval (open_polynomial_morphism 𝒢 pb.gen) q A B h_ne_zero_136] at hg
    have hqz := (mul_eq_zero.1 hg).resolve_left (pow_ne_zero _ h_ne_zero_136)
    let Φ' : MvPolynomial ι ℂ →+* integralClosure (MvPolynomial (Fin d) ℂ) L :=
      (open_polynomial_morphism 𝒢 pb.gen).codRestrict (integralClosure (MvPolynomial (Fin d) ℂ) L) h_loc_20158
    have hz' : IsIntegral (integralClosure (MvPolynomial (Fin d) ℂ) L) z := by
      refine ⟨q.map Φ', hq.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      rw [Polynomial.eval_map] at hqz
      exact hqz
    exact isIntegral_trans z hz'
  have hgen : IsIntegral (MvPolynomial (Fin d) ℂ) pb.gen :=
    ⟨𝒢.eqn, h_monic_17, by rw [← Polynomial.aeval_def]; exact scaled_root_bound⟩
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin K (B := pb) hgen hzint
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨H₀, h_loc_107⟩ := hmem
  change Polynomial.aeval pb.gen H₀ = _ at h_loc_107
  have hdim : pb.dim = 𝒢.eqn.natDegree := by
    rw [← pb.natDegree_minpoly, stable_subspace_of_commuting_span, h_monic_17.natDegree_map]
  have hleft : Algebra.leftMulMatrix pb.basis pb.gen =
      (square_matrix_of_polynomial 𝒢.eqn pb.dim).map (algebraMap _ K) := by
    rw [PowerBasis.leftMulMatrix, pb.minpolyGen_eq, stable_subspace_of_commuting_span]
    ext i j
    simp only [square_matrix_of_polynomial, Matrix.map_apply, Matrix.of_apply, Polynomial.coeff_map]
    split_ifs <;> simp
  have hdisc : Algebra.discr K pb.basis = algebraMap _ K (polynomial_moment 𝒢.eqn pb.dim) := by
    rw [Algebra.discr_def, polynomial_moment, RingHom.map_det]
    congr 1
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply, pb.basis_eq_pow i, pb.basis_eq_pow j, ← pow_add,
      Algebra.trace_eq_matrix_trace pb.basis, map_pow, hleft, trace_map_pow]
  have hδ : ∀ s, eval s 𝒢.scaled_ball_mean_le_integral ≠ 0 → eval s (polynomial_moment 𝒢.eqn pb.dim) ≠ 0 := by
    intro s hs
    rw [map_trace_discriminant]
    exact trace_discriminant_ne_zero_of_separable (h_monic_17.map _) (by rw [h_monic_17.natDegree_map, hdim]) (hsep s hs)
  have h_loc_1568 : 𝒢.scaled_ball_mean_le_integral ∈ (Ideal.span {polynomial_moment 𝒢.eqn pb.dim}).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro s hs
    rw [MvPolynomial.mem_zeroLocus_iff] at hs
    by_contra hDs
    exact hδ s hDs (hs _ (Ideal.mem_span_singleton_self _))
  obtain ⟨k, hk⟩ := h_loc_1568
  obtain ⟨E, hE⟩ := Ideal.mem_span_singleton'.1 hk
  have hz' : z * algebraMap (MvPolynomial (Fin d) ℂ) L 𝒢.scaled_ball_mean_le_integral ^ k =
      Polynomial.aeval pb.gen (Polynomial.C E * H₀) := by
    rw [map_mul, Polynomial.aeval_C, h_loc_107, hdisc, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply, ← map_pow, ← hE, map_mul]
    ring
  refine ⟨(Polynomial.C E * H₀).eval₂ (aeval 𝒢.coord).toRingHom 𝒢.sep, k,
    fun x hx hD h_loc_11024 => ?_⟩
  have r₁ := (rep B).mul (⟨Polynomial.C E * H₀, 0, by simp, fun x _ _ => by simp⟩ :
    is_etale_polynomial_presentation P 𝒢 pb.gen (Polynomial.aeval pb.gen (Polynomial.C E * H₀))
      (fun x => chart_pair_evaluation (Polynomial.C E * H₀) (𝒢.exists_embedding_tensor_retraction x) (eval x 𝒢.sep)))
  have r₂ := (rep A).mul (is_etale_polynomial_presentation.etale_presentation_eval (P := P) (ℓ := pb.gen) (𝒢.scaled_ball_mean_le_integral ^ k))
  have heq : open_polynomial_morphism 𝒢 pb.gen B * Polynomial.aeval pb.gen (Polynomial.C E * H₀) =
      open_polynomial_morphism 𝒢 pb.gen A * algebraMap (MvPolynomial (Fin d) ℂ) L (𝒢.scaled_ball_mean_le_integral ^ k) := by
    rw [← hz', map_pow, hz]
    field_simp
  have hxe := is_etale_polynomial_presentation.etale_presentation_unique hF exists_det_difference_representation r₁ (r₂.congr heq.symm (fun _ _ _ => rfl)) x hx hD
  rw [eval_chart_pair]
  apply mul_left_cancel₀ h_loc_11024
  rw [hxe, map_pow, ← hBA x hx hD]
  ring

theorem integral_polynomial_identity : power_denominator_representation := by
  intro ι _ P h d 𝒢 hP hpres q w A B hq hqw hB hBA
  have h_irred_35 : Irreducible (𝒢.eqn.map (algebraMap (MvPolynomial (Fin d) ℂ)
      (FractionRing (MvPolynomial (Fin d) ℂ)))) :=
    (hpres.1.irreducible_iff_irreducible_map_fraction_map).1 hpres.2.1
  have := Fact.mk h_irred_35
  have : Module.Finite (FractionRing (MvPolynomial (Fin d) ℂ)) (AdjoinRoot (𝒢.eqn.map
      (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))))) :=
    (AdjoinRoot.powerBasis h_irred_35.ne_zero).finite
  refine separating_chart_fraction_field hP hpres (AdjoinRoot.powerBasis h_irred_35.ne_zero) ?_
    hq hqw hB hBA
  rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root h_irred_35.ne_zero,
    (hpres.1.map _).leadingCoeff]
  simp

end w_arith.AbelianHeights_1
