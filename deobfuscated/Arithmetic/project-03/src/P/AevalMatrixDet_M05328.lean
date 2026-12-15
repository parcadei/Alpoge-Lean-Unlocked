module
public import P.PolynomialValuationBound_M83000
public import P.ExistsSubstitutionDifference_M90376
public import P.ExistsEquivExtendingInjection_M92096
public import P.AevalWeightedSmul_M03437
public import P.ExistsEvalDetNeZeroOfLinearIndependent_M20874

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_coordinate_polynomial_condition

open MvPolynomial w_arith.V.EffectiveForm_1 Matrix Finset

section Transfer

variable {ι K S : Type} [Field K] [CommRing S] {w : ι → K} {x : ι → S}

theorem specialises_aeval_eq (hx : Specialises_1 w x) {G H : MvPolynomial ι ℤ} (h : aeval w G = aeval w H) :
    aeval x G = aeval x H := by
  have := hx (G - H) (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

theorem exists_integer_polynomial_of_mem_closure {a : K} (h : a ∈ Subring.closure (Set.range w)) :
    ∃ q : MvPolynomial ι ℤ, aeval w q = a := by
  have h' : a ∈ Algebra.adjoin ℤ (Set.range w) := by rw [Algebra.adjoin_int]; exact h
  rw [Algebra.adjoin_range_eq_range_aeval] at h'
  obtain ⟨q, hq⟩ := h'
  exact ⟨q, hq⟩

theorem exists_polynomial_inverse_under_specialization {F : MvPolynomial ι ℤ} (h : coordinate_family_relation w (aeval w F)) :
    ∃ q : MvPolynomial ι ℤ, ∀ {S : Type} [CommRing S] (x : ι → S), Specialises_1 w x → aeval x F * aeval x q = 1 := by
  obtain ⟨q, hq⟩ := exists_integer_polynomial_of_mem_closure h.2
  refine ⟨q, fun x hx => ?_⟩
  have := specialises_aeval_eq hx (G := F * q) (H := 1) (by rw [map_mul, hq, map_one, mul_inv_cancel₀ h.1])
  simpa using this

end Transfer

theorem aeval_matrix_det {ι R S n : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n]
    (x : ι → S) (M : n → n → MvPolynomial ι R) :
    aeval x (Matrix.of M).det = (Matrix.of fun i j => aeval x (M i j)).det := by
  rw [AlgHom.map_det]; rfl

theorem sum_fibers_mul_eq_sum {E S : Type} [Fintype E] [DecidableEq E] [CommRing S] {g : ℕ} (fr : Fin g → E) (a : Fin g → S)
    (F : E → S) : ∑ e, (∑ j, if fr j = e then a j else 0) * F e = ∑ j, a j * F (fr j) := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem independent_family_with_identity_minor {K L : Type} [Field K] {g r k : ℕ} (σ : Fin r ⊕ Fin k ≃ Fin g)
    (v : Fin g → L → K) (wed_100 : LinearIndependent K v) (M : Fin r → Fin g → K)
    (hM : ∀ i i', M i (σ (.inl i')) = if i = i' then 1 else 0) (c : K) (hc : c ≠ 0) :
    LinearIndependent K fun i l => c * ∑ j, M i j * v j l := by
  rw [Fintype.linearIndependent_iff] at wed_100 ⊢
  intro a ha i'
  have hsum : ∀ l, ∑ j, (c * ∑ i, a i * M i j) * v j l = ∑ i, a i * (c * ∑ j, M i j * v j l) := fun l => by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h1 : ∑ j, (c * ∑ i, a i * M i j) • v j = 0 := by
    funext l
    have := congr_fun ha l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    rw [hsum l, this]
  have h2 := wed_100 _ h1 (σ (.inl i'))
  simp only [hM, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
  exact (mul_eq_zero.1 h2).resolve_left hc

section invariant_pair_family

variable {𝒞 : Cone} {g r k : ℕ} {𝓗 : ConePolynomialSystem 𝒞 g} {σ : Fin r ⊕ Fin k ≃ Fin g} {ι K τ : Type} [Field K]
  [DecidableEq τ] {w : ι → K} (Λ : ConeTangentCoordinates 𝓗 σ w τ) {S : Type} [CommRing S] {x : ι → S}

include Λ in
theorem aeval_eq_zero_of_specialises (hx : Specialises_1 w x) : ∀ G ∈ 𝒞.I, aeval (x ∘ Λ.point) G = 0 := fun G hG => by
  rw [← aeval_rename]
  exact hx _ (by rw [aeval_rename]; exact Λ.relations G hG)

theorem homogeneous_opposite_map_specialization (hx : Specialises_1 w x) (t : τ) : ConePolynomialSystem.HomogeneousOppositeMap 𝒞 (x ∘ Λ.point) (x ∘ Λ.tangent t) := by
  intro G hG
  have := specialises_aeval_eq hx (G := ∑ l, X (Λ.tangent t l) * rename Λ.point (pderiv l G)) (H := 0)
    (by simpa [aeval_rename] using Λ.isTangent t G hG)
  simpa [aeval_rename] using this

theorem specialized_tangent_relation (hx : Specialises_1 w x) {a : 𝒞.θ}
    (exists_det_difference_representation : ∀ i t e, ∑ j, w (Λ.ν i j) * 𝓗.conjugate_dual_list_criterion (w ∘ Λ.point) a (w ∘ Λ.tangent t) (Λ.frame j) e = 0)
    (i : Fin r) (t : τ) (e : 𝓗.E) :
    ∑ j, x (Λ.ν i j) * 𝓗.conjugate_dual_list_criterion (x ∘ Λ.point) a (x ∘ Λ.tangent t) (Λ.frame j) e = 0 := by
  have := specialises_aeval_eq hx (G := ∑ j, X (Λ.ν i j) * ∑ c, rename Λ.point (𝓗.R a (Λ.frame j) e c) * X (Λ.tangent t (.inl c)))
    (H := 0) (by simpa [aeval_rename, ConePolynomialSystem.conjugate_dual_list_criterion] using exists_det_difference_representation i t e)
  simpa [aeval_rename, ConePolynomialSystem.conjugate_dual_list_criterion] using this

theorem specialization_preserves_int (hx : Specialises_1 w x) {i : ι} {n : ℤ} (h : w i = n) : x i = n := by
  simpa using specialises_aeval_eq hx (G := X i) (H := C n) (by simpa using h)

theorem witt_vector_eq_truncation_add_tail (hx : Specialises_1 w x) (i i' : Fin r) : x (Λ.ν i (σ (.inl i'))) = if i = i' then 1 else 0 := by
  have h := Λ.split i i'
  split_ifs at h ⊢
  · exact_mod_cast specialization_preserves_int hx (n := 1) (by simpa using h)
  · exact_mod_cast specialization_preserves_int hx (n := 0) (by simpa using h)

theorem specialized_target_eq_eval (hx : Specialises_1 w x) (q : (Fin g → 𝓗.E) × 𝒞.Φ) :
    x (Λ.target q) = aeval (x ∘ Λ.point) (𝓗.D q.1 * 𝒞.W q.2 ^ r) := by
  rw [← aeval_rename]
  simpa using specialises_aeval_eq hx (G := X (Λ.target q)) (H := rename Λ.point (𝓗.D q.1 * 𝒞.W q.2 ^ r))
    (by simpa [aeval_rename] using Λ.target_eq q)

theorem specialized_frame_matrix_identity (hx : Specialises_1 w x) (I : Fin k → 𝓗.E) :
    aeval (x ∘ Λ.point) (𝓗.D Λ.frame) ^ k * x (Λ.u I) = aeval (x ∘ Λ.point) (𝓗.D Λ.frame) *
      (Matrix.of fun i j => Sum.elim (fun i => x ∘ Λ.ν i)
        (fun i => 𝓗.exists_torsion_scalar_translate (x ∘ Λ.point) Λ.frame (I i)) i (σ j)).det := by
  have key : ∀ {S : Type} [CommRing S] (y : ι → S), aeval y ((rename Λ.point (𝓗.D Λ.frame)) ^ k * X (Λ.u I)) =
      aeval (y ∘ Λ.point) (𝓗.D Λ.frame) ^ k * y (Λ.u I) ∧
      aeval y (rename Λ.point (𝓗.D Λ.frame) * (Matrix.of fun i j => Sum.elim (fun i j => X (Λ.ν i j))
        (fun i j => rename Λ.point (𝓗.D (Function.update Λ.frame j (I i)))) i (σ j)).det) =
      aeval (y ∘ Λ.point) (𝓗.D Λ.frame) * (Matrix.of fun i j => Sum.elim (fun i => y ∘ Λ.ν i)
        (fun i => 𝓗.exists_torsion_scalar_translate (y ∘ Λ.point) Λ.frame (I i)) i (σ j)).det := by
    intro S _ y
    refine ⟨by simp [aeval_rename], ?_⟩
    rw [map_mul, aeval_matrix_det, aeval_rename]
    congr 2
    ext i j
    rcases i with i | i <;> simp [aeval_rename, ConePolynomialSystem.exists_torsion_scalar_translate]
  rw [← (key x).1, ← (key x).2]
  exact specialises_aeval_eq hx (by rw [(key w).1, (key w).2]; exact Λ.u_eq I)

end invariant_pair_family

section IndexedCoordinateData

variable {𝒞 : Cone} {g r k : ℕ} {𝓗 : ConePolynomialSystem 𝒞 g} {σ : Fin r ⊕ Fin k ≃ Fin g} {ι K τ : Type} [Field K]
  [DecidableEq τ] [Fintype τ] {w : ι → K} (Λ : ConeTangentCoordinates 𝓗 σ w τ) {p : ℕ} [Fact p.Prime]

theorem specialized_frame_determinant_identity [CharZero K] (hL : 𝓗.EquivariantRadialContraction) (hopen : 𝓗.parameter_solution_condition (w ∘ Λ.point)) {S : Type} [CommRing S] {x : ι → S}
    (hx : Specialises_1 w x) (E : Fin g → 𝓗.E) :
    aeval (x ∘ Λ.point) (𝓗.D Λ.frame) ^ g * aeval (x ∘ Λ.point) (𝓗.D E) = aeval (x ∘ Λ.point) (𝓗.D Λ.frame) *
      (Matrix.of fun i j => 𝓗.exists_torsion_scalar_translate (x ∘ Λ.point) Λ.frame (E i) j).det := by
  have key : ∀ {S : Type} [CommRing S] (y : ι → S),
      aeval y (rename Λ.point (𝓗.D Λ.frame) ^ g * rename Λ.point (𝓗.D E)) =
        aeval (y ∘ Λ.point) (𝓗.D Λ.frame) ^ g * aeval (y ∘ Λ.point) (𝓗.D E) ∧
      aeval y (rename Λ.point (𝓗.D Λ.frame) *
        (Matrix.of fun i j => rename Λ.point (𝓗.D (Function.update Λ.frame j (E i)))).det) =
        aeval (y ∘ Λ.point) (𝓗.D Λ.frame) * (Matrix.of fun i j => 𝓗.exists_torsion_scalar_translate (y ∘ Λ.point) Λ.frame (E i) j).det := by
    intro S _ y
    refine ⟨by simp [aeval_rename], ?_⟩
    rw [map_mul, aeval_matrix_det, aeval_rename]
    simp [aeval_rename, ConePolynomialSystem.exists_torsion_scalar_translate]
  rw [← (key x).1, ← (key x).2]
  exact specialises_aeval_eq hx (by rw [(key w).1, (key w).2]; exact (hL K _ hopen).1 Λ.frame E)

theorem witt_constraint_restriction {S : Type} [Field S] {x : ι → S} {δ : MvPolynomial ι ℤ → S}
    (hδ : ideal_derivation_condition p (number_field_absolute_value_condition_33.witt_constraint_polynomials w) x δ) :
    ideal_derivation_condition p 𝒞.I (x ∘ Λ.point) fun G => δ (rename Λ.point G) := by
  refine ⟨?_, fun G hG => hδ.2 _ ?_⟩
  · have h := hδ.1.comp (rename Λ.point : MvPolynomial _ ℤ →ₐ[ℤ] MvPolynomial ι ℤ).toRingHom
    have e : (aeval (x ∘ Λ.point) : MvPolynomial _ ℤ →ₐ[ℤ] S).toRingHom =
        (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom.comp (rename Λ.point).toRingHom :=
      RingHom.ext fun G => by simp [aeval_rename]
    rw [e]
    exact h
  · show aeval w (rename Λ.point G) = 0
    rw [aeval_rename]
    exact Λ.relations G hG

def row (P : 𝓗.LabeledAffineCoefficients (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) (ξ : 𝒞.θ → MvPolynomial ι ℤ) (h_arg_11768 : MvPolynomial ι ℤ) (f₀ : 𝒞.Φ)
    (l : P.Label) (i : Fin r) : MvPolynomial ι (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) :=
  MvPolynomial.map (algebraMap ℤ _) h_arg_11768 ^ p * ∑ j, X (Λ.ν i j) ^ p * (rename Λ.point (P.const l f₀ (Λ.frame j)) +
    ∑ c, rename Λ.point (P.lin l f₀ (Λ.frame j) c) * MvPolynomial.map (algebraMap ℤ _) (ξ c))

theorem aeval_labeled_affine_coefficients (P : 𝓗.LabeledAffineCoefficients (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) (ξ : 𝒞.θ → MvPolynomial ι ℤ) (h_arg_11768 : MvPolynomial ι ℤ)
    (f₀ : 𝒞.Φ) (l : P.Label) (i : Fin r) {S : Type} [CommRing S] [Algebra (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : ι → S) :
    aeval x (row Λ P ξ h_arg_11768 f₀ l i) = aeval x h_arg_11768 ^ p *
      ∑ j, x (Λ.ν i j) ^ p * P.value_1 (x ∘ Λ.point) (fun c => aeval x (ξ c)) l f₀ (Λ.frame j) := by
  simp [row, ConePolynomialSystem.LabeledAffineCoefficients.value_1, aeval_rename, aeval_map_algebraMap]

theorem specialization_of_dual_relations (P : 𝓗.LabeledAffineCoefficients (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) (ξ : 𝒞.θ → MvPolynomial ι ℤ) (f₀ : 𝒞.Φ) {a₀ : 𝒞.θ}
    (exists_det_difference_representation : ∀ i t e, ∑ j, w (Λ.ν i j) * 𝓗.conjugate_dual_list_criterion (w ∘ Λ.point) a₀ (w ∘ Λ.tangent t) (Λ.frame j) e = 0)
    {S : Type} [Field S] [Algebra (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) S] {x : ι → S} {δ : MvPolynomial ι ℤ → S}
    (hx : Specialises_1 w x) (h_loc_11455 : P.FrobeniusEulerRelations p (x ∘ Λ.point))
    (hu : IsUnit (x (Λ.point (.inl a₀)) * aeval (x ∘ Λ.point) (𝒞.W f₀ * 𝓗.D Λ.frame)))
    (hξ : ∀ c, δ (X (Λ.point (.inl c))) =
      aeval x (ξ c) + ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p)
    (l : P.Label) (i : Fin r) :
    ∑ j, x (Λ.ν i j) ^ p * P.value_1 (x ∘ Λ.point) (fun c => aeval x (ξ c)) l f₀ (Λ.frame j) =
      ∑ j, x (Λ.ν i j) ^ p * P.value_1 (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) l f₀ (Λ.frame j) := by
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
  have exists_chain_preimage : ∀ t, ∑ j, x (Λ.ν i j) ^ p *
      ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) * x (Λ.tangent t (.inl c)) ^ p = 0 := by
    intro t
    have h := h_loc_11455.flat (x ∘ Λ.tangent t) (homogeneous_opposite_map_specialization Λ hx t) a₀ f₀ Λ.frame hu
      (fun e => ∑ j, if Λ.frame j = e then x (Λ.ν i j) else 0)
      (fun e' => by rw [sum_fibers_mul_eq_sum]; exact specialized_tangent_relation Λ hx exists_det_difference_representation i t e') l
    have hz : ∀ e, (∑ j, if Λ.frame j = e then x (Λ.ν i j) else 0) ^ p =
        ∑ j, if Λ.frame j = e then x (Λ.ν i j) ^ p else 0 := fun e => by
      rw [sum_pow_char]
      exact Finset.sum_congr rfl fun j _ => by
        split_ifs
        · rfl
        · exact zero_pow (Fact.out : p.Prime).ne_zero
    simp only [hz, mul_assoc, ← Finset.mul_sum] at h
    rw [sum_fibers_mul_eq_sum] at h
    exact h
  have house_zero_2 : ∑ j, x (Λ.ν i j) ^ p * ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) *
      ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p = 0 := by
    have e : ∀ j, x (Λ.ν i j) ^ p * ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) *
        ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p =
        ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * (x (Λ.ν i j) ^ p *
          ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) * x (Λ.tangent t (.inl c)) ^ p) := fun j => by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, exists_chain_preimage]
  rw [show (fun c => δ (X (Λ.point (.inl c)))) = fun c => aeval x (ξ c) +
      ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p from funext hξ]
  simp only [ConePolynomialSystem.LabeledAffineCoefficients.value_1, mul_add, Finset.sum_add_distrib]
  rw [house_zero_2, add_zero]

end IndexedCoordinateData

theorem characteristic_p_frame_relation (hB : has_gauss_bound) {S : Type} [Field S] (O : ValuationSubring S) {r k g : ℕ}
    (σ : Fin r ⊕ Fin k ≃ Fin g) {ArithmeticCompatibility determinant_product_equations : Type} (p : ℕ) [Fact p.Prime] [CharP S p] (V reduction_coefficient : ArithmeticCompatibility → determinant_product_equations → S)
    (fr E : Fin g → determinant_product_equations) (nu : Fin r → Fin g → S) (coord : determinant_product_equations → Fin g → S) (U : (Fin k → determinant_product_equations) → S)
    (W₀ CompatibleLieCongruences fin_200 D₀ h_loc_19502 h_le_8336 T β : S) (col : Fin r → ArithmeticCompatibility) (ThetaAdditionLaw : Fin r → Fin r → S)
    (hW : W₀ * fin_200 = 1) (hD : D₀ * h_loc_19502 = 1) (h_loc_4251 : ∀ l e, CompatibleLieCongruences ^ p * V l e = W₀ ^ p * reduction_coefficient l e)
    (hR : ∀ i i', ThetaAdditionLaw i i' = fin_200 ^ p * ∑ j, nu i j ^ p * V (col i') (fr j))
    (h_loc_23588 : ∀ l e, D₀ ^ p * reduction_coefficient l e = ∑ j, coord e j ^ p * reduction_coefficient l (fr j))
    (noe_100 : ∀ l e, O.valuation (reduction_coefficient l e) ≤ O.valuation β)
    (h_loc_11455 : D₀ ^ g * h_le_8336 = D₀ * (Matrix.of fun i j => coord (E i) j).det)
    (hu : ∀ I, D₀ ^ k * U I = D₀ * (Matrix.of fun i j => Sum.elim nu (fun i => coord (I i)) i (σ j)).det)
    (hT : T = h_le_8336 * CompatibleLieCongruences ^ r) :
    ∃ I : Fin k → determinant_product_equations, O.valuation ((Matrix.of ThetaAdditionLaw).det * T ^ p) ≤ O.valuation (U I ^ p * β ^ r) := by
  have hWp : (W₀ * fin_200) ^ p = 1 := by rw [hW, one_pow]
  have h_loc_6066 : (D₀ * h_loc_19502) ^ p = 1 := by rw [hD, one_pow]
  have h_loc_2606 : (D₀ * h_loc_19502) ^ g = 1 := by rw [hD, one_pow]
  have h_loc_18474 : (D₀ * h_loc_19502) ^ k = 1 := by rw [hD, one_pow]
  have h_loc_16502 : ∀ l e, fin_200 ^ p * CompatibleLieCongruences ^ p * V l e = reduction_coefficient l e := fun l e => by
    linear_combination fin_200 ^ p * h_loc_4251 l e + reduction_coefficient l e * hWp
  have frob : ∀ {n : Type} [Fintype n] [DecidableEq n] (M : n → n → S),
      (Matrix.of fun i j => M i j ^ p).det = (Matrix.of M).det ^ p := fun M => by
    calc (Matrix.of fun i j => M i j ^ p).det = ((frobenius S p).mapMatrix (Matrix.of M)).det := by
          congr 1
      _ = frobenius S p (Matrix.of M).det := (RingHom.map_det _ _).symm
      _ = _ := frobenius_def _ _
  let A : Fin r → Fin g → S := fun i j => reduction_coefficient (col i) (fr j)
  let ν' : Fin r → Fin g → S := fun i j => nu i j ^ p
  let h : Fin g → Fin g → S := fun j' j => (h_loc_19502 * coord (E j') j) ^ p
  have h_loc_8034 : ∀ i e, A i ⬝ᵥ h e = reduction_coefficient (col i) (E e) := by
    intro i e
    simp only [A, h, dotProduct, mul_pow]
    have := h_loc_23588 (col i) (E e)
    calc ∑ j, reduction_coefficient (col i) (fr j) * (h_loc_19502 ^ p * coord (E e) j ^ p) =
          h_loc_19502 ^ p * ∑ j, coord (E e) j ^ p * reduction_coefficient (col i) (fr j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = reduction_coefficient (col i) (E e) := by rw [← this]; linear_combination reduction_coefficient (col i) (E e) * h_loc_6066
  obtain ⟨E₂, h_loc_11752⟩ := hB S O r k g σ ν' A h β fun i e => by rw [h_loc_8034]; exact noe_100 _ _
  refine ⟨E ∘ E₂, ?_⟩
  have h_loc_13146 : (Matrix.of h).det = (h_loc_19502 * h_le_8336) ^ p := by
    rw [show Matrix.of h = Matrix.of fun j' j => (h_loc_19502 * coord (E j') j) ^ p from rfl, frob]
    congr 1
    have := det_mul_column (fun _ : Fin g => h_loc_19502) (Matrix.of fun i j => coord (E i) j)
    simp only [of_apply] at this
    rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    linear_combination (-h_loc_19502 ^ (g + 1)) * h_loc_11455 - h_loc_19502 ^ g * (Matrix.of fun i j => coord (E i) j).det * hD +
      h_loc_19502 * h_le_8336 * h_loc_2606
  have h_loc_6688 : (Matrix.of fun i j => Sum.elim ν' (h ∘ E₂) i (σ j)).det = (h_loc_19502 * U (E ∘ E₂)) ^ p := by
    have e1 : (Matrix.of fun i j => Sum.elim ν' (h ∘ E₂) i (σ j)) = Matrix.of fun i j =>
        (Sum.elim (fun _ => (1 : S)) (fun _ => h_loc_19502) i *
          Sum.elim nu (fun i => coord ((E ∘ E₂) i)) i (σ j)) ^ p := by
      ext i j; rcases i with i | i <;> simp [ν', h]
    rw [e1, frob]
    congr 1
    have := det_mul_column (Sum.elim (fun _ => (1 : S)) (fun _ : Fin k => h_loc_19502))
      (Matrix.of fun i j => Sum.elim nu (fun i => coord ((E ∘ E₂) i)) i (σ j))
    simp only [of_apply] at this
    rw [this, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    linear_combination (-h_loc_19502 ^ (k + 1)) * hu (E ∘ E₂) -
      h_loc_19502 ^ k * (Matrix.of fun i j => Sum.elim nu (fun i => coord ((E ∘ E₂) i)) i (σ j)).det * hD +
      h_loc_19502 * U (E ∘ E₂) * h_loc_18474
  have hN : (CompatibleLieCongruences ^ p) ^ r * (Matrix.of ThetaAdditionLaw).det = (Matrix.of fun i i' => A i ⬝ᵥ ν' i').det := by
    rw [← det_transpose (Matrix.of fun i i' => A i ⬝ᵥ ν' i')]
    have := det_mul_column (fun _ : Fin r => CompatibleLieCongruences ^ p) (Matrix.of ThetaAdditionLaw)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    rw [← this]
    congr 1
    ext i i'
    simp only [of_apply, transpose_apply, hR, A, ν', dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← h_loc_16502]; ring
  have lhs : (Matrix.of ThetaAdditionLaw).det * T ^ p =
      D₀ ^ p * ((Matrix.of h).det * (Matrix.of fun i i' => A i ⬝ᵥ ν' i').det) := by
    rw [h_loc_13146, ← hN, hT]
    linear_combination (-((CompatibleLieCongruences ^ p) ^ r * (Matrix.of ThetaAdditionLaw).det * h_le_8336 ^ p)) * h_loc_6066
  have rhs : U (E ∘ E₂) ^ p * β ^ r =
      D₀ ^ p * (β ^ r * (Matrix.of fun i j => Sum.elim ν' (h ∘ E₂) i (σ j)).det) := by
    rw [h_loc_6688]
    linear_combination (-(U (E ∘ E₂) ^ p * β ^ r)) * h_loc_6066
  rw [lhs, rhs, map_mul, map_mul]
  exact mul_le_mul' le_rfl h_loc_11752

theorem directional_valuation_bound_of_top (hA : finite_matrix_estimate_6) (hB : has_gauss_bound) (hK : valued_polynomial_condition_12) (hC : polynomial_valuation_bound_8)
    (hM : polynomial_valuation_bound) (hN : valuative_polynomial_condition_6) : weighted_index_of_valuation_comparison := by
  intro blo_104 𝒞 g r k b s 𝓗 σ ι K τ _ _ _ _ w Λ hL hcol p _ hp d z hz
  obtain ⟨P, hwt, h_loc_23921, hrank⟩ := hcol p hp
  obtain ⟨ξ, hξ⟩ := hA blo_104 𝒞 g r k 𝓗 σ ι K τ w Λ p
  obtain ⟨a₀, ha₀, exists_det_difference_representation⟩ := Λ.kernel
  obtain ⟨α, f₀, hunit⟩ := Λ.units
  rw [← aeval_rename] at hunit
  obtain ⟨q, hq⟩ := exists_polynomial_inverse_under_specialization hunit
  have hq' : ∀ {S : Type} [CommRing S] (x : ι → S), Specialises_1 w x →
      aeval (x ∘ Λ.point) (𝓗.U α) * aeval (x ∘ Λ.point) (𝒞.W f₀) * aeval (x ∘ Λ.point) (𝓗.D Λ.frame) *
        aeval x q = 1 := by
    intro S _ x hx
    have h := hq x hx
    simp only [map_mul, aeval_rename] at h
    exact h
  obtain ⟨h_arg_11768, hW⟩ : ∃ matrix_pair_compatible_1 : MvPolynomial ι ℤ, ∀ {S : Type} [CommRing S] (x : ι → S), Specialises_1 w x →
      aeval (x ∘ Λ.point) (𝒞.W f₀) * aeval x matrix_pair_compatible_1 = 1 :=
    ⟨rename Λ.point (𝓗.U α * 𝓗.D Λ.frame) * q, by
      intro S _ x hx; simp only [map_mul, aeval_rename]; linear_combination hq' x hx⟩
  obtain ⟨h_loc_9331, hD⟩ : ∃ Isr_100 : MvPolynomial ι ℤ, ∀ {S : Type} [CommRing S] (x : ι → S), Specialises_1 w x →
      aeval (x ∘ Λ.point) (𝓗.D Λ.frame) * aeval x Isr_100 = 1 :=
    ⟨rename Λ.point (𝓗.U α * 𝒞.W f₀) * q, by
      intro S _ x hx; simp only [map_mul, aeval_rename]; linear_combination hq' x hx⟩
  have hopen : ∀ {S : Type} [CommRing S] (x : ι → S), Specialises_1 w x → 𝓗.parameter_solution_condition (x ∘ Λ.point) := by
    intro S _ x hx
    exact ⟨aeval_eq_zero_of_specialises Λ hx, α, IsUnit.of_mul_eq_one
      (aeval (x ∘ Λ.point) (𝒞.W f₀) * aeval (x ∘ Λ.point) (𝓗.D Λ.frame) * aeval x q)
      (by linear_combination hq' x hx)⟩
  have h_loc_2169 : 𝓗.parameter_solution_condition (w ∘ Λ.point) := hopen w fun _ h => h
  have eva_108 : ∀ j, aeval (z j ∘ Λ.point) (𝒞.W f₀ * 𝓗.D Λ.frame) ≠ 0 := by
    intro j h0
    have h1 := hq' (z j) (hz j)
    rw [map_mul] at h0
    have h2 : aeval (z j ∘ Λ.point) (𝓗.U α) * aeval (z j ∘ Λ.point) (𝒞.W f₀) * aeval (z j ∘ Λ.point) (𝓗.D Λ.frame) *
        aeval (z j) q = 0 := by
      linear_combination (aeval (z j ∘ Λ.point) (𝓗.U α) * aeval (z j) q) * h0
    exact one_ne_zero (h1.symm.trans h2)
  have hli : ∀ j, LinearIndependent (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) fun i l => aeval (z j) (row Λ P ξ h_arg_11768 f₀ l i) := by
    intro j
    have h := independent_family_with_identity_minor σ _
      (hrank (z j ∘ Λ.point) (hopen _ (hz j)) f₀ Λ.frame (eva_108 j) fun c => aeval (z j) (ξ c))
      (fun i j' => z j (Λ.ν i j') ^ p)
      (fun i i' => by
        simp only [witt_vector_eq_truncation_add_tail Λ (hz j)]
        split_ifs <;> simp [(Fact.out : p.Prime).ne_zero])
      (aeval (z j) h_arg_11768 ^ p) (pow_ne_zero _ (right_ne_zero_of_mul_eq_one (hW (z j) (hz j))))
    convert h using 1
    funext i l
    exact aeval_labeled_affine_coefficients Λ P ξ h_arg_11768 f₀ l i (z j)
  choose col hcol using fun j => hN _ _ r _ (hli j)
  have heval : ∀ j (F : MvPolynomial ι (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)), eval (z j) F = aeval (z j) F := fun j F => rfl
  obtain ⟨lam, homogeneous_pred⟩ := hM _ ι d (fun j => (Matrix.of fun i i' => row Λ P ξ h_arg_11768 f₀ (col j i') i).det) z
    fun j => by rw [heval, aeval_matrix_det]; exact hcol j
  refine ⟨∑ j', C (lam j') * (Matrix.of fun i i' => row Λ P ξ h_arg_11768 f₀ (col j' i') i).det,
    fun j => by rw [← heval]; exact homogeneous_pred j, ?_⟩
  intro S _ _ O x δ a hx hδ hint exists_uniform_fixed_space_bounds
  obtain ⟨E, f⟩ := exists_uniform_fixed_space_bounds
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
  have h_loc_14253 := witt_constraint_restriction Λ hδ
  have h_loc_11455 := h_loc_23921 S (x ∘ Λ.point) (hopen x hx)
  have h_loc_2015 := hξ S x δ (CharP.cast_eq_zero S p) hx hδ
  have hu : IsUnit (x (Λ.point (.inl a₀)) * aeval (x ∘ Λ.point) (𝒞.W f₀ * 𝓗.D Λ.frame)) := by
    rw [specialization_preserves_int hx (n := 1) (by simpa using ha₀)]
    refine IsUnit.of_mul_eq_one (aeval (x ∘ Λ.point) (𝓗.U α) * aeval x q) ?_
    simp only [map_mul, Int.cast_one, one_mul]
    linear_combination hq' x hx
  have noe_100 := hC 𝒞 g 𝓗 b p P hwt S O (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) a (aeval_eq_zero_of_specialises Λ hx)
    h_loc_11455.euler hint
  have key : ∀ j, ∃ I : Fin k → 𝓗.E, O.valuation
      ((Matrix.of fun i i' => aeval x (row Λ P ξ h_arg_11768 f₀ (col j i') i)).det * x (Λ.target (E, f)) ^ p) ≤
      O.valuation (x (Λ.u I) ^ p * (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r) := fun j =>
    characteristic_p_frame_relation hB O σ p
      (fun l e => P.value_1 (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) l f₀ e)
      (fun l e => P.value_1 (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) l f e)
      Λ.frame E (fun i j => x (Λ.ν i j)) (𝓗.exists_torsion_scalar_translate (x ∘ Λ.point) Λ.frame) (fun I => x (Λ.u I))
      (aeval (x ∘ Λ.point) (𝒞.W f₀)) (aeval (x ∘ Λ.point) (𝒞.W f)) (aeval x h_arg_11768)
      (aeval (x ∘ Λ.point) (𝓗.D Λ.frame)) (aeval x h_loc_9331) (aeval (x ∘ Λ.point) (𝓗.D E)) (x (Λ.target (E, f)))
      (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) (col j)
      (fun i i' => aeval x (row Λ P ξ h_arg_11768 f₀ (col j i') i)) (hW x hx) (hD x hx)
      (fun l e => by simpa only [rename_X] using h_loc_11455.cross _ h_loc_14253 l f₀ f e)
      (fun i i' => by rw [aeval_labeled_affine_coefficients, specialization_of_dual_relations Λ P ξ f₀ exists_det_difference_representation hx h_loc_11455 hu h_loc_2015])
      (fun l e => h_loc_11455.cramer _ l f e Λ.frame) (fun l e => noe_100 l f e) (specialized_frame_determinant_identity Λ hL h_loc_2169 hx E)
      (specialized_frame_matrix_identity Λ hx) (by rw [specialized_target_eq_eval Λ hx]; simp)
  choose I hI using key
  have hβ : (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r =
      x (Λ.point (.inl a)) ^ (p * (r * (𝒞.k₁ + 1)) + r * b) := by
    rw [← pow_mul]; congr 1; ring
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact ⟨Λ.frame ∘ σ ∘ .inr, by simp⟩
  · obtain ⟨j₀, -, degree_budget⟩ := Finset.exists_max_image Finset.univ
      (fun j => O.valuation (x (Λ.u (I j)) ^ p * (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r))
      ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    refine ⟨I j₀, ?_⟩
    simp only [Function.comp_apply, ← hβ]
    rw [map_sum, Finset.sum_mul]
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul (aeval x), aeval_C, mul_assoc, Valuation.map_mul, aeval_matrix_det]
    calc _ ≤ 1 * O.valuation (x (Λ.u (I j)) ^ p * (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r) :=
          mul_le_mul' (hK p S O (lam j)) (hI j)
      _ ≤ _ := by rw [one_mul]; exact degree_budget j (Finset.mem_univ _)

end w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_coordinate_polynomial_condition

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion

public theorem number_field_coordinate_bound_2 : weighted_index_of_valuation_comparison :=
  cone_coordinate_polynomial_condition.directional_valuation_bound_of_top cone_coordinate_polynomial_condition.finite_matrix_estimate_holds cone_coordinate_polynomial_condition.gauss_bound cone_coordinate_polynomial_condition.valued_polynomial_condition_holds_2
    cone_coordinate_polynomial_condition.polynomial_valuation_estimate_6 cone_coordinate_polynomial_condition.affine_combination_derivation cone_coordinate_polynomial_condition.exists_eval_det_ne_zero_of_linear_independent

end w_arith.AbelianHeights_1.GradedOperatorExpansion
