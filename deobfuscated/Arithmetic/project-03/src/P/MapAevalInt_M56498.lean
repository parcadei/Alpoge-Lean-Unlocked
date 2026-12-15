import P.ReducedPeriodMatrix_M04187
import P.MulPowLeOfMulLe_M16000

noncomputable section
namespace w_arith.V.number_field_polynomial_2.integral_extension_condition_50
open MvPolynomial NumberField Module w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1
open Fintype (card)

variable {γ σ : Type} {s r : ℕ}

theorem map_nested_polynomial_eval {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (c : γ → S)
    (x : Fin s → S) (Θ : S) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    φ (eval_polynomial_mv_polynomial c x Θ W) = eval_polynomial_mv_polynomial (φ ∘ c) (φ ∘ x) (φ Θ) W := by
  rw [eval_polynomial_mv_polynomial, eval_polynomial_mv_polynomial, Polynomial.hom_eval₂]
  congr 1
  ext i
  · simp [eval_nested_mv_polynomial]
  · cases i <;> simp [eval_nested_mv_polynomial]

theorem fiber_sum_eq_linear_combination [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.finsum_over_fiber_eq_base_add_ite c t ϑ z f = ∑ k, z k * 𝒮.finsum_over_fiber_eq_base_add_ite c t ϑ (Pi.single k 1) f := by
  simp only [MonicPolynomialSystem.finsum_over_fiber_eq_base_add_ite, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem evaluation_eq_sum_single [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution c t ϑ z l = ∑ k, z k * 𝒮.extended_substitution c t ϑ (Pi.single k 1) l := by
  simp only [MonicPolynomialSystem.extended_substitution, fiber_sum_eq_linear_combination 𝒮 c t ϑ z, Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]

theorem extended_substitution_sum_smul [Fintype γ] [DecidableEq γ] {S κ : Type} [Field S] [Fintype κ] (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (a : κ → S) (Z : κ → γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution c t ϑ (∑ τ, a τ • Z τ) l = ∑ τ, a τ * 𝒮.extended_substitution c t ϑ (Z τ) l := by
  have e : ∀ τ, 𝒮.extended_substitution c t ϑ (Z τ) l = ∑ k, Z τ k * 𝒮.extended_substitution c t ϑ (Pi.single k 1) l := fun τ =>
    evaluation_eq_sum_single 𝒮 c t ϑ (Z τ) l
  rw [evaluation_eq_sum_single]
  simp only [e, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem map_extended_substitution [Fintype γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    φ (𝒮.extended_substitution c t ϑ z l) = 𝒮.extended_substitution (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ z) l := by
  simp [MonicPolynomialSystem.extended_substitution, MonicPolynomialSystem.finsum_over_fiber_eq_base_add_ite, map_div₀, map_sub, map_mul, map_sum, map_nested_polynomial_eval]

theorem map_generator_bound {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) :
    φ (𝒮.exists_geometric_bound_of_generators c t ϑ l) = 𝒮.exists_geometric_bound_of_generators (φ ∘ c) (φ ∘ t) (φ ϑ) l := by
  simp [MonicPolynomialSystem.exists_geometric_bound_of_generators, map_div₀, map_nested_polynomial_eval]

theorem regular_map {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (h : 𝒮.Regular_1 c t ϑ) : 𝒮.Regular_1 (φ ∘ c) (φ ∘ t) (φ ϑ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun l => ?_⟩
  · rw [← map_nested_polynomial_eval, h1, map_zero]
  · rw [← map_nested_polynomial_eval]; exact (map_ne_zero φ).2 h2
  · rw [← map_generator_bound]; exact (map_ne_zero φ).2 (h3 l)

theorem ring_hom_comp_single_one [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (k : γ ⊕ Fin s) :
    φ ∘ (Pi.single k 1 : γ ⊕ Fin s → S) = Pi.single k 1 := by
  funext x
  by_cases hx : x = k
  · subst hx; simp
  · simp [hx]

theorem extended_substitution_expand [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) (u : γ → S) (v : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution c t ϑ (Sum.elim u v) l = ∑ k, u k * 𝒮.extended_substitution c t ϑ (Pi.single (.inl k) 1) l +
      ∑ j, v j * 𝒮.extended_substitution c t ϑ (Pi.single (.inr j) 1) l := by
  rw [evaluation_eq_sum_single, Fintype.sum_sum_type]
  rfl

theorem scaled_minor_formula [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) :
    𝒮.row_100 c t ϑ I = (Matrix.of fun j i => 𝒮.extended_substitution c t ϑ (Pi.single (.inr j) 1) (I i)).det := by
  unfold MonicPolynomialSystem.row_100
  congr 1
  ext j i
  rw [Matrix.of_apply, Matrix.of_apply, extended_substitution_expand]
  simp [Pi.single_apply]

theorem extended_substitution_single [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S')
    (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S) (k : γ ⊕ Fin s) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution (φ ∘ c) (φ ∘ t) (φ ϑ) (Pi.single k 1) l = φ (𝒮.extended_substitution c t ϑ (Pi.single k 1) l) := by
  rw [map_extended_substitution, ring_hom_comp_single_one]

theorem map_aeval_int {ι S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (f : ι → S)
    (P : MvPolynomial ι ℤ) : φ (aeval f P) = aeval (φ ∘ f) P := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem derivation_coefficient_det_map [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S')
    (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) :
    𝒮.row_100 (φ ∘ c) (φ ∘ t) (φ ϑ) I = φ (𝒮.row_100 c t ϑ I) := by
  rw [scaled_minor_formula, scaled_minor_formula, RingHom.map_det]
  congr 1
  ext j i
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, extended_substitution_single]

theorem exists_separating_vector_over_base [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) {I : Fin s → σ ⊕ Fin r} (hI : 𝒮.row_100 c t ϑ I ≠ 0) (u : γ → S) :
    ∃ y : Fin s → S, ∀ j, 𝒮.extended_substitution c t ϑ (Sum.elim u y) (I j) = 0 := by
  set M : Matrix (Fin s) (Fin s) S := Matrix.of fun j i => 𝒮.extended_substitution c t ϑ (Pi.single (.inr j) 1) (I i) with hM
  have dif_105 : M.det ≠ 0 := by rw [hM, ← scaled_minor_formula]; exact hI
  set g : Fin s → S := fun i => ∑ k, u k * 𝒮.extended_substitution c t ϑ (Pi.single (.inl k) 1) (I i) with hg
  refine ⟨Matrix.vecMul (-g) M⁻¹, fun j => ?_⟩
  have hy : Matrix.vecMul (Matrix.vecMul (-g) M⁻¹) M = -g := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 dif_105), Matrix.vecMul_one]
  have h2 : ∑ j', Matrix.vecMul (-g) M⁻¹ j' * 𝒮.extended_substitution c t ϑ (Pi.single (.inr j') 1) (I j) = -g j := by
    exact congrFun hy j
  rw [extended_substitution_expand, h2, hg]
  exact add_neg_cancel _

theorem extended_substitution_formula [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) {I : Fin s → σ ⊕ Fin r} (hI : 𝒮.row_100 c t ϑ I ≠ 0) {u : γ → S} {y y' : Fin s → S}
    (h : ∀ j, 𝒮.extended_substitution c t ϑ (Sum.elim u y) (I j) = 𝒮.extended_substitution c t ϑ (Sum.elim u y') (I j)) : y = y' := by
  set M : Matrix (Fin s) (Fin s) S := Matrix.of fun j i => 𝒮.extended_substitution c t ϑ (Pi.single (.inr j) 1) (I i) with hM
  have dif_105 : M.det ≠ 0 := by rw [hM, ← scaled_minor_formula]; exact hI
  have hdiff : Matrix.vecMul (y - y') M = 0 := by
    funext i
    have h1 := h i
    rw [extended_substitution_expand, extended_substitution_expand] at h1
    simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, hM,
      Matrix.of_apply]
    linear_combination h1
  have h2 := congrArg (fun x => Matrix.vecMul x M⁻¹) hdiff
  simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 dif_105), Matrix.vecMul_one,
    Matrix.zero_vecMul] at h2
  exact sub_eq_zero.1 h2

theorem monic_system_indexed_substitution [Fintype γ] [DecidableEq γ] [Fintype σ] [DecidableEq σ] {S κ : Type} [Field S] [Fintype κ]
    (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (a : κ → S) (u : κ → γ → S) (h : ∀ τ, 𝒮.integral_parameter_condition ρ c t ϑ (u τ)) :
    𝒮.integral_parameter_condition ρ c t ϑ (∑ τ, a τ • u τ) := by
  intro i
  have e : Sum.elim (∑ τ, a τ • u τ) (0 : Fin s → S) = ∑ τ, a τ • Sum.elim (u τ) 0 := by
    funext k
    cases k <;> simp [Finset.sum_apply]
  simp only [e, extended_substitution_sum_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun τ _ => ?_
  have h' := h τ i
  calc ∑ l, aeval (𝒮.exists_geometric_bound_of_generators c t ϑ) (pderiv l (ρ i)) * (𝒮.exists_geometric_bound_of_generators c t ϑ l * (a τ * 𝒮.extended_substitution c t ϑ (Sum.elim (u τ) 0) l))
      = a τ * ∑ l, aeval (𝒮.exists_geometric_bound_of_generators c t ϑ) (pderiv l (ρ i)) * (𝒮.exists_geometric_bound_of_generators c t ϑ l *
          𝒮.extended_substitution c t ϑ (Sum.elim (u τ) 0) l) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [h', mul_zero]

theorem monic_system_coordinate_substitution [Fintype γ] [Fintype σ] [DecidableEq σ] {S S' : Type} [Field S] [Field S']
    (φ : S →+* S') (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S)
    (t : Fin s → S) (ϑ : S) (u : γ → S) (h : 𝒮.integral_parameter_condition ρ (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ u)) :
    𝒮.integral_parameter_condition ρ c t ϑ u := by
  intro i
  apply φ.injective
  rw [map_zero, ← h i, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : 𝒮.exists_geometric_bound_of_generators (φ ∘ c) (φ ∘ t) (φ ϑ) = φ ∘ 𝒮.exists_geometric_bound_of_generators c t ϑ := funext fun l => (map_generator_bound φ 𝒮 c t ϑ l).symm
  have hz : Sum.elim (φ ∘ u) (0 : Fin s → S') = φ ∘ Sum.elim u 0 := by
    funext k
    cases k <;> simp
  rw [hc, hz, ← map_extended_substitution, map_mul, map_mul, map_aeval_int]
  rfl


section NumberFieldNorm_2
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

omit [NumberField F] in
theorem map_int_trace_eq_sum_embeddings (φ : F →+* ℂ) {x : E} {m : ℤ} (hm : (m : ℚ) = Algebra.trace ℚ E x) :
    φ (m : F) = ∑ τ : E →ₐ[ℚ] ℂ, τ x := by
  rw [map_intCast, ← trace_eq_sum_embeddings ℂ (K := ℚ) (L := E) (x := x), ← hm, map_intCast]

theorem monic_system_conjugate_relations [Fintype γ] [DecidableEq γ] [Fintype σ] [DecidableEq σ]
    (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) {n : ℕ}
    {z : Fin (card σ) → γ → E}
    {q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) E}
    {t₀ : Fin s → E} {h_loc_18741 : E} (hW : 𝒮.indexed_polynomial_family_parameter_condition ρ (algebraMap ℚ E ∘ c) n z q t₀ h_loc_18741) (i : Fin (card σ)) (a : E)
    {z' : γ → ℤ} (hz' : ∀ k, (z' k : ℚ) = Algebra.trace ℚ E (a * z i k)) {t : Fin s → F} {ϑ : F}
    (hreg : 𝒮.Regular_1 (algebraMap ℚ F ∘ c) t ϑ) (φ : F →+* ℂ) :
    𝒮.integral_parameter_condition ρ (algebraMap ℚ F ∘ c) t ϑ (fun k => (z' k : F)) ∧ ∀ (I : Fin s → σ ⊕ Fin r) (v : Fin s → F),
      𝒮.row_100 (algebraMap ℚ F ∘ c) t ϑ I ≠ 0 →
      (∀ j, 𝒮.extended_substitution (algebraMap ℚ F ∘ c) t ϑ (Sum.elim (fun k => (z' k : F)) v) (I j) = 0) → ∀ l,
      ∃ u : (E →ₐ[ℚ] ℂ) → ℂ, φ (𝒮.extended_substitution (algebraMap ℚ F ∘ c) t ϑ (Sum.elim (fun k => (z' k : F)) v) l) =
        ∑ τ, τ a * u τ ∧ ∀ τ : E →ₐ[ℚ] ℂ, u τ ^ n + ∑ k, eval₂ (τ : E →+* ℂ) (fun I' => φ
          (𝒮.row_100 (algebraMap ℚ F ∘ c) t ϑ I' / 𝒮.row_100 (algebraMap ℚ F ∘ c) t ϑ I)) (q i I l k) *
            u τ ^ (k : ℕ) = 0 := by
  set cF := algebraMap ℚ F ∘ c with hcF
  have h_loc_17000 := regular_map φ 𝒮 cF t ϑ hreg
  have key : ∀ τ : E →+* ℂ, 𝒮.integral_parameter_condition ρ (φ ∘ cF) (φ ∘ t) (φ ϑ) (τ ∘ z i) ∧
      ∀ (I : Fin s → σ ⊕ Fin r) (y : Fin s → ℂ), 𝒮.row_100 (φ ∘ cF) (φ ∘ t) (φ ϑ) I ≠ 0 →
      (∀ j, 𝒮.extended_substitution (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim (τ ∘ z i) y) (I j) = 0) → ∀ l,
      𝒮.extended_substitution (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim (τ ∘ z i) y) l ^ n + ∑ k, eval₂ τ
        (fun I' => 𝒮.row_100 (φ ∘ cF) (φ ∘ t) (φ ϑ) I' / 𝒮.row_100 (φ ∘ cF) (φ ∘ t) (φ ϑ) I) (q i I l k) *
        𝒮.extended_substitution (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim (τ ∘ z i) y) l ^ (k : ℕ) = 0 := by
    intro τ
    let _ : Algebra E ℂ := τ.toAlgebra
    have hc : ⇑τ ∘ (algebraMap ℚ E ∘ c) = φ ∘ cF := by
      funext k
      simp only [Function.comp_apply, hcF, eq_ratCast, map_ratCast]
    have hc' : algebraMap E ℂ ∘ (algebraMap ℚ E ∘ c) = φ ∘ cF := hc
    have h := hW.2.2.2 ℂ (φ ∘ t) (φ ϑ) (by rw [hc']; exact h_loc_17000) i
    simp only [aeval_def, RingHom.algebraMap_toAlgebra, hc] at h
    exact h
  have h_loc_22733 : φ ∘ (fun k => (z' k : F)) = ∑ τ : E →ₐ[ℚ] ℂ, τ a • ((τ : E →+* ℂ) ∘ z i) := by
    funext k
    rw [Function.comp_apply, map_int_trace_eq_sum_embeddings φ (hz' k), Finset.sum_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, map_mul]
    rfl
  refine ⟨monic_system_coordinate_substitution φ 𝒮 ρ cF t ϑ _ ?_, fun I v stable_subspace_of_commuting_span wed_100 l => ?_⟩
  · rw [h_loc_22733]
    exact monic_system_indexed_substitution 𝒮 ρ (φ ∘ cF) (φ ∘ t) (φ ϑ) (fun τ : E →ₐ[ℚ] ℂ => τ a) _ fun τ => (key τ).1
  have h_ne_zero_812 : 𝒮.row_100 (φ ∘ cF) (φ ∘ t) (φ ϑ) I ≠ 0 := by rw [derivation_coefficient_det_map]; exact (map_ne_zero φ).2 stable_subspace_of_commuting_span
  choose y hy using fun τ : E →ₐ[ℚ] ℂ => exists_separating_vector_over_base 𝒮 (φ ∘ cF) (φ ∘ t) (φ ϑ) h_ne_zero_812 ((τ : E →+* ℂ) ∘ z i)
  have helim : Sum.elim (φ ∘ fun k => (z' k : F)) (∑ τ, τ a • y τ) =
      ∑ τ : E →ₐ[ℚ] ℂ, τ a • Sum.elim ((τ : E →+* ℂ) ∘ z i) (y τ) := by
    rw [h_loc_22733]
    funext k
    cases k <;> simp [Finset.sum_apply]
  have h_loc_22623 : ∀ l', 𝒮.extended_substitution (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim (φ ∘ fun k => (z' k : F)) (∑ τ, τ a • y τ)) l' =
      ∑ τ : E →ₐ[ℚ] ℂ, τ a * 𝒮.extended_substitution (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim ((τ : E →+* ℂ) ∘ z i) (y τ)) l' := by
    intro l'
    rw [helim, extended_substitution_sum_smul]
  have is_unit_of_matrix_base_change : φ ∘ Sum.elim (fun k => (z' k : F)) v = Sum.elim (φ ∘ fun k => (z' k : F)) (φ ∘ v) := by
    funext k
    cases k <;> rfl
  have h_loc_2569 : φ ∘ v = ∑ τ, τ a • y τ := by
    refine extended_substitution_formula 𝒮 (φ ∘ cF) (φ ∘ t) (φ ϑ) h_ne_zero_812 (u := φ ∘ fun k => (z' k : F)) fun j => ?_
    rw [h_loc_22623, Finset.sum_eq_zero fun τ _ => by rw [hy τ j, mul_zero], ← is_unit_of_matrix_base_change, ← map_extended_substitution, wed_100 j, map_zero]
  refine ⟨fun τ => 𝒮.extended_substitution (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim ((τ : E →+* ℂ) ∘ z i) (y τ)) l, ?_, fun τ => ?_⟩
  · rw [map_extended_substitution, is_unit_of_matrix_base_change, h_loc_2569, h_loc_22623]
  · have h := (key τ).2 I (y τ) h_ne_zero_812 (hy τ) l
    simp only [derivation_coefficient_det_map] at h
    simpa only [map_div₀] using h

end NumberFieldNorm_2

theorem is_integral_of_monic_relation {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ} (x : A) (e : Fin n → A)
    (he : ∀ k, IsIntegral R (e k)) (h : x ^ n + ∑ k, e k * x ^ (k : ℕ) = 0) : IsIntegral R x := by
  let B := integralClosure R A
  let f : Fin n → B := fun k => ⟨e k, he k⟩
  have hm : (Polynomial.X ^ n + ∑ k, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).Monic :=
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt f)
  refine isIntegral_trans (R := R) (A := B) x ⟨_, hm, ?_⟩
  simpa [Polynomial.eval₂_finsetSum, f] using h

theorem is_integral_mul_of_scaled_coefficients {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ} {m x : A}
    (e : Fin n → A) (hm : IsIntegral R m) (he : ∀ k, IsIntegral R (m * e k))
    (h : x ^ n + ∑ k, e k * x ^ (k : ℕ) = 0) : IsIntegral R (m * x) := by
  refine is_integral_of_monic_relation (m * x) (fun k => m ^ (n - 1 - k) * (m * e k)) (fun k => (hm.pow _).mul (he k)) ?_
  have e' : (m * x) ^ n + ∑ k : Fin n, m ^ (n - 1 - k) * (m * e k) * (m * x) ^ (k : ℕ) =
      m ^ n * (x ^ n + ∑ k : Fin n, e k * x ^ (k : ℕ)) := by
    rw [mul_add, Finset.mul_sum, mul_pow]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := k.2
    rw [show m ^ n = m ^ (n - 1 - k) * m * m ^ (k : ℕ) by rw [← pow_succ, ← pow_add]; congr 1; omega]
    ring
  rw [e', h, mul_zero]

section NumberFieldNorm_2
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

theorem non_102 (w : FinitePlace F) (m : ℤ) : w (m : F) ≤ 1 := by
  refine Int.induction_on m (by simp) (fun k ih => ?_) (fun k ih => ?_)
  · push_cast at ih ⊢
    exact (FinitePlace.add_le w _ _).trans (max_le ih (by simp))
  · push_cast at ih ⊢
    rw [sub_eq_add_neg]
    exact (FinitePlace.add_le w _ _).trans (max_le ih (by simp))

def nonarchimedean_unit_ball_1 (w : FinitePlace F) : Subalgebra ℤ F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    change w a ≤ 1 at ha
    change w b ≤ 1 at hb
    change w (a * b) ≤ 1
    rw [map_mul]
    calc w a * w b ≤ 1 * 1 := mul_le_mul ha hb (apply_nonneg w b) zero_le_one
      _ = 1 := one_mul 1
  one_mem' := by simp
  add_mem' {a b} ha hb := (FinitePlace.add_le w a b).trans (max_le ha hb)
  zero_mem' := by simp
  algebraMap_mem' m := by simpa using non_102 w m

theorem valuation_le_one_of_is_integral (w : FinitePlace F) {x : F} (hx : IsIntegral (nonarchimedean_unit_ball_1 w) x) : w x ≤ 1 := by
  obtain ⟨p, hp, hpx⟩ := hx
  by_contra h
  push Not at h
  rw [hp.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at hpx
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at hpx
  set n := p.natDegree
  have hsum : w (∑ i ∈ Finset.range n, algebraMap (nonarchimedean_unit_ball_1 w) F (p.coeff i) * x ^ i) ≤ w x ^ (n - 1) := by
    refine Finset.sum_induction _ (fun y => w y ≤ w x ^ (n - 1))
      (fun a b ha hb => (FinitePlace.add_le w a b).trans (max_le ha hb))
      (by rw [map_zero]; exact pow_nonneg (apply_nonneg w x) _) fun i hi => ?_
    rw [map_mul, map_pow]
    have hc : w (algebraMap (nonarchimedean_unit_ball_1 w) F (p.coeff i)) ≤ 1 := (p.coeff i).2
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.1 hi; omega
    calc w (algebraMap (nonarchimedean_unit_ball_1 w) F (p.coeff i)) * w x ^ i ≤ 1 * w x ^ (n - 1) :=
          mul_le_mul hc (pow_le_pow_right₀ h.le hi') (pow_nonneg (apply_nonneg w x) _) zero_le_one
      _ = w x ^ (n - 1) := one_mul _
  have hn : n ≠ 0 := by
    intro h0
    rw [h0] at hpx
    simp at hpx
  have e := eq_neg_of_add_eq_zero_left hpx
  have h1 : w x ^ n ≤ w x ^ (n - 1) := by rw [← map_pow, e, map_neg_eq_map]; exact hsum
  have h2 : w x ^ (n - 1) < w x ^ n := pow_lt_pow_right₀ h (by omega)
  linarith

theorem finite_place_eval_bound (w : FinitePlace F) (φ : F →+* ℂ) {ι : Type} [Fintype ι] (g : ι → F)
    (hg : ∀ j, w (g j) ≤ 1) {n D : ℕ} (P : Fin n → MvPolynomial ι E)
    (hP : ∀ k α, IsIntegral ℤ ((D : E) * (P k).coeff α)) {ω : E} (hω : IsIntegral ℤ ω) (X : F)
    (u : (E →ₐ[ℚ] ℂ) → ℂ) (hX : φ X = ∑ τ, τ (ω * D) * u τ)
    (hu : ∀ τ : E →ₐ[ℚ] ℂ, u τ ^ n + ∑ k, eval₂ (τ : E →+* ℂ) (φ ∘ g) (P k) * u τ ^ (k : ℕ) = 0) : w X ≤ 1 := by
  classical
  let _ : Algebra F ℂ := φ.toAlgebra
  have int_109 : ∀ {x : ℂ}, IsIntegral ℤ x → IsIntegral (nonarchimedean_unit_ball_1 w) x := fun hx => hx.tower_top
  have h_mem_2452 : ∀ j, IsIntegral (nonarchimedean_unit_ball_1 w) (φ (g j)) := fun j => by
    have := isIntegral_algebraMap (R := nonarchimedean_unit_ball_1 w) (A := ℂ) (x := ⟨g j, hg j⟩)
    exact this
  have h_loc_16179 : ∀ (τ : E →ₐ[ℚ] ℂ) k, IsIntegral (nonarchimedean_unit_ball_1 w) ((D : ℂ) * eval₂ (τ : E →+* ℂ) (φ ∘ g) (P k)) := by
    intro τ k
    rw [eval₂_eq', Finset.mul_sum]
    refine IsIntegral.sum _ fun α _ => ?_
    rw [← mul_assoc, ← map_natCast (τ : E →+* ℂ) D, ← map_mul]
    exact (int_109 ((hP k α).map (τ : E →+* ℂ).toIntAlgHom)).mul (IsIntegral.prod _ fun j _ => (h_mem_2452 j).pow _)
  have h_loc_20039 : IsIntegral (nonarchimedean_unit_ball_1 w) (D : ℂ) := by
    have : IsIntegral ℤ (algebraMap ℤ ℂ (D : ℤ)) := isIntegral_algebraMap
    exact int_109 (by simpa using this)
  have h_loc_3497 : IsIntegral (nonarchimedean_unit_ball_1 w) (φ X) := by
    rw [hX]
    refine IsIntegral.sum _ fun τ _ => ?_
    rw [map_mul, map_natCast, mul_assoc]
    exact (int_109 (hω.map (τ : E →+* ℂ).toIntAlgHom)).mul (is_integral_mul_of_scaled_coefficients _ h_loc_20039 (h_loc_16179 τ) (hu τ))
  exact valuation_le_one_of_is_integral w
    ((isIntegral_algHom_iff (IsScalarTower.toAlgHom (nonarchimedean_unit_ball_1 w) F ℂ) φ.injective).1 h_loc_3497)

end NumberFieldNorm_2


section NumberFieldNorm_2
variable {E : Type} [Field E] [NumberField E]

omit [NumberField E] in
theorem norm_eval_le_of_unit_polydisc {ι : Type} [Fintype ι] {n : ℕ} (τ : E →+* ℂ) (P : MvPolynomial ι E)
    (hP : P.totalDegree ≤ n) {R : ℝ} (hlo_118 : 0 ≤ R) (hR : ∀ α, ‖τ (P.coeff α)‖ ≤ R) (g : ι → ℂ)
    (hg : ∀ j, ‖g j‖ ≤ 1) : ‖eval₂ τ g P‖ ≤ (n + 1) ^ card ι * R := by
  rw [eval₂_eq']
  calc ‖∑ α ∈ P.support, τ (P.coeff α) * ∏ j, g j ^ α j‖ ≤ ∑ _α ∈ P.support, R := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        rw [norm_mul, norm_prod]
        calc ‖τ (P.coeff α)‖ * ∏ j, ‖g j ^ α j‖ ≤ R * 1 :=
              mul_le_mul (hR α) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by
                rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hg j))
                (Finset.prod_nonneg fun _ _ => norm_nonneg _) hlo_118
          _ = R := mul_one R
    _ = P.support.card * R := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n + 1) ^ card ι * R :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast dedekind_extension_property.card_support_le_of_homogeneous P hP) hlo_118

omit [NumberField E] in
theorem norm_root_le_of_eval_coeff_bounds {ι : Type} [Fintype ι] {n N D : ℕ} {b : ℝ} (τ : E →+* ℂ) (P : Fin n → MvPolynomial ι E)
    (hP : ∀ k, (P k).totalDegree ≤ n) (hPc : ∀ k α, ‖τ ((D : E) * (P k).coeff α)‖ ≤ Real.exp b) (hD : 0 < D)
    (hN : n * (n + 1) ^ card ι ≤ N) (g : ι → ℂ) (hg : ∀ j, ‖g j‖ ≤ 1) (x : ℂ)
    (hx : x ^ n + ∑ k, eval₂ τ g (P k) * x ^ (k : ℕ) = 0) : ‖x‖ ≤ 1 + N * Real.exp b := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hc : ∀ k α, ‖τ ((P k).coeff α)‖ ≤ Real.exp b := by
    intro k α
    have h1 := hPc k α
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at h1
    nlinarith [norm_nonneg (τ ((P k).coeff α))]
  refine (dedekind_extension_property.norm_root_le_one_add_sum x _ hx).trans ?_
  have analytic_polynomial_condition_of_special_linear : 0 ≤ Real.exp b := (Real.exp_pos b).le
  have hs : ∑ k, ‖eval₂ τ g (P k)‖ ≤ n * (n + 1) ^ card ι * Real.exp b := by
    calc ∑ k, ‖eval₂ τ g (P k)‖ ≤ ∑ _k : Fin n, ((n + 1 : ℝ) ^ card ι * Real.exp b) :=
          Finset.sum_le_sum fun k _ => norm_eval_le_of_unit_polydisc τ (P k) (hP k) analytic_polynomial_condition_of_special_linear (hc k) g hg
      _ = n * (n + 1) ^ card ι * Real.exp b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hN' : (n : ℝ) * (n + 1) ^ card ι ≤ N := by exact_mod_cast hN
  nlinarith

theorem norm_sum_embeddings_le {N D : ℕ} {b : ℝ} (hb : 1 ≤ b) (hd : finrank ℚ E ≤ N) (hD : 0 < D) (h_loc_20842 : Real.log D ≤ b)
    {ω : E} (hω : ∀ τ : E →+* ℂ, ‖τ ω‖ ≤ Real.exp (N * b)) (u : (E →ₐ[ℚ] ℂ) → ℂ)
    (hu : ∀ τ, ‖u τ‖ ≤ 1 + N * Real.exp b) :
    ‖∑ τ : E →ₐ[ℚ] ℂ, τ (ω * D) * u τ‖ ≤ Real.exp ((3 * N + 3) * b) := by
  have hD' : (D : ℝ) ≤ Real.exp b := by
    rw [← Real.exp_log (by exact_mod_cast hD : (0 : ℝ) < D)]
    exact Real.exp_le_exp.2 h_loc_20842
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_le_2509 : (N : ℝ) + 1 ≤ Real.exp (N * b) := by
    have h1 := Real.add_one_le_exp (N * b)
    nlinarith
  have h_ne_zero_861 : 0 ≤ Real.exp (N * b) := (Real.exp_pos _).le
  have hB0 : 0 ≤ Real.exp b := (Real.exp_pos _).le
  have hB1 : 1 ≤ Real.exp b := Real.one_le_exp (by linarith)
  have h_loc_5629 : ∀ τ : E →ₐ[ℚ] ℂ, ‖τ (ω * D) * u τ‖ ≤
      Real.exp (N * b) * Real.exp b * (Real.exp (N * b) * Real.exp b) := by
    intro τ
    rw [norm_mul, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    have h1 : ‖u τ‖ ≤ Real.exp (N * b) * Real.exp b :=
      calc ‖u τ‖ ≤ 1 + N * Real.exp b := hu τ
        _ ≤ (N + 1) * Real.exp b := by nlinarith
        _ ≤ Real.exp (N * b) * Real.exp b := mul_le_mul_of_nonneg_right h_le_2509 hB0
    exact mul_le_mul (mul_le_mul (hω (τ : E →+* ℂ)) hD' (Nat.cast_nonneg _) h_ne_zero_861) h1 (norm_nonneg _)
      (mul_nonneg h_ne_zero_861 hB0)
  have h_le_4383 : (finrank ℚ E : ℝ) ≤ Real.exp (N * b) := by
    have : (finrank ℚ E : ℝ) ≤ N := by exact_mod_cast hd
    linarith
  calc ‖∑ τ : E →ₐ[ℚ] ℂ, τ (ω * D) * u τ‖
      ≤ ∑ h_arg_5252 : E →ₐ[ℚ] ℂ, Real.exp (N * b) * Real.exp b * (Real.exp (N * b) * Real.exp b) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => h_loc_5629 τ)
    _ = finrank ℚ E * (Real.exp (N * b) * Real.exp b * (Real.exp (N * b) * Real.exp b)) := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ E ℂ, nsmul_eq_mul]
    _ ≤ Real.exp (N * b) * (Real.exp (N * b) * Real.exp b * (Real.exp (N * b) * Real.exp b)) :=
        mul_le_mul_of_nonneg_right h_le_4383 (by positivity)
    _ = Real.exp (N * b + (N * b + b + (N * b + b))) := by simp only [Real.exp_add]
    _ ≤ Real.exp ((3 * N + 3) * b) := Real.exp_le_exp.2 (by nlinarith)

end NumberFieldNorm_2

end w_arith.V.number_field_polynomial_2.integral_extension_condition_50

namespace w_arith.V.number_field_polynomial_2
open MvPolynomial NumberField w_arith.V.CoprimeSumHypotheses integral_extension_condition_50
open Fintype (card)

theorem matrix_level_bound : integral_extension_condition_50 := by
  intro F γ σ E _ _ _ _ _ _ _ s r n N D 𝒮 ρ c z q t₀ h_loc_18741 b ω i z' t ϑ hW hd hN hb hD h_loc_20842 hq hω hz' hreg
  classical
  have h_loc_12379 : ∀ k, (z' k : ℚ) = Algebra.trace ℚ E (ω * D * z i k) := fun k => by rw [hz' k, mul_assoc]
  have h_mem_1416 := fun φ : F →+* ℂ => monic_system_conjugate_relations 𝒮 ρ c hW i (ω * D) h_loc_12379 hreg φ
  obtain ⟨φ₀⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have hcard : n * (n + 1) ^ card (Fin s → σ ⊕ Fin r) ≤ N := by
    rw [show card (Fin s → σ ⊕ Fin r) = (card σ + r) ^ s by simp [Fintype.card_sum]]
    calc n * (n + 1) ^ ((card σ + r) ^ s) ≤ (n + 1) * (n + 1) ^ ((card σ + r) ^ s) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (n + 1) ^ ((card σ + r) ^ s + 1) := by ring
      _ ≤ N := hN
  refine ⟨(h_mem_1416 φ₀).1, fun I v stable_subspace_of_commuting_span wed_100 l => ⟨fun w hw => ?_, fun w hw => ?_⟩⟩
  · obtain ⟨u, hu, h_loc_231⟩ := (h_mem_1416 φ₀).2 I v stable_subspace_of_commuting_span wed_100 l
    have hg : ∀ I', w (𝒮.row_100 (algebraMap ℚ F ∘ c) t ϑ I' / 𝒮.row_100 (algebraMap ℚ F ∘ c) t ϑ I) ≤ 1 :=
      fun I' => by rw [map_div₀]; exact div_le_one_of_le₀ (hw I') (apply_nonneg w _)
    exact finite_place_eval_bound w φ₀ _ hg (q i I l) (fun k α => (hq I l k α).1) hω.1 _ u hu h_loc_231
  · obtain ⟨u, hu, h_loc_231⟩ := (h_mem_1416 w.embedding).2 I v stable_subspace_of_commuting_span wed_100 l
    have hg : ∀ I', ‖w.embedding (𝒮.row_100 (algebraMap ℚ F ∘ c) t ϑ I' /
        𝒮.row_100 (algebraMap ℚ F ∘ c) t ϑ I)‖ ≤ 1 := fun I' => by
      rw [InfinitePlace.norm_embedding_eq, map_div₀]; exact div_le_one_of_le₀ (hw I') (apply_nonneg w _)
    rw [← InfinitePlace.norm_embedding_eq, hu]
    exact norm_sum_embeddings_le hb hd hD h_loc_20842 hω.2 u fun τ => norm_root_le_of_eval_coeff_bounds (τ : E →+* ℂ) (q i I l) (fun k => hW.1 i I l k)
      (fun k α => (hq I l k α).2 τ) hD hcard _ hg _ (h_loc_231 τ)

end w_arith.V.number_field_polynomial_2
