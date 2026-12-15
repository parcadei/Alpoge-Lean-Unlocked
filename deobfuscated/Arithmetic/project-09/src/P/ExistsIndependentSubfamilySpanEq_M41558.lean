import P.WeightedFramePolynomials_M56032

noncomputable section

open MvPolynomial

namespace w_arith.Hyperbolic_1.IntermediateFieldCoordinates

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def nested_evaluation_linear_map (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →ₗ[k] K where
  toFun := eval_section_at_point ξ t
  map_add' S S' := by simp [eval_section_at_point, Polynomial.eval₂_add]
  map_smul' a S := by
    rw [← algebraMap_smul (MvPolynomial (Fin n) k) a S]
    simp [eval_section_at_point, Algebra.smul_def]

theorem section_evaluation_eq (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    nested_evaluation_linear_map ξ t S = eval_section_at_point ξ t S := rfl

variable [Algebra k ℂ]

omit [Field K] [Algebra k K] in
theorem complexify_polynomial_add (S S' : Polynomial (MvPolynomial (Fin n) k)) :
    complexify_polynomial (S + S') = complexify_polynomial S + complexify_polynomial S' := by
  simp [complexify_polynomial]

omit [Field K] [Algebra k K] in
theorem complexify_polynomial_smul (a : k) (S : Polynomial (MvPolynomial (Fin n) k)) :
    complexify_polynomial (a • S) = algebraMap k ℂ a • complexify_polynomial S := by
  ext q α
  simp [complexify_polynomial, Polynomial.coeff_map, coeff_map, Algebra.smul_def]

omit [Field K] [Algebra k K] in
theorem constant_mul_eq_smul (c : ℂ) (Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    Polynomial.C (MvPolynomial.C c) * Q = c • Q := by
  ext q α
  simp

theorem exists_independent_subfamily_span_eq {r : ℕ} (ξ : Fin n → K) (t : K) (A : Set (Polynomial (MvPolynomial (Fin n) k)))
    (hA : A.Finite) (hinj : ∀ Q ∈ Submodule.span k A, eval_section_at_point ξ t Q = 0 → Q = 0)
    (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ))
    (hS : LinearIndependent ℂ S) (hlo_136 : ∀ i, S i ∈ Submodule.span ℂ (complexify_polynomial '' A)) :
    ∃ s : Fin r → K, LinearIndependent k s ∧ ∀ a, ∃ F ∈ A, s a = eval_section_at_point ξ t F := by
  classical
  obtain ⟨T, h_mem_380, h_loc_7270, h_linIndep_51⟩ := exists_linearIndependent k A
  have : Fintype T := (hA.subset h_mem_380).fintype
  have hcx : ∀ F ∈ Submodule.span k T,
      complexify_polynomial F ∈ Submodule.span ℂ
        (Set.range fun x : T => complexify_polynomial (x : Polynomial (MvPolynomial (Fin n) k))) := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
    | zero => simp [complexify_polynomial]
    | add x y _ _ hx hy => rw [complexify_polynomial_add]; exact add_mem hx hy
    | smul a x _ hx => rw [complexify_polynomial_smul]; exact Submodule.smul_mem _ _ hx
  have hle : Submodule.span ℂ (Set.range S) ≤
      Submodule.span ℂ
        (Set.range fun x : T => complexify_polynomial (x : Polynomial (MvPolynomial (Fin n) k))) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.span_le.2 ?_ (hlo_136 i)
    rintro _ ⟨F, hF, rfl⟩
    exact hcx F (h_loc_7270 ▸ Submodule.subset_span hF)
  have hr : r ≤ Fintype.card T := by
    have h1 := finrank_span_eq_card hS
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun x : T =>
        complexify_polynomial (x : Polynomial (MvPolynomial (Fin n) k)))) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have h2 := Submodule.finrank_mono hle
    have h3 := finrank_range_le_card (R := ℂ)
      fun x : T => complexify_polynomial (x : Polynomial (MvPolynomial (Fin n) k))
    simp only [Fintype.card_fin] at h1
    rw [Set.finrank] at h3
    omega
  have hli : LinearIndependent k
      (nested_evaluation_linear_map ξ t ∘ (Subtype.val : T → Polynomial (MvPolynomial (Fin n) k))) := by
    refine h_linIndep_51.map ?_
    rw [Submodule.disjoint_def]
    intro Q hQ exists_det_difference_representation
    rw [Subtype.range_coe, h_loc_7270] at hQ
    exact hinj Q hQ exists_det_difference_representation
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := T) (by simpa using hr)
  exact ⟨fun a => eval_section_at_point ξ t (e a : Polynomial (MvPolynomial (Fin n) k)), hli.comp e e.injective,
    fun a => ⟨e a, h_mem_380 (e a).2, rfl⟩⟩

end w_arith.Hyperbolic_1.IntermediateFieldCoordinates
