import P.ExistsDenominatorOfPolynomialRelation_M70909

section

noncomputable section
namespace w_arith.V.is_adapted_family.ArithmeticSpecialization_2
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section Substitution
variable {γ α α' ι S T : Type} [CommRing S] [CommRing T]

theorem rename_aeval (k : α → α') (f : ι → MvPolynomial α S) (P : MvPolynomial ι ℤ) :
    rename k (aeval f P) = aeval (rename k ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem eval_specialize_sum_vars (f : S →+* T) (c : γ → S) (y : α → T) (P : MvPolynomial (γ ⊕ α) ℤ) :
    eval₂ f y (ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize c P) = ExplicitBounds_1.eval_sum_vars (f ∘ c) y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize, ExplicitBounds_1.eval_sum_vars]; exact map_intCast (eval₂Hom f y) a
  | add P Q hP hQ => simp_all [ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize, ExplicitBounds_1.eval_sum_vars]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize, ExplicitBounds_1.eval_sum_vars]

theorem eval_specialize_1 (c : γ → S) (y : α → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    eval y (ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize c P) = ExplicitBounds_1.eval_sum_vars c y P := by
  exact eval_specialize_sum_vars (RingHom.id S) c y P

theorem adapted_family_specialize_comp (f : S →+* T) (c : γ → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    map f (ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize c P) = ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize (f ∘ c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize]
  | add P Q hP hQ => simp_all [ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize]

theorem map_eval_nested_mv_polynomial (f : S →+* T) (c : γ → S) (x : α → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    f (ExplicitBounds_1.eval_sum_vars c x P) = ExplicitBounds_1.eval_sum_vars (f ∘ c) (f ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ExplicitBounds_1.eval_sum_vars]
  | add P Q hP hQ => simp_all [ExplicitBounds_1.eval_sum_vars]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [ExplicitBounds_1.eval_sum_vars]

theorem specialize_rename (c : γ → S) (k : α → α') (P : MvPolynomial (γ ⊕ α) ℤ) :
    ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize c (rename (Sum.map id k) P) = rename k (ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize c P) := by
  simp only [ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize, aeval_rename, rename_aeval]
  refine congrArg (fun f => aeval f P) ?_
  funext x
  rcases x with g | a <;> simp

theorem specialize_rename_inr {σ : Type} (c : γ → S) (k : σ → α) (Q : MvPolynomial σ ℤ) :
    ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize c (rename (Sum.inr ∘ k) Q) = rename k (map (Int.castRingHom S) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize]
  | add P Q hP hQ => simp_all [ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize]
  | mul_X P i hP => simp_all [ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize]

end Substitution

section PrimeFamilyCompatibility
variable {γ α β σ μ R : Type} [CommRing R]

def auxiliary_relation_polynomials (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (γ ⊕ ExplicitBounds_1.height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl false) => X (.inr (.inr (.inl 1))) - X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den
  | .inr (.inl true) => X (.inr (.inr (.inl 2))) - X (.inr (.inl (.inl u))) ^ a * X (.inr (.inr (.inl 1))) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inr (.inl 3))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem specialize_relation_polynomial (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
    (a E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R) (q : β ⊕ Bool ⊕ μ × μ) :
    ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize c (auxiliary_relation_polynomials den num e u a E mon q) =
      ExplicitBounds_1.height_bound_with_error.is_adapted_family.auxiliary_relation_polynomial (ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize c den) (fun l => ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize c (num l)) e u a E mon q := by
  have hX : ∀ v : ExplicitBounds_1.height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ, ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize c (X (Sum.inr v) : MvPolynomial (γ ⊕ ExplicitBounds_1.height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ) ℤ) = X v := fun v => by
    simp [ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ ExplicitBounds_1.height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ) ℤ, ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize c (P - Q) = ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize c P - ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize c Q :=
    fun P Q => map_sub _ P Q
  have log_height_add_le_of_finrank_le : ∀ P Q : MvPolynomial (γ ⊕ ExplicitBounds_1.height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ) ℤ, ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize c (P + Q) = ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize c P + ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ ExplicitBounds_1.height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ) ℤ, ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize c (P * Q) = ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize c P * ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize c Q :=
    fun P Q => map_mul _ P Q
  have ten_101 : ∀ (P : MvPolynomial (γ ⊕ ExplicitBounds_1.height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ) ℤ) (m : ℕ), ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize c (P ^ m) = ExplicitBounds_1.height_bound_with_error.is_adapted_family.specialize c P ^ m :=
    fun P m => map_pow _ P m
  rcases q with l | b | ⟨b, i⟩
  · simp only [auxiliary_relation_polynomials, ExplicitBounds_1.height_bound_with_error.is_adapted_family.auxiliary_relation_polynomial, hsub, hmul, hX, specialize_rename]
  · cases b <;> simp only [auxiliary_relation_polynomials, ExplicitBounds_1.height_bound_with_error.is_adapted_family.auxiliary_relation_polynomial, hsub, hmul, ten_101, hX, specialize_rename]
  · simp only [auxiliary_relation_polynomials, ExplicitBounds_1.height_bound_with_error.is_adapted_family.auxiliary_relation_polynomial, hsub, log_height_add_le_of_finrank_le, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ ExplicitBounds_1.height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ) = Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      specialize_rename_inr]
    simp

def extended_coordinate_assignment_1 (z : α ⊕ β → R) (ζ G U w : R) (t : μ → R) (v : μ → μ → R) (y : μ → R) : ExplicitBounds_1.height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ → R
  | .inl l => z l
  | .inr (.inl j) => ![ζ, G, U, w] j
  | .inr (.inr (.inl b)) => t b
  | .inr (.inr (.inr (b, i, false))) => v b i
  | .inr (.inr (.inr (b, i, true))) => t b * y i + w * v b i

theorem eval_of_denominator_relations (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) (z : α ⊕ β → R) (ζ w : R) (t : μ → R) (v : μ → μ → R)
    (hrel : ∀ l, eval (z ∘ Sum.inl) den * z (.inr l) = eval (z ∘ Sum.inl) (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    eval (extended_coordinate_assignment_1 z ζ (ζ * eval (z ∘ Sum.inl) den) (z (.inl u) ^ a * (ζ * eval (z ∘ Sum.inl) den) ^ E) w t v
      (fun i => eval (fun s => z (.inl (e s))) (monomial (mon i) 1))) (ExplicitBounds_1.height_bound_with_error.is_adapted_family.auxiliary_relation_polynomial den num e u a E mon q) = 0 := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [ExplicitBounds_1.height_bound_with_error.is_adapted_family.auxiliary_relation_polynomial, map_sub, map_mul, eval_rename, eval_X]
    rw [sub_eq_zero]
    exact hrel l
  · cases b <;> simp [ExplicitBounds_1.height_bound_with_error.is_adapted_family.auxiliary_relation_polynomial, eval_rename, extended_coordinate_assignment_1, Function.comp_def]
  · simp [ExplicitBounds_1.height_bound_with_error.is_adapted_family.auxiliary_relation_polynomial, eval_rename, extended_coordinate_assignment_1, Function.comp_def]

end PrimeFamilyCompatibility

end w_arith.V.is_adapted_family.ArithmeticSpecialization_2
