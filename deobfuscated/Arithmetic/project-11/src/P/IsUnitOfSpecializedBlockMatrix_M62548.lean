import P.PresentationMatrixData_M52375
import P.EffectiveFormBoundMono_M66836

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
open w_arith MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 NumberFieldPolynomials_7.FiltrationBreakpoints NumberFieldPolynomials_7.dedekind_domain_field_condition_2
open Fintype (card)

namespace presentation_matrix_polynomial_identity_condition

variable {σ Φ ψ Ξ : Type} {s r r' : ℕ} {𝓛 : PointedFieldExtension σ r}
  {𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ} {nm : Ξ → Φ}

abbrev pointed_extension_family (𝓛 : PointedFieldExtension σ r) (s r' : ℕ) (Ξ : Type) : Type :=
  𝓛.γ ⊕ (polynomial_family_space (σ ⊕ Fin r) s 𝓛.s r' ⊕ Ξ)

def specialization_at_marked_point (𝓛 : PointedFieldExtension σ r) {S : Type} (d : 𝓛.γ → S) (w : IndexedCoordinateData (σ ⊕ Fin r) s 𝓛.s r' S)
    (t : Ξ → S) :
    pointed_extension_family 𝓛 s r' Ξ → S :=
  Sum.elim d (Sum.elim (slice_intersection_dimension_bound w) t)

open Classical in
def substitution_polynomial (𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) (k : polynomial_family_space (σ ⊕ Fin r) s 𝓛.s r') :
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  (slice_intersection_dimension_bound 𝒩.name k).elim 0 fun φ => if h : φ ∈ Set.range nm then X (.inr h.choose) else 0

def specialize_option_vars (𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) : pointed_extension_family 𝓛 s r' Ξ →
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  Sum.elim (X ∘ .inl) (Sum.elim (substitution_polynomial 𝒩 nm) (X ∘ .inr))

theorem slice_bound_map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : IndexedCoordinateData ι s s' r' S)
    (k : polynomial_family_space ι s s' r') :
    slice_intersection_dimension_bound (z.map f) k = f (slice_intersection_dimension_bound z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

theorem bounded_named_polynomial (k : polynomial_family_space (σ ⊕ Fin r) s 𝓛.s r') :
    Bounded_1 1 (substitution_polynomial 𝒩 nm k) := by
  unfold substitution_polynomial
  cases slice_intersection_dimension_bound 𝒩.name k with
  | none => exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_zero_1 1
  | some φ =>
    dsimp only [Option.elim]
    split_ifs
    exacts [MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _, MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_zero_1 1]

theorem eval_named_polynomial (hn : ∀ k φ, slice_intersection_dimension_bound 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type}
    [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (k : polynomial_family_space (σ ⊕ Fin r) s 𝓛.s r') :
    aeval (Sum.elim d (w ∘ nm)) (substitution_polynomial 𝒩 nm k) =
        slice_intersection_dimension_bound (𝒩.name.map fun o => o.elim 0 w) k := by
  rw [slice_bound_map]
  unfold substitution_polynomial
  cases hk : slice_intersection_dimension_bound 𝒩.name k with
  | none => simp
  | some φ =>
    have hφ := hn k φ hk
    simp only [Option.elim, hφ, ↓reduceDIte, aeval_X, Sum.elim_inr, Function.comp_apply,
        hφ.choose_spec]

theorem aeval_specialize_option_vars (hn : ∀ k φ, slice_intersection_dimension_bound 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type}
    [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (H : MvPolynomial (pointed_extension_family 𝓛 s r' Ξ) ℤ) :
    aeval (Sum.elim d (w ∘ nm)) (aeval (specialize_option_vars 𝒩 nm) H) =
      aeval (specialization_at_marked_point 𝓛 d (𝒩.name.map fun o => o.elim 0 w) (w ∘ nm)) H := by
  rw [aeval_eq_bind₁, aeval_bind₁]
  refine congrArg (fun f => aeval f H) (funext fun i => ?_)
  rcases i with k | k | p
  · simp [specialize_option_vars, specialization_at_marked_point]
  · simp [specialize_option_vars, specialization_at_marked_point, eval_named_polynomial hn]
  · simp [specialize_option_vars, specialization_at_marked_point]

theorem auxiliary_degree_bounds (g W D l' : ℕ) {N n : ℕ} (hn : n ≤ N) :
    2 * (2 + 1) ≤ reconstruction_degree_sum_bound N g W D l' ∧ 2 * (2 * g + (1 + 1) + n + 1) ≤ reconstruction_degree_sum_bound N g W D l' ∧
      2 * (n * (1 + n) + 1 + 1) ≤ reconstruction_degree_sum_bound N g W D l' := by
  unfold reconstruction_degree_sum_bound polynomial_degree_bound
  have h1 : n * (1 + n) ≤ N * N + N := by nlinarith
  have h2 : 2 * g + N + 2 ≤ (N + 1) * (2 * g + N + 2) := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> omega

variable [Fintype σ] [DecidableEq σ] {δ g W D l' : ℕ} {x : σ ⊕ Fin r → ℚ}
  {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ} {q : Φ → ℚ} {S : Type} [CommRing S] {c : 𝓛.γ → S} {v : Φ → S}

theorem transfer (h : PresentationMatrixData 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : bounded_relation_transfer (reconstruction_degree_sum_bound (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {b : ℕ} {P Q : MvPolynomial (pointed_extension_family 𝓛 s r' Ξ) ℤ} (hP : Bounded_1 b P) (hQ : Bounded_1 b Q)
    (hb : 2 * (b + 1) ≤ reconstruction_degree_sum_bound (card σ + r) g W D l')
    (h0 : aeval (specialization_at_marked_point 𝓛 𝓛.c (indexed_data_of_matrices 𝒩.ε x V A ν) (q ∘ nm)) P =
      aeval (specialization_at_marked_point 𝓛 𝓛.c (indexed_data_of_matrices 𝒩.ε x V A ν) (q ∘ nm)) Q) :
    aeval (specialization_at_marked_point 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) P =
      aeval (specialization_at_marked_point 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) Q := by
  have hB : Bounded_1 (b + 1) (P - Q) := sub_eq_add_neg P Q ▸
      MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_add_2 hP (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_neg hQ)
  have hS := MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_height_aeval_le hB (specialize_option_vars 𝒩 nm) fun i => by
    rcases i with k | k | p
    exacts [MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _, bounded_named_polynomial k,
        MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _]
  have := hI _ (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (by rw [mul_one]; omega) hS) (by
    rw [aeval_specialize_option_vars h.named, h.names, map_sub, h0, sub_self])
  rw [aeval_specialize_option_vars h.named, map_sub] at this
  exact sub_eq_zero.mp this

def exists_derivation_test_family {κ : Type} (j : κ → σ ⊕ Fin r) : 𝓛.γ ⊕ κ → pointed_extension_family 𝓛 s r' Ξ :=
  Sum.map id fun l => .inl (.inl (j l))

omit [Fintype σ] [DecidableEq σ] in
theorem eval_rename_nested {κ T : Type} [CommRing T] (j : κ → σ ⊕ Fin r) (d : 𝓛.γ → T)
    (w : IndexedCoordinateData (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T) (P : MvPolynomial (𝓛.γ ⊕ κ) ℤ) :
    aeval (specialization_at_marked_point 𝓛 d w t) (rename (exists_derivation_test_family j) P) = eval_sum_vars d (w.x ∘ j) P := by
  rw [aeval_rename, aeval_def, algebraMap_int_eq]
  exact congrArg (fun f => eval₂ (Int.castRingHom T) f P)
      (funext fun i => by rcases i with k | l <;> rfl)

theorem exists_dual_coordinate_expansion (h : PresentationMatrixData 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : bounded_relation_transfer (reconstruction_degree_sum_bound (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (a b : Fin s) :
    (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝒩.ε b)) * (𝒩.name.map fun o => o.elim 0 v).V
      (.inl (𝒩.ε b)) a = if a = b then 1 else 0 := by
  have hC : Bounded_1 2 (if a = b then 1 else 0 : MvPolynomial (pointed_extension_family 𝓛 s r' Ξ) ℤ) := by
    split_ifs
    exacts [by simpa using MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_int_const (σ := pointed_extension_family 𝓛 s r' Ξ)
                 (g := 2) (m := 1) (by norm_num),
                 MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_zero_1 2]
  have h1 := transfer h hI (P := X (.inr (.inl (.inl (.inl (𝒩.ε b))))) * X
      (.inr (.inl (.inr (.inl (.inl (𝒩.ε b), a))))))
    (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _)
        (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _)) hC (auxiliary_degree_bounds g W D l' (Nat.zero_le _)).1 (by
      have := h.point.ne_zero (.inl (𝒩.ε b))
      split_ifs with hab
      · simp [specialization_at_marked_point, slice_intersection_dimension_bound, indexed_data_of_matrices, h.point.dual, hab, this]
      · simp [specialization_at_marked_point, slice_intersection_dimension_bound, indexed_data_of_matrices, h.point.dual, hab])
  split_ifs at h1 ⊢ <;> simpa [specialization_at_marked_point, slice_intersection_dimension_bound] using h1

theorem tangent_1 (h : PresentationMatrixData 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : bounded_relation_transfer (reconstruction_degree_sum_bound (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {κ : Type} [Fintype κ] (j : κ → σ ⊕ Fin r) (hκ : card κ ≤ card σ + r)
    (R : MvPolynomial (𝓛.γ ⊕ κ) ℤ)
    (hR : Bounded_1 g R) (col : κ → polynomial_family_space (σ ⊕ Fin r) s 𝓛.s r') (u : κ → ℚ)
    (hu : ∑ l, eval_sum_vars 𝓛.c (x ∘ j) (pderiv (.inr l) R) * u l = 0)
    (hcol : ∀ l, slice_intersection_dimension_bound (indexed_data_of_matrices 𝒩.ε x V A ν) (col l) = u l / x (j l)) :
    ∑ l, eval_sum_vars c ((𝒩.name.map fun o => o.elim 0 v).x ∘ j) (pderiv (.inr l) R) *
      ((𝒩.name.map fun o => o.elim 0 v).x (j l) * slice_intersection_dimension_bound (𝒩.name.map fun o => o.elim 0 v)
          (col l)) = 0 := by
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : IndexedCoordinateData (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T), aeval (specialization_at_marked_point 𝓛 d w t)
        (∑ l, rename (exists_derivation_test_family (s := s) (r' := r') (Ξ := Ξ) j) (pderiv (.inr l) R) *
            (X (.inr (.inl (.inl (j l)))) * X (.inr (.inl (col l))))) =
      ∑ l, eval_sum_vars d (w.x ∘ j) (pderiv (.inr l) R) * (w.x (j l) * slice_intersection_dimension_bound w (col l)) := by
    intro T _ d w t
    simp only [map_sum, map_mul, aeval_X, eval_rename_nested]
    rfl
  have hB := MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_sum_of_card_le_pow_two Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
    MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_rename_of_le
        (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_pderiv_3 hR (.inr l))
        (exists_derivation_test_family (s := s) (r' := r') (Ξ := Ξ) j))
      (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable (.inr
          (.inl (.inl (j l))) : pointed_extension_family 𝓛 s r' Ξ))
          (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable (.inr (.inl (col l)) : pointed_extension_family 𝓛 s r' Ξ)))
  rw [Finset.card_univ] at hB
  have h1 := transfer h hI hB (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_zero_1 _) (auxiliary_degree_bounds g W D l'
      hκ).2.1 (by
    rw [key, map_zero]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans hu
    have := h.point.ne_zero (j l)
    rw [hcol]
    change _ * (x (j l) * (u l / x (j l))) = _
    congr 1
    field_simp)
  rwa [key, map_zero] at h1

theorem is_unit_of_specialized_block_matrix (h : PresentationMatrixData 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : bounded_relation_transfer (reconstruction_degree_sum_bound (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (wed_100 : ∀ φ, IsUnit (v φ)) :
    IsUnit (Matrix.of fun i j => Sum.elim ((𝒩.name.map fun o => o.elim 0 v).A (.inl i))
      ((𝒩.name.map fun o => o.elim 0 v).ν (.inl i)) (𝒩.span j)).det := by
  obtain ⟨p, hp⟩ := h.span
  let M : Matrix σ σ (MvPolynomial (pointed_extension_family 𝓛 s r' Ξ) ℤ) := Matrix.of fun i j =>
    X (.inr (.inl ((𝒩.span j).elim (fun a => .inr (.inr (.inl (.inl i, a)))) fun b =>
        .inr (.inr (.inr (.inl i, b))))))
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : IndexedCoordinateData (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T), aeval (specialization_at_marked_point 𝓛 d w t) M.det =
          (Matrix.of fun i j => Sum.elim (w.A (.inl i)) (w.ν (.inl i)) (𝒩.span j)).det := by
    intro T _ d w t
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
    cases 𝒩.span j <;> rfl
  have h1 := transfer h hI (P := X (.inr (.inr p))) (b := card σ * (1 + card σ) + 1)
    (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono
        (by omega) (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _))
        (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono
            (by omega) (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_det_2 M fun _ _ =>
                MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _))
    (auxiliary_degree_bounds g W D l' (Nat.le_add_right _ r)).2.2 (by rw [key, aeval_X]; exact hp)
  rw [key, aeval_X] at h1
  rw [← h1]
  exact wed_100 (nm p)

end presentation_matrix_polynomial_identity_condition

theorem specialized_presentation_tangent_identities : presentation_matrix_polynomial_identity_condition := by
  intro _ σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c v h hI wed_100
  refine ⟨fun a b => presentation_matrix_polynomial_identity_condition.exists_dual_coordinate_expansion h hI a b, fun a i => ?_, fun a i => ?_, fun a i => ?_,
    fun a i hi => ?_, presentation_matrix_polynomial_identity_condition.is_unit_of_specialized_block_matrix h hI wed_100⟩
  · exact presentation_matrix_polynomial_identity_condition.tangent_1 h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inl (l, a)))
        (V (𝒩.ε a))
      (h.point.tangent _ i) fun _ => rfl
  · exact presentation_matrix_polynomial_identity_condition.tangent_1 h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inl (l, a)))) (A a)
      ((h.point.sequence_conditions a).1 i) fun _ => rfl
  · exact presentation_matrix_polynomial_identity_condition.tangent_1 h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inr (l, a)))) (ν a)
      (h.normal a i) fun _ => rfl
  · exact presentation_matrix_polynomial_identity_condition.tangent_1 h hI Sum.inl (Nat.le_add_right _ r) (𝓛.R i) (h.size.2.1 i)
      (fun l => .inr (.inr (.inl (.inl l, a)))) (fun l => A a (.inl l))
          ((h.point.sequence_conditions a).2 i hi) fun _ => rfl

end ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
