import P.EffectiveFormBoundMono_M41442
import P.EffectiveFormBoundMono_M51896

noncomputable section
namespace w_arith.RelativeForm_1.ProjectiveImageCriterion
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.One w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1
open Fintype (card)
open w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
variable {F : Type} [Field F]

namespace presentation_matrix_polynomial_identity_condition

variable {σ Φ ψ Ξ : Type} {s r r' : ℕ} {𝓛 : PointedFieldExtension σ r} {c₀ : 𝓛.γ → F}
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
  | none => exact bounded_zero_1 1
  | some φ =>
    dsimp only [Option.elim]
    split_ifs
    exacts [degree_coeff_bound_variable _, bounded_zero_1 1]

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

variable [Fintype σ] [DecidableEq σ] {δ g W D l' : ℕ} {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) F} {q : Φ → F} {S : Type} [CommRing S] {c : 𝓛.γ → S} {v : Φ → S}

theorem transfer (h : PresentationMatrixData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : bounded_relation_transfer (reconstruction_degree_sum_bound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {b : ℕ} {P Q : MvPolynomial (pointed_extension_family 𝓛 s r' Ξ) ℤ} (hP : Bounded_1 b P) (hQ : Bounded_1 b Q)
    (hb : 2 * (b + 1) ≤ reconstruction_degree_sum_bound (card σ + r) g W D l')
    (h0 : aeval (specialization_at_marked_point 𝓛 c₀ (indexed_data_of_matrices 𝒩.ε x V A ν) (q ∘ nm)) P =
      aeval (specialization_at_marked_point 𝓛 c₀ (indexed_data_of_matrices 𝒩.ε x V A ν) (q ∘ nm)) Q) :
    aeval (specialization_at_marked_point 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) P =
      aeval (specialization_at_marked_point 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) Q := by
  have hB : Bounded_1 (b + 1) (P - Q) := sub_eq_add_neg P Q ▸ bounded_add_2 hP (bounded_neg hQ)
  have hS := degree_height_aeval_le hB (specialize_option_vars 𝒩 nm) fun i => by
    rcases i with k | k | p
    exacts [degree_coeff_bound_variable _, bounded_named_polynomial k, degree_coeff_bound_variable _]
  have := hI _ (effective_form_bound_mono (by rw [mul_one]; omega) hS) (by
    rw [aeval_specialize_option_vars h.named, h.names, map_sub, h0, sub_self])
  rw [aeval_specialize_option_vars h.named, map_sub] at this
  exact sub_eq_zero.mp this

def exists_derivation_test_family {κ : Type} (j : κ → σ ⊕ Fin r) : 𝓛.γ ⊕ κ → pointed_extension_family 𝓛 s r' Ξ :=
  Sum.map id fun l => .inl (.inl (j l))

omit [Fintype σ] [DecidableEq σ] in
theorem eval_rename_nested {κ T : Type} [CommRing T] (j : κ → σ ⊕ Fin r) (d : 𝓛.γ → T)
    (w : IndexedCoordinateData (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T) (P : MvPolynomial (𝓛.γ ⊕ κ) ℤ) :
    aeval (specialization_at_marked_point 𝓛 d w t) (rename (exists_derivation_test_family j) P) = eval_nested_mv_polynomial d (w.x ∘ j) P := by
  rw [aeval_rename, aeval_def, algebraMap_int_eq]
  exact congrArg (fun f => eval₂ (Int.castRingHom T) f P)
      (funext fun i => by rcases i with k | l <;> rfl)

theorem exists_dual_coordinate_expansion (h : PresentationMatrixData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : bounded_relation_transfer (reconstruction_degree_sum_bound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (a b : Fin s) :
    (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝒩.ε b)) * (𝒩.name.map fun o => o.elim 0 v).V
        (.inl (𝒩.ε b)) a =
      if a = b then 1 else 0 := by
  have hC : Bounded_1 2 (if a = b then 1 else 0 : MvPolynomial (pointed_extension_family 𝓛 s r' Ξ) ℤ) := by
    split_ifs
    exacts [by simpa using bounded_int_const (σ := pointed_extension_family 𝓛 s r' Ξ) (g := 2) (m := 1) (by norm_num),
                 bounded_zero_1 2]
  have h1 := transfer h hI (P := X (.inr (.inl (.inl (.inl (𝒩.ε b))))) * X
      (.inr (.inl (.inr (.inl (.inl (𝒩.ε b), a))))))
    (mv_polynomial_mul_bounded_add (degree_coeff_bound_variable _) (degree_coeff_bound_variable _)) hC (auxiliary_degree_bounds g W D l' (Nat.zero_le _)).1 (by
      have := h.point.ne_zero (.inl (𝒩.ε b))
      split_ifs with hab
      · simp [specialization_at_marked_point, slice_intersection_dimension_bound, indexed_data_of_matrices, h.point.dual, hab, this]
      · simp [specialization_at_marked_point, slice_intersection_dimension_bound, indexed_data_of_matrices, h.point.dual, hab])
  split_ifs at h1 ⊢ <;> simpa [specialization_at_marked_point, slice_intersection_dimension_bound] using h1

theorem tangent_1 (h : PresentationMatrixData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : bounded_relation_transfer (reconstruction_degree_sum_bound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {κ : Type} [Fintype κ] (j : κ → σ ⊕ Fin r) (hκ : card κ ≤ card σ + r)
    (R : MvPolynomial (𝓛.γ ⊕ κ) ℤ)
    (hR : Bounded_1 g R) (col : κ → polynomial_family_space (σ ⊕ Fin r) s 𝓛.s r') (u : κ → F)
    (hu : ∑ l, eval_nested_mv_polynomial c₀ (x ∘ j) (pderiv (.inr l) R) * u l = 0)
    (hcol : ∀ l, slice_intersection_dimension_bound (indexed_data_of_matrices 𝒩.ε x V A ν) (col l) = u l / x (j l)) :
    ∑ l, eval_nested_mv_polynomial c ((𝒩.name.map fun o => o.elim 0 v).x ∘ j) (pderiv (.inr l) R) *
      ((𝒩.name.map fun o => o.elim 0 v).x (j l) * slice_intersection_dimension_bound (𝒩.name.map fun o => o.elim 0 v)
          (col l)) = 0 := by
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : IndexedCoordinateData (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T),
      aeval (specialization_at_marked_point 𝓛 d w t) (∑ l, rename (exists_derivation_test_family (s := s) (r' := r') (Ξ := Ξ) j)
          (pderiv (.inr l) R) *
        (X (.inr (.inl (.inl (j l)))) * X (.inr (.inl (col l))))) =
      ∑ l, eval_nested_mv_polynomial d (w.x ∘ j) (pderiv (.inr l) R) * (w.x (j l) * slice_intersection_dimension_bound w (col l)) := by
    intro T _ d w t
    simp only [map_sum, map_mul, aeval_X, eval_rename_nested]
    rfl
  have hB := bounded_sum_of_card_le_pow_two Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
    mv_polynomial_mul_bounded_add (bounded_rename_of_le (bounded_pderiv_3 hR (.inr l))
        (exists_derivation_test_family (s := s) (r' := r') (Ξ := Ξ) j))
      (mv_polynomial_mul_bounded_add (degree_coeff_bound_variable (.inr (.inl (.inl (j l))) : pointed_extension_family 𝓛 s r' Ξ))
          (degree_coeff_bound_variable (.inr (.inl (col l)) : pointed_extension_family 𝓛 s r' Ξ)))
  rw [Finset.card_univ] at hB
  have h1 := transfer h hI hB (bounded_zero_1 _) (auxiliary_degree_bounds g W D l' hκ).2.1 (by
    rw [key, map_zero]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans hu
    have := h.point.ne_zero (j l)
    rw [hcol]
    change _ * (x (j l) * (u l / x (j l))) = _
    congr 1
    field_simp)
  rwa [key, map_zero] at h1

theorem is_unit_of_specialized_block_matrix (h : PresentationMatrixData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : bounded_relation_transfer (reconstruction_degree_sum_bound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (wed_100 : ∀ φ, IsUnit (v φ)) :
    IsUnit (Matrix.of fun i j => Sum.elim ((𝒩.name.map fun o => o.elim 0 v).A (.inl i))
      ((𝒩.name.map fun o => o.elim 0 v).ν (.inl i)) (𝒩.span j)).det := by
  obtain ⟨p, hp⟩ := h.span
  let M : Matrix σ σ (MvPolynomial (pointed_extension_family 𝓛 s r' Ξ) ℤ) := Matrix.of fun i j =>
    X (.inr (.inl ((𝒩.span j).elim (fun a => .inr (.inr (.inl (.inl i, a)))) fun b =>
        .inr (.inr (.inr (.inl i, b))))))
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : IndexedCoordinateData (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T),
      aeval (specialization_at_marked_point 𝓛 d w t) M.det = (Matrix.of fun i j =>
          Sum.elim (w.A (.inl i)) (w.ν (.inl i)) (𝒩.span j)).det := by
    intro T _ d w t
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
    cases 𝒩.span j <;> rfl
  have h1 := transfer h hI (P := X (.inr (.inr p))) (b := card σ * (1 + card σ) + 1)
    (effective_form_bound_mono (by omega) (degree_coeff_bound_variable _))
        (effective_form_bound_mono (by omega) (bounded_det_2 M fun _ _ => degree_coeff_bound_variable _))
    (auxiliary_degree_bounds g W D l' (Nat.le_add_right _ r)).2.2 (by rw [key, aeval_X]; exact hp)
  rw [key, aeval_X] at h1
  rw [← h1]
  exact wed_100 (nm p)

end presentation_matrix_polynomial_identity_condition

theorem specialized_presentation_tangent_identities : presentation_matrix_polynomial_identity_condition := by
  intro _ σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c v h hI wed_100
  refine ⟨fun a b => presentation_matrix_polynomial_identity_condition.exists_dual_coordinate_expansion h hI a b, fun a i => ?_, fun a i => ?_, fun a i => ?_,
      fun a i hi => ?_,
    presentation_matrix_polynomial_identity_condition.is_unit_of_specialized_block_matrix h hI wed_100⟩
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

end w_arith.RelativeForm_1.ProjectiveImageCriterion

end

noncomputable section
namespace w_arith.RelativeForm_1.ProjectiveImageCriterion
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
variable {F : Type} [Field F]

private theorem bounded_rename_of_injective_1 {σ τ : Type} {f : σ → τ}
    (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) : Bounded_1 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem subst_rename_left {σ γ γ' : Type} {r : ℕ} (c : γ → F) (c' : γ' → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    subst (Sum.elim c c') (rename (Sum.map Sum.inl (Sum.inl : σ → σ ⊕ Fin r)) P) =
      rename Sum.inl (subst c P) := by
  simp only [subst, aeval_rename]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rcases i with k | l <;> simp [hp]

private theorem subst_extend_constants {ι γ γ' : Type} (c : γ → F) (c' : γ' → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst (Sum.elim c c') (rename (Sum.map Sum.inl id) P) = subst c P := by
  have h : (Sum.elim (fun k => C (Sum.elim c c' k)) X ∘ Sum.map Sum.inl id : γ ⊕ ι →
      MvPolynomial ι F) =
      Sum.elim (fun k => C (c k)) X := by
    funext i
    rcases i with k | l <;> rfl
  simp only [subst, aeval_rename, h]

private theorem aeval_substitution {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c P) = eval_nested_mv_polynomial c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* F) = eval_nested_mv_polynomial c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [eval_nested_mv_polynomial]
    · rintro (k | l) <;> simp [eval_nested_mv_polynomial]
  exact RingHom.congr_fun h P

private theorem pderiv_inr_rename_inl {σ ν : Type} (Q : MvPolynomial σ F) (j : ν) :
    pderiv (Sum.inr j : σ ⊕ ν) (rename Sum.inl Q) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (vars_rename _ _ h)
  exact Sum.inl_ne_inr hk

theorem finite_family_property : polynomial_degree_hypothesis := by
  intro σ γ' _ _ r g 𝓛 F _ c₀
    c' x V A hS hA
  classical
  have hF : ∀ l, subst (Sum.elim c₀ c') (lifted_relation_family 𝓛 γ' (.inl l)) =
      rename Sum.inl (subst c₀ (𝓛.R l)) :=
    fun l => subst_rename_left c₀ c' (𝓛.R l)
  have hG : ∀ i, subst (Sum.elim c₀ c') (lifted_relation_family 𝓛 γ' (.inr i)) = subst c₀ (𝓛.ρ i) :=
    fun i => subst_extend_constants c₀ c' (𝓛.ρ i)
  have hT : ∀ l, Sum.inl l ∈ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) ↔
      l ∈ Finset.univ.map 𝓛.e := by
    intro l; simp [Finset.mem_map]
  have hT' : ∀ i, Sum.inr i ∉ Finset.univ.map
      (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) := by
    intro i; simp [Finset.mem_map]
  refine ⟨?_, ?_, ?_⟩
  · rintro (l | i)
    · exact bounded_rename_of_injective_1 (Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩)
          (hS.2.1 l)
    · exact bounded_rename_of_injective_1 (Sum.map_injective.2
          ⟨Sum.inl_injective, Function.injective_id⟩)
        (hS.2.2 i)
  · rintro (l | i) hi <;> dsimp only
    · rw [hF, aeval_rename]
      exact hA.etale.1 l fun h => hi ((hT l).2 h)
    · rw [hG, aeval_substitution]
      exact hA.zero i
  · intro v wed_100 hsum
    have h1 : v ∘ Sum.inl = 0 := by
      apply hA.etale.2
      · intro l hl
        exact wed_100 _ ((hT l).2 hl)
      · intro l hl
        dsimp only
        have := hsum (.inl l) fun h => hl ((hT l).1 h)
        dsimp only at this
        rw [hF, Fintype.sum_sum_type] at this
        simpa [pderiv_rename Sum.inl_injective, aeval_rename, pderiv_inr_rename_inl] using this
    have h2 : v ∘ Sum.inr = 0 := by
      have dif_105 := hA.jacobian_ne_zero
      rw [complement_jacobian, AlgHom.map_det] at dif_105
      by_contra eva_108
      refine dif_105 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, eva_108, ?_⟩)
      funext i
      have := hsum (.inr i) (hT' i)
      dsimp only at this
      rw [hG, Fintype.sum_sum_type] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm, show ∀ l, v (.inl l) = 0 from congrFun h1]
          using this
    funext l
    rcases l with l | j
    · exact congrFun h1 l
    · exact congrFun h2 j

end w_arith.RelativeForm_1.ProjectiveImageCriterion

end

noncomputable section
namespace w_arith.RelativeForm_1.ProjectiveImageCriterion
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.One
open Fintype (card)
open w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
variable {F : Type} [Field F]

namespace height_reduction_of_bombieri_lang

private theorem eval_nested_clear_denominators {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : eval_nested_mv_polynomial c x P = aeval (Sum.elim c x) P := by
  rw [aeval_def]
  rfl

private def filtration_estimate_of_indep {κ γ' ι Ψ : Type} : κ ⊕ (ι ⊕ Ψ) → ((κ ⊕ γ') ⊕ ι) ⊕ Ψ :=
  Sum.elim (fun k => .inl (.inl (.inl k))) (Sum.elim (fun l => .inl (.inr l)) .inr)

private theorem rational_height_bound_of_bombieri_lang (hB : bombieri_lang_height_conjecture_1) (hIQ : polynomial_atlas_condition_6) {κ γ' ι Ψ Φ S : Type}
    [Fintype Ψ]
    [CommRing S] (m e : ℕ) (extension_set_of_finset : κ → F) (c' : γ' → F) (x : ι → F) (cS : κ ⊕ γ' → S) (q : Φ → F)
        (v : Φ → S)
    (co : ι → Φ) (sym : Ψ → Φ) (num den : Ψ → MvPolynomial ((κ ⊕ γ') ⊕ ι) ℤ) (h_arg_3123 : q ∘ co = x)
    (hsym : ∀ f, Bounded_1 e (num f) ∧ Bounded_1 e (den f) ∧ eval_nested_mv_polynomial (Sum.elim extension_set_of_finset c') x (den f) ≠ 0 ∧
      eval_nested_mv_polynomial (Sum.elim extension_set_of_finset c') x (den f) * q (sym f) = eval_nested_mv_polynomial (Sum.elim extension_set_of_finset c') x (num f))
    (hunit : ∀ f, IsUnit (eval_nested_mv_polynomial cS (v ∘ co) (den f)) ∧
      v (sym f) * eval_nested_mv_polynomial cS (v ∘ co) (den f) = eval_nested_mv_polynomial cS (v ∘ co) (num f))
    (h_arg_8866 : ∀ h, Bounded_1 (2 * (m + 1) * (card Ψ * e + 1)) h → eval_nested_mv_polynomial (Sum.elim extension_set_of_finset c') x h = 0 →
      eval_nested_mv_polynomial cS (v ∘ co) h = 0) :
    bounded_relation_transfer m (Sum.elim extension_set_of_finset (q ∘ Sum.elim co sym))
        (Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym)) := by
  have key := hIQ hB m e ((κ ⊕ γ') ⊕ ι) Ψ F S (Sum.elim (Sum.elim extension_set_of_finset c') x)
      (Sum.elim cS (v ∘ co)) num den
    (q ∘ sym) (v ∘ sym) (fun f => ⟨(hsym f).1, (hsym f).2.1⟩)
    (fun f => by
      rw [← eval_nested_clear_denominators, ← eval_nested_clear_denominators]
      exact ⟨(hsym f).2.2.1, (hsym f).2.2.2⟩)
    (fun f => by
      rw [← eval_nested_clear_denominators, ← eval_nested_clear_denominators, mul_comm]
      exact hunit f)
    (fun h hb h0 => by
      rw [← eval_nested_clear_denominators] at h0 ⊢
      exact h_arg_8866 h hb h0)
  have hy : Sum.elim (Sum.elim (Sum.elim extension_set_of_finset c') x) (q ∘ sym) ∘ filtration_estimate_of_indep =
      Sum.elim extension_set_of_finset (q ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f
    · rfl
    · exact (congrFun h_arg_3123 l).symm
    · rfl
  have hw : Sum.elim (Sum.elim cS (v ∘ co)) (v ∘ sym) ∘ filtration_estimate_of_indep =
      Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f <;> rfl
  intro h hb h0
  have hb' : Bounded_1 m (rename (filtration_estimate_of_indep (γ' := γ')) h) :=
    (hB (κ ⊕ (ι ⊕ Ψ)) (((κ ⊕ γ') ⊕ ι) ⊕ Ψ) m m h 0).2.2.2.2.2.2.2.2.2.1 hb _
  have := key _ hb' (by rw [aeval_rename, hy]; exact h0)
  rwa [aeval_rename, hw] at this

private theorem matrix_height_bound_of_bombieri_lang (hB : bombieri_lang_height_conjecture_1) {σ Φ ψ Ψ S : Type} [Fintype σ] [DecidableEq σ]
    [CommRing S]
    {s r r' δ g W D l' : ℕ} {𝓛 : PointedFieldExtension σ r} {c₀ : 𝓛.γ → F} {𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ}
    {x : σ ⊕ Fin r → F}
    {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
    {ν : Matrix (Fin r') (σ ⊕ Fin r) F}
    {q : Φ → F} {co : σ ⊕ Fin r → Φ} {sym : Ψ → Φ} {c : 𝓛.γ → S} {v : Φ → S}
    (h_loc_15316 : PresentationMatrixData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym)) (h_arg_3123 : q ∘ co = x)
    (h_arg_8866 : bounded_relation_transfer (reconstruction_degree_sum_bound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ Sum.elim co sym))
      (Sum.elim c (v ∘ Sum.elim co sym))) (l : σ ⊕ Fin r) : (𝒩.name.x l).elim 0 v = v (co l) := by
  let m := reconstruction_degree_sum_bound (card σ + r) g W D l'
  have hF : 2 ≤ m := by simp only [m, reconstruction_degree_sum_bound]; omega
  have mono : ∀ (P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ) (a b : ℕ), a ≤ b → Bounded_1 a P →
      Bounded_1 b P :=
    fun P a b => (hB _ Empty a b P 0).1
  have hX : ∀ i : 𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ), Bounded_1 1 (X i : MvPolynomial _ ℤ) :=
      (hB _ Empty 0 0 0 0).2.2.1
  have hx : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg IndexedCoordinateData.x h_loc_15316.names) l
  have h_loc_8304 : q (co l) = x l := congrFun h_arg_3123 l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hx
    have h0 : aeval (Sum.elim c₀ (q ∘ Sum.elim co sym))
        (X (.inr (.inl l)) : MvPolynomial (𝓛.γ ⊕ _) ℤ) = 0 := by
      rw [aeval_X]
      exact h_loc_8304.trans hx.symm
    have := h_arg_8866 _ (mono _ 1 m (by omega) (hX _)) h0
    rw [aeval_X] at this
    exact this.symm
  | some φ =>
    rw [hn] at hx
    obtain ⟨p, hp⟩ := h_loc_15316.named (.inl l) φ hn
    subst hp
    let P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p) - X (.inr (.inl l))
    have hb : Bounded_1 m P := by
      let Y : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr (.inl l))
      let Z : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p)
      have hneg : Bounded_1 1 (-Y) := (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Y 0).2.2.2.2.1 (hX _)
      have log_height_add_le_of_finrank_le : Bounded_1 2 (Z + -Y) :=
        (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Z (-Y)).2.2.2.2.2.1 (hX _) hneg
      have hP : P = Z + -Y := sub_eq_add_neg _ _
      rw [hP]
      exact mono _ 2 m hF log_height_add_le_of_finrank_le
    have h0 : aeval (Sum.elim c₀ (q ∘ Sum.elim co sym)) P = 0 := by
      simp only [P, map_sub, aeval_X]
      exact sub_eq_zero.mpr (hx.trans h_loc_8304.symm)
    have := h_arg_8866 P hb h0
    simp only [P, map_sub, aeval_X] at this
    exact sub_eq_zero.mp this

end height_reduction_of_bombieri_lang

open height_reduction_of_bombieri_lang in
theorem bombieri_lang_height_reduction : height_reduction_of_bombieri_lang := by
  intro hB hIQ hE hC h_le_3895 hN σ γ' γ Φ ψ Ψ _ _ _ s r r' δ g e W D l' 𝓛 F _ c₀
    𝒩 𝓜 I c' wei_130 x V A ν q num den co sym hM
    h_arg_3123 h_loc_15316 hsym S _ c T Θ v hI hP hT hunit h_arg_8866
  have h_loc_4227 := rational_height_bound_of_bombieri_lang hB hIQ (reconstruction_degree_sum_bound (card σ + r) g W D l') e c₀ c' x
      (c ∘ wei_130) q v co sym num den
    h_arg_3123 hsym hunit h_arg_8866
  have hu : ∀ φ, IsUnit (v φ) := fun φ =>
    IsUnit.of_mul_eq_one _ ((hM S c T Θ v hI hP.1 hP.2.1 hP.2.2).2.1 φ)
  have hT' : ∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i := fun i =>
    (matrix_height_bound_of_bombieri_lang hB h_loc_15316 h_arg_3123 h_loc_4227 (.inl (𝓛.e i))).trans (hT i)
  exact ⟨hE hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ wei_130 ∘ Sum.inl) T v h_loc_15316 h_loc_4227 hu hT',
    hC hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ wei_130 ∘ Sum.inl) v h_loc_15316 h_loc_4227 hu,
    h_le_3895 hB hN σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ wei_130 ∘ Sum.inl) v h_loc_15316 h_loc_4227 hu⟩

end w_arith.RelativeForm_1.ProjectiveImageCriterion

end
