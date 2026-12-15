import P.FinsumOverFiberEqBaseAddIte_M06603

noncomputable section
namespace w_arith.witt_homogeneous_certificate
open NumberField Height MvPolynomial Module NumberFieldPolynomials_2

private def split {τ : Type} [DecidableEq τ] (D : Finset τ) : {s // s ∉ D} ⊕ D ≃ τ where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun l := if h : l ∈ D then .inr ⟨l, h⟩ else .inl ⟨l, h⟩
  left_inv := by rintro (⟨l, h⟩ | ⟨l, h⟩) <;> simp [h]
  right_inv l := by by_cases h : l ∈ D <;> simp [h]

private lemma weight_map_domain_2 {ι ι' M : Type} [AddCommMonoid M] (f : ι → ι') (w : ι' → M) (u : ι →₀ ℕ) :
    Finsupp.weight w (u.mapDomain f) = Finsupp.weight (w ∘ f) u := by
  simp [Finsupp.weight_apply, Finsupp.sum_mapDomain_index, add_smul]

private lemma mul_108 {ι ι' B : Type} [DecidableEq B] {β : ι → B} {β' : ι' → B} {n : ℕ} {f : ι → ι'}
    (hf : Function.Injective f) (hβ : ∀ l, β' (f l) = β l) {P : MvPolynomial ι ℤ} (hP : projective_point_field_condition β n P) :
    projective_point_field_condition β' n (rename f P) := by
  classical
  obtain ⟨⟨k, hk⟩, exists_weighted_homogeneous_monic_relation, hc⟩ := hP
  refine ⟨⟨k, fun {d} hd => ?_⟩, ?_, fun α => ?_⟩
  · rw [← MvPolynomial.mem_support_iff, support_rename_of_injective hf, Finset.mem_image] at hd
    obtain ⟨u, hu, rfl⟩ := hd
    rw [weight_map_domain_2]
    convert hk (MvPolynomial.mem_support_iff.mp hu) using 3
    funext l
    simp [hβ]
  · exact (totalDegree_rename_le f P).trans exists_weighted_homogeneous_monic_relation
  · by_cases hα : α ∈ (rename f P).support
    · rw [support_rename_of_injective hf, Finset.mem_image] at hα
      obtain ⟨u, -, rfl⟩ := hα
      rw [coeff_rename_mapDomain f hf]
      exact hc u
    · rw [MvPolynomial.notMem_support_iff.mp hα]
      simp

section Transport
variable {τ ι F : Type} [Field F]

private lemma aeval_pderiv_rename_subtype (g : ι ≃ τ) (x : τ → F) (P : MvPolynomial τ ℤ) (l : ι) :
    aeval (x ∘ g) (pderiv l (rename g.symm P)) = aeval x (pderiv (g l) P) := by
  conv_lhs => rw [← g.symm_apply_apply l]
  have hx : (x ∘ g) ∘ g.symm = x := by
    funext t
    simp
  rw [pderiv_rename g.symm.injective, aeval_rename, hx]

private lemma aeval_comp_rename_symm (g : ι ≃ τ) (x : τ → F) (P : MvPolynomial τ ℤ) :
    aeval (x ∘ g) (rename g.symm P) = aeval x P := by
  have hx : (x ∘ g) ∘ g.symm = x := by
    funext t
    simp
  rw [aeval_rename, hx]

private lemma jacobian_minor_preimage {σ : Type} [Fintype σ] [DecidableEq σ] (g : ι → τ) (Λ : Set τ) (x : τ → F)
    (w : σ → τ → F) (I J : σ → ι) :
    jacobian_minor (g ⁻¹' Λ) (x ∘ g) (fun s => w s ∘ g) I J = jacobian_minor Λ x w (g ∘ I) (g ∘ J) := rfl

variable [NumberField F]

private lemma fiber_height_reindex {B : Type} (g : ι ≃ τ) (β : τ → B) (x : τ → F) (b : B) :
    fib_104 (β ∘ g) (x ∘ g) b = fib_104 β x b := by
  unfold fib_104
  exact logHeight_comp_equiv (g.subtypeEquiv fun _ => Iff.rfl) (fun l : {l // β l = b} => x l)

private lemma affine_ratio_height_reindex {B : Type} (g : ι ≃ τ) (β : τ → B) (Λ : Set τ) (x : τ → F) :
    affine_ratio_height (β ∘ g) (g ⁻¹' Λ) (x ∘ g) = affine_ratio_height β Λ x := by
  unfold affine_ratio_height
  congr! 3 with w
  constructor
  · rintro ⟨l, hl, l', h1, h2⟩
    exact ⟨g l, hl, g l', h1, h2⟩
  · rintro ⟨l, hl, l', h1, h2⟩
    refine ⟨g.symm l, by simpa using hl, g.symm l', by simpa using h1, by simpa using h2⟩

end Transport

theorem number_field_polynomial_height_condition : number_field_polynomial_bound_4 := by
  intro evaluation_at_injective_places 𝒟 e B C hG τ F _ _ _ _ β x n S v Λ wed_100 hp hcard exists_weighted_homogeneous_monic_relation hΛ
  let g := split S.D
  have hG' := hG n {s // s ∉ S.D} S.D Bool (β ∘ g) (fun i => rename g.symm (S.R i.1)) (g ⁻¹' Λ)
    (hp.imp_right fun h => by simp [h]) (by rw [Fintype.card_congr g]; exact hcard)
    (fun i => mul_108 g.symm.injective (fun l => by simp) (S.small i.1 i.2)) F (x ∘ g)
    (fun s => v s.1 ∘ g) exists_weighted_homogeneous_monic_relation (fun l hl => hΛ _ hl) (fun i => by rw [aeval_comp_rename_symm]; exact S.zero i.1 i.2)
    (by
      convert S.jacobian using 2
      funext i j
      exact aeval_pderiv_rename_subtype g x _ _)
    (fun s t => by
      have := (wed_100 s.1 s.2).1 t.1 t.2
      simpa [g, split, Subtype.ext_iff] using this)
    (fun s i => by
      simp only [Function.comp_apply, aeval_pderiv_rename_subtype]
      exact (Equiv.sum_comp g (fun l => v s.1 l * aeval x (pderiv l (S.R i.1)))).trans ((wed_100 s.1 s.2).2 i.1 i.2))
  rcases hG' with ⟨H, h_ne_zero_173, hHs, h_loc_17913⟩ | hle
  · refine Or.inl ⟨rename Subtype.val H, fun h => h_ne_zero_173 (rename_injective _ Subtype.val_injective (by simpa using h)),
      mul_108 Subtype.val_injective (fun _ => rfl) hHs, fun l hl => ?_, by rw [aeval_rename]; exact h_loc_17913⟩
    obtain ⟨s, -, rfl⟩ := mem_vars_rename _ _ hl
    exact s.2
  · refine Or.inr ?_
    let E : {p : ({s // s ∉ S.D} → {s // s ∉ S.D} ⊕ S.D) × ({s // s ∉ S.D} → {s // s ∉ S.D} ⊕ S.D) //
        (β ∘ g) ∘ p.1 = (β ∘ g) ∘ .inl ∧ (β ∘ g) ∘ p.2 = (β ∘ g) ∘ .inl} ≃
        {p : ({s // s ∉ S.D} → τ) × ({s // s ∉ S.D} → τ) // β ∘ p.1 = β ∘ Subtype.val ∧ β ∘ p.2 = β ∘ Subtype.val} :=
      ((Equiv.arrowCongr (.refl _) g).prodCongr (Equiv.arrowCongr (.refl _) g)).subtypeEquiv fun _ => Iff.rfl
    have hme_109 : ∑ s, fib_104 (β ∘ g) (x ∘ g) ((β ∘ g) (.inl s)) =
        ∑ s : {s // s ∉ S.D}, fib_104 β x (β s.1) :=
      Finset.sum_congr rfl fun s _ => fiber_height_reindex g β x _
    have szp_100 : ∑ b, fib_104 (β ∘ g) (x ∘ g) b = ∑ b, fib_104 β x b :=
      Finset.sum_congr rfl fun b _ => fiber_height_reindex g β x b
    rw [hme_109, szp_100, affine_ratio_height_reindex] at hle
    rw [← logHeight_comp_equiv E]
    exact hle

end w_arith.witt_homogeneous_certificate
