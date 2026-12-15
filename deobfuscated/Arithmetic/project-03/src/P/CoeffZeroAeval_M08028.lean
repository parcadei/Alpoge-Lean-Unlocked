module
public import P.WeightedWittForms_M37192

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.ExplicitInequalities_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section Witt

variable {p : ℕ} [Fact p.Prime] {σ A : Type} [CommRing A]

theorem coeff_zero_aeval (y : WittCoordinateLift p σ A) (G : MvPolynomial σ ℤ) :
    (aeval y G).coeff 0 = aeval (fun l => (y l).coeff 0) G := by
  have := DFunLike.congr_fun
    (comp_aeval y (WittVector.constantCoeff (p := p) (R := A)).toIntAlgHom) G
  rw [AlgHom.comp_apply] at this
  exact this

theorem aeval_constant_coeff_eq_zero {y : WittCoordinateLift p σ A} {G : MvPolynomial σ ℤ} (h : aeval y G = 0) :
    aeval (fun l => (y l).coeff 0) G = 0 := by
  rw [← coeff_zero_aeval, h, WittVector.zero_coeff]

theorem coeff_zero_pow_mul {t : WittVector p A} (ht : t.coeff 0 = 1) (n : ℕ)
    (w : WittVector p A) : (t ^ n * w).coeff 0 = w.coeff 0 := by
  rw [WittVector.mul_coeff_zero, ← WittVector.constantCoeff_apply, map_pow,
    WittVector.constantCoeff_apply, ht, one_pow, one_mul]

end Witt

theorem is_weighted_homogeneous_rename {σ τ R M : Type*} [CommSemiring R] [AddCommMonoid M]
    {w : σ → M} {w' : τ → M} {e : σ → τ} (he : ∀ i, w' (e i) = w i) {G : MvPolynomial σ R}
    {m : M} (hG : G.IsWeightedHomogeneous w m) : (rename e G).IsWeightedHomogeneous w' m := by
  rw [G.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [rename_monomial]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hG (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  simp [he]

theorem weighted_degree_mul_le_of_weight_zero {σ R : Type*} [CommSemiring R] {w : σ → ℕ}
    {E : MvPolynomial σ R} (hE : E.IsWeightedHomogeneous w 0) (T : MvPolynomial σ R) :
    (E * T).weightedTotalDegree w ≤ T.weightedTotalDegree w := by
  classical
  refine Finset.sup_le fun d hd => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [map_add, hE (mem_support_iff.mp ha), zero_add]
  exact le_weightedTotalDegree w hb

section Cone

variable (𝒞 : Cone)

def constant_degree_atlas (l : 𝒞.θ ⊕ 𝒞.η) : RelationTerm 𝒞.depth :=
  ⟨(l, 0), by cases l <;> simp [Cone.depth]⟩

def cone_relation_term (m : 𝒞.θ) : RelationTerm 𝒞.depth :=
  ⟨(.inl m, 1), by simp [Cone.depth]⟩

theorem constant_degree_atlas_injective : Function.Injective (constant_degree_atlas 𝒞) :=
  fun _ _ h => congrArg (fun v : RelationTerm 𝒞.depth => v.1.1) h

variable {𝒞}

theorem relation_term_cases (v : RelationTerm 𝒞.depth) :
    (∃ l, v = constant_degree_atlas 𝒞 l) ∨ ∃ m, v = cone_relation_term 𝒞 m := by
  obtain ⟨⟨l, n⟩, h⟩ := v
  rcases l with m | y
  · have hn : n < 2 := h
    interval_cases n
    exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
  · have hn : n < 1 := h
    interval_cases n
    exact .inl ⟨_, rfl⟩

variable {k : Type} [CommRing k]

theorem eval_rename_constant_degree {p : ℕ} {A : Type} [CommRing A] [Algebra k A]
    (y : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) A) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :
    ev k 𝒞.depth y (rename (constant_degree_atlas 𝒞) G) = aeval (fun l => (y l).coeff 0) G := by
  rw [ev, aeval_rename]
  rfl

theorem rename_weighted_homogeneous (p : ℕ) {G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k} {m : ℕ}
    (hG : G.IsWeightedHomogeneous 𝒞.weighted_norm_mul_le m) :
    (rename (constant_degree_atlas 𝒞) G).IsWeightedHomogeneous (fun v => 𝒞.weighted_norm_mul_le v.1.1 * p ^ v.1.2) m :=
  is_weighted_homogeneous_rename (fun l => by simp [constant_degree_atlas]) hG

theorem rename_weight_zero (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :
    (rename (constant_degree_atlas 𝒞) G).IsWeightedHomogeneous (fun v => v.1.2) 0 :=
  is_weighted_homogeneous_rename (w := fun _ => 0) (fun l => by simp [constant_degree_atlas])
    fun d _ => by simp [Finsupp.weight_apply]

end Cone

end w_arith.AbelianHeights_1.ExplicitInequalities_1
