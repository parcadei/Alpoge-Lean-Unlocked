import Mathlib
import P.ExistsSectionDerivativeMatrix_M13195

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.B.InvariantPairHypotheses

noncomputable section

theorem polynomial_relation_of_independent_subfamily {V : Type} (complex_block_matrix : Finset V) (j : V) (hj : j ∉ complex_block_matrix) (G : MvPolynomial V ℂ)
    (hG : G ∈ MvPolynomial.supported ℂ (insert j (↑complex_block_matrix : Set V))) (hne_106 : G ≠ 0) :
    ∃ Q : Polynomial (MvPolynomial complex_block_matrix ℂ), Q ≠ 0 ∧ Q.natDegree ≤ MvPolynomial.degreeOf j G ∧
      ∀ (B : Type) [CommRing B] (φ : MvPolynomial V ℂ →+* B),
        Polynomial.eval (φ (MvPolynomial.X j))
          (Q.map (φ.comp (MvPolynomial.rename (Subtype.val : complex_block_matrix → V)).toRingHom)) = φ G := by
  classical
  let W := {v : V // v ≠ j}
  let e : Option W ≃ V := Equiv.optionSubtypeNe j
  let E : MvPolynomial V ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial W ℂ) :=
    (MvPolynomial.renameEquiv ℂ e.symm).trans (MvPolynomial.optionEquivLeft ℂ W)
  have h_loc_1884 : E (MvPolynomial.X j) = Polynomial.X := by
    have h1 : e.symm j = none := e.symm_apply_eq.2 rfl
    simp only [E, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, h1,
      MvPolynomial.optionEquivLeft_X_none]
  let incl : complex_block_matrix → W := fun i => ⟨i.1, fun h => hj (h ▸ i.2)⟩
  have h_inj_98 : Function.Injective incl := by
    intro a b h
    exact Subtype.ext (by simpa [incl] using congrArg Subtype.val h)
  have h_loc_24041 : ∀ i : complex_block_matrix, E (MvPolynomial.X i.1) = Polynomial.C (MvPolynomial.X (incl i)) := by
    intro i
    have eva_108 : i.1 ≠ j := fun h => hj (h ▸ i.2)
    simp [E, e, Equiv.optionSubtypeNe_symm_of_ne eva_108, MvPolynomial.optionEquivLeft_X_some, incl]
  let ρ : MvPolynomial complex_block_matrix ℂ →ₐ[ℂ] MvPolynomial W ℂ := MvPolynomial.rename incl
  let Φ : Polynomial (MvPolynomial complex_block_matrix ℂ) →ₐ[ℂ] Polynomial (MvPolynomial W ℂ) :=
    Polynomial.mapAlgHom ρ
  have hmem : E G ∈ Φ.range := by
    have hle : MvPolynomial.supported ℂ (insert j (↑complex_block_matrix : Set V)) ≤
        Φ.range.comap E.toAlgHom := by
      rw [MvPolynomial.supported_eq_adjoin_X, Algebra.adjoin_le_iff]
      rintro _ ⟨v, wed_100, rfl⟩
      rcases wed_100 with rfl | wed_100
      · exact ⟨Polynomial.X, by simp [Φ, h_loc_1884]⟩
      · refine ⟨Polynomial.C (MvPolynomial.X ⟨v, wed_100⟩), ?_⟩
        have := h_loc_24041 ⟨v, wed_100⟩
        simp [Φ, ρ, this]
    exact hle hG
  obtain ⟨Q, hQ⟩ := hmem
  have h_loc_11629 : Q.map ρ.toRingHom = E G := by
    rw [← hQ]; simp [Φ]
  have h_inj_133 : Function.Injective ρ.toRingHom := MvPolynomial.rename_injective incl h_inj_98
  refine ⟨Q, ?_, ?_, ?_⟩
  · rintro rfl
    apply hne_106
    have : E G = 0 := by rw [← h_loc_11629]; simp
    simpa using this
  · rw [← Polynomial.natDegree_map_eq_of_injective h_inj_133, h_loc_11629]
    simp only [E, AlgEquiv.trans_apply, MvPolynomial.natDegree_optionEquivLeft]
    have h1 : (none : Option W) = e.symm j := (Equiv.optionSubtypeNe_symm_self j).symm
    rw [MvPolynomial.renameEquiv_apply, h1, MvPolynomial.degreeOf_rename_of_injective e.symm.injective]
  · intro B _ φ
    let ψ : Polynomial (MvPolynomial W ℂ) →+* B := φ.comp E.symm.toRingEquiv.toRingHom
    have hψ : ψ = Polynomial.eval₂RingHom (ψ.comp Polynomial.C) (φ (MvPolynomial.X j)) := by
      apply Polynomial.ringHom_ext
      · intro a; simp
      · simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        simp [ψ, ← h_loc_1884]
    have hcomp : (ψ.comp Polynomial.C).comp ρ.toRingHom =
        φ.comp (MvPolynomial.rename (Subtype.val : complex_block_matrix → V)).toRingHom := by
      have : (E.symm.toAlgHom.comp ((Polynomial.CAlgHom (R := ℂ)).comp ρ)) =
          MvPolynomial.rename (Subtype.val : complex_block_matrix → V) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, MvPolynomial.rename_X]
        change E.symm _ = _
        rw [AlgEquiv.symm_apply_eq, h_loc_24041 i]
        simp [ρ]
      have hC : ∀ p : ℂ, E.symm (Polynomial.C (MvPolynomial.C p)) = MvPolynomial.C p := by
        intro p
        rw [AlgEquiv.symm_apply_eq]
        simp [E, MvPolynomial.optionEquivLeft_C]
      ext p
      · simp only [RingHom.comp_apply]
        simp [ψ, ρ, hC]
      · simp only [RingHom.comp_apply]
        rw [← this]; simp [ψ]
    have key : φ G = ψ (Q.map ρ.toRingHom) := by
      rw [h_loc_11629]; simp [ψ]
    rw [key, hψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, hcomp, Polynomial.eval_map]

abbrev CyclotomicBaseField {V : Type} (complex_block_matrix : Finset V) : Type := FractionRing (MvPolynomial complex_block_matrix ℂ)

abbrev AffineLieMorphism {V : Type} (complex_block_matrix : Finset V) : Type := AlgebraicClosure (CyclotomicBaseField complex_block_matrix)

theorem injective_affine_lie_algebra_map {V : Type} (complex_block_matrix : Finset V) :
    Function.Injective (algebraMap (MvPolynomial complex_block_matrix ℂ) (AffineLieMorphism complex_block_matrix)) := by
  rw [IsScalarTower.algebraMap_eq (MvPolynomial complex_block_matrix ℂ) (CyclotomicBaseField complex_block_matrix) (AffineLieMorphism complex_block_matrix)]
  exact (algebraMap (CyclotomicBaseField complex_block_matrix) (AffineLieMorphism complex_block_matrix)).injective.comp (IsFractionRing.injective _ _)


theorem algebraic_of_injective_tower (R S M : Type) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [Field M] [IsAlgClosed M] [Algebra R M]
    (hS : Function.Injective (algebraMap R S)) (hM : Function.Injective (algebraMap R M))
    (halg : Algebra.IsAlgebraic R S) :
    ∃ ψ : S →ₐ[R] M, Function.Injective ψ := by
  haveI : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.2 hS
  haveI : Module.IsTorsionFree R M := Module.isTorsionFree_iff_algebraMap_injective.2 hM
  let h_loc_17097 : S →ₐ[R] M := IsAlgClosed.lift
  refine ⟨h_loc_17097, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra eva_108
  have hc := Ideal.comap_ne_bot_of_algebraic_mem (I := RingHom.ker h_loc_17097) eva_108
    (RingHom.mem_ker.2 hx) (halg.isAlgebraic x)
  apply hc
  rw [eq_bot_iff]
  intro y hy
  rw [Ideal.mem_comap, RingHom.mem_ker] at hy
  have e1 : algebraMap R M y = 0 := by
    rw [← h_loc_17097.commutes]; exact hy
  rw [Ideal.mem_bot]
  exact hM (by rw [e1, map_zero])

theorem algebraic_of_surjective_polynomial_map {V : Type} (R S : Type) [CommRing R] [IsDomain R] [CommRing S]
    [Algebra R S] (g : MvPolynomial V ℂ →+* S) (hg : Function.Surjective g)
    (hC : ∀ c : ℂ, ∃ r : R, algebraMap R S r = g (MvPolynomial.C c))
    (hX : ∀ v, IsAlgebraic R (g (MvPolynomial.X v))) : Algebra.IsAlgebraic R S := by
  constructor
  intro a
  obtain ⟨f, rfl⟩ := hg a
  have hf : g f ∈ Subalgebra.algebraicClosure R S := by
    induction f using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨r, hr⟩ := hC c
      rw [← hr]; exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul]
      exact mul_mem hp ((Subalgebra.mem_algebraicClosure _ _).2 (hX v))
  exact (Subalgebra.mem_algebraicClosure _ _).1 hf

theorem exists_group_hom_of_mul_on_points {V : Type} (complex_block_matrix : Finset V) (δ : ℕ) (G : V → MvPolynomial V ℂ)
    (hG : ∀ j, j ∉ complex_block_matrix → G j ≠ 0 ∧ G j ∈ MvPolynomial.supported ℂ (insert j (↑complex_block_matrix : Set V)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ)
    (𝔭 : Ideal (MvPolynomial V ℂ)) (h_prime_4 : 𝔭 ∈ stable_polynomial_ideals complex_block_matrix G) :
    ∃ ψ : MvPolynomial V ℂ →+* AffineLieMorphism complex_block_matrix, RingHom.ker ψ = 𝔭 ∧
      ψ.comp (MvPolynomial.rename (Subtype.val : complex_block_matrix → V)).toRingHom =
        algebraMap (MvPolynomial complex_block_matrix ℂ) (AffineLieMorphism complex_block_matrix) := by
  classical
  obtain ⟨hprime, h_loc_24264, h_loc_14297⟩ := h_prime_4
  haveI := hprime
  letI : Algebra (MvPolynomial complex_block_matrix ℂ) (MvPolynomial V ℂ ⧸ 𝔭) :=
    ((Ideal.Quotient.mk 𝔭).comp (MvPolynomial.rename (Subtype.val : complex_block_matrix → V)).toRingHom).toAlgebra
  have is_unit_of_matrix_base_change : ∀ p, algebraMap (MvPolynomial complex_block_matrix ℂ) (MvPolynomial V ℂ ⧸ 𝔭) p =
      Ideal.Quotient.mk 𝔭 (MvPolynomial.rename (Subtype.val : complex_block_matrix → V) p) := fun p => rfl
  have inj : Function.Injective (algebraMap (MvPolynomial complex_block_matrix ℂ) (MvPolynomial V ℂ ⧸ 𝔭)) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [is_unit_of_matrix_base_change, Ideal.Quotient.eq_zero_iff_mem] at hp
    have hs : MvPolynomial.rename (Subtype.val : complex_block_matrix → V) p ∈
        MvPolynomial.supported ℂ (↑complex_block_matrix : Set V) := by
      rw [MvPolynomial.supported_eq_range_rename]; exact ⟨p, rfl⟩
    have h0 := h_loc_14297 _ hs hp
    exact MvPolynomial.rename_injective _ Subtype.val_injective (by rw [map_zero]; exact h0)
  have hX : ∀ v, IsAlgebraic (MvPolynomial complex_block_matrix ℂ)
      (Ideal.Quotient.mk 𝔭 (MvPolynomial.X v : MvPolynomial V ℂ)) := by
    intro v
    by_cases wed_100 : v ∈ complex_block_matrix
    · have e1 : Ideal.Quotient.mk 𝔭 (MvPolynomial.X v) =
          algebraMap (MvPolynomial complex_block_matrix ℂ) (MvPolynomial V ℂ ⧸ 𝔭) (MvPolynomial.X ⟨v, wed_100⟩) := by
        rw [is_unit_of_matrix_base_change]
        exact (congrArg (Ideal.Quotient.mk 𝔭) (MvPolynomial.rename_X Subtype.val ⟨v, wed_100⟩)).symm
      rw [e1]; exact isAlgebraic_algebraMap _
    · obtain ⟨h0, hs, -⟩ := hG v wed_100
      obtain ⟨Q, h_ne_zero_368, -, exi_115⟩ := polynomial_relation_of_independent_subfamily complex_block_matrix v wed_100 (G v) hs h0
      refine ⟨Q, h_ne_zero_368, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      have e2 := exi_115 (MvPolynomial V ℂ ⧸ 𝔭) (Ideal.Quotient.mk 𝔭)
      have spe_100 : algebraMap (MvPolynomial complex_block_matrix ℂ) (MvPolynomial V ℂ ⧸ 𝔭) =
          (Ideal.Quotient.mk 𝔭).comp (MvPolynomial.rename (Subtype.val : complex_block_matrix → V)).toRingHom := rfl
      rw [spe_100, e2, Ideal.Quotient.eq_zero_iff_mem]
      exact h_loc_24264 v wed_100
  have halg : Algebra.IsAlgebraic (MvPolynomial complex_block_matrix ℂ) (MvPolynomial V ℂ ⧸ 𝔭) := by
    refine algebraic_of_surjective_polynomial_map _ _ (Ideal.Quotient.mk 𝔭) Ideal.Quotient.mk_surjective ?_ hX
    intro c
    refine ⟨MvPolynomial.C c, ?_⟩
    rw [is_unit_of_matrix_base_change]
    exact congrArg (Ideal.Quotient.mk 𝔭) (MvPolynomial.rename_C Subtype.val c)
  obtain ⟨h_loc_17097, h_arg_7499⟩ := algebraic_of_injective_tower (MvPolynomial complex_block_matrix ℂ) (MvPolynomial V ℂ ⧸ 𝔭) (AffineLieMorphism complex_block_matrix)
    inj (injective_affine_lie_algebra_map complex_block_matrix) halg
  refine ⟨h_loc_17097.toRingHom.comp (Ideal.Quotient.mk 𝔭), ?_, ?_⟩
  · ext f
    rw [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_eq_zero_iff h_loc_17097 h_arg_7499, Ideal.Quotient.eq_zero_iff_mem]
  · refine RingHom.ext fun p => ?_
    show h_loc_17097 (algebraMap (MvPolynomial complex_block_matrix ℂ) (MvPolynomial V ℂ ⧸ 𝔭) p) = _
    exact h_loc_17097.commutes p

theorem analytic_field_polynomial_criterion : AnalyticFieldExtensions_1.B.section_derivative_analytic_chart_condition := by
  intro V _ complex_block_matrix δ G hG
  classical
  let P0 := MvPolynomial complex_block_matrix ℂ
  let L := AffineLieMorphism complex_block_matrix
  let ι := algebraMap P0 L
  let θ : P0 →+* MvPolynomial V ℂ := (MvPolynomial.rename (Subtype.val : complex_block_matrix → V)).toRingHom
  let N := {j : V // j ∉ complex_block_matrix}
  have hQ : ∀ j : N, ∃ Q : Polynomial P0, Q ≠ 0 ∧ Q.natDegree ≤ δ ∧
      ∀ (B : Type) [CommRing B] (φ : MvPolynomial V ℂ →+* B),
        Polynomial.eval (φ (MvPolynomial.X j.1)) (Q.map (φ.comp θ)) = φ (G j.1) := by
    intro j
    obtain ⟨h0, hs, hd⟩ := hG j.1 j.2
    obtain ⟨Q, h_ne_zero_368, h_loc_7783, exi_115⟩ := polynomial_relation_of_independent_subfamily complex_block_matrix j.1 j.2 (G j.1) hs h0
    exact ⟨Q, h_ne_zero_368, h_loc_7783.trans hd, exi_115⟩
  choose Q h_ne_zero_368 h_loc_7783 h_arg_1116 using hQ
  have hψ : ∀ 𝔭 (_ : 𝔭 ∈ stable_polynomial_ideals complex_block_matrix G), ∃ ψ : MvPolynomial V ℂ →+* L, RingHom.ker ψ = 𝔭 ∧
      ψ.comp θ = ι := fun 𝔭 h => exists_group_hom_of_mul_on_points complex_block_matrix δ G hG 𝔭 h
  have key : ∀ 𝔭 (h : 𝔭 ∈ stable_polynomial_ideals complex_block_matrix G) p, Classical.choose (hψ 𝔭 h) (θ p) = ι p := by
    intro 𝔭 h p
    rw [← RingHom.comp_apply, (Classical.choose_spec (hψ 𝔭 h)).2]
  let R : N → Finset L := fun j => ((Q j).map ι).roots.toFinset
  let T : Finset (N → L) := Fintype.piFinset R
  let F : Ideal (MvPolynomial V ℂ) → (N → L) := fun 𝔭 =>
    if h : 𝔭 ∈ stable_polynomial_ideals complex_block_matrix G then fun j => (Classical.choose (hψ 𝔭 h)) (MvPolynomial.X j.1)
    else 0
  have hF : ∀ 𝔭 ∈ stable_polynomial_ideals complex_block_matrix G, F 𝔭 ∈ (↑T : Set (N → L)) := by
    intro 𝔭 h
    have exists_det_difference_representation := (Classical.choose_spec (hψ 𝔭 h)).1
    have hcomp := (Classical.choose_spec (hψ 𝔭 h)).2
    simp only [F, dif_pos h]
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    have eva_108 : (Q j).map ι ≠ 0 := (Polynomial.map_ne_zero_iff (injective_affine_lie_algebra_map complex_block_matrix)).2 (h_ne_zero_368 j)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots eva_108, Polynomial.IsRoot.def]
    have e1 := h_arg_1116 j L (Classical.choose (hψ 𝔭 h))
    rw [hcomp] at e1
    rw [e1, ← RingHom.mem_ker, exists_det_difference_representation]
    exact h.2.1 j.1 j.2
  have hinj : Set.InjOn F (stable_polynomial_ideals complex_block_matrix G) := by
    intro 𝔭 h 𝔮 h' heq
    simp only [F, dif_pos h, dif_pos h'] at heq
    have h_loc_5482 : Classical.choose (hψ 𝔭 h) = Classical.choose (hψ 𝔮 h') := by
      apply MvPolynomial.ringHom_ext
      · intro r
        have e1 : (MvPolynomial.C r : MvPolynomial V ℂ) = θ (MvPolynomial.C r) :=
          (MvPolynomial.rename_C Subtype.val r).symm
        rw [e1, key 𝔭 h, key 𝔮 h']
      · intro v
        by_cases wed_100 : v ∈ complex_block_matrix
        · have e1 : (MvPolynomial.X v : MvPolynomial V ℂ) = θ (MvPolynomial.X ⟨v, wed_100⟩) :=
            (MvPolynomial.rename_X Subtype.val ⟨v, wed_100⟩).symm
          rw [e1, key 𝔭 h, key 𝔮 h']
        · exact congrFun heq ⟨v, wed_100⟩
    rw [← (Classical.choose_spec (hψ 𝔭 h)).1, ← (Classical.choose_spec (hψ 𝔮 h')).1, h_loc_5482]
  have hfin : (stable_polynomial_ideals complex_block_matrix G).Finite :=
    Set.Finite.of_finite_image
      ((T.finite_toSet).subset (by rintro _ ⟨𝔭, h, rfl⟩; exact hF 𝔭 h)) hinj
  have hR : ∀ j ∈ (Finset.univ : Finset N), (R j).card ≤ δ := fun j _ =>
    (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (h_loc_7783 j)))
  refine ⟨hfin, ?_⟩
  calc (stable_polynomial_ideals complex_block_matrix G).ncard ≤ (↑T : Set (N → L)).ncard :=
        Set.ncard_le_ncard_of_injOn F hF hinj T.finite_toSet
    _ = T.card := Set.ncard_coe_finset T
    _ = ∏ j, (R j).card := Fintype.card_piFinset R
    _ ≤ δ ^ (Finset.univ : Finset N).card := Finset.prod_le_pow_card _ _ _ hR
    _ = δ ^ (Fintype.card V - complex_block_matrix.card) := by
        congr 1
        rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_coe]

end

end AnalyticFieldExtensions_1.B.InvariantPairHypotheses
