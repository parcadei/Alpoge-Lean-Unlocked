import P.TorsionEncard_M48535

namespace NumberFieldEmbeddings_1

open CategoryTheory AlgebraicGeometry Eff_100 Limits

private theorem independent_germ_family_bound {F : Type} [Field F] (A : Abe_100 F) {g : ℕ} (hg : topologicalKrullDim A.X.left ≤ g) : dim A ≤ g := by
  unfold dim
  generalize topologicalKrullDim A.X.left = k at hg
  induction k using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
    have : k ≤ (g : ℕ∞) := by exact_mod_cast hg
    simpa using ENat.toNat_le_of_le_natCast this

private theorem faltings_bound_base_change_equiv {F K : Type} [Field F] [Field K] (φ : F ≃+* K) (A : Abe_100 F) :
    dim (laurent_subalgebra_base_change φ.toRingHom A) = dim A := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  have e : topologicalKrullDim (pullback A.X.hom (specMap_1 φ.toRingHom) : Scheme) = topologicalKrullDim A.X.left :=
    IsHomeomorph.topologicalKrullDim_eq _
      (Scheme.homeoOfIso (asIso (pullback.fst A.X.hom (specMap_1 φ.toRingHom)))).isHomeomorph
  exact congrArg (fun k : WithBot ℕ∞ => (k.unbotD 0).toNat) e

private theorem encard_torsion_le_of_injective {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (inj : Function.Injective f) :
    {P : G | IsOfFinAddOrder P}.encard ≤ {P : H | IsOfFinAddOrder P}.encard := by
  rw [← inj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨P, hP, rfl⟩
  exact AddMonoidHom.isOfFinAddOrder _ hP

private theorem torsion_encard_le_base_change {F K : Type} [Field F] [Field K] (j : F →+* K) [Epi (specMap_1 j)] (A : Abe_100 F) :
    {P : WittCoordinateLift A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : WittCoordinateLift (laurent_subalgebra_base_change j A) (RingHom.id K) | IsOfFinAddOrder P}.encard := by
  obtain ⟨u, -⟩ := exists_add_equiv_base_change j A (RingHom.id K)
  refine le_trans (encard_torsion_le_of_injective
    (WittCoordinateLift.map A (i := RingHom.id F) (i' := (RingHom.id K).comp j) j (RingHom.ext fun _ => rfl))
    fun P Q e => WittCoordinateLift.ext ?_) (encard_torsion_le_of_injective u.toAddMonoidHom u.injective)
  have k : specMap_1 j ≫ P.derivation_compatibility_of_realizations = specMap_1 j ≫ Q.derivation_compatibility_of_realizations := congrArg WittCoordinateLift.derivation_compatibility_of_realizations e
  exact (cancel_epi _).1 k

private theorem torsion_encard_base_change_equiv {F K : Type} [Field F] [Field K] (φ : F ≃+* K) (A : Abe_100 F) :
    {P : WittCoordinateLift A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : WittCoordinateLift (laurent_subalgebra_base_change φ.toRingHom A) (RingHom.id K) | IsOfFinAddOrder P}.encard := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  exact torsion_encard_le_base_change φ.toRingHom A

theorem field_degree_condition_1.galois_matrix_factorization_bound {g d t : ℕ} (h : field_degree_condition_1 g d t) (F : Type) [Field F] [NumberField F] (A : Abe_100 F)
    (hd : Module.finrank ℚ F ≤ d) (hg : topologicalKrullDim A.X.left ≤ g) :
    {P : WittCoordinateLift A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤ t := by
  have := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨K, ⟨φ⟩⟩ : ∃ K : Equ_100, Nonempty (F ≃ₐ[ℚ] K) :=
    ⟨(IsAlgClosed.lift : F →ₐ[ℚ] Alg_100).fieldRange, ⟨AlgEquiv.ofInjectiveField (IsAlgClosed.lift : F →ₐ[ℚ] Alg_100)⟩⟩
  have fin : FiniteDimensional ℚ K := φ.toLinearEquiv.finiteDimensional
  have : NumberField K := {}
  have hK : Module.finrank ℚ K ≤ d := φ.toLinearEquiv.finrank_eq.symm.trans_le hd
  exact (torsion_encard_base_change_equiv φ.toRingEquiv A).trans
    (h K _ hK ((faltings_bound_base_change_equiv φ.toRingEquiv A).trans_le (independent_germ_family_bound A hg))).1

end NumberFieldEmbeddings_1
