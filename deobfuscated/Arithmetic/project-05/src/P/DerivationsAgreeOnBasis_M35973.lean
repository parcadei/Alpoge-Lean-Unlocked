module
public import P.SumSmulDerivationApply_M28698
public import P.ExistsRangeHom_M05425
public import P.PolynomialSpecializationTransfer_M63048

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial

namespace lie_reduction_finite_place_condition

theorem aeval_mem_of_integral_coeffs {E L σ : Type} [Field E] [Field L] [Algebra E L] (O : ValuationSubring L)
    (hE : ∀ c, algebraMap E L c ∈ O) (y : σ → L) (hy : ∀ v, y v ∈ O) (P : MvPolynomial σ E) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hE a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy v)

theorem aeval_sum_elim_3 {E A : Type} [CommRing E] [CommRing A] [Algebra E A] {m n : ℕ} (c : Fin m → E)
    (y : Fin n → A) (F : MvPolynomial (Fin m ⊕ Fin n) E) :
    aeval y (aeval (Sum.elim (fun s => C (c s)) X) F) = aeval (Sum.elim (fun s => algebraMap E A (c s)) y) F := by
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext v
  cases v <;> simp

theorem alg_hom_ne_zero_of_inv_mem {E K₂ L : Type} [Field E] [Field K₂] [Field L] [Algebra E K₂] [Algebra E L]
    {S : Subalgebra E K₂} (ψ : S →ₐ[E] L) (s : S) (hs : (s : K₂)⁻¹ ∈ S) (h0 : (s : K₂) ≠ 0) : ψ s ≠ 0 := by
  intro h
  have h1 : s * ⟨_, hs⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  have h2 := congrArg ψ h1
  rw [map_mul, h, zero_mul, map_one] at h2
  exact zero_ne_one h2

theorem sum_identity_sub_mul_apply {R' : Type} [CommRing R'] {n p m' : ℕ} (l : Fin n) (h_loc_12153 : Fin p → R')
    (coef : Fin p → Fin n → R') (σ : Fin m' → Fin n) (h_arg_10980 : Fin m' → R') (ReductionBounds : Fin n → R') :
    ∑ l', ((if l' = l then 1 else 0) - ∑ j, h_loc_12153 j * coef j l' - ∑ s, if σ s = l' then h_arg_10980 s else 0) * ReductionBounds l' =
      ReductionBounds l - ∑ j, h_loc_12153 j * ∑ l', coef j l' * ReductionBounds l' - ∑ s, h_arg_10980 s * ReductionBounds (σ s) := by
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (f := fun l' j => h_loc_12153 j * (coef j l' * ReductionBounds l'))]
  congr 1
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

theorem derivations_agree_on_basis {E K₂ L : Type} [Field E] [Field K₂] [Field L] [Algebra E K₂] [Algebra E L]
    {n p m' : ℕ} (S : Subalgebra E K₂) (ψ : S →ₐ[E] L) (w : Fin n → K₂) (hw : ∀ l, w l ∈ S)
    (h_mem_1245 : ∀ a : Fin n → S, (∀ D₀ : Derivation E K₂ K₂, ∑ l, (a l : K₂) * D₀ (w l) = 0) →
      ∀ D : Derivation E L L, ∑ l, ψ (a l) * D (ψ ⟨w l, hw l⟩) = 0)
    (l : Fin n) (h_loc_12153 : Fin p → S) (coef : Fin p → Fin n → S) (σ : Fin m' → Fin n) (h_arg_10980 : Fin m' → S)
    (hK : ∀ D₀ : Derivation E K₂ K₂, D₀ (w l) =
      ∑ j, (h_loc_12153 j : K₂) * ∑ l', (coef j l' : K₂) * D₀ (w l') + ∑ s, (h_arg_10980 s : K₂) * D₀ (w (σ s)))
    (D : Derivation E L L) :
    D (ψ ⟨w l, hw l⟩) = ∑ j, ψ (h_loc_12153 j) * ∑ l', ψ (coef j l') * D (ψ ⟨w l', hw l'⟩) +
      ∑ s, ψ (h_arg_10980 s) * D (ψ ⟨w (σ s), hw (σ s)⟩) := by
  classical
  let a' : Fin n → S := fun l' =>
    (if l' = l then 1 else 0) - ∑ j, h_loc_12153 j * coef j l' - ∑ s, if σ s = l' then h_arg_10980 s else 0
  have h := h_mem_1245 a' (fun D₀ => ?_) D
  · have e := sum_identity_sub_mul_apply l (fun j => ψ (h_loc_12153 j)) (fun j l' => ψ (coef j l')) σ (fun s => ψ (h_arg_10980 s))
      (fun l' => D (ψ ⟨w l', hw l'⟩))
    beta_reduce at e
    simp only [a', map_sub, map_sum, map_mul, apply_ite ψ, map_one, map_zero] at h
    linear_combination h - e
  · have e := sum_identity_sub_mul_apply l (fun j => (h_loc_12153 j : K₂)) (fun j l' => (coef j l' : K₂)) σ (fun s => (h_arg_10980 s : K₂))
      (fun l' => D₀ (w l'))
    beta_reduce at e
    have hc : ∀ l', (a' l' : K₂) = (if l' = l then 1 else 0) - ∑ j, (h_loc_12153 j : K₂) * coef j l' -
        ∑ s, if σ s = l' then (h_arg_10980 s : K₂) else 0 := by
      intro l'
      simp [a', apply_ite Subtype.val]
    simp only [hc]
    linear_combination e + hK D₀

end lie_reduction_finite_place_condition

theorem finite_place_comparison_1 : lie_reduction_finite_place_condition := by
  intro h_arg_3723 k _ _ r ι ρ hρ ω G commuting_matrix_polynomial_relation E K K₀ _ _ _ _ _ _ _ _ _ _ _ m p e lam h_loc_15940 o β hβ h1 h2 h_loc_18639 ζ hζ _
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨K₂, _, _, _, _, i, β₂, z', o', j₀, m', σ, A, B, h_loc_19997, h_loc_8812, hB, hℓ, h_loc_11455, hinj, local_valuation_transfer_of_variable_family⟩ :=
    lie_reduction_finite_place_condition.exists_generic_evaluation hρ G commuting_matrix_polynomial_relation e lam h_loc_15940 hβ h1 h2 hζ
  set ζ₂ : Fin (r + 1) → K₂ := fun l => i (ζ l)
  have hζ₂ : ω.projective_chart_condition_1 h_loc_18639 ζ₂ := lie_reduction_finite_place_condition.projective_chart_map (i.restrictScalars k) hζ
  set t : Fin m' → K₂ := fun s => z' (σ s)
  set ℓ := aeval (Sum.elim ζ₂ β₂) (G.law j₀ o')
  obtain ⟨hb, -, h_arg_3369⟩ := lie_reduction_finite_place_condition.exists_specialization_with_inverses (E := E) β₂
  obtain ⟨hz, -, h_arg_13445⟩ := lie_reduction_finite_place_condition.exists_specialization_with_inverses (E := E) z'
  let exists_finite_bihomogeneous_relations : Set K₂ := Set.range ζ₂ ∪ Set.range β₂ ∪ Set.range z' ∪
    Set.range (fun x : Fin (r + 1) × Fin p => A x.1 x.2) ∪ Set.range (fun x : Fin (r + 1) × Fin m' => B x.1 x.2) ∪
    Set.range (fun l => (aeval β₂ (hb l))⁻¹) ∪ Set.range (fun l => (aeval z' (hz l))⁻¹) ∪ {ℓ⁻¹}
  let S : Subalgebra E K₂ := Algebra.adjoin E exists_finite_bihomogeneous_relations
  have h_le_396 : ∀ x ∈ exists_finite_bihomogeneous_relations, x ∈ S := fun x hx => Algebra.subset_adjoin hx
  have h_mem_1127 : ∀ l, ζ₂ l ∈ S := fun l => h_le_396 _ (by simp [exists_finite_bihomogeneous_relations])
  have h_loc_5999 : ∀ l, β₂ l ∈ S := fun l => h_le_396 _ (by simp [exists_finite_bihomogeneous_relations])
  have h_mem_158 : ∀ l, z' l ∈ S := fun l => h_le_396 _ (by simp [exists_finite_bihomogeneous_relations])
  have h_le_13 : ∀ l j, A l j ∈ S := fun l j => h_le_396 _ (by simp [exists_finite_bihomogeneous_relations])
  have hBS : ∀ l s, B l s ∈ S := fun l s => h_le_396 _ (by simp [exists_finite_bihomogeneous_relations])
  have h_le_3715 : ∀ l, (aeval β₂ (hb l))⁻¹ ∈ S := fun l => h_le_396 _ (by simp [exists_finite_bihomogeneous_relations])
  have h_mem_2097 : ∀ l, (aeval z' (hz l))⁻¹ ∈ S := fun l => h_le_396 _ (by simp [exists_finite_bihomogeneous_relations])
  have h_mem_1121 : ℓ⁻¹ ∈ S := h_le_396 _ (by simp [exists_finite_bihomogeneous_relations])
  have hfin : exists_finite_bihomogeneous_relations.Finite :=
    (((((((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_singleton _)
  haveI : Algebra.FiniteType E S := (Subalgebra.fg_iff_finiteType S).1 ⟨hfin.toFinset, by simp [S]⟩
  let R : Subalgebra E K₂ := (aeval (Sum.elim t ζ₂) : MvPolynomial (Fin m' ⊕ Fin (r + 1)) E →ₐ[E] K₂).range
  have hRS : R ≤ S := by
    rintro _ ⟨F, rfl⟩
    show aeval (Sum.elim t ζ₂) F ∈ S
    induction F using MvPolynomial.induction_on with
    | C a => rw [aeval_C]; exact S.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul, aeval_X]
      refine S.mul_mem hp ?_
      rcases v with s | l
      · exact h_mem_158 (σ s)
      · exact h_mem_1127 l
  letI : Algebra R S := (Subalgebra.inclusion hRS).toRingHom.toAlgebra
  haveI : IsScalarTower E R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType R S := Algebra.FiniteType.of_restrictScalars_finiteType E R S
  obtain ⟨f, eq_zero_of_rat_mul_integral, hf⟩ := h_arg_3723 R S (Subalgebra.inclusion_injective hRS)
  obtain ⟨F, hF⟩ := f.2
  have hF0 : aeval (Sum.elim t fun l => i (ζ l)) F ≠ 0 := fun h => eq_zero_of_rat_mul_integral (Subtype.ext (hF.symm.trans h))
  obtain ⟨c, hc⟩ := lie_reduction_finite_place_condition.polynomial_specialization_transfer i t ζ F hF0
  refine ⟨aeval (Sum.elim (fun s => C (c s)) X) F, by rwa [lie_reduction_finite_place_condition.aeval_sum_elim_3], ?_⟩
  intro L _ _ _ _ _ x hx h_loc_6467
  rw [lie_reduction_finite_place_condition.aeval_sum_elim_3] at h_loc_6467 ⊢
  obtain ⟨φ, hφ⟩ := intermediate_field_condition_108.exists_range_hom (E := E) (Sum.elim t ζ₂)
    (Sum.elim (fun s => algebraMap E L (c s)) x)
    fun G' hG' => lie_reduction_finite_place_condition.specialization_of_injective_evaluation i t hinj ζ x hx c G' hG'
  have h_loc_4991 : ∀ G' : MvPolynomial (Fin m' ⊕ Fin (r + 1)) E,
      φ ((aeval (Sum.elim t ζ₂)).rangeRestrict G') = aeval (Sum.elim (fun s => algebraMap E L (c s)) x) G' := by
    intro G'
    rw [← AlgHom.comp_apply]
    refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun v => ?_) G'
    rw [AlgHom.comp_apply, aeval_X, ← hφ v]
    congr 1
    exact Subtype.ext (by simp)
  have h_inj_66 : f = (aeval (Sum.elim t ζ₂)).rangeRestrict F := Subtype.ext hF.symm
  have h_ne_zero_347 : φ f = aeval (Sum.elim (fun s => algebraMap E L (c s)) x) F := by rw [h_inj_66, h_loc_4991]
  obtain ⟨ψ, hψ, h_loc_141⟩ := hf L φ.toRingHom (by show φ f ≠ 0; rw [h_ne_zero_347]; exact h_loc_6467)
  have h_loc_13371 : ∀ y : R, ψ (Subalgebra.inclusion hRS y) = φ y := fun y => RingHom.congr_fun hψ y
  let h_loc_10922 : S →ₐ[E] L :=
    { ψ with commutes' := fun a => (congrArg ψ (Subtype.ext rfl)).trans ((h_loc_13371 (algebraMap E R a)).trans (φ.commutes a)) }
  let h_loc_11776 : Fin (r + 1) → S := fun l => ⟨ζ₂ l, h_mem_1127 l⟩
  let h_loc_15003 : Fin (r + 1) → S := fun l => ⟨β₂ l, h_loc_5999 l⟩
  let h_loc_25205 : Fin (r + 1) → S := fun l => ⟨z' l, h_mem_158 l⟩
  have h_loc_12248 : ∀ l, h_loc_10922 (h_loc_11776 l) = x l := by
    intro l
    have h := (h_loc_13371 ((aeval (Sum.elim t ζ₂)).rangeRestrict (X (Sum.inr l)))).trans (h_loc_4991 _)
    rw [aeval_X, Sum.elim_inr] at h
    exact (congrArg ψ (Subtype.ext (by
      show ζ₂ l = aeval (Sum.elim t ζ₂) (X (Sum.inr l))
      rw [aeval_X]; rfl))).trans h
  have h_loc_792 : ∀ s, h_loc_10922 (h_loc_25205 (σ s)) = algebraMap E L (c s) := by
    intro s
    have h := (h_loc_13371 ((aeval (Sum.elim t ζ₂)).rangeRestrict (X (Sum.inl s)))).trans (h_loc_4991 _)
    rw [aeval_X, Sum.elim_inl] at h
    exact (congrArg ψ (Subtype.ext (by
      show z' (σ s) = aeval (Sum.elim t ζ₂) (X (Sum.inl s))
      rw [aeval_X]; rfl))).trans h
  have tr : ∀ {σ' : Type} (u : σ' → S) (P : MvPolynomial σ' k),
      h_loc_10922 (aeval u (map (algebraMap k E) P)) = aeval (fun v => h_loc_10922 (u v)) P := fun u P => by
    rw [← aeval_map_algebraMap E (fun v => h_loc_10922 (u v)) P, intermediate_field_condition_108.aeval_alg_hom_apply]
  have exists_polynomial_inverse_family : ∀ {σ' : Type} (u : σ' → S) (P : MvPolynomial σ' k),
      ((aeval u (map (algebraMap k E) P) : S) : K₂) = aeval (fun v => (u v : K₂)) P := fun u P => by
    rw [← aeval_map_algebraMap E (fun v => (u v : K₂)) P]
    exact (intermediate_field_condition_108.aeval_alg_hom_apply S.val u _).symm
  have h_loc_84 : ∀ {h_arg_10390 : Fin (r + 1)} (u : Fin (r + 1) → S), ω.projective_chart_condition_1 h_arg_10390 (fun l => (u l : K₂)) →
      ω.projective_chart_condition_1 h_arg_10390 (fun l => h_loc_10922 (u l)) := by
    intro h_arg_10390 u hu
    refine ⟨hu.1, ?_, fun j => ?_⟩
    · show h_loc_10922 (u h_arg_10390) = 1
      rw [show u h_arg_10390 = 1 from Subtype.ext hu.2.1, map_one]
    · rw [← tr, show aeval u (map (algebraMap k E) (ρ j)) = 0 from
        Subtype.ext ((exists_polynomial_inverse_family u (ρ j)).trans (hu.2.2 j)), map_zero]
  have hxc : ω.projective_chart_condition_1 h_loc_18639 x := by
    have h := h_loc_84 h_loc_11776 hζ₂
    rwa [show (fun l => h_loc_10922 (h_loc_11776 l)) = x from funext h_loc_12248] at h
  have hbc : ω.projective_chart_condition_1 o (fun l => h_loc_10922 (h_loc_15003 l)) := h_loc_84 h_loc_15003 h_loc_19997
  have h_cont_70 : ω.projective_chart_condition_1 o' (fun l => h_loc_10922 (h_loc_25205 l)) := h_loc_84 h_loc_25205 h_loc_8812
  have hint : ∀ {h_arg_10390 : Fin (r + 1)} {v : Fin (r + 1) → L}, ω.projective_chart_condition_1 h_arg_10390 v → Interior_1 ω.Λ v :=
    fun h => ⟨_, h.1, by rw [h.2.1]; exact one_ne_zero⟩
  obtain ⟨base_bound_of_witness, hpx⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ hxc.2.2 (hint hxc)
  obtain ⟨pb, hpb⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ hbc.2.2 (hint hbc)
  let uS : Fin (r + 1) ⊕ Fin (r + 1) → S := Sum.elim h_loc_11776 h_loc_15003
  have h_subset_95 : (fun v => (uS v : K₂)) = Sum.elim ζ₂ β₂ := funext fun v => by cases v <;> rfl
  have h_loc_15828 : (fun v => h_loc_10922 (uS v)) = Sum.elim x fun l => h_loc_10922 (h_loc_15003 l) :=
    funext fun v => by cases v <;> simp [uS, h_loc_12248]
  let h_loc_12069 : Fin (r + 1) → S := fun l => aeval uS (map (algebraMap k E) (G.law j₀ l))
  have h_loc_9739 : ∀ l, (h_loc_12069 l : K₂) = aeval (Sum.elim ζ₂ β₂) (G.law j₀ l) := fun l => by
    rw [exists_polynomial_inverse_family, h_subset_95]
  have h_loc_9190 : ∀ l, h_loc_10922 (h_loc_12069 l) = aeval (Sum.elim x fun l => h_loc_10922 (h_loc_15003 l)) (G.law j₀ l) := fun l => by
    rw [tr, h_loc_15828]
  have h_loc_11491 : h_loc_10922 (h_loc_12069 o') ≠ 0 :=
    lie_reduction_finite_place_condition.alg_hom_ne_zero_of_inv_mem h_loc_10922 (h_loc_12069 o') (by rw [h_loc_9739]; exact h_mem_1121) (by rw [h_loc_9739]; exact hℓ)
  have h_loc_24246 : ∀ l, h_loc_10922 (h_loc_25205 l) * h_loc_10922 (h_loc_12069 o') = h_loc_10922 (h_loc_12069 l) := fun l => by
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    rw [Subalgebra.coe_mul, h_loc_9739, h_loc_9739]
    exact h_loc_11455 l
  have hsub := G.sound L base_bound_of_witness pb x _ hpx hpb j₀ o' (by rw [← h_loc_9190]; exact h_loc_11491)
  have hη : ((G.group L).sub base_bound_of_witness pb).BaseChangeCompatibility fun l => h_loc_10922 (h_loc_25205 l) := by
    have h := hsub.smul (inv_ne_zero h_loc_11491)
    convert h using 1
    funext l
    show h_loc_10922 (h_loc_25205 l) = (h_loc_10922 (h_loc_12069 o'))⁻¹ * aeval (Sum.elim x fun l => h_loc_10922 (h_loc_15003 l)) (G.law j₀ l)
    rw [← h_loc_9190, ← h_loc_24246 l, mul_comm (h_loc_10922 (h_loc_25205 l)), ← mul_assoc, inv_mul_cancel₀ h_loc_11491, one_mul]
  have h_loc_7001 : ∀ (D : Derivation E L L) a, ω.value_1 a o' (fun l => h_loc_10922 (h_loc_25205 l)) D =
      ω.value_1 a h_loc_18639 x D - ω.value_1 a o (fun l => h_loc_10922 (h_loc_15003 l)) D :=
    fun D a => G.invariant L base_bound_of_witness pb x _ _ h_loc_18639 o o' hpx hpb hη hxc hbc h_cont_70 a (D.restrictScalars k)
  have hbL : ∀ (D : Derivation E L L) j, ∑ a, lam j a • ω.value_1 a o (fun l => h_loc_10922 (h_loc_15003 l)) D = 0 := by
    intro D j
    have hs := h_arg_3369 S h_loc_5999 h_le_3715
      (fun l => ∑ a, lam j a • aeval h_loc_15003 (map (algebraMap k E) (ω.c a o l))) (fun D₀ => ?_) L h_loc_10922 D
    · rw [lie_reduction_finite_place_condition.sum_smul_differential_values]
      simp only [map_sum, map_smul, tr] at hs
      exact hs
    · have h := hB D₀ j
      rw [lie_reduction_finite_place_condition.sum_smul_differential_values] at h
      simpa [exists_polynomial_inverse_family, h_loc_15003] using h
  have h_loc_7175 : ∀ (D : Derivation E L L) l, D (h_loc_10922 (h_loc_25205 l)) = ∑ j, h_loc_10922 ⟨A l j, h_le_13 l j⟩ *
      ∑ a, lam j a • ω.value_1 a o' (fun l => h_loc_10922 (h_loc_25205 l)) D + ∑ s, h_loc_10922 ⟨B l s, hBS l s⟩ * D (h_loc_10922 (h_loc_25205 (σ s))) := by
    intro D l
    let h_loc_16953 : Fin p → Fin (r + 1) → S := fun j l' =>
      ∑ a, lam j a • aeval h_loc_25205 (map (algebraMap k E) (ω.c a o' l'))
    have h := lie_reduction_finite_place_condition.derivations_agree_on_basis S h_loc_10922 z' h_mem_158 (fun a' ha' D => h_arg_13445 S h_mem_158 h_mem_2097 a' ha' L h_loc_10922 D) l
      (fun j => ⟨A l j, h_le_13 l j⟩) h_loc_16953 σ (fun s => ⟨B l s, hBS l s⟩) (fun D₀ => ?_) D
    · simp only [h_loc_16953, map_sum, map_smul, tr] at h
      simp only [lie_reduction_finite_place_condition.sum_smul_differential_values]
      exact h
    · rw [local_valuation_transfer_of_variable_family D₀ l]
      simp only [h_loc_16953, lie_reduction_finite_place_condition.sum_smul_differential_values, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, exists_polynomial_inverse_family]
      rfl
  refine ⟨o', fun l => h_loc_10922 (h_loc_25205 l), h_cont_70, fun O hE h_loc_13692 h_mem_2459 l => ?_, fun D => ⟨fun j => ?_, fun hD l => ?_⟩⟩
  · refine h_loc_141 O (fun y => ?_) ?_ (h_loc_25205 l)
    · obtain ⟨G', hG'⟩ := y.2
      have hy : y = (aeval (Sum.elim t ζ₂)).rangeRestrict G' := Subtype.ext hG'.symm
      show φ y ∈ O
      rw [hy, h_loc_4991]
      exact lie_reduction_finite_place_condition.aeval_mem_of_integral_coeffs O hE _ (fun v => by rcases v with s | l'; exacts [hE (c s), h_loc_13692 l']) G'
    · show (φ f)⁻¹ ∈ O
      rw [h_ne_zero_347]
      exact h_mem_2459
  · simp only [h_loc_7001, smul_sub, Finset.sum_sub_distrib, hbL D j, sub_zero]
  · have hθ : ∀ j, ∑ a, lam j a • ω.value_1 a o' (fun l => h_loc_10922 (h_loc_25205 l)) D = 0 := fun j => by
      simp only [h_loc_7001, smul_sub, Finset.sum_sub_distrib, hbL D j, sub_zero]
      exact hD j
    have exc_101 : ∀ s, D (h_loc_10922 (h_loc_25205 (σ s))) = 0 := fun s => by rw [h_loc_792 s]; exact D.map_algebraMap _
    show D (h_loc_10922 (h_loc_25205 l)) = 0
    rw [h_loc_7175 D l]
    simp [hθ, exc_101]

end Corollaries_1.LogCotangent_1
