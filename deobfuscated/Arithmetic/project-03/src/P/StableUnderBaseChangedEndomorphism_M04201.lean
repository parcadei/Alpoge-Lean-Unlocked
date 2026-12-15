module
public import P.LiftOfValuationAndNonresonance_M38405
public import P.DedekindFieldCondition_M12422

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Dual.integral_subgroup_condition

open scoped TensorProduct
open Algebra.TensorProduct MvPolynomial

section Model

variable {K L E E' : Type} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E]
  [Field E'] [Algebra L E'] [Algebra K E'] [IsScalarTower K L E']
  (R : Subalgebra K E) (φ : E →ₐ[K] E')

def laurent_series_base_change_1 : L ⊗[K] R →ₐ[L] E' :=
  lift (Algebra.ofId L E') (φ.comp R.val) fun _ _ => Commute.all _ _

theorem laurent_base_change_tmul (l : L) (r : R) :
    laurent_series_base_change_1 R φ (l ⊗ₜ r) = algebraMap L E' l * φ r := by
  simp [laurent_series_base_change_1]

theorem laurent_base_change_injective
    (coefficient_linear_map_3 : ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (φ ∘ x)) :
    Function.Injective (laurent_series_base_change_1 (L := L) R φ) := by
  let b := Module.Free.chooseBasis K R
  let b' := Algebra.TensorProduct.basis L b
  have hK : LinearIndependent K (fun i => (b i : E)) :=
    b.linearIndependent.map' R.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hL : LinearIndependent L (laurent_series_base_change_1 R φ ∘ b') := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have h := coefficient_linear_map_3 _ _ (hK.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
    have h2 := h.comp _ s.equivFin.injective
    convert h2 using 1
    funext i
    simp [b', laurent_base_change_tmul]
  have key : ∀ t, laurent_series_base_change_1 R φ t =
      Finsupp.linearCombination L (laurent_series_base_change_1 R φ ∘ b') (b'.repr t) := fun t => by
    conv_lhs => rw [← b'.linearCombination_repr t]
    exact Finsupp.apply_linearCombination L (laurent_series_base_change_1 R φ).toLinearMap _ _
  intro t₁ t₂ h
  exact b'.repr.injective ((show Function.Injective _ from hL) (by rw [← key, ← key, h]))

def base_ring_hom : R →+* (laurent_series_base_change_1 (L := L) R φ).range :=
  (laurent_series_base_change_1 R φ).rangeRestrict.toRingHom.comp (includeRight : R →ₐ[K] L ⊗[K] R).toRingHom

theorem base_ring_hom_apply_1 (r : R) : (base_ring_hom (L := L) R φ r : E') = φ r := by
  simp [base_ring_hom, laurent_base_change_tmul]

theorem base_ring_hom_apply (k : K) :
    base_ring_hom (L := L) R φ (algebraMap K R k) =
      algebraMap L (laurent_series_base_change_1 (L := L) R φ).range (algebraMap K L k) := by
  apply Subtype.ext
  rw [base_ring_hom_apply_1]
  change φ (algebraMap K E k) = algebraMap L E' (algebraMap K L k)
  rw [φ.commutes, IsScalarTower.algebraMap_apply K L E']

theorem base_change_range_restrict_tmul (l : L) (r : R) :
    (laurent_series_base_change_1 R φ).rangeRestrict (l ⊗ₜ r) =
      algebraMap L (laurent_series_base_change_1 (L := L) R φ).range l * base_ring_hom R φ r := by
  apply Subtype.ext
  simp [base_ring_hom_apply_1, laurent_base_change_tmul]

theorem base_change_of_injective (hinj : Function.Injective (laurent_series_base_change_1 (L := L) R φ))
    (r : R) : (AlgEquiv.ofInjective _ hinj).symm (base_ring_hom R φ r) = (1 : L) ⊗ₜ r := by
  rw [AlgEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [base_ring_hom_apply_1, AlgEquiv.ofInjective_apply, laurent_base_change_tmul, map_one, one_mul]

theorem base_change_finite_generation (hR : R.FG) : (laurent_series_base_change_1 (L := L) R φ).range.FG := by
  have : Algebra.FiniteType K R := ⟨(Subalgebra.fg_top R).2 hR⟩
  rw [← Algebra.map_top]
  exact (Algebra.FiniteType.out : (⊤ : Subalgebra L (L ⊗[K] R)).FG).map _

theorem base_change_fraction_ring (hR : IsFractionRing R E)
    (hgen : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤) :
    IsFractionRing (laurent_series_base_change_1 (L := L) R φ).range E' := by
  set A := (laurent_series_base_change_1 (L := L) R φ).range
  have hφ : ∀ r : R, φ r ∈ A := fun r =>
    base_ring_hom_apply_1 (L := L) R φ r ▸ (base_ring_hom (L := L) R φ r).2
  have nonvanishing_on_closed_ball_of_frequently : Subfield.closure (A : Set E') = ⊤ := by
    rw [_root_.eq_top_iff, ← hgen, Subfield.closure_le]
    rintro _ (⟨l, rfl⟩ | ⟨a, rfl⟩)
    · exact Subfield.subset_closure (A.algebraMap_mem l)
    · obtain ⟨r, t, -, rfl⟩ := IsFractionRing.div_surjective (A := R) a
      rw [map_div₀]
      exact div_mem (Subfield.subset_closure (hφ r)) (Subfield.subset_closure (hφ t))
  refine IsFractionRing.of_field A E' fun z => ?_
  have hz : z ∈ Subfield.closure (A : Set E') := nonvanishing_on_closed_ball_of_frequently ▸ Subfield.mem_top z
  obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hz
  have hA : Subring.closure (A : Set E') = A.toSubring := Subring.closure_eq A.toSubring
  rw [hA] at hy hw
  exact ⟨⟨y, hy⟩, ⟨w, hw⟩, rfl⟩

theorem algebraic_independence_base_change {ι : Type} (x : ι → R)
    (hx : AlgebraicIndependent K fun i => (x i : E))
    (hinj : Function.Injective (laurent_series_base_change_1 (L := L) R φ)) :
    AlgebraicIndependent L fun i => φ (x i) := by
  rw [algebraicIndependent_iff_injective_aeval] at hx ⊢
  let h_loc_19056 : MvPolynomial ι K →ₐ[K] R := aeval x
  have haK : Function.Injective h_loc_19056 := by
    intro p q h
    apply hx
    have h2 := congrArg R.val h
    rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval] at h2
  have is_unit_of_matrix_base_change : Function.Injective (Algebra.TensorProduct.map (AlgHom.id L L) h_loc_19056) :=
    Module.Flat.lTensor_preserves_injective_linearMap h_loc_19056.toLinearMap haK
  have heq : (aeval fun i => φ (x i) : MvPolynomial ι L →ₐ[L] E') =
      ((laurent_series_base_change_1 R φ).comp (Algebra.TensorProduct.map (AlgHom.id L L) h_loc_19056)).comp
        (algebraTensorAlgEquiv (σ := ι) K L).symm.toAlgHom := by
    ext i
    simp [algebraTensorAlgEquiv_symm_X, laurent_base_change_tmul, h_loc_19056]
  rw [heq]
  exact (hinj.comp is_unit_of_matrix_base_change).comp (algebraTensorAlgEquiv (σ := ι) K L).symm.injective

theorem base_change_transcendence_basis {ι : Type} (x : ι → R)
    (hx : IsTranscendenceBasis K fun i => (x i : E))
    (hinj : Function.Injective (laurent_series_base_change_1 (L := L) R φ))
    (hgen : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤) :
    IsTranscendenceBasis L fun i => φ (x i) := by
  have hind := algebraic_independence_base_change R φ x hx.1 hinj
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨hind, ?_⟩
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top, ← algebraicClosure.eq_top_iff,
    _root_.eq_top_iff]
  intro y _
  have hy : y ∈ Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) := hgen ▸ trivial
  refine (Subfield.closure_le (t := (algebraicClosure
    (IntermediateField.adjoin L (Set.range fun i => φ (x i))) E').toSubfield)).2 ?_ hy
  rintro _ (⟨l, rfl⟩ | ⟨a, rfl⟩)
  · refine mem_algebraicClosure_iff.2 ?_
    rw [IsScalarTower.algebraMap_apply L (IntermediateField.adjoin L (Set.range fun i => φ (x i)))
      E']
    exact isAlgebraic_algebraMap _
  · refine mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 ?_)
    have ha := (hx.isAlgebraic).isAlgebraic a
    set S := Algebra.adjoin K (Set.range fun i => (x i : E))
    set A := Algebra.adjoin L (Set.range fun i => φ (x i))
    have hle : S ≤ (A.restrictScalars K).comap φ := Algebra.adjoin_le (by
      rintro _ ⟨i, rfl⟩
      exact Algebra.subset_adjoin ⟨i, rfl⟩)
    let ρ : S →+* A := (φ.toRingHom.comp S.val.toRingHom).codRestrict A fun y => hle y.2
    have hρ : Function.Injective ρ := fun y z h =>
      Subtype.val_injective (φ.toRingHom.injective (congrArg Subtype.val h))
    exact ha.ringHom_of_comp_eq ρ φ hρ (RingHom.ext fun _ => rfl)

end Model

section Norm

variable {g : ℕ} {K L E E' : Type} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E]
  [Field E'] [Algebra L E'] [Algebra K E'] [IsScalarTower K L E'] (φ : E →ₐ[K] E')

abbrev stable_under_base_changed_endomorphism (m : AffineFunctionFieldModel K E g)
    (hinj : Function.Injective (laurent_series_base_change_1 (L := L) m.ring φ))
    (hgen : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤) :
    AffineFunctionFieldModel L E' g where
  ring := (laurent_series_base_change_1 m.ring φ).range
  algebra_map_compatibility := base_change_finite_generation m.ring φ m.algebra_map_compatibility
  isFractionRing := base_change_fraction_ring m.ring φ m.isFractionRing hgen
  coord j := base_ring_hom m.ring φ (m.coord j)
  isTranscendenceBasis := by
    convert base_change_transcendence_basis m.ring φ m.coord m.isTranscendenceBasis hinj hgen using 1
    funext j
    exact base_ring_hom_apply_1 m.ring φ (m.coord j)
  coeff := base_ring_hom m.ring φ m.coeff
  coeff_ne_zero := by
    intro h
    have h2 : φ (m.coeff : E) = 0 := by rw [← base_ring_hom_apply_1 (L := L) m.ring φ, h]; rfl
    exact m.coeff_ne_zero (by simpa using h2)

theorem affine_model_base_change (m : AffineFunctionFieldModel K E g)
    (hinj : Function.Injective (laurent_series_base_change_1 (L := L) m.ring φ))
    (hgen : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤) (s : L →+* ℂ) :
    (stable_under_base_changed_endomorphism φ m hinj hgen).archimedean_contribution s = m.archimedean_contribution (s.comp (algebraMap K L)) := by
  unfold AffineFunctionFieldModel.archimedean_contribution
  congr 1
  funext z
  let F : {ψ : (stable_under_base_changed_endomorphism φ m hinj hgen).ring →+* ℂ //
      ψ.comp (algebraMap L (stable_under_base_changed_endomorphism φ m hinj hgen).ring) = s ∧
        ∀ j, ψ ((stable_under_base_changed_endomorphism φ m hinj hgen).coord j) = z j} →
      {χ : m.ring →+* ℂ // χ.comp (algebraMap K m.ring) = s.comp (algebraMap K L) ∧
        ∀ j, χ (m.coord j) = z j} := fun ψ =>
    ⟨ψ.1.comp (base_ring_hom m.ring φ), RingHom.ext fun k => by
      simp only [RingHom.comp_apply]
      rw [base_ring_hom_apply]
      exact RingHom.congr_fun ψ.2.1 _, fun j => ψ.2.2 j⟩
  have hF : Function.Bijective F := by
    constructor
    · intro ψ₁ ψ₂ h
      have h' : ∀ r, ψ₁.1 (base_ring_hom m.ring φ r) = ψ₂.1 (base_ring_hom m.ring φ r) := fun r =>
        RingHom.congr_fun (congrArg Subtype.val h) r
      apply Subtype.ext
      apply RingHom.ext
      intro y
      obtain ⟨t, rfl⟩ := (laurent_series_base_change_1 m.ring φ).rangeRestrict_surjective y
      induction t using TensorProduct.inductionOn with
      | tmul l r =>
        rw [base_change_range_restrict_tmul, map_mul, map_mul, h' r]
        congr 1
        exact (RingHom.congr_fun ψ₁.2.1 l).trans (RingHom.congr_fun ψ₂.2.1 l).symm
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    · intro χ
      let _ : Algebra L ℂ := s.toAlgebra
      let _ : Algebra K ℂ := (s.comp (algebraMap K L)).toAlgebra
      have _ : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
      let h_loc_14482 : m.ring →ₐ[K] ℂ := { χ.1 with commutes' := fun k => RingHom.congr_fun χ.2.1 k }
      let Λ : L ⊗[K] m.ring →ₐ[L] ℂ := lift (Algebra.ofId L ℂ) h_loc_14482 fun _ _ => Commute.all _ _
      let ψ : (stable_under_base_changed_endomorphism φ m hinj hgen).ring →+* ℂ :=
        Λ.toRingHom.comp (AlgEquiv.ofInjective _ hinj).symm.toAlgHom.toRingHom
      have hψ : ∀ r, ψ (base_ring_hom m.ring φ r) = χ.1 r := fun r => by
        simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          AlgEquiv.coe_toAlgHom]
        rw [base_change_of_injective]
        simp [Λ, h_loc_14482]
      refine ⟨⟨ψ, RingHom.ext fun l => ?_, fun j => (hψ _).trans (χ.2.2 j)⟩,
        Subtype.ext (RingHom.ext hψ)⟩
      simp [ψ, Λ, RingHom.algebraMap_toAlgebra]
  exact Equiv.tsum_eq (Equiv.ofBijective F hF) (fun χ => (‖χ.1 m.coeff‖₊ : ENNReal) ^ 2)

end Norm

variable {K L E E' : Type} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E] [Field E'] [Algebra L E']

theorem scalar_extension_compatibility {φ : E →+* E'}
    (hc : IsCompositum_1 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ) :
    letI : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
    ∃ φK : E →ₐ[K] E', (φK : E →+* E') = φ ∧
      (∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (φK ∘ x)) ∧
      Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φK) = ⊤ := by
  obtain ⟨hsq, coefficient_linear_map_3, hgen⟩ := hc
  letI : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
  refine ⟨{ φ with commutes' := fun k => RingHom.congr_fun hsq k }, rfl, ?_, hgen⟩
  have h₁ : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
  have h₂ : (algebraMap L E').toAlgebra = ‹Algebra L E'› := Algebra.algebra_ext _ _ fun _ => rfl
  rw [h₁, h₂] at coefficient_linear_map_3
  exact coefficient_linear_map_3

theorem exists_affine_model_base_change {g : ℕ} {φ : E →+* E'}
    (hc : IsCompositum_1 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ) (m : AffineFunctionFieldModel K E g) :
    ∃ m' : AffineFunctionFieldModel L E' g, (∀ j, (m'.coord j : E') = φ (m.coord j)) ∧ (m'.coeff : E') = φ m.coeff ∧
      ∀ s : L →+* ℂ, m'.archimedean_contribution s = m.archimedean_contribution (s.comp (algebraMap K L)) := by
  letI : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
  haveI : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨φK, rfl, h_loc_205, h_loc_18392⟩ := scalar_extension_compatibility hc
  have hinj := laurent_base_change_injective m.ring φK h_loc_205
  exact ⟨stable_under_base_changed_endomorphism φK m hinj h_loc_18392, fun j => base_ring_hom_apply_1 m.ring φK (m.coord j),
    base_ring_hom_apply_1 m.ring φK m.coeff, fun s => affine_model_base_change φK m hinj h_loc_18392 s⟩

theorem algebraic_independent_compositum {ι : Type} {φ : E →+* E'}
    (hc : IsCompositum_1 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ) {x : ι → E}
    (hx : AlgebraicIndependent K x) : AlgebraicIndependent L (φ ∘ x) := by
  letI : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
  haveI : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨φK, rfl, h_loc_205, -⟩ := scalar_extension_compatibility hc
  have hinj := laurent_base_change_injective (⊤ : Subalgebra K E) φK h_loc_205
  exact algebraic_independence_base_change (⊤ : Subalgebra K E) φK (fun i => ⟨x i, trivial⟩) hx hinj

end w_arith.AbelianHeights_1.Dual.integral_subgroup_condition
