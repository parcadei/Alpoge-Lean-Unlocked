module
public import P.DedekindExtensionCondition_M18511

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MeasureTheory

variable {g : ℕ} {L E' : Type} [Field L] [Field E'] [Algebra L E'] {γ : L ≃+* L} {Γ : E' ≃+* E'}

private theorem symm_algebra_map_1 (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (a : L) : Γ.symm (algebraMap L E' a) = algebraMap L E' (γ.symm a) := by
  apply Γ.injective
  rw [RingEquiv.apply_symm_apply, hΓ, RingEquiv.apply_symm_apply]

private def transport_subalgebra (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (R : Subalgebra L E') : Subalgebra L E' :=
  { R.toSubring.comap (Γ.symm : E' →+* E') with
    algebraMap_mem' := fun a => by
      change Γ.symm (algebraMap L E' a) ∈ R
      rw [symm_algebra_map_1 hΓ]
      exact R.algebraMap_mem _ }

private theorem mem_transport_subalgebra_iff (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (R : Subalgebra L E') {y : E'} : y ∈ transport_subalgebra hΓ R ↔ Γ.symm y ∈ R :=
  Iff.rfl

private def subalgebra_transport_equiv (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (R : Subalgebra L E') : R ≃+* transport_subalgebra hΓ R where
  toFun y := ⟨Γ y, by
    rw [mem_transport_subalgebra_iff, RingEquiv.symm_apply_apply]
    exact y.2⟩
  invFun z := ⟨Γ.symm z, z.2⟩
  left_inv y := Subtype.ext (Γ.symm_apply_apply _)
  right_inv z := Subtype.ext (Γ.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul Γ _ _)
  map_add' x y := Subtype.ext (map_add Γ _ _)

private theorem transport_algebra_map_1
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) (R : Subalgebra L E') (a : L) :
    subalgebra_transport_equiv hΓ R (algebraMap L R a) = algebraMap L (transport_subalgebra hΓ R) (γ a) :=
  Subtype.ext (hΓ a)

private theorem transport_algebra_map
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) (R : Subalgebra L E') (a : L) :
    (subalgebra_transport_equiv hΓ R).symm (algebraMap L (transport_subalgebra hΓ R) a) =
      algebraMap L R (γ.symm a) := by
  apply (subalgebra_transport_equiv hΓ R).injective
  rw [RingEquiv.apply_symm_apply, transport_algebra_map_1, RingEquiv.apply_symm_apply]

private theorem fg_transport (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    {R : Subalgebra L E'} (hR : R.FG) : (transport_subalgebra hΓ R).FG := by
  classical
  obtain ⟨t, ht⟩ := hR
  have key : ∀ w ∈ Algebra.adjoin L (t : Set E'),
      Γ w ∈ Algebra.adjoin L (Γ '' (t : Set E')) := by
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap a => rw [hΓ]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  refine ⟨t.image Γ, ?_⟩
  rw [Finset.coe_image]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_transport_subalgebra_iff, RingEquiv.symm_apply_apply, ← ht]
    exact Algebra.subset_adjoin hx
  · intro y hy
    have h2 : Γ.symm y ∈ Algebra.adjoin L (t : Set E') := by
      rw [ht]
      exact hy
    simpa using key _ h2

private theorem is_fraction_ring_transport
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) (R : Subalgebra L E')
    [IsFractionRing R E'] : IsFractionRing (transport_subalgebra hΓ R) E' := by
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨p, q, -, hpq⟩ := IsFractionRing.div_surjective (A := R) (Γ.symm z)
  refine ⟨subalgebra_transport_equiv hΓ R p, subalgebra_transport_equiv hΓ R q, ?_⟩
  calc z = Γ (Γ.symm z) := (Γ.apply_symm_apply z).symm
    _ = Γ ((p : E') / q) := by rw [← hpq]; rfl
    _ = Γ p / Γ q := map_div₀ Γ _ _

private theorem algebraic_independent_comp_equiv
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) {ι : Type} {x : ι → E'}
    (hx : AlgebraicIndependent L x) : AlgebraicIndependent L (Γ ∘ x) :=
  hx.ringHom_of_comp_eq γ Γ γ.surjective Γ.injective (RingHom.ext fun a => by simp [hΓ])

private theorem is_transcendence_basis_comp
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) {ι : Type} {x : ι → E'}
    (hx : IsTranscendenceBasis L x) : IsTranscendenceBasis L (Γ ∘ x) := by
  refine ⟨algebraic_independent_comp_equiv hΓ hx.1, fun s hs hxs => ?_⟩
  have hind : AlgebraicIndependent L (Γ.symm ∘ fun y : s => (y : E')) :=
    algebraic_independent_comp_equiv (symm_algebra_map_1 hΓ) hs
  have ht := hx.2 _ hind.to_subtype_range (by
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨Γ (x j), hxs ⟨j, rfl⟩⟩, by simp⟩)
  refine Set.Subset.antisymm hxs fun y hy => ?_
  have hmem : Γ.symm y ∈ Set.range x := by
    rw [ht]
    exact ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨j, hj⟩ := hmem
  exact ⟨j, by simp [hj]⟩

private def transport_affine_model (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (m : AffineFunctionFieldModel L E' g) : AffineFunctionFieldModel L E' g :=
  haveI := m.isFractionRing
  { ring := transport_subalgebra hΓ m.ring
    algebra_map_compatibility := fg_transport hΓ m.algebra_map_compatibility
    isFractionRing := is_fraction_ring_transport hΓ m.ring
    coord := fun j => subalgebra_transport_equiv hΓ m.ring (m.coord j)
    isTranscendenceBasis := is_transcendence_basis_comp hΓ m.isTranscendenceBasis
    coeff := subalgebra_transport_equiv hΓ m.ring m.coeff
    coeff_ne_zero := (map_ne_zero_iff _ (subalgebra_transport_equiv hΓ m.ring).injective).mpr m.coeff_ne_zero }

private def transported_model_locus (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (m : AffineFunctionFieldModel L E' g) (s : L →+* ℂ) (z : Fin g → ℂ) :
    {ψ : transport_subalgebra hΓ m.ring →+* ℂ //
        ψ.comp (algebraMap L (transport_subalgebra hΓ m.ring)) = s ∧
          ∀ j, ψ (subalgebra_transport_equiv hΓ m.ring (m.coord j)) = z j} ≃
      {φ : m.ring →+* ℂ //
        φ.comp (algebraMap L m.ring) = s.comp (γ : L →+* L) ∧ ∀ j, φ (m.coord j) = z j} where
  toFun ψ := ⟨ψ.1.comp (subalgebra_transport_equiv hΓ m.ring : m.ring →+* transport_subalgebra hΓ m.ring), by
    refine ⟨RingHom.ext fun a => ?_, fun j => ψ.2.2 j⟩
    change ψ.1 (subalgebra_transport_equiv hΓ m.ring (algebraMap L m.ring a)) = s (γ a)
    rw [transport_algebra_map_1]
    exact RingHom.congr_fun ψ.2.1 (γ a)⟩
  invFun φ := ⟨φ.1.comp
      ((subalgebra_transport_equiv hΓ m.ring).symm : transport_subalgebra hΓ m.ring →+* m.ring), by
    refine ⟨RingHom.ext fun a => ?_, fun j => ?_⟩
    · change φ.1 ((subalgebra_transport_equiv hΓ m.ring).symm (algebraMap L _ a)) = s a
      rw [transport_algebra_map]
      simpa using RingHom.congr_fun φ.2.1 (γ.symm a)
    · change φ.1 ((subalgebra_transport_equiv hΓ m.ring).symm (subalgebra_transport_equiv hΓ m.ring (m.coord j))) = z j
      rw [RingEquiv.symm_apply_apply]
      exact φ.2.2 j⟩
  left_inv ψ := Subtype.ext (RingHom.ext fun y =>
    congrArg ψ.1 ((subalgebra_transport_equiv hΓ m.ring).apply_symm_apply y))
  right_inv φ := Subtype.ext (RingHom.ext fun y =>
    congrArg φ.1 ((subalgebra_transport_equiv hΓ m.ring).symm_apply_apply y))

private theorem archimedean_contribution_transport
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) (m : AffineFunctionFieldModel L E' g)
    (s : L →+* ℂ) :
    (transport_affine_model hΓ m).archimedean_contribution s = m.archimedean_contribution (s.comp (γ : L →+* L)) := by
  unfold AffineFunctionFieldModel.archimedean_contribution
  refine lintegral_congr fun z => ?_
  exact Equiv.tsum_eq (transported_model_locus hΓ m s z) fun φ => (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

theorem field_algebra_transport : theta_number_field_condition := by
  intro g L E' _ _ _ γ Γ hΓ m
  exact ⟨transport_affine_model hΓ m, fun j => rfl, rfl, archimedean_contribution_transport hΓ m⟩

end w_arith.AbelianHeights_1
