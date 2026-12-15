import P.Algebraic_M91589

noncomputable section

open Set Topology

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

open Hyperbolic_1 (Space_1)

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

private theorem torus_realization_apply {A : Subalgebra k K} (φ : TorusCoordinateRealization A) (a : A) :
    φ.val (a : K) = (show A →ₐ[k] ℂ from φ) a := by
  unfold TorusCoordinateRealization.val
  simp [a.2]

private theorem eval_mapped_coordinates {A : Subalgebra k K} {σ : Type} (x : σ → K) (hx : ∀ s, x s ∈ A)
    (φ : TorusCoordinateRealization A) (P : MvPolynomial σ k) :
    MvPolynomial.aeval (TorusCoordinateRealization.exi_110 x φ) P = φ.val (MvPolynomial.aeval x P) := by
  let xA : σ → A := fun s => ⟨x s, hx s⟩
  have h : MvPolynomial.aeval x P = ((MvPolynomial.aeval xA P : A) : K) := by
    rw [← A.val_apply, MvPolynomial.comp_aeval_apply]
    rfl
  rw [h, torus_realization_apply, MvPolynomial.comp_aeval_apply]
  exact congrArg (fun v => MvPolynomial.aeval v P) (funext fun s => torus_realization_apply φ (xA s))

private theorem has_fderiv_at_mv_aeval {σ : Type} [Fintype σ] [DecidableEq σ]
    (P : MvPolynomial σ k) (w : σ → ℂ) :
    HasStrictFDerivAt (fun u : σ → ℂ => MvPolynomial.aeval u P)
      (∑ s, MvPolynomial.aeval w (MvPolynomial.pderiv s P) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) s) w := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa using hasStrictFDerivAt_const (algebraMap k ℂ a) w
  | add p q hp hq =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    have h := hp.mul (hasStrictFDerivAt_apply i w)
    convert h using 1
    · funext u
      simp
    · ext v
      simp [Derivation.leibniz, Pi.single_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
        apply_ite (MvPolynomial.aeval w), mul_left_comm, mul_comm]

private theorem aeval_sum_elim_of_relations {A : Subalgebra k K} {n M : ℕ} (z : Fin n → K)
    (x : Fin M → K) (hA : ∀ s, Sum.elim z x s ∈ A) (f : Fin M → MvPolynomial (Fin n ⊕ Fin M) k)
    (g : MvPolynomial (Fin n ⊕ Fin M) k)
    (hf : ∀ i, MvPolynomial.aeval (Sum.elim z x) (f i) = 0 ∧ ∀ j,
      MvPolynomial.aeval (Sum.elim z x) (MvPolynomial.pderiv (Sum.inr j) (f i)) = if i = j then 1 else 0)
    (hg : MvPolynomial.aeval (Sum.elim z x) g = 1)
    (hrel : ∀ h, MvPolynomial.aeval (Sum.elim z x) h = 0 → g * h ∈ Ideal.span (range f))
    (h_loc_6245 : IsEmbedding (TorusCoordinateRealization.exi_110 (Sum.elim z x) : TorusCoordinateRealization A → Fin n ⊕ Fin M → ℂ))
    (hrange : range (TorusCoordinateRealization.exi_110 (Sum.elim z x) : TorusCoordinateRealization A → Fin n ⊕ Fin M → ℂ) =
      {v | ∀ h : MvPolynomial (Fin n ⊕ Fin M) k, MvPolynomial.aeval (Sum.elim z x) h = 0 →
        MvPolynomial.aeval v h = 0}) :
    IsLocalHomeomorph (TorusCoordinateRealization.exi_110 z : TorusCoordinateRealization A → Space_1 n) := by
  classical
  let e : TorusCoordinateRealization A → Fin n ⊕ Fin M → ℂ := TorusCoordinateRealization.exi_110 (Sum.elim z x)
  have com_102 : ∀ (φ : TorusCoordinateRealization A) (P : MvPolynomial (Fin n ⊕ Fin M) k),
      MvPolynomial.aeval (e φ) P = φ.val (MvPolynomial.aeval (Sum.elim z x) P) :=
    fun φ P => eval_mapped_coordinates _ hA φ P
  have house_zero_2 : ∀ φ : TorusCoordinateRealization A, φ.val 0 = 0 := fun φ =>
    (torus_realization_apply φ 0).trans (map_zero (show A →ₐ[k] ℂ from φ))
  have bounded_field_representation_one : ∀ φ : TorusCoordinateRealization A, φ.val 1 = 1 := fun φ =>
    (torus_realization_apply φ 1).trans (map_one (show A →ₐ[k] ℂ from φ))
  have hmem : ∀ w : Fin n ⊕ Fin M → ℂ, (∀ j, MvPolynomial.aeval w (f j) = 0) →
      MvPolynomial.aeval w g ≠ 0 → w ∈ range e := by
    intro w hw h_loc_18451
    rw [hrange]
    intro h hh
    have exists_det_difference_representation : Ideal.span (range f) ≤ RingHom.ker (MvPolynomial.aeval w : _ →ₐ[k] ℂ) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hw j
    have h0 := exists_det_difference_representation (hrel h hh)
    rw [RingHom.mem_ker, map_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left h_loc_18451
  let F : (Fin n ⊕ Fin M → ℂ) → Fin n ⊕ Fin M → ℂ := fun u s =>
    Sum.elim (fun i => u (Sum.inl i)) (fun j => MvPolynomial.aeval u (f j)) s
  let ι : Space_1 n → Fin n ⊕ Fin M → ℂ := fun ζ => Sum.elim ζ fun _ => 0
  have hι : Continuous ι := continuous_pi fun s => by
    rcases s with i | j
    · exact continuous_apply i
    · exact continuous_const
  have h_monic_44 : ∀ φ : TorusCoordinateRealization A, F (e φ) = ι (TorusCoordinateRealization.exi_110 z φ) := fun φ => by
    funext s
    rcases s with i | j
    · rfl
    · change MvPolynomial.aeval (e φ) (f j) = 0
      rw [com_102, (hf j).1, house_zero_2]
  have mem_bot_of_is_algebraic : Continuous fun u : Fin n ⊕ Fin M → ℂ => MvPolynomial.aeval u g :=
    continuous_iff_continuousAt.2 fun u => (has_fderiv_at_mv_aeval g u).continuousAt
  refine IsLocalHomeomorph.mk _ fun p => ?_
  have : Nonempty (TorusCoordinateRealization A) := ⟨p⟩
  let L : Fin n ⊕ Fin M → (Fin n ⊕ Fin M → ℂ) →L[ℂ] ℂ := Sum.elim
    (fun i => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ⊕ Fin M => ℂ) (Sum.inl i))
    (fun j => ∑ s, MvPolynomial.aeval (e p) (MvPolynomial.pderiv s (f j)) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ⊕ Fin M => ℂ) s)
  have hL : HasStrictFDerivAt F (ContinuousLinearMap.pi L) (e p) := by
    refine hasStrictFDerivAt_pi.2 fun s => ?_
    rcases s with i | j
    · exact hasStrictFDerivAt_apply (Sum.inl i) (e p)
    · exact has_fderiv_at_mv_aeval (f j) (e p)
  have h_loc_1386 : ∀ j l, MvPolynomial.aeval (e p) (MvPolynomial.pderiv (Sum.inr l) (f j)) =
      if j = l then 1 else 0 := by
    intro j l
    rw [com_102, (hf j).2 l]
    split_ifs
    · exact bounded_field_representation_one p
    · exact house_zero_2 p
  have hinj : Function.Injective (ContinuousLinearMap.pi L) := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    have hl : ∀ i, h (Sum.inl i) = 0 := fun i => congrFun hh (Sum.inl i)
    funext s
    rcases s with i | j
    · exact hl i
    · have hj := congrFun hh (Sum.inr j)
      simpa [L, Fintype.sum_sum_type, hl, h_loc_1386] using hj
  let Le := (LinearEquiv.ofInjectiveEndo (ContinuousLinearMap.pi L :
    (Fin n ⊕ Fin M → ℂ) →ₗ[ℂ] Fin n ⊕ Fin M → ℂ) hinj).toContinuousLinearEquiv
  have h_loc_16413 : (Le : (Fin n ⊕ Fin M → ℂ) →L[ℂ] Fin n ⊕ Fin M → ℂ) = ContinuousLinearMap.pi L := by
    ext1 u
    rfl
  have hF : HasStrictFDerivAt F (Le : (Fin n ⊕ Fin M → ℂ) →L[ℂ] Fin n ⊕ Fin M → ℂ) (e p) :=
    h_loc_16413 ▸ hL
  let Φ := hF.toOpenPartialHomeomorph F
  have hΦ : ∀ w, Φ w = F w := fun w => congrFun hF.toOpenPartialHomeomorph_coe w
  let S : Set (Fin n ⊕ Fin M → ℂ) := Φ.source ∩ {w | MvPolynomial.aeval w g ≠ 0}
  have hS : IsOpen S := Φ.open_source.inter (isOpen_ne_fun mem_bot_of_is_algebraic continuous_const)
  let W : Set (Space_1 n) := ι ⁻¹' (Φ '' S)
  have hW : IsOpen W := (Φ.isOpen_image_of_subset_source hS inter_subset_left).preimage hι
  have hW' : ∀ ζ ∈ W, Φ.symm (ι ζ) ∈ S ∧ e (Function.invFun e (Φ.symm (ι ζ))) = Φ.symm (ι ζ) ∧
      F (Φ.symm (ι ζ)) = ι ζ := by
    rintro ζ ⟨w, h_loc_23872, h_lt_290⟩
    have h_loc_4252 : F w = ι ζ := by rw [← hΦ]; exact h_lt_290
    rw [← h_lt_290, Φ.left_inv h_loc_23872.1]
    exact ⟨h_loc_23872, Function.invFun_eq (hmem w (fun j => congrFun h_loc_4252 (Sum.inr j)) h_loc_23872.2), (hΦ w).symm⟩
  let E : OpenPartialHomeomorph (TorusCoordinateRealization A) (Space_1 n) :=
    { toFun := TorusCoordinateRealization.exi_110 z
      invFun := fun ζ => Function.invFun e (Φ.symm (ι ζ))
      source := e ⁻¹' S
      target := W
      map_source' := fun φ hφ => ⟨e φ, hφ, by rw [hΦ, h_monic_44]⟩
      map_target' := fun ζ hζ => by
        change e _ ∈ S
        rw [(hW' ζ hζ).2.1]
        exact (hW' ζ hζ).1
      left_inv' := fun φ hφ => by
        rw [← h_monic_44, ← hΦ, Φ.left_inv hφ.1]
        exact Function.leftInverse_invFun h_loc_6245.injective φ
      right_inv' := fun ζ hζ => by
        obtain ⟨-, h1, h2⟩ := hW' ζ hζ
        funext i
        change e (Function.invFun e (Φ.symm (ι ζ))) (Sum.inl i) = ζ i
        rw [h1]
        exact congrFun h2 (Sum.inl i)
      open_source := hS.preimage h_loc_6245.continuous
      open_target := hW
      continuousOn_toFun :=
        (continuous_pi fun i => (continuous_apply (Sum.inl i)).comp h_loc_6245.continuous).continuousOn
      continuousOn_invFun := by
        rw [h_loc_6245.isInducing.continuousOn_iff]
        refine ContinuousOn.congr (Φ.continuousOn_symm.comp hι.continuousOn ?_) fun ζ hζ =>
          (hW' ζ hζ).2.1
        rintro ζ ⟨w, hw, h_lt_290⟩
        rw [← h_lt_290]
        exact Φ.map_source hw.1 }
  refine ⟨E, ⟨hF.mem_toOpenPartialHomeomorph_source, ?_⟩, fun _ _ => rfl⟩
  change MvPolynomial.aeval (e p) g ≠ 0
  rw [com_102, hg, bounded_field_representation_one]
  exact one_ne_zero

theorem continuous_evaluation_property : auxiliary_condition_21 := by
  intro h_loc_22160 hSpace k K _ _ _ _ n d y A _ z a hfg h_loc_84 denominator_mul_height_le_prod
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨t, ht⟩ := hfg
  let x : Fin t.card → K := fun j => (t.equivFin.symm j : K)
  have hrx : range x = (t : Set K) := by
    ext w
    constructor
    · rintro ⟨j, rfl⟩
      exact (t.equivFin.symm j).2
    · intro hw
      exact ⟨t.equivFin ⟨w, hw⟩, by simp [x]⟩
  have h_analytic_18 : ∀ i, z i ∈ A := fun i => (h_loc_84.2.mem i).1
  have hxA : ∀ j, x j ∈ A := fun j => ht ▸ Algebra.subset_adjoin (t.equivFin.symm j).2
  have hadj : Algebra.adjoin k (range (Sum.elim z x)) = A := by
    rw [Set.Sum.elim_range, hrx]
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro _ (⟨i, rfl⟩ | hw)
      · exact h_analytic_18 i
      · exact ht ▸ Algebra.subset_adjoin hw
    · rw [← ht]
      exact Algebra.adjoin_mono subset_union_right
  obtain ⟨f, g, hf, hg, hrel⟩ :=
    h_loc_22160 k K n t.card A z x hadj h_loc_84.1 denominator_mul_height_le_prod fun j => h_loc_84.2.span (x j) (hxA j)
  obtain ⟨h_loc_6245, hrange⟩ := hSpace k K (Fin n ⊕ Fin t.card) A (Sum.elim z x) hadj
  exact aeval_sum_elim_of_relations z x (fun s => s.rec h_analytic_18 hxA) f g hf hg hrel
    h_loc_6245.isEmbedding hrange

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
