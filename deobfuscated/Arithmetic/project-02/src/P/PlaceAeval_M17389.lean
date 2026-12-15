import P.Algebraic_M91589

noncomputable section

open Set

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

variable {k K ι : Type} [Field k] [Field K] [Algebra k K]

private lemma valuation_of_mem_not_mem_sq [Algebra k ℂ] {A : Subalgebra k K} (φ : TorusCoordinateRealization A) {s : K} (hs : s ∈ A) :
    φ.val s = (show A →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp [TorusCoordinateRealization.val, hs]

private lemma torus_value_eq_zero_of_not_mem [Algebra k ℂ] {A : Subalgebra k K} (φ : TorusCoordinateRealization A) {s : K} (hs : s ∉ A) :
    φ.val s = 0 := by
  simp [TorusCoordinateRealization.val, hs]

private def subalgebra_to_adjoin (x : ι → K) : MvPolynomial ι k →ₐ[k] Algebra.adjoin k (range x) :=
  MvPolynomial.aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

private lemma coe_subalgebra_to_adjoin (x : ι → K) (h : MvPolynomial ι k) :
    (subalgebra_to_adjoin x h : K) = MvPolynomial.aeval x h := by
  rw [subalgebra_to_adjoin, ← Subalgebra.val_apply, MvPolynomial.comp_aeval_apply]
  rfl

private lemma surjective_subalgebra_to_adjoin (x : ι → K) : Function.Surjective (subalgebra_to_adjoin (k := k) x) := by
  intro y
  have hy : (y : K) ∈ (MvPolynomial.aeval x : MvPolynomial ι k →ₐ[k] K).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact y.2
  obtain ⟨h, hh⟩ := hy
  exact ⟨h, Subtype.ext ((coe_subalgebra_to_adjoin x h).trans hh)⟩

private lemma place_aeval [Algebra k ℂ] (x : ι → K) (φ : TorusCoordinateRealization (Algebra.adjoin k (range x))) (h : MvPolynomial ι k) :
    φ.val (MvPolynomial.aeval x h) = MvPolynomial.aeval (TorusCoordinateRealization.exi_110 x φ) h := by
  have hm : MvPolynomial.aeval x h ∈ Algebra.adjoin k (range x) := by
    rw [← coe_subalgebra_to_adjoin]; exact (subalgebra_to_adjoin x h).2
  rw [valuation_of_mem_not_mem_sq φ hm]
  have : (⟨MvPolynomial.aeval x h, hm⟩ : Algebra.adjoin k (range x)) = subalgebra_to_adjoin x h :=
    Subtype.ext (coe_subalgebra_to_adjoin x h).symm
  rw [this, subalgebra_to_adjoin, MvPolynomial.comp_aeval_apply]
  exact congrArg (fun f => MvPolynomial.aeval f h) (funext fun i => (valuation_of_mem_not_mem_sq φ _).symm)

private lemma continuous_mv_polynomial_aeval [Algebra k ℂ] (h : MvPolynomial ι k) :
    Continuous fun v : ι → ℂ => MvPolynomial.aeval v h := by
  have : (fun v : ι → ℂ => MvPolynomial.aeval v h) =
      fun v => MvPolynomial.eval v (MvPolynomial.map (algebraMap k ℂ) h) := by
    funext v; rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  rw [this]; exact MvPolynomial.continuous_eval _

theorem field_valuation_condition_holds_1 : coordinate_closed_embedding_and_range := by
  intro k K ι _ _ _ _ A x hA
  subst hA
  classical
  let pre : K → MvPolynomial ι k := fun s =>
    if hs : s ∈ Algebra.adjoin k (range x) then (surjective_subalgebra_to_adjoin (k := k) x ⟨s, hs⟩).choose else 0
  let G : (ι → ℂ) → K → ℂ := fun v s =>
    if s ∈ Algebra.adjoin k (range x) then MvPolynomial.aeval v (pre s) else 0
  have hG : Continuous G := by
    refine continuous_pi fun s => ?_
    by_cases hs : s ∈ Algebra.adjoin k (range x)
    · simp only [G, hs, ite_true]; exact continuous_mv_polynomial_aeval _
    · simp only [G, hs, ite_false]; exact continuous_const
  have h_loc_10308 : ∀ φ : TorusCoordinateRealization (Algebra.adjoin k (range x)), G (TorusCoordinateRealization.exi_110 x φ) = fun s => φ.val s := by
    intro φ; funext s
    by_cases hs : s ∈ Algebra.adjoin k (range x)
    · simp only [G, hs, ite_true]
      rw [← place_aeval]
      congr 1
      have := (surjective_subalgebra_to_adjoin (k := k) x ⟨s, hs⟩).choose_spec
      simp only [pre, hs, ↓reduceDIte]
      rw [← coe_subalgebra_to_adjoin, this]
    · simp only [G, hs, ite_false]; exact (torus_value_eq_zero_of_not_mem φ hs).symm
  have hind : Topology.IsInducing (fun φ : TorusCoordinateRealization (Algebra.adjoin k (range x)) => fun s => φ.val s) :=
    ⟨rfl⟩
  have hcont : Continuous (TorusCoordinateRealization.exi_110 x : TorusCoordinateRealization (Algebra.adjoin k (range x)) → ι → ℂ) :=
    continuous_pi fun i => (continuous_apply (x i)).comp hind.continuous
  have hinj : Function.Injective (TorusCoordinateRealization.exi_110 x : TorusCoordinateRealization (Algebra.adjoin k (range x)) → ι → ℂ) := by
    intro φ ψ e
    have wed_100 := congrArg G e
    rw [h_loc_10308, h_loc_10308] at wed_100
    refine AlgHom.ext fun y => ?_
    have := congrFun wed_100 y
    rwa [valuation_of_mem_not_mem_sq φ y.2, valuation_of_mem_not_mem_sq ψ y.2] at this
  have hrange : range (TorusCoordinateRealization.exi_110 x : TorusCoordinateRealization (Algebra.adjoin k (range x)) → ι → ℂ) =
      {v | ∀ h : MvPolynomial ι k, MvPolynomial.aeval x h = 0 → MvPolynomial.aeval v h = 0} := by
    ext v
    constructor
    · rintro ⟨φ, rfl⟩ h hh
      rw [← place_aeval, hh, valuation_of_mem_not_mem_sq φ (Subalgebra.zero_mem _)]
      exact map_zero (show Algebra.adjoin k (range x) →ₐ[k] ℂ from φ)
    · intro wed_100
      have exists_det_difference_representation : ∀ h ∈ RingHom.ker (subalgebra_to_adjoin (k := k) x), MvPolynomial.aeval v h = 0 := by
        intro h hh
        apply wed_100
        rw [← coe_subalgebra_to_adjoin, RingHom.mem_ker.mp hh]; rfl
      let φ : TorusCoordinateRealization (Algebra.adjoin k (range x)) :=
        (Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v) exists_det_difference_representation).comp
          (Ideal.quotientKerAlgEquivOfSurjective (surjective_subalgebra_to_adjoin (k := k) x)).symm.toAlgHom
      refine ⟨φ, funext fun i => ?_⟩
      have hx : (⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (range x)) =
          subalgebra_to_adjoin x (MvPolynomial.X i) := by
        rw [subalgebra_to_adjoin, MvPolynomial.aeval_X]
      simp only [TorusCoordinateRealization.exi_110]
      rw [valuation_of_mem_not_mem_sq φ (Algebra.subset_adjoin ⟨i, rfl⟩), hx]
      simp only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.quotientKerAlgEquivOfSurjective_symm_apply, Ideal.Quotient.liftₐ_apply]
      exact MvPolynomial.aeval_X v i
  have hclosed : IsClosed (range (TorusCoordinateRealization.exi_110 x : TorusCoordinateRealization (Algebra.adjoin k (range x)) → ι → ℂ)) := by
    rw [hrange]
    have : {v : ι → ℂ | ∀ h : MvPolynomial ι k, MvPolynomial.aeval x h = 0 → MvPolynomial.aeval v h = 0} =
        ⋂ h : MvPolynomial ι k, ⋂ _ : MvPolynomial.aeval x h = 0, {v | MvPolynomial.aeval v h = 0} := by
      ext v; simp
    rw [this]
    exact isClosed_iInter fun h => isClosed_iInter fun _ =>
      isClosed_eq (continuous_mv_polynomial_aeval h) continuous_const
  have h_loc_19794 : Topology.IsInducing (TorusCoordinateRealization.exi_110 x : TorusCoordinateRealization (Algebra.adjoin k (range x)) → ι → ℂ) :=
    Topology.IsInducing.of_comp hcont hG (by
      have : G ∘ TorusCoordinateRealization.exi_110 x = fun φ : TorusCoordinateRealization (Algebra.adjoin k (range x)) => fun s => φ.val s :=
        funext h_loc_10308
      rw [this]; exact hind)
  exact ⟨⟨⟨h_loc_19794, hinj⟩, hclosed⟩, hrange⟩

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
