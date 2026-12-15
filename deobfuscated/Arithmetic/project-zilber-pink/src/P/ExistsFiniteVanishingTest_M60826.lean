import P.ExistsNonzeroMinorAndLargerVanish_M51573

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.G
open MvPolynomial Filter Topology Set
open SiegelGeometry (complex_family_growth)
variable {ι σ μ Λ κ ρ : Type} [Fintype ι] [Fintype σ] [Fintype μ] [Fintype κ] [Fintype ρ] {Ω : Set (ι → ℂ)}
  {φ : Λ → (ι → ℂ) → σ → ℂ} {prepend_coordinate_pair : μ → (ι → ℂ) → ι → ℂ} {a : μ → σ → MvPolynomial σ ℂ}

variable (Ω φ prepend_coordinate_pair a) in
structure AnalyticFrameEquations : Prop where
  op : IsOpen Ω
  ana_103 : (∀ l, AnalyticOnNhd ℂ (φ l) Ω) ∧ ∀ k, AnalyticOnNhd ℂ (prepend_coordinate_pair k) Ω
  span : ∀ v ∈ Ω, ∀ z, ∃ c : μ → ℂ, z = ∑ k, c k • prepend_coordinate_pair k v
  aev_100 : ∀ l k, ∀ v ∈ Ω, fderiv ℂ (φ l) v (prepend_coordinate_pair k v) = fun i => eval (φ l v) (a k i)
  exists_theta_mem_mul_with_smul_identity : ∀ z, (∀ f : MvPolynomial σ ℂ, (∀ l, ∀ v ∈ Ω, eval (φ l v) f = 0) → eval z f = 0) → ∃ l, ∃ v ∈ Ω, φ l v = z

theorem AnalyticFrameEquations.ext [DecidableEq ρ] (F : AnalyticFrameEquations Ω φ prepend_coordinate_pair a) : AnalyticFrameEquations ((fun v : ι ⊕ ρ → ℂ => v ∘ Sum.inl) ⁻¹' Ω)
    (fun l v => Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr))
    (Sum.elim (fun k v => Sum.elim (prepend_coordinate_pair k (v ∘ Sum.inl)) 0) fun r _ => Sum.elim 0 (Pi.single r 1))
    (Sum.elim (fun k => Sum.elim (fun i => rename Sum.inl (a k i)) 0) fun r => Sum.elim 0 (Pi.single r 1)) := by
  let p : (ι ⊕ ρ → ℂ) →L[ℂ] ι → ℂ := .pi fun i => .proj (.inl i)
  have d : ∀ l v, p v ∈ Ω → ∀ z, fderiv ℂ (fun v : ι ⊕ ρ → ℂ => Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr)) v z =
      Sum.elim (fderiv ℂ (φ l) (v ∘ Sum.inl) (z ∘ Sum.inl)) (z ∘ Sum.inr) := fun l v h z => by
    rw [(hasFDerivAt_pi (φ := fun i (v : ι ⊕ ρ → ℂ) => Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr) i) (φ' := Sum.elim
      (fun i => (ContinuousLinearMap.proj i).comp ((fderiv ℂ (φ l) (p v)).comp p)) fun r => .proj (.inr r)).2 (by
        rintro (i | r)
        exacts [hasFDerivAt_pi'.1 ((F.ana_103.1 l _ h).differentiableAt.hasFDerivAt.comp v p.hasFDerivAt) i,
          hasFDerivAt_apply _ _])).fderiv]
    exact funext fun i => by cases i <;> rfl
  refine ⟨F.op.preimage p.continuous, ⟨fun l v h => analyticAt_pi_iff.2 ?_, ?_⟩, fun v h z => ?_, ?_, fun z h => ?_⟩
  · rintro (i | r)
    exacts [analyticAt_pi_iff.1 ((F.ana_103.1 l _ h).comp (f := p) (p.analyticAt v)) i, analyticAt_pi_iff.1 analyticAt_id _]
  · rintro (k | r) v h
    · refine analyticAt_pi_iff.2 ?_
      rintro (i | r)
      exacts [analyticAt_pi_iff.1 ((F.ana_103.2 k _ h).comp (f := p) (p.analyticAt v)) i, analyticAt_const]
    · exact analyticAt_const
  · obtain ⟨c, e⟩ := F.span _ h (z ∘ Sum.inl)
    refine ⟨Sum.elim c (z ∘ Sum.inr), funext ?_⟩
    rintro (i | r)
    · simpa using congrFun e i
    · simp [Pi.single_apply]
  · rintro l (k | r) v h <;> rw [d l v h] <;> funext i <;> cases i
    · exact (congrFun (F.aev_100 l k _ h) _).trans
        (eval_rename Sum.inl (Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr)) (a k _)).symm
    · exact (map_zero _).symm
    · exact (congrFun (map_zero (fderiv ℂ (φ l) (v ∘ Sum.inl))) _).trans (map_zero _).symm
    · simp [Pi.single_apply, apply_ite]
  · obtain ⟨l, v, m, e⟩ := F.exists_theta_mem_mul_with_smul_identity (z ∘ Sum.inl) fun f u => (eval_rename _ _ _).symm.trans
      (h (rename Sum.inl f) fun l v m => (eval_rename _ _ _).trans (u l _ m))
    exact ⟨l, Sum.elim v (z ∘ Sum.inr), m, funext fun i => by cases i; exacts [congrFun e _, rfl]⟩

theorem exists_finite_vanishing_test_1 {τ : Type} [Finite τ] (𝓔 : Set (MvPolynomial τ ℂ)) : ∃ S : Finset (MvPolynomial τ ℂ), ∀ z,
    (∀ f ∈ S, eval z f = 0) ↔ ∀ f ∈ 𝓔, eval z f = 0 := by
  obtain ⟨S, e⟩ := IsNoetherian.noetherian (Ideal.span 𝓔)
  exact ⟨S, fun z => ((Ideal.span_le (I := RingHom.ker (eval z))).symm.trans (iff_of_eq (congrArg (· ≤ _) e))).trans
    (Ideal.span_le (I := RingHom.ker (eval z)))⟩

theorem exists_countable_alg_closed_coeff_field {τ τ' : Type} {A : Set (MvPolynomial τ ℂ)} {B : Set (MvPolynomial τ' ℂ)} (hA : A.Countable) (hB : B.Countable) :
    ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K ∧ (∀ f ∈ A, ∃ g : MvPolynomial τ K, ∀ z, aeval z g = eval z f) ∧
      ∀ f ∈ B, ∃ g : MvPolynomial τ' K, ∀ z, aeval z g = eval z f := by
  let T : Set ℂ := (⋃ f ∈ A, f.coeffs) ∪ ⋃ f ∈ B, f.coeffs
  let E := IntermediateField.adjoin ℚ T
  have : Countable E := lie_102 ℚ ((hA.biUnion fun _ _ => Finset.countable_toSet _).union
    (hB.biUnion fun _ _ => Finset.countable_toSet _))
  have k : ∀ {τ : Type} (f : MvPolynomial τ ℂ), ↑f.coeffs ⊆ T →
      ∃ g : MvPolynomial τ (algebraicClosure E ℂ).toSubfield, ∀ z, aeval z g = eval z f := fun f h => by
    obtain ⟨g, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap (algebraicClosure E ℂ).toSubfield ℂ)).2 fun x u =>
      ⟨⟨x, (algebraicClosure E ℂ).algebraMap_mem ⟨x, IntermediateField.subset_adjoin _ _ (h u)⟩⟩, rfl⟩
    exact ⟨g, fun z => (eval_map _ _ _).symm⟩
  exact ⟨(algebraicClosure E ℂ).toSubfield, ((Algebraic.countable E ℂ).mono fun x u =>
    mem_algebraicClosure_iff.1 u).to_subtype, IsAlgClosure.isAlgClosed (K := algebraicClosure E ℂ) E,
    fun f u => k f fun x v => Or.inl (mem_biUnion u v), fun f u => k f fun x v => Or.inr (mem_biUnion u v)⟩

theorem analytic_family_algebraic_locus (analytic_extension_theorem : analytic_extension_condition_55) (F : AnalyticFrameEquations Ω φ prepend_coordinate_pair a) (e : κ → σ) {w : ℕ} (j : Fin (w + 1) → κ) (𝒰 : Ultrafilter ℕ) (l : ℕ → Λ)
    (s : ℕ → (Fin (w + 1) → ℂ) → ι → ℂ) {Z : Set (σ → ℂ)} (int_109 : ∃ 𝓔 : Set (MvPolynomial σ ℂ), ∀ z, (∀ f ∈ 𝓔, eval z f = 0) ↔ z ∈ Z)
    {𝓡 : Set (MvPolynomial (κ ⊕ κ) ℂ)} (hR : 𝓡.Countable)
    (H : ∀ᶠ n in (𝒰 : Filter ℕ), AnalyticAt ℂ (s n) 0 ∧ s n 0 ∈ Ω ∧ ∀ᶠ τ in 𝓝 0, φ (l n) (s n τ) ∈ Z ∧
      ∀ i, φ (l n) (s n τ) (e (j i)) = φ (l n) (s n 0) (e (j i)) + τ i) :
    ∃ (l₀ : Λ) (β : ℂ → ι → ℂ), ∃ t₀ ∈ Metric.ball (0 : ℂ) 1, AnalyticOnNhd ℂ β (Metric.ball 0 1) ∧
      φ l₀ (β t₀) ∘ e ≠ φ l₀ (β 0) ∘ e ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, β t ∈ Ω ∧ φ l₀ (β t) ∈ Z) ∧
      ∃ b, complex_family_growth b (fun t => φ l₀ (β t) ∘ e) ∧ ∀ᶠ n in (𝒰 : Filter ℕ), ∃ᶠ τ in 𝓝 0, ∃ Y : Set (κ → ℂ),
        zeroLocus ℂ (vanishingIdeal ℂ Y) = Y ∧ (∀ q ∈ Y, (∀ f ∈ 𝓡, eval (Sum.elim (φ l₀ (β 0) ∘ e) (φ l₀ (β t₀) ∘ e)) f = 0 →
          eval (Sum.elim (φ (l n) (s n τ) ∘ e) q) f = 0) ∧
          ∃ P : Ideal (MvPolynomial κ ℂ), P.IsPrime ∧ b + w ≤ SiegelGeometry.F.exists_primitive_element_over_basis P ∧ q ∈ zeroLocus ℂ P ∧ zeroLocus ℂ P ⊆ Y) ∧
        ∀ O ∈ 𝓝 (s n τ), ∀ g : MvPolynomial (Fin (w + 1)) ℂ, (∀ v ∈ O, φ (l n) v ∈ Z →
          φ (l n) v ∘ e ∈ Y → eval (φ (l n) v ∘ e ∘ j) g = 0) → g = 0 := by
  obtain ⟨𝓔, int_109⟩ := int_109
  obtain ⟨S, hS⟩ := exists_finite_vanishing_test_1 𝓔
  obtain ⟨S', hS'⟩ := exists_finite_vanishing_test_1 {f : MvPolynomial σ ℂ | ∀ l, ∀ v ∈ Ω, eval (φ l v) f = 0}
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := exists_countable_alg_closed_coeff_field ((S.countable_toSet.union S'.countable_toSet).union
    (countable_range fun p : μ × σ => a p.1 p.2)) hR
  choose! π hπ using ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have z : ∀ z, (∀ f ∈ π '' S, aeval z f = 0) ↔ z ∈ Z := fun z => (forall_mem_image.trans
    (forall₂_congr fun f u => by rw [hπ f (Or.inl (Or.inl u))])).trans ((hS z).trans (int_109 z))
  have := analytic_extension_theorem ι σ μ Λ κ K Ω φ prepend_coordinate_pair (fun k i => π (a k i)) e w j 𝒰 l s (π '' S) shifted_commutator_sandwich_eq_zero mul_106 ⟨F.op, F.ana_103, F.span, fun l k v m =>
    (F.aev_100 l k v m).trans (funext fun i => (hπ _ (Or.inr ⟨(k, i), rfl⟩) _).symm), fun x u => F.exists_theta_mem_mul_with_smul_identity x ((hS' x).1 fun f m =>
      (hπ f (Or.inl (Or.inr m)) x).symm.trans (u _ fun l v m' => (hπ f (Or.inl (Or.inr m)) _).trans
        ((hS' _).2 (fun f y => y l v m') f m)))⟩
  simp only [z] at this
  obtain ⟨l₀, β, t₀, h0, h1, h2, h3, b, h4, h5⟩ := this H
  refine ⟨l₀, β, t₀, h0, h1, h2, h3, b, h4, h5.mono fun n u => u.mono fun τ v => v.imp fun Y y =>
    ⟨y.1, fun q m => ⟨fun f x x' => ?_, (y.2.1 q m).2⟩, y.2.2⟩⟩
  obtain ⟨g, hg⟩ := scaled_product_le_scaled_sq f x
  exact (hg _).symm.trans ((y.2.1 q m).1 g ((hg _).trans x'))

theorem exists_nonzero_rename_mem_ideal (shifted_commutator_sandwich_eq_zero : SiegelGeometry.F.coordinate_field) {P J : Ideal (MvPolynomial κ ℂ)} (hP : P.IsPrime) (h : P < J) {r : ℕ} (hr : SiegelGeometry.F.exists_primitive_element_over_basis P ≤ r)
    (j : Fin r → κ) : ∃ g : MvPolynomial (Fin r) ℂ, g ≠ 0 ∧ rename j g ∈ J := by
  by_contra n
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := Ideal.exists_le_prime_disjoint J ((nonZeroDivisors (MvPolynomial (Fin r) ℂ)).map (rename j))
    (disjoint_left.2 fun _ u ⟨g, v, e⟩ => n ⟨g, nonZeroDivisors.ne_zero v, e.symm ▸ u⟩)
  exact (((shifted_commutator_sandwich_eq_zero κ P hP).2.2.1 Q bracket_quadratic_form_le (h.trans_le definable_formula_exists_arrays)).trans_le hr).not_ge (((shifted_commutator_sandwich_eq_zero κ Q bracket_quadratic_form_le).1 r).2 ⟨j, fun g u =>
    by_contra fun v => disjoint_left.1 eva_104 u ⟨g, mem_nonZeroDivisors_of_ne_zero v, rfl⟩⟩)

theorem eventually_constant_of_finite_range_1 {α : Type} (𝒰 : Ultrafilter ℕ) (f : ℕ → α) {S : Set α} (h : S.Finite) (m : ∀ n, f n ∈ S) :
    ∃ x, ∀ᶠ n in (𝒰 : Filter ℕ), f n = x := by
  obtain ⟨x, -, e⟩ := Ultrafilter.eq_pure_of_finite_mem (f := 𝒰.map f) h (univ_mem' m : f ⁻¹' S ∈ (𝒰 : Filter ℕ))
  exact ⟨x, show {x} ∈ 𝒰.map f from e.symm ▸ Ultrafilter.mem_pure.2 rfl⟩

end finite_scale_index.G
