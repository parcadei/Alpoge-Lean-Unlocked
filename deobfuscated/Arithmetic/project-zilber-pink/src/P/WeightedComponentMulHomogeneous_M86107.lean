module
public import P.HomExtOfNilpotentKernel_M34537
public import P.SquareZeroTaylorExpansion_M51587
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

@[expose] public section

open MvPolynomial

namespace CoordinateRings

variable {A V : Type*} [CommRing A] [Fintype V] [DecidableEq V]

attribute [local instance] MvPolynomial.weightedGradedAlgebra

omit [Fintype V] [DecidableEq V] in
private lemma finsupp_weight_int_cast (wt : V → ℕ) (e : V →₀ ℕ) :
    Finsupp.weight (fun v ↦ (wt v : ℤ)) e = (Finsupp.weight wt e : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  push_cast
  rfl

omit [Fintype V] [DecidableEq V] in
private lemma weighted_homogeneous_int_cast {wt : V → ℕ} {φ : MvPolynomial V A} {m : ℕ}
    (h : φ.IsWeightedHomogeneous wt m) :
    φ.IsWeightedHomogeneous (fun v ↦ (wt v : ℤ)) (m : ℤ) := by
  intro d hd
  rw [finsupp_weight_int_cast, h hd]

omit [Fintype V] in
private lemma exists_nat_weighted_degree {wt : V → ℕ} {φ : MvPolynomial V A} {D : ℤ}
    (h : φ.IsWeightedHomogeneous (fun v ↦ (wt v : ℤ)) D) :
    ∃ m, φ.IsWeightedHomogeneous wt m := by
  by_cases hφ : φ = 0
  · exact ⟨0, hφ ▸ isWeightedHomogeneous_zero _ _ _⟩
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero hφ
  refine ⟨Finsupp.weight wt d, fun d' hd' ↦ ?_⟩
  have := (h hd').trans (h hd).symm
  rw [finsupp_weight_int_cast, finsupp_weight_int_cast] at this
  exact_mod_cast this

omit [Fintype V] in
private lemma weighted_homogeneous_jacobian_det (wt : V → ℕ) {b : Finset V}
    (eqn : b → MvPolynomial V A) (h_mem_1469 : ∀ i, ∃ m, (eqn i).IsWeightedHomogeneous wt m) :
    ∃ m, (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det.IsWeightedHomogeneous wt m := by
  choose m hm using h_mem_1469
  refine exists_nat_weighted_degree (D := ∑ i, (m i : ℤ) - ∑ i : b, (wt i : ℤ)) ?_
  rw [Matrix.det_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  have height_bound_prod : (∏ i : b, pderiv (i : V) (eqn (σ i))).IsWeightedHomogeneous (fun v ↦ (wt v : ℤ))
      (∑ i, ((m (σ i) : ℤ) - wt i)) :=
    IsWeightedHomogeneous.prod _ _ _ fun i _ ↦
      IsWeightedHomogeneous.pderiv (weighted_homogeneous_int_cast (hm (σ i))) (sub_add_cancel _ _)
  rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (fun i ↦ (m i : ℤ))] at height_bound_prod
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · rw [one_smul]; exact height_bound_prod
  · rw [Units.neg_smul, one_smul]; exact height_bound_prod.neg

omit [Fintype V] [DecidableEq V] in
private lemma weighted_component_mul_homogeneous (wt : V → ℕ) {G : MvPolynomial V A} {k : ℕ}
    (hG : G.IsWeightedHomogeneous wt k) (u : MvPolynomial V A) (m : ℕ) :
    weightedHomogeneousComponent wt (m + k) (u * G) = weightedHomogeneousComponent wt m u * G := by
  have := DirectSum.coe_decompose_mul_of_right_mem_of_le (𝒜 := weightedHomogeneousSubmodule A wt)
    (a := u) (n := m + k) hG (Nat.le_add_left k m)
  have e : ∀ (x : MvPolynomial V A) (n : ℕ),
      (DirectSum.decompose (weightedHomogeneousSubmodule A wt) x n : MvPolynomial V A) =
        weightedHomogeneousComponent wt n x :=
    fun x n ↦ weightedDecomposition.decompose'_apply A wt x n
  rwa [e, e, Nat.add_sub_cancel] at this

theorem weighted_homogeneous_eval_relation [IsNoetherianRing A] (wt : V → ℕ)
    (I : Ideal (MvPolynomial V A))
    (hI : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent wt m G ∈ I) (b : Finset V)
    (t : MvPolynomial V A) {d : ℕ} (ht : t.IsWeightedHomogeneous wt d)
    (h : (aeval (fun v : {v // v ∉ b} ↦
      algebraMap (MvPolynomial V A ⧸ I) (Localization.Away (Ideal.Quotient.mk I t))
        (Ideal.Quotient.mk I (X v))) :
      MvPolynomial {v // v ∉ b} A →ₐ[A] Localization.Away (Ideal.Quotient.mk I t)).toRingHom.Etale) :
    ∃ (n : ℕ) (eqn : Fin n → b → MvPolynomial V A) (Δ : Fin n → MvPolynomial V A),
      (∀ α i, eqn α i ∈ I) ∧ (∀ α, ∃ m, (Δ α).IsWeightedHomogeneous wt m) ∧
      (∀ α, (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn α i)).det ∣ Δ α) ∧
      (∀ α, ∀ G ∈ I, Δ α * G ∈ Ideal.span (Set.range (eqn α))) ∧
      (∀ α, t ∣ Δ α) ∧ t ∈ (I ⊔ Ideal.span (Set.range Δ)).radical := by
  classical
  let s : Set (MvPolynomial V A) := {G | G ∈ I ∧ ∃ m, G.IsWeightedHomogeneous wt m}
  have hs : Ideal.span s = I := by
    refine le_antisymm (Ideal.span_le.2 fun G hG ↦ hG.1) fun G hG ↦ ?_
    have hsum := sum_weightedHomogeneousComponent wt G
    rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp G)] at hsum
    rw [← hsum]
    exact Ideal.sum_mem _ fun m _ ↦ Ideal.subset_span
      ⟨hI G hG m, m, weightedHomogeneousComponent_isWeightedHomogeneous m G⟩
  let S : Set (MvPolynomial V A) := {Δ | ∃ eqn : b → MvPolynomial V A, (∀ i, eqn i ∈ I) ∧
      (∃ m, Δ.IsWeightedHomogeneous wt m) ∧
      (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det ∣ Δ ∧
      (∀ G ∈ I, Δ * G ∈ Ideal.span (Set.range eqn)) ∧ t ∣ Δ}
  have hlocal : ∀ q : Ideal (MvPolynomial V A), q.IsPrime → I ≤ q → t ∉ q → ∃ Δ ∈ S, Δ ∉ q := by
    intro q hq hIq even_theta_relations_of_arithmetic_data
    obtain ⟨eqn, heqs, dif_105⟩ :=
      localized_quotient_generators I s hs b t h.formallyUnramified q hIq even_theta_relations_of_arithmetic_data
    have h_mem_1696 : ∀ i, eqn i ∈ I := fun i ↦ (heqs i).1
    obtain ⟨u, h_mem_1813, hu⟩ :=
      localization_quotient_relation I b t h q hIq even_theta_relations_of_arithmetic_data eqn h_mem_1696 dif_105
    have blo_104 : (Ideal.span (Set.range eqn)).IsHomogeneous (weightedHomogeneousSubmodule A wt) :=
      Ideal.homogeneous_span _ _ (by rintro _ ⟨i, rfl⟩; exact (heqs i).2)
    obtain ⟨m, parabolic_lie_automorphism_iff_real⟩ : ∃ m, weightedHomogeneousComponent wt m u ∉ q := by
      by_contra! szp_100
      apply h_mem_1813
      have hsum := sum_weightedHomogeneousComponent wt u
      rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp u)] at hsum
      rw [← hsum]
      exact Ideal.sum_mem _ fun m _ ↦ szp_100 m
    have hum : ∀ G ∈ I, weightedHomogeneousComponent wt m u * G ∈ Ideal.span (Set.range eqn) := by
      intro G hG
      rw [← hs] at hG
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hG
      · rintro G ⟨h_mem_1697, k, hk⟩
        rw [← weighted_component_mul_homogeneous wt hk]
        exact weightedHomogeneousComponent_mem_of_mem A wt blo_104 (hu G h_mem_1697) _
      · simp
      · intro x y _ _ hx hy
        rw [mul_add]
        exact add_mem hx hy
      · intro a x _ hx
        rw [smul_eq_mul, mul_left_comm]
        exact Ideal.mul_mem_left _ _ hx
    obtain ⟨d0, has_matrix_derivative_at_ratio⟩ := weighted_homogeneous_jacobian_det wt eqn fun i ↦ (heqs i).2
    refine ⟨(Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det *
      weightedHomogeneousComponent wt m u * t, ⟨eqn, h_mem_1696,
        ⟨_, (has_matrix_derivative_at_ratio.mul (weightedHomogeneousComponent_isWeightedHomogeneous m u)).mul ht⟩,
        dvd_mul_of_dvd_left (dvd_mul_right _ _) _, fun G hG ↦ ?_, dvd_mul_left _ _⟩, ?_⟩
    · have := Ideal.mul_mem_left _ (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det
        (hum (t * G) (I.mul_mem_left t hG))
      convert this using 1
      ring
    · intro hmem
      rcases hq.mem_or_mem hmem with h1 | h1
      · rcases hq.mem_or_mem h1 with h2 | h2
        · exact dif_105 h2
        · exact parabolic_lie_automorphism_iff_real h2
      · exact even_theta_relations_of_arithmetic_data h1
  have h_loc_1568 : t ∈ (I ⊔ Ideal.span S).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro q ⟨h_le_7507, hq⟩
    by_contra even_theta_relations_of_arithmetic_data
    obtain ⟨Δ, hΔ, h_ne_zero_531⟩ := hlocal q hq (le_sup_left.trans h_le_7507) even_theta_relations_of_arithmetic_data
    exact h_ne_zero_531 (h_le_7507 (Ideal.mem_sup_right (Ideal.subset_span hΔ)))
  obtain ⟨k, hk⟩ := h_loc_1568
  obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1 hk
  obtain ⟨T, hTS, h_loc_6340⟩ := Submodule.mem_span_finite_of_mem_span hc
  have hlo_168 : ∀ α : Fin T.card, (T.equivFin.symm α : MvPolynomial V A) ∈ S :=
    fun α ↦ hTS (T.equivFin.symm α).2
  choose eqn h_mem_1469 hhom dif_105 hlo_136 h_arg_14727 using hlo_168
  refine ⟨T.card, eqn, fun α ↦ T.equivFin.symm α, h_mem_1469, hhom, dif_105, hlo_136, h_arg_14727, k, ?_⟩
  rw [← hac]
  refine Submodule.add_mem_sup ha (Submodule.span_mono ?_ h_loc_6340)
  intro x hx
  exact ⟨T.equivFin ⟨x, hx⟩, by simp⟩

end CoordinateRings
