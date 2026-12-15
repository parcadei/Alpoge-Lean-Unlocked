module
public import P.WittHomMapConst_M48611
public import P.FgAdjoinAndIsTranscendenceBasis_M56140

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.has_normalized_valuation
open MvPolynomial w_arith.V.EffectiveForm_1 Pointwise

theorem aeval_option_eq_eval {R σ A : Type} [CommRing R] [CommRing A] [Algebra R A] (x : A) (v : σ → A)
    (F : MvPolynomial (Option σ) R) :
    aeval (fun o : Option σ => o.elim x v) F = (optionEquivLeft R σ F).eval₂ (aeval v).toRingHom x := by
  induction F using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem exists_small_exceptional_set {Ω : Type} [Field Ω] [CharZero Ω] {a M : ℕ} {w : Fin a → Ω}
    (hw : AlgebraicIndependent ℚ w) {F : MvPolynomial (Option (Fin a)) ℤ} (hF : F ≠ 0) (hb : Bounded_1 M F) :
    ∃ R : Finset Ω, R.card ≤ M ∧ ∀ x, aeval (fun o : Option (Fin a) => o.elim x w) F = 0 → x ∈ R := by
  classical
  set p : Polynomial Ω := (optionEquivLeft ℤ (Fin a) F).map (aeval w).toRingHom with hp
  have hinj : Function.Injective (aeval w : MvPolynomial (Fin a) ℤ →ₐ[ℤ] Ω) := by
    intro c c' h
    refine MvPolynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _) (hw ?_)
    rw [aeval_map_algebraMap, aeval_map_algebraMap]
    exact h
  have hp0 : p ≠ 0 := by
    rw [hp, Ne, Polynomial.map_eq_zero_iff hinj]
    exact fun h => hF ((optionEquivLeft ℤ (Fin a)).injective (by rw [h, map_zero]))
  refine ⟨p.roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans ?_),
    fun x hx => ?_⟩
  · rw [hp]
    refine Polynomial.natDegree_map_le.trans ?_
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree F none).trans hb.1
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot, hp, Polynomial.eval_map,
      ← aeval_option_eq_eval]
    exact hx

theorem exists_monic_polynomial_and_interpolator {S : SmoothHomogeneousPresentation} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.FieldValuedPoint Ω) {a M : ℕ} {w : Fin a → Ω}
    (hw : AlgebraicIndependent ℚ w) (hfix : ∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.FieldValuedPoint S.E),
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) P = P + S.const Ω s → ∀ i, σ (w i) = w i)
    {Q : S.G.FieldValuedPoint Ω} {η : Fin (S.r + 1) → Ω} (hQ : Q.BaseChangeCompatibility η) (h_loc_22427 : ∀ l, Alg_102 M w (η l))
    {H : AddSubgroup (S.G.FieldValuedPoint S.E)} (hH : S.binary_witt_polynomials (P - Q) = H) :
    ∃ n, 0 < n ∧ n ≤ (M ^ (S.r + 1)).factorial ∧ ∀ s ∈ S.point_subgroup P, n • s ∈ H := by
  classical
  choose F hF0 h_ne_zero_193 h_loc_4150 using h_loc_22427
  choose R h_le_7125 hR using fun l => exists_small_exceptional_set hw (hF0 l) (h_ne_zero_193 l)
  choose σ hσ using fun s : S.point_subgroup P => exists_conjugate_of_subgroup_mem P s.2
  let f : S.point_subgroup P → S.G.FieldValuedPoint Ω →+ S.G.FieldValuedPoint Ω := fun s =>
    S.G.map S.homogeneous (((σ s : Ω ≃ₐ[S.E] Ω) : Ω →ₐ[S.E] Ω).restrictScalars S.k)
  let φ : S.point_subgroup P → Fin (S.r + 1) → Ω := fun s l => σ s (η l)
  have h_mem_219 : ∀ s, φ s ∈ Fintype.piFinset R := by
    intro s
    rw [Fintype.mem_piFinset]
    intro l
    apply hR
    have e : (fun o : Option (Fin a) => o.elim (φ s l) w) =
        fun o : Option (Fin a) => (σ s).toAlgHom.toRingHom.toIntAlgHom (o.elim (η l) w) := by
      funext o
      cases o with
      | none => rfl
      | some i => exact (hfix (σ s) s (hσ s) i).symm
    rw [e, ← MvPolynomial.comp_aeval_apply, h_loc_4150 l, map_zero]
  have hlo_102 : ∀ s t : S.point_subgroup P, φ s = φ t → (s : S.G.FieldValuedPoint S.E) - t ∈ H := by
    intro s t h
    have hQs : ∀ s, (f s Q).BaseChangeCompatibility (φ s) := fun s => S.G.base_change_compatibility_map S.homogeneous _ hQ
    have h_loc_18107 : f s Q = f t Q := (hQs s).ext (h ▸ hQs t)
    have hloc : ∀ s, S.binary_witt_polynomials (f s (P - Q)) = H := fun s => by
      rw [← hH]
      exact SmoothHomogeneousPresentation.IntermediateNumberFields.witt_polynomials_map_invariant S ((σ s : Ω ≃ₐ[S.E] Ω) : Ω →ₐ[S.E] Ω) (P - Q)
    have hsum : f s (P - Q) = f t (P - Q) + S.const Ω ((s : S.G.FieldValuedPoint S.E) - t) := by
      simp only [map_sub, f, hσ, h_loc_18107]
      abel
    have h1 := hloc s
    rw [hsum, SmoothHomogeneousPresentation.IntermediateNumberFields_2.witt_polynomials_add_const, hloc t] at h1
    have h0 : ((s : S.G.FieldValuedPoint S.E) - t) + 0 ∈ ((s : S.G.FieldValuedPoint S.E) - t) +ᵥ (H : Set (S.G.FieldValuedPoint S.E)) :=
      Set.vadd_mem_vadd_set H.zero_mem
    rwa [h1, add_zero] at h0
  let K := H.addSubgroupOf (S.point_subgroup P)
  let ψ : S.point_subgroup P ⧸ K → Fintype.piFinset R := fun q => ⟨φ q.out, h_mem_219 _⟩
  have hψ : Function.Injective ψ := by
    intro q q' h
    rw [← QuotientAddGroup.out_eq' q, ← QuotientAddGroup.out_eq' q', QuotientAddGroup.eq,
      AddSubgroup.mem_addSubgroupOf]
    have h2 := H.neg_mem (hlo_102 _ _ (congrArg Subtype.val h))
    rw [neg_sub] at h2
    simpa [sub_eq_neg_add] using h2
  have : Finite (S.point_subgroup P ⧸ K) := Finite.of_injective ψ hψ
  have hcard : Nat.card (S.point_subgroup P ⧸ K) ≤ M ^ (S.r + 1) := by
    refine (Nat.card_le_card_of_injective ψ hψ).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_piFinset]
    simpa using Finset.prod_le_pow_card Finset.univ (fun l => (R l).card) M fun l _ => h_le_7125 l
  refine ⟨(M ^ (S.r + 1)).factorial, Nat.factorial_pos _, le_rfl, fun s hs => ?_⟩
  have hdvd : addOrderOf (QuotientAddGroup.mk ⟨s, hs⟩ : S.point_subgroup P ⧸ K) ∣ (M ^ (S.r + 1)).factorial :=
    (addOrderOf_dvd_natCard _).trans (Nat.dvd_factorial Nat.card_pos hcard)
  have h0 := addOrderOf_dvd_iff_nsmul_eq_zero.1 hdvd
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
  simpa using h0

end Corollaries_1.LogCotangent_1.has_normalized_valuation
