module
public import P.UltrafilterBoxFamily_M11172
public import P.ExceptionalMono_M77211

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

namespace NumberFieldPlace

private theorem marked_coordinate_relation {S : SmoothHomogeneousPresentation} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.homogeneous_chart_data g θ) :
    S.homogeneous_chart_data g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, h_loc_15469, h_arg_11062⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, h_loc_15469.mono h, h_arg_11062⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

private theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (he : e ≤ e')
    (ht : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, h0, hb, hH⟩ := ht
  exact ⟨H, h0, hb.mono he, hH⟩

private theorem quot_of_size_mono {τ K : Type} [CommRing K] {e e' : ℕ} {w : τ → K} {t : K} (he : e ≤ e')
    (ht : Quo_100 e w t) : Quo_100 e' w t := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := ht
  exact ⟨a, b, ha.mono he, hb.mono he, h0, hab⟩

private theorem polynomial_relation_of_specialization {K L κ : Type} [CommRing K] [CommRing L] {t : κ → K} {c : K} {t' : κ → L}
    {c' : L} (h : Specialises_1 (fun i : Option κ => i.elim c t) fun i => i.elim c' t')
    (R : Polynomial (MvPolynomial κ ℤ)) (hR : R.eval₂ (aeval t).toRingHom c = 0) :
    R.eval₂ (aeval t').toRingHom c' = 0 := by
  let exists_polynomial_lift_with_support : MvPolynomial κ ℤ →+* MvPolynomial (Option κ) ℤ := (rename some).toRingHom
  have key : ∀ {M : Type} [CommRing M] (s : κ → M) (d : M),
      aeval (fun i : Option κ => i.elim d s) (R.eval₂ exists_polynomial_lift_with_support (X none)) =
        R.eval₂ (aeval s).toRingHom d := by
    intro M _ s d
    have e1 : (aeval (fun i : Option κ => i.elim d s)).toRingHom.comp exists_polynomial_lift_with_support =
        (aeval s).toRingHom := RingHom.ext fun p => by
      show aeval _ (rename some p) = aeval s p
      rw [aeval_rename]
      rfl
    calc aeval (fun i : Option κ => i.elim d s) (R.eval₂ exists_polynomial_lift_with_support (X none))
        = (aeval (fun i : Option κ => i.elim d s)).toRingHom (R.eval₂ exists_polynomial_lift_with_support (X none)) := rfl
      _ = R.eval₂ ((aeval (fun i : Option κ => i.elim d s)).toRingHom.comp exists_polynomial_lift_with_support)
            ((aeval (fun i : Option κ => i.elim d s)).toRingHom (X none)) := Polynomial.hom_eval₂ _ _ _ _
      _ = R.eval₂ (aeval s).toRingHom d := by
        rw [e1]
        simp
  have h' := h _ (by rw [key]; exact hR)
  rwa [key] at h'

private def paired_exponent {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) : κ ⊕ κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun j => m j) fun j => d - m j)

private theorem paired_exponent_inl {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) : paired_exponent d m (Sum.inl j) = m j :=
  rfl

private theorem paired_exponent_inr {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) :
    paired_exponent d m (Sum.inr j) = d - m j :=
  rfl

private def exists_homogeneous_substitution {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) : MvPolynomial (κ ⊕ κ) ℤ :=
  ∑ m ∈ f.support, monomial (paired_exponent d m) (f.coeff m)

private theorem exponent_le_of_total_degree {κ : Type} [Fintype κ] {d : ℕ} {f : MvPolynomial κ ℤ} (hf : f.totalDegree ≤ d)
    {m : κ →₀ ℕ} (hm : m ∈ f.support) : ∑ j, m j ≤ d := by
  have h := (le_totalDegree hm).trans hf
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h

private theorem aeval_homogeneous_substitution_1 {κ F : Type} [Fintype κ] [CommRing F] {d : ℕ} {f : MvPolynomial κ ℤ}
    (hf : f.totalDegree ≤ d) (A B u : κ → F) (hAB : ∀ j, A j = B j * u j) :
    aeval (Sum.elim A B) (exists_homogeneous_substitution d f) = (∏ j, B j ^ d) * aeval u f := by
  conv_rhs => rw [f.as_sum]
  rw [exists_homogeneous_substitution, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h_le_2117 : ∀ j, m j ≤ d := fun j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (exponent_le_of_total_degree hf hm)
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type]
  simp only [paired_exponent_inl, paired_exponent_inr, Sum.elim_inl, Sum.elim_inr, hAB]
  have : (∏ j, (B j * u j) ^ m j) * ∏ j, B j ^ (d - m j) = (∏ j, B j ^ d) * ∏ j, u j ^ m j := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (h_le_2117 j)]
  rw [this]
  ring

private theorem specialization_of_ratios {ι κ K L : Type} [Field K] [Field L] [Fintype κ] {W : ι → K} {x : ι → L}
    (hWx : Specialises_1 W x) (a b : κ → MvPolynomial ι ℤ) (w : κ → K) (hb : ∀ j, aeval x (b j) ≠ 0)
    (hw : ∀ j, aeval W (b j) * w j = aeval W (a j)) :
    Specialises_1 w fun j => aeval x (a j) / aeval x (b j) := by
  intro f hf
  have hcomp : ∀ {M : Type} [CommRing M] (v : ι → M), aeval v (aeval (Sum.elim a b) (exists_homogeneous_substitution f.totalDegree f)) =
      aeval (Sum.elim (fun j => aeval v (a j)) fun j => aeval v (b j)) (exists_homogeneous_substitution f.totalDegree f) := by
    intro M _ v
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    exact congrArg (fun g => aeval g (exists_homogeneous_substitution f.totalDegree f)) (funext fun n => by cases n <;> rfl)
  have hW : aeval W (aeval (Sum.elim a b) (exists_homogeneous_substitution f.totalDegree f)) = 0 := by
    rw [hcomp, aeval_homogeneous_substitution_1 le_rfl _ _ w fun j => (hw j).symm, hf, mul_zero]
  have hx := hWx _ hW
  rw [hcomp, aeval_homogeneous_substitution_1 le_rfl _ _ (fun j => aeval x (a j) / aeval x (b j)) fun j => by
    have := hb j
    field_simp] at hx
  exact (mul_eq_zero.1 hx).resolve_left (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hb j))

private theorem specialises_preserves_eq {τ K L : Type} [CommRing K] [CommRing L] {w : τ → K} {w' : τ → L}
    (h : Specialises_1 w w') {i j : τ} (hij : w i = w j) : w' i = w' j := by
  have h' := h (X i - X j) (by simp [hij])
  simpa [sub_eq_zero] using h'

end NumberFieldPlace

open NumberFieldPlace growth_duality_local_valuation_bound in
theorem homogeneous_chart_of_empty_boundary {G : ℕ → ℕ} (hG : Num_100 G) (hT : GrowthDualityHypotheses G) (h_le_6322 : full_locus_witness G) (h_loc_15266 : integral_coordinate_derivation_witnesses G)
    (h_loc_14443 : global_valuation_bound_1 G) (S : SmoothHomogeneousPresentation) (hΛ : ∀ b, S.ω.Λ b = ∅) {m : ℕ} {θ : S.k} (hS : S.homogeneous_chart_data m θ)
    (K : Type) [Field K] [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K)
    (hgen : S.ω.normalized_at o₁ ζ) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {C : IntermediateField S.E Ω} (Γ : S.FieldPointCoordinateData (G m) θ P o ξ C) (F : Type) [Field F] [NumberField F]
    [Algebra S.k F] (x : Fin (S.r + 1) → F)
    (hspec : Specialises_1 (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ)
      fun i => i.elim (algebraMap S.k F θ) x)
    (h_loc_3318 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded_1 (G^[50] m) h →
      aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) h ≠ 0 →
        aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k F θ) x) h ≠ 0)
    (t : Ω) (ht : t = algebraMap S.k Ω θ ∨ (∃ i, t = algebraMap C Ω (Γ.u i)) ∨ ∃ i b, t = algebraMap S.E Ω (Γ.lam i b))
    (a b : MvPolynomial (Option (Fin (S.r + 1))) ℤ) (ha : Bounded_1 (G^[5] m) a) (hb : Bounded_1 (G^[5] m) b)
    (h_loc_25122 : aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) b ≠ 0)
    (h_arg_11792 : aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) b * t =
      aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) a) :
    logHeight₁ (aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k F θ) x) a /
        aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k F θ) x) b) ≤
      (G^[30] (m + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  obtain ⟨hlt, -, -, h_loc_11490, hsum, -⟩ := polynomial_presentation_property G hG
  haveI : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  letI : Algebra F Ω := (IsAlgClosed.lift (M := Ω) (R := ℚ) (S := F)).toRingHom.toAlgebra
  have h_loc_15627 : S.homogeneous_chart_data (G m) θ := marked_coordinate_relation (hlt m).le hS
  obtain ⟨K₀, _, _, _, _, Z, h_loc_18639, h_loc_4676, T₀, int_109, h_loc_8499⟩ := h_le_6322 S m θ hS K o₁ ζ hgen
  obtain ⟨N, n, h_arg_10390, y, h_le_6503, hy, hint⟩ := h_loc_15266 S (G m) θ h_loc_15627 K₀ Z h_loc_18639 h_loc_4676 T₀ int_109 h_loc_8499 Ω C P o ξ Γ
  have hN : 0 < N := by
    obtain ⟨j, -⟩ := hint ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o, Γ.reindex_auxiliary_polynomial.1, by rw [Γ.reindex_auxiliary_polynomial.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    exact j.pos
  obtain ⟨h_exists_53, h_arg_8674, h_arg_4287⟩ := intermediate_field_point_criterion S C Γ hN n h_arg_10390 y (fun j => (hy j).1) (fun j => (hy j).2.2.2.2)
  have h13 : G m ≤ G^[3] m := h_loc_11490 1 3 m m (by norm_num) le_rfl
  have h23 : G (G m) ≤ G^[3] m := h_loc_11490 2 3 m m (by norm_num) le_rfl
  have h_le_3817 : G m ≤ G^[4] m := h_loc_11490 1 4 m m (by norm_num) le_rfl
  have h_loc_19667 : G (G m) ≤ G^[4] m := h_loc_11490 2 4 m m (by norm_num) le_rfl
  have h_lt_190 : G m ≤ G^[5] m := h_loc_11490 1 5 m m (by norm_num) le_rfl
  have h_le_2079 : G (G^[4] m) ≤ G^[5] m := (Function.iterate_succ_apply' G 4 m).symm.le
  have h_loc_10182 : 1 ≤ G^[2] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (h_loc_11490 1 2 m m (by norm_num) le_rfl)
  have h_le_550 : G^[5] m ≤ G^[50] m := h_loc_11490 5 50 m m (by norm_num) le_rfl
  have hr1 : S.r + 1 ≤ m := by
    obtain ⟨_, hlo_122, -⟩ := hS
    exact hlo_122.2.2.2.1
  have hg1 : S.ω.g ≤ m := by
    obtain ⟨_, hlo_122, -⟩ := hS
    exact hlo_122.2.2.2.2.2.1
  have h_loc_16641 : Γ.a + N + Γ.p ≤ G^[3] m := by
    have h1 : Γ.a + Γ.p ≤ G^[2] m := (by have := Γ.card; omega : Γ.a + Γ.p ≤ G m).trans
      (h_loc_11490 1 2 m m (by norm_num) le_rfl)
    have h3 : Γ.a + Γ.p + N ≤ G^[3] m := (hsum 2 m (Γ.a + Γ.p) N h1 h_le_6503).1
    omega
  have hu : AlgebraicIndependent ℚ Γ.u :=
    AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom
      (Γ.basis.1.comp Sum.inl Sum.inl_injective)
  obtain ⟨hh, h_loc_13043, h_loc_4783, h_loc_3855⟩ := h_loc_14443 S (G^[3] m) θ (marked_coordinate_relation ((hlt m).le.trans h13) hS) C Γ.a N Γ.p Γ.u n h_arg_10390
    (fun i => y i.1 i.2) (fun i => Γ.lam i.1 i.2) _ hN h_loc_16641 hu
    (fun i => ((hy i.1).2.2.2.1 i.2).1.mono h23) (fun i => exceptional_mono_1 h13 (Γ.exceptional_parameter i.1 i.2).1)
    (fun j => ⟨(hy j).1, ((hy j).2.1).trans h23, (hy j).2.2.1, fun D i => h_exists_53 j D i⟩) h_arg_8674
  let v : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t
  let EB : FinitelyIndexedField := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := v, indep := Γ.basis.1 }
  have h_le_3059 : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G^[4] m := by
    have hT : Γ.T.card ≤ S.r + 1 := by simpa using Γ.T.card_le_univ
    have := Γ.card
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  set W : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ
  set modular_invariant_identity : Option (Fin (S.r + 1)) → F := fun i => i.elim (algebraMap S.k F θ) x
  have h_loc_18131 : EB.Inv_100 (G^[4] m) W := by
    refine ⟨h_le_3059, ?_, fun i => ?_⟩
    · rw [Fintype.card_option, Fintype.card_fin]
      have := hlt m
      omega
    · rcases i with _ | l
      · exact (S.alg_of_size_chart_scalar hS v).mono (((hlt m).le.trans h_le_3817))
      · exact (Γ.size l).mono h_le_3817
  let W' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C :=
    fun i => i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (Γ.lam i.1 i.2)) fun i => y i.1 i.2)
  let exists_homogeneous_auxiliary_family : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a → Ω :=
    Sum.elim (fun i => algebraMap C Ω (W' i)) fun i => algebraMap C Ω (Γ.u i)
  have hquot : ∀ q, Quo_100 (G^[5] m) W (exists_homogeneous_auxiliary_family q) := by
    rintro ((_ | (⟨i, c⟩ | ⟨j, l⟩)) | i)
    · refine ⟨X none, 1, ((bombieri_lang_height_conjecture_holds_1 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) 0 0 0 0).2.2.1 none).mono
        (h_loc_10182.trans (h_loc_11490 2 5 m m (by norm_num) le_rfl)), ?_, by simp, ?_⟩
      · simpa using (bombieri_lang_height_conjecture_holds_1 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) (G^[5] m) 0 0 0).2.2.2.1 1
          (by simp [Nat.one_le_two_pow])
      · simp only [map_one, one_mul, aeval_X]
        exact (IsScalarTower.algebraMap_apply S.k C Ω θ).symm
    · have e : exists_homogeneous_auxiliary_family (Sum.inl (some (Sum.inl (i, c)))) = algebraMap S.E Ω (Γ.lam i c) :=
        (IsScalarTower.algebraMap_apply S.E C Ω _).symm
      rw [e]
      exact quot_of_size_mono h_lt_190 (Γ.exceptional_parameter i c).2
    · exact quot_of_size_mono h_le_2079 (hT.1.2.2.2.2.1 EB (G^[4] m) _ W _ h_loc_18131
        ((alg_108 _ ((hy j).2.2.2.1 l).1).mono h_loc_19667) ((hy j).2.2.2.1 l).2)
    · exact quot_of_size_mono h_lt_190 (Γ.quot i)
  choose skew_adjoint_of_hermitian_contraction rational_matrix_bound_of_similitude hqa hqb h_ne_zero_80 h_loc_13256 using hquot
  let wt : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) → Ω :=
    fun q => q.elim t exists_homogeneous_auxiliary_family
  let scale_separation_estimates_1 : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) →
    MvPolynomial (Option (Fin (S.r + 1))) ℤ := fun q => q.elim a skew_adjoint_of_hermitian_contraction
  let dens : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) →
    MvPolynomial (Option (Fin (S.r + 1))) ℤ := fun q => q.elim b rational_matrix_bound_of_similitude
  have h_loc_5729 : ∀ q, Bounded_1 (G^[5] m) (scale_separation_estimates_1 q) ∧ Bounded_1 (G^[5] m) (dens q) := by
    rintro (_ | q)
    · exact ⟨ha, hb⟩
    · exact ⟨hqa q, hqb q⟩
  have h_mem_1111 : ∀ q, aeval W (dens q) ≠ 0 := by
    rintro (_ | q)
    · exact h_loc_25122
    · exact h_ne_zero_80 q
  have hwt : ∀ q, aeval W (dens q) * wt q = aeval W (scale_separation_estimates_1 q) := by
    rintro (_ | q)
    · exact h_arg_11792
    · exact h_loc_13256 q
  have hbx : ∀ q, aeval modular_invariant_identity (dens q) ≠ 0 := fun q => h_loc_3318 _ ((h_loc_5729 q).2.mono h_le_550) (h_mem_1111 q)
  let combine_invariant_families : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) → F :=
    fun q => aeval modular_invariant_identity (scale_separation_estimates_1 q) / aeval modular_invariant_identity (dens q)
  have h_loc_16309 : Specialises_1 wt combine_invariant_families := specialization_of_ratios hspec scale_separation_estimates_1 dens wt hbx hwt
  have hsub : ∀ {ι₀ : Type} (e : ι₀ → Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a)),
      Specialises_1 (wt ∘ e) (combine_invariant_families ∘ e) := by
    intro ι₀ e f hf
    have h := h_loc_16309 (rename e f) (by rw [aeval_rename]; exact hf)
    rwa [aeval_rename] at h
  have h_le_7361 : Fintype.card (Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a)) ≤
      G^[6] m := by
    have hp : Γ.p ≤ G m := by have := Γ.card; omega
    have h_loc_6483 : S.ω.g ≤ G m := hg1.trans (hlt m).le
    have h1 : Γ.p * S.ω.g ≤ G^[2] m := (hsum 1 m Γ.p S.ω.g hp h_loc_6483).2.1
    have rea_104 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (h_loc_11490 1 2 m m (by norm_num) le_rfl))
    have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) h_le_6503 rea_104).2.1
    have h3 : Γ.p * S.ω.g + N * (S.r + 1) ≤ G^[4] m :=
      (hsum 3 m _ _ (h1.trans (h_loc_11490 2 3 m m (by norm_num) le_rfl)) h2).1
    have ha' : Γ.a + (S.r + 1) + 1 ≤ G^[4] m := by
      have hca := Γ.card
      have := (hsum 1 m (Γ.a + (S.r + 1)) 1 (show Γ.a + (S.r + 1) ≤ G m by omega) ((Nat.zero_lt_of_lt (hlt m)))).1
      exact this.trans (h_loc_11490 2 4 m m (by norm_num) le_rfl)
    have h5 : Γ.p * S.ω.g + N * (S.r + 1) + (Γ.a + (S.r + 1) + 1) ≤ G^[5] m := (hsum 4 m _ _ h3 ha').1
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have h_le_210 : G^[5] m ≤ G^[6] m := h_loc_11490 5 6 m m (by norm_num) le_rfl
    linarith
  have hM : ∀ g'', g'' ≤ G^[6] m → G (G^[5] m + g'' + Fintype.card
      (Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a))) ≤ G^[50] m := by
    intro g'' h_loc_12469
    have abv_100 := (hsum 6 m _ _ (h_loc_11490 5 6 m m (by norm_num) le_rfl) h_loc_12469).1
    have h7 := (hsum 7 m _ _ abv_100 (h_le_7361.trans (h_loc_11490 6 7 m m (by norm_num) le_rfl))).1
    calc _ ≤ G (G^[8] m) := hG.1 h7
      _ = G^[9] m := (Function.iterate_succ_apply' G 8 m).symm
      _ ≤ G^[50] m := h_loc_11490 9 50 m m (by norm_num) le_rfl
  have eva_108 : ∀ (f : MvPolynomial (Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a)) ℤ)
      (g'' : ℕ), g'' ≤ G^[6] m → Bounded_1 g'' f → aeval wt f ≠ 0 → aeval combine_invariant_families f ≠ 0 :=
    fun f g'' hg hf hfw => aeval_ne_zero_of_bounded_ratio_specialization hG (hM g'' hg) W modular_invariant_identity h_loc_3318 scale_separation_estimates_1 dens h_loc_5729 wt h_mem_1111 hwt f hf hfw
  let x' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F := fun i => combine_invariant_families (some (Sum.inl i))
  have h_loc_20550 : Specialises_1 W' x' := by
    intro f hf
    have h := h_loc_16309 (rename (some ∘ Sum.inl) f) (by
      rw [aeval_rename]
      change aeval (algebraMap C Ω ∘ W') f = 0
      rw [aeval_algebraMap_apply, hf, map_zero])
    rwa [aeval_rename] at h
  have h_le_2910 : G (G^[3] m) ≤ G^[5] m := by
    rw [← Function.iterate_succ_apply' G 3 m]
    exact h_loc_11490 4 5 m m (by norm_num) le_rfl
  have h_loc_7625 : aeval x' hh ≠ 0 := by
    have h := eva_108 (rename (some ∘ Sum.inl) hh) (G (G^[3] m)) (h_le_2910.trans (h_loc_11490 5 6 m m (by norm_num) le_rfl))
      (h_loc_13043.rename _) (by
        rw [aeval_rename]
        change aeval (algebraMap C Ω ∘ W') hh ≠ 0
        rw [aeval_algebraMap_apply]
        exact fun h => h_loc_4783 ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
    rwa [aeval_rename] at h
  have h_loc_300 : ∀ w ∉ (∅ : Finset (FinitePlace F)),
      ∃ j, finite_place_coordinate_condition_1 S.ω.Λ w fun l => x' (some (.inr (j, l))) := by
    intro w _
    refine ⟨⟨0, hN⟩, ?_⟩
    have h1 : x' (some (.inr (⟨0, hN⟩, h_arg_10390 ⟨0, hN⟩))) = 1 := by
      have h := h_loc_20550 (X (some (.inr (⟨0, hN⟩, h_arg_10390 ⟨0, hN⟩))) - 1) (by
        simp only [map_sub, aeval_X, map_one]
        exact sub_eq_zero.2 (hy ⟨0, hN⟩).2.2.1.2.1)
      simpa [sub_eq_zero] using h
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ
      (fun l => w (x' (some (.inr (⟨0, hN⟩, l))))) Finset.univ_nonempty
    refine ⟨l, hΛ l, fun h0 => ?_, fun l' => hl l' (Finset.mem_univ _)⟩
    have h_loc_23187 : x' (some (.inr (⟨0, hN⟩, l))) = 0 := h0
    have h2 := hl (h_arg_10390 ⟨0, hN⟩) (Finset.mem_univ _)
    rw [h1, h_loc_23187, map_one, map_zero] at h2
    norm_num at h2
  have hbound := h_loc_3855 F x' h_loc_20550 h_loc_7625 ∅ h_loc_300
  rw [Finset.sum_empty, mul_zero, zero_add] at hbound
  set d := finrank ℚ F
  have hD : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have h_le_5719 : d ≤ G^[5] (m + d) := (by omega : d ≤ m + d).trans (h_loc_11490 0 5 (m + d) (m + d) (by norm_num) le_rfl)
  have h_loc_19712 : G (G^[3] m + d) ≤ G^[5] (m + d) := by
    have h3 : G^[3] m ≤ G^[3] (m + d) := h_loc_11490 3 3 m (m + d) le_rfl (by omega)
    have hlo_173 : d ≤ G^[3] (m + d) := (by omega : d ≤ m + d).trans (h_loc_11490 0 3 (m + d) (m + d) (by norm_num) le_rfl)
    have h4 := (hsum 3 (m + d) _ _ h3 hlo_173).1
    exact (hsum 4 (m + d) _ _ h4 h4).2.2.2.2.2
  have hB : ∀ i, logHeight₁ (x' i) ≤ (G (G^[3] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := fun i =>
    (Finset.single_le_sum (fun j _ => Height.zero_le_logHeight₁ (x' j)) (Finset.mem_univ i)).trans hbound
  have h_loc_18269 : (G (G^[3] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      (G^[30] (m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact_mod_cast h_loc_19712.trans (h_loc_11490 5 30 (m + d) (m + d) (by norm_num) le_rfl)
  have heq : ∀ q q', wt q = wt q' → combine_invariant_families q = combine_invariant_families q' := fun q q' h => specialises_preserves_eq h_loc_16309 h
  show logHeight₁ (combine_invariant_families none) ≤ _
  rcases ht with rfl | ⟨i, rfl⟩ | ⟨i, c, rfl⟩
  · rw [heq none (some (Sum.inl none)) (IsScalarTower.algebraMap_apply S.k C Ω θ)]
    exact (hB none).trans h_loc_18269
  swap
  · rw [heq none (some (Sum.inl (some (Sum.inl (i, c))))) (IsScalarTower.algebraMap_apply S.E C Ω (Γ.lam i c))]
    exact (hB _).trans h_loc_18269
  ·
    rw [heq none (some (Sum.inr i)) rfl]
    let split_variable_equiv : Fin N × Fin (S.r + 1) → Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) :=
      fun q => some (Sum.inl (some (Sum.inr q)))
    have h_le_2709 : Γ.a + Fintype.card (Fin N × Fin (S.r + 1)) + 1 ≤ G^[4] m := by
      have rea_104 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (h_loc_11490 1 2 m m (by norm_num) le_rfl))
      have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) h_le_6503 rea_104).2.1
      have hca := Γ.card
      have ha' : Γ.a + 1 ≤ G^[3] m :=
        ((hsum 1 m Γ.a 1 (show Γ.a ≤ G m by omega) (Nat.zero_lt_of_lt (hlt m))).1).trans
          (h_loc_11490 2 3 m m (by norm_num) le_rfl)
      have h4 : N * (S.r + 1) + (Γ.a + 1) ≤ G^[4] m := (hsum 3 m _ _ h2 ha').1
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      linarith
    obtain ⟨h_loc_7156, h_arg_4881, h_arg_13680, h_loc_7275⟩ := algebraically_independent_size_estimate hT.1 hG (E := S.E) Γ.u hu
      (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) h_le_2709
      (fun q => ((hy q.1).2.2.2.1 q.2).1.mono h_loc_19667) (fun D hD => h_arg_4287 D fun j l => hD (j, l)) i
    have h_loc_5725 : G (G (G^[4] m)) ≤ G^[6] m := by
      rw [← Function.iterate_succ_apply' G 4 m, ← Function.iterate_succ_apply' G 5 m]
    have h_le_3409 : AbcStatement_1.ht (combine_invariant_families (some (Sum.inr i))) ≤
        G (G (G (G^[4] m))) * (1 + ∑ q, AbcStatement_1.ht (combine_invariant_families (split_variable_equiv q))) := by
      refine hT.2.2.2.2.2.2.1 _ F _ (fun q => combine_invariant_families (split_variable_equiv q)) _ h_loc_7156 h_arg_4881 ?_ ?_
      · obtain ⟨k, hk⟩ := h_arg_13680
        refine ⟨k, ?_⟩
        have h := eva_108 (rename split_variable_equiv (h_loc_7156.coeff k)) _ h_loc_5725 ((h_arg_4881.2 k).rename _) (by
          rw [aeval_rename]
          change aeval (algebraMap C Ω ∘ fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) _ ≠ 0
          rw [aeval_algebraMap_apply]
          exact fun h => hk ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
        rwa [aeval_rename] at h
      · have h_mem_2487 := eval₂_map (algebraMap C Ω) (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) h_loc_7156 (Γ.u i) h_loc_7275
        have hs := hsub (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (some (Sum.inr i)) split_variable_equiv)
        rw [show wt ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (some (Sum.inr i)) split_variable_equiv) =
            fun o => o.elim (wt (some (Sum.inr i))) (wt ∘ split_variable_equiv) from funext fun o => by cases o <;> rfl,
          show combine_invariant_families ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (some (Sum.inr i)) split_variable_equiv) =
            fun o => o.elim (combine_invariant_families (some (Sum.inr i))) (combine_invariant_families ∘ split_variable_equiv) from funext fun o => by cases o <;> rfl] at hs
        exact polynomial_relation_of_specialization hs h_loc_7156 h_mem_2487
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have hdl : ∀ z : F, logHeight₁ z = (d : ℝ) * AbcStatement_1.ht z := fun z => by
      show _ = (d : ℝ) * (logHeight₁ z / d)
      field_simp
    have hY : (d : ℝ) * ∑ q, AbcStatement_1.ht (combine_invariant_families (split_variable_equiv q)) ≤ (G (G^[3] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
      have finite_prime_condition_of_max_valuation_diff : (d : ℝ) * ∑ q, AbcStatement_1.ht (combine_invariant_families (split_variable_equiv q)) = ∑ q, logHeight₁ (x' (some (Sum.inr q))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => (hdl _).symm
      have h_le_3060 : ∑ q, logHeight₁ (x' (some (Sum.inr q))) ≤ ∑ j, logHeight₁ (x' j) := by
        rw [Fintype.sum_option, Fintype.sum_sum_type]
        have h1 := Height.zero_le_logHeight₁ (x' none)
        have h2 : 0 ≤ ∑ c, logHeight₁ (x' (some (Sum.inl c))) :=
          Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
        linarith
      rw [finite_prime_condition_of_max_valuation_diff]
      exact h_le_3060.trans hbound
    have h7 : G (G (G (G^[4] m))) ≤ G^[7] (m + d) := by
      rw [← Function.iterate_succ_apply' G 4 m, ← Function.iterate_succ_apply' G 5 m,
        ← Function.iterate_succ_apply' G 6 m]
      exact h_loc_11490 7 7 m (m + d) le_rfl (by omega)
    have h_le_8503 : d + G (G^[3] m + d) ≤ G^[7] (m + d) :=
      ((hsum 5 (m + d) _ _ h_le_5719 h_loc_19712).1).trans (h_loc_11490 6 7 (m + d) (m + d) (by norm_num) le_rfl)
    have height_bound_prod : G (G (G (G^[4] m))) * (d + G (G^[3] m + d)) ≤ G^[30] (m + d) :=
      ((hsum 7 (m + d) _ _ h7 h_le_8503).2.1).trans (h_loc_11490 8 30 (m + d) (m + d) (by norm_num) le_rfl)
    have h_loc_23578 : ((G (G (G (G^[4] m))) : ℕ) : ℝ) * ((d : ℝ) + G (G^[3] m + d)) ≤ G^[30] (m + d) := by
      exact_mod_cast height_bound_prod
    set L := 1 + Real.log |(discr F : ℝ)|
    set continuous_polynomial_of_lie_reduction : ℝ := ((G (G (G (G^[4] m))) : ℕ) : ℝ)
    have h_le_7316 : 0 ≤ continuous_polynomial_of_lie_reduction := Nat.cast_nonneg _
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    calc logHeight₁ (combine_invariant_families (some (Sum.inr i))) = (d : ℝ) * AbcStatement_1.ht (combine_invariant_families (some (Sum.inr i))) := hdl _
      _ ≤ (d : ℝ) * (continuous_polynomial_of_lie_reduction * (1 + ∑ q, AbcStatement_1.ht (combine_invariant_families (split_variable_equiv q)))) := mul_le_mul_of_nonneg_left h_le_3409 has_matrix_derivative_at_ratio
      _ = continuous_polynomial_of_lie_reduction * ((d : ℝ) + (d : ℝ) * ∑ q, AbcStatement_1.ht (combine_invariant_families (split_variable_equiv q))) := by ring
      _ ≤ continuous_polynomial_of_lie_reduction * ((d : ℝ) * L + (G (G^[3] m + d) : ℝ) * L) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ hY) h_le_7316
        nlinarith
      _ = (continuous_polynomial_of_lie_reduction * ((d : ℝ) + G (G^[3] m + d))) * L := by ring
      _ ≤ (G^[30] (m + d) : ℝ) * L := mul_le_mul_of_nonneg_right h_loc_23578 (by linarith)

end Corollaries_1.LogCotangent_1
