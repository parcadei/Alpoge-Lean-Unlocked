import P.Closed_M25736

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Scheme

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 SmoothCurve_1 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace local_height_condition_holds_5

theorem galois_of_adjoin_eq_top (F : Type) [Field F] [NumberField F] [Algebra F base_field] : IsGalois F base_field := by
  have : IsScalarTower ℚ F base_field := IsScalarTower.of_algebraMap_eq fun x => by
    rw [eq_ratCast (algebraMap ℚ base_field), eq_ratCast (algebraMap ℚ F), map_ratCast]
  have : Algebra.IsAlgebraic F base_field := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F base_field := ⟨inferInstance, inferInstance⟩
  exact IsAlgClosure.isGalois F base_field

theorem span_galois_orbit_eq_top (F : Type) [Field F] [NumberField F] [Algebra F base_field] {n : ℕ} (c : Fin n → base_field)
    (hc : LinearIndependent F c) :
    Submodule.span base_field (Set.range fun γ : base_field ≃ₐ[F] base_field => fun j => γ (c j)) = ⊤ := by
  classical
  have := galois_of_adjoin_eq_top F
  by_contra hT
  obtain ⟨f, eq_zero_of_rat_mul_integral, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hT)
  set Rel : Set (Fin n → base_field) :=
    {b | b ≠ 0 ∧ ∀ γ : base_field ≃ₐ[F] base_field, ∑ j, b j * γ (c j) = 0} with lattice_period_condition_holds
  have hex : ∃ k, ∃ b ∈ Rel, (Finset.univ.filter fun j => b j ≠ 0).card = k := by
    refine ⟨_, fun j => f (fun i => if j = i then 1 else 0), ⟨?_, fun γ => ?_⟩, rfl⟩
    · intro h
      apply eq_zero_of_rat_mul_integral
      refine LinearMap.ext fun x => ?_
      rw [LinearMap.pi_apply_eq_sum_univ f x, LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun h i
      simp only [Pi.zero_apply] at this
      rw [this, smul_zero]
    · have h := hf (Submodule.subset_span ⟨γ, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ f] at h
      simpa [smul_eq_mul, mul_comm] using h
  let com_109 := Nat.find hex
  obtain ⟨b, hb, h_loc_1268⟩ := Nat.find_spec hex
  have stable_subspace_of_commuting_span : ∀ b' ∈ Rel, com_109 ≤ (Finset.univ.filter fun j => b' j ≠ 0).card :=
    fun b' hb' => Nat.find_min' hex ⟨b', hb', rfl⟩
  obtain ⟨i0, h_loc_1735⟩ := Function.ne_iff.1 hb.1
  have mul_vec_mem_kernel : b i0 ≠ 0 := h_loc_1735
  set evr_100 : Fin n → base_field := fun j => (b i0)⁻¹ * b j with hb1
  have h_loc_12053 : evr_100 i0 = 1 := inv_mul_cancel₀ mul_vec_mem_kernel
  have h_loc_18614 : ∀ j, b j = 0 → evr_100 j = 0 := fun j h => by simp [hb1, h]
  have h_loc_19711 : ∀ γ : base_field ≃ₐ[F] base_field, ∑ j, evr_100 j * γ (c j) = 0 := fun γ => by
    simp only [hb1, mul_assoc, ← Finset.mul_sum, hb.2 γ, mul_zero]
  have hfix : ∀ (δ : base_field ≃ₐ[F] base_field) j, δ (evr_100 j) = evr_100 j := by
    intro δ
    by_contra eva_108
    push Not at eva_108
    set blm_100 : Fin n → base_field := fun j => evr_100 j - δ (evr_100 j) with hb2
    have h_ne_zero_1033 : blm_100 ≠ 0 := by
      obtain ⟨j, hj⟩ := eva_108
      exact Function.ne_iff.2 ⟨j, sub_ne_zero.2 (Ne.symm hj)⟩
    have h_loc_1903 : ∀ γ : base_field ≃ₐ[F] base_field, ∑ j, blm_100 j * γ (c j) = 0 := by
      intro γ
      have h1 := h_loc_19711 γ
      have h2 := congrArg δ (h_loc_19711 (γ.trans δ.symm))
      simp only [map_sum, map_mul, map_zero, AlgEquiv.trans_apply,
        AlgEquiv.apply_symm_apply] at h2
      simp only [hb2, sub_mul, Finset.sum_sub_distrib, h1, h2, sub_zero]
    have hlt : (Finset.univ.filter fun j => blm_100 j ≠ 0).card < com_109 := by
      show _ < Nat.find hex
      rw [← h_loc_1268]
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset ?_).2 ⟨i0, ?_, ?_⟩
      · intro j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hj h
        apply hj
        simp [hb2, h_loc_18614 j h]
      · simp [mul_vec_mem_kernel]
      · simp [hb2, h_loc_12053]
    exact absurd (stable_subspace_of_commuting_span blm_100 ⟨h_ne_zero_1033, h_loc_1903⟩) (not_le.2 hlt)
  have hmem : ∀ j, ∃ a : F, algebraMap F base_field a = evr_100 j := fun j => by
    have : evr_100 j ∈ (⊥ : IntermediateField F base_field) :=
      (InfiniteGalois.mem_bot_iff_fixed _).2 (fun δ => hfix δ j)
    exact IntermediateField.mem_bot.1 this
  choose a ha using hmem
  have hsum : ∑ j, a j • c j = 0 := by
    have := h_loc_19711 AlgEquiv.refl
    simpa [Algebra.smul_def, ha] using this
  have h0 := ha i0
  rw [Fintype.linearIndependent_iff.1 hc a hsum i0, map_zero, h_loc_12053] at h0
  exact zero_ne_one h0

section

variable {F K₀ K : Type} [Field F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F base_field] [Algebra K₀ K] [Algebra base_field K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F base_field K]

theorem exists_finsupp_scalar_expansion [NumberField F] (hadj : adjoin base_field (Set.range (algebraMap K₀ K)) = ⊤) (f : K) :
    ∃ a : base_field →₀ K₀, f = a.sum fun c k => algebraMap base_field K c * algebraMap K₀ K k := by
  have := galois_of_adjoin_eq_top F
  have halg : ∀ x ∈ Set.range (algebraMap base_field K), IsAlgebraic K₀ x := by
    rintro _ ⟨c, rfl⟩
    have hc : IsAlgebraic F c := Algebra.IsAlgebraic.isAlgebraic c
    exact (hc.algHom (IsScalarTower.toAlgHom F base_field K)).tower_top K₀
  have htop : IntermediateField.adjoin K₀ (Set.range (algebraMap base_field K)) = ⊤ := by
    set L := IntermediateField.adjoin K₀ (Set.range (algebraMap base_field K)) with hL
    let L' : IntermediateField base_field K := L.toSubfield.toIntermediateField fun c =>
      IntermediateField.subset_adjoin K₀ _ ⟨c, rfl⟩
    have hle : adjoin base_field (Set.range (algebraMap K₀ K)) ≤ L' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      exact L.algebraMap_mem k
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ L' := hle (hadj ▸ IntermediateField.mem_top)
    exact hx
  have hf : f ∈ Algebra.adjoin K₀ (Set.range (algebraMap base_field K)) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg, htop]
    simp
  have nonvanishing_on_closed_ball_of_frequently : (Submonoid.closure (Set.range (algebraMap base_field K)) : Set K) =
      Set.range (algebraMap base_field K) := by
    refine le_antisymm ?_ Submonoid.subset_closure
    intro x hx
    have := (Submonoid.closure_le (S := (algebraMap base_field K).rangeS.toSubmonoid)).2
      (fun y hy => hy) hx
    exact this
  have hf' : f ∈ Submodule.span K₀ (Set.range (algebraMap base_field K)) := by
    have := (Subalgebra.mem_toSubmodule _).2 hf
    rwa [Algebra.adjoin_eq_span, nonvanishing_on_closed_ball_of_frequently] at this
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf'
  refine ⟨a, ?_⟩
  rw [← ha]
  simp only [Finsupp.sum, Algebra.smul_def, mul_comm]

theorem exists_independent_product_expansion [NumberField F] (hadj : adjoin base_field (Set.range (algebraMap K₀ K)) = ⊤)
    (f : K) :
    ∃ (m : ℕ) (b : Fin m → base_field) (k : Fin m → K₀), LinearIndependent F b ∧
      f = ∑ l, algebraMap base_field K (b l) * algebraMap K₀ K (k l) := by
  obtain ⟨a, rfl⟩ := exists_finsupp_scalar_expansion (F := F) hadj f
  set C := Submodule.span F (a.support : Set base_field)
  have : FiniteDimensional F C := FiniteDimensional.span_finset F a.support
  let map_polynomial_family_comp := Module.finBasis F C
  have hmem : ∀ c : a.support, (c : base_field) ∈ C := fun c => Submodule.subset_span c.2
  let r : a.support → Fin (Module.finrank F C) → F := fun c => map_polynomial_family_comp.repr ⟨c, hmem c⟩
  refine ⟨_, fun l => (map_polynomial_family_comp l : base_field), fun l => ∑ c : a.support, r c l • a c, ?_, ?_⟩
  · exact map_polynomial_family_comp.linearIndependent.map' C.subtype (Submodule.ker_subtype C)
  · have hc : ∀ c : a.support,
        (c : base_field) = ∑ l, algebraMap F base_field (r c l) * (map_polynomial_family_comp l : base_field) := by
      intro c
      have := congrArg Subtype.val (map_polynomial_family_comp.sum_repr ⟨c, hmem c⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def] at this
      exact this.symm
    rw [Finsupp.sum, ← Finset.sum_coe_sort a.support]
    simp only [hc]
    simp only [map_sum, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end

end local_height_condition_holds_5

namespace local_height_condition_holds_5

section

variable {F K₀ K : Type} [Field F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F base_field] [Algebra K₀ K] [Algebra base_field K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F base_field K]

theorem automorphism_scalar_compatibility (hadj : adjoin base_field (Set.range (algebraMap K₀ K)) = ⊤) (X : Frame base_field K)
    (d : Derivation F K₀ K₀) (hD : ∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a))
    (σ : K ≃+* K) (γ : base_field ≃+* base_field)
    (h_loc_22762 : ∀ c, σ (algebraMap base_field K c) = algebraMap base_field K (γ c))
    (h_le_6533 : ∀ a, σ (algebraMap K₀ K a) = algebraMap K₀ K a) (x : K) :
    X.D (σ x) = σ (X.D x) := by
  let S : Subfield K :=
    { carrier := {x | X.D (σ x) = σ (X.D x)}
      mul_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [map_mul, Derivation.leibniz, Derivation.leibniz, hx, hy]
        simp only [smul_eq_mul, map_add, map_mul]
      one_mem' := by simp
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        simp only [map_add, hx, hy]
      zero_mem' := by simp
      neg_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        simp only [map_neg, hx]
      inv_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [map_inv₀, Derivation.leibniz_inv, Derivation.leibniz_inv, hx]
        simp only [smul_eq_mul, map_mul, map_neg, map_pow, map_inv₀] }
  let E : IntermediateField base_field K := S.toIntermediateField fun c => by
    show X.D (σ _) = σ (X.D _)
    rw [h_loc_22762, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
  have hle : adjoin base_field (Set.range (algebraMap K₀ K)) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    show X.D (σ _) = σ (X.D _)
    rw [h_le_6533, hD, h_le_6533]
  have hx : x ∈ E := hle (hadj ▸ IntermediateField.mem_top)
  exact hx

theorem place_ext_of_ring_eq {P Q : Place_1 base_field K} (h : P.R = Q.R) : P = Q := by
  cases P; cases Q; cases h; rfl

theorem invariant (hL : Bou_101) [IsCurveFunctionField base_field K]
    (hadj : adjoin base_field (Set.range (algebraMap K₀ K)) = ⊤) (X : Frame base_field K)
    (d : Derivation F K₀ K₀) (hD : ∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a))
    (σ : K ≃+* K) (γ : base_field ≃+* base_field)
    (h_loc_22762 : ∀ c, σ (algebraMap base_field K c) = algebraMap base_field K (γ c))
    (h_le_6533 : ∀ a, σ (algebraMap K₀ K a) = algebraMap K₀ K a) (w : ℕ) (f : K)
    (hf : f ∈ X.R w 0) : σ f ∈ X.R w 0 := by
  have hcomm := automorphism_scalar_compatibility hadj X d hD σ γ h_loc_22762 h_le_6533
  let φ : SemilinearFieldEquiv base_field K K := ⟨σ, γ, h_loc_22762⟩
  let ψ : SemilinearFieldEquiv base_field K K := ⟨σ.symm, γ.symm, fun c => by
    apply σ.injective
    rw [RingEquiv.apply_symm_apply, h_loc_22762, RingEquiv.apply_symm_apply]⟩
  have hlo_120 : ∀ Q : Place_1 base_field K, (Q.eventually_siegel_family_estimate ψ).eventually_siegel_family_estimate φ = Q := fun Q => by
    apply place_ext_of_ring_eq
    ext x
    simp [Place_1.eventually_siegel_family_estimate, ValuationSubring.mem_comap, φ, ψ]
  have hK : ∀ P : Place_1 base_field K, X.K (P.eventually_siegel_family_estimate φ) = X.K P := by
    intro P
    obtain ⟨z, hz⟩ := hL.algebraic_extension_condition_3 base_field K P
    have h1 := (hL.intermediate_algebra_condition base_field K K φ P z).1
    have h2 := (hL.intermediate_algebra_condition base_field K K φ P (X.D z)).1
    rw [hL.field_extension_condition_11 base_field K X P z hz, hL.field_extension_condition_11 base_field K X (P.eventually_siegel_family_estimate φ) (σ z) (h1.trans hz)]
    rw [hcomm]
    exact congrArg Neg.neg h2
  have e : X.R w 0 = galois_double_theta_translate base_field ((w : ℤ) • X.K + 0) := rfl
  rw [e, hL.algebraic_extension_condition_1 base_field K] at hf ⊢
  intro Q
  obtain ⟨P, rfl⟩ : ∃ P : Place_1 base_field K, P.eventually_siegel_family_estimate φ = Q := ⟨_, hlo_120 Q⟩
  have hP := hf P
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, add_zero,
    smul_eq_mul, hK] at hP ⊢
  unfold Place_1.finrank_le_sum_local_contributions at hP ⊢
  have h1 := (hL.intermediate_algebra_condition base_field K K φ P f).1
  rcases hP with h | h
  · left
    show σ f = 0
    rw [h, map_zero]
  · right
    exact h.trans_eq h1.symm

end

end local_height_condition_holds_5

theorem local_height_condition_holds_5 : closed_local_height_condition := by
  intro hL hG h_loc_8440 F K₀ _ _ _ _ h_mem_1663 K _ _ _ _ _ _ _ _ X d hadj hx hD w
  obtain ⟨⟨ρ, h_loc_10500, h_lt_505⟩, -, hind⟩ := hG F K₀ h_mem_1663 K X d hadj hx hD
  have hreg : ∀ (w : ℕ) φ, EquivariantDomainMap d w φ ↔ algebraMap K₀ K φ ∈ X.R w 0 :=
    h_loc_8440 F K₀ h_mem_1663 K X d hadj hx hD
  have hlo_136 : ∀ w : ℕ,
      X.R w 0 = Submodule.span base_field (algebraMap K₀ K '' {φ | EquivariantDomainMap d w φ}) := by
    intro w
    apply le_antisymm
    · intro f hf
      obtain ⟨m, b, k, hb, rfl⟩ := local_height_condition_holds_5.exists_independent_product_expansion (F := F) hadj f
      have hk : ∀ l, algebraMap K₀ K (k l) ∈ X.R w 0 := by
        intro l
        let ProjectiveBoxChart : (Fin m → base_field) →ₗ[base_field] K :=
          ∑ l, (LinearMap.proj l).smulRight (algebraMap K₀ K (k l))
        have h_loc_21788 : ∀ v, ProjectiveBoxChart v = ∑ l, algebraMap base_field K (v l) * algebraMap K₀ K (k l) := by
          intro v
          simp [ProjectiveBoxChart, Algebra.smul_def]
        have hle :
            Submodule.span base_field (Set.range fun γ : base_field ≃ₐ[F] base_field => fun j => γ (b j)) ≤
            (X.R w 0).comap ProjectiveBoxChart := by
          rw [Submodule.span_le]
          rintro _ ⟨γ, rfl⟩
          show ProjectiveBoxChart _ ∈ X.R w 0
          rw [h_loc_21788]
          have := local_height_condition_holds_5.invariant hL hadj X d hD (ρ γ) γ.toRingEquiv (fun c => h_loc_10500 γ c)
            (h_lt_505 γ) w _ hf
          simpa [map_sum, map_mul, h_loc_10500, h_lt_505] using this
        rw [local_height_condition_holds_5.span_galois_orbit_eq_top F b hb] at hle
        have := hle (Submodule.mem_top (x := Pi.single l 1))
        simpa [h_loc_21788, Pi.single_apply] using this
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k l, (hreg w (k l)).2 (hk l), rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨φ, hφ, rfl⟩
      exact (hreg w φ).1 hφ
  have hgen : finrank base_field (X.R 1 0) = prime_matrix_condition_of_siegel_geometry base_field K := by
    have h_loc_4634 := hL.chart_compatibility base_field K X X.K
    have h_loc_18421 := hL.algebraic_extension_condition_2 base_field K X
    have h0 : finrank base_field (galois_double_theta_translate base_field (X.K - X.K)) = 1 := by
      rw [sub_self]
      have hle := hL.field_algebra_condition_13 base_field K 0 (by simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels])
      have : FiniteDimensional base_field (galois_double_theta_translate base_field (0 : CartierDivisor base_field K)) := hL.field_algebra_condition_18 base_field K 0
      have hpos : 0 < finrank base_field (galois_double_theta_translate base_field (0 : CartierDivisor base_field K)) := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        refine ⟨⟨1, (hL.algebraic_extension_condition_1 base_field K 0 1).2 fun P => Or.inr ?_⟩, ?_⟩
        · have := hL.field_algebra_condition base_field K P 1 one_ne_zero
          rw [map_one] at this
          simp [this]
        · intro h
          exact one_ne_zero (congrArg Subtype.val h)
      simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels] at hle
      omega
    have hX : X.R 1 0 = galois_double_theta_translate base_field X.K := by simp [Frame.R]
    rw [hX]
    rw [h0] at h_loc_4634
    omega
  refine ⟨hlo_136 w, hgen, fun hw hg => ?_⟩
  set g := prime_matrix_condition_of_siegel_geometry base_field K with h_arg_11927
  let ιF : K₀ →ₗ[F] K := (IsScalarTower.toAlgHom F K₀ K).toLinearMap
  let S : Submodule F K₀ := ((X.R w 0).restrictScalars F).comap ιF
  have hS : ∀ φ, φ ∈ S ↔ EquivariantDomainMap d w φ := fun φ => (hreg w φ).symm
  have : FiniteDimensional base_field (X.R w 0) := hL.field_algebra_condition_18 base_field K _
  have h_loc_11218 : finrank base_field (X.R w 0) = dim g w := by
    have e : X.R w 0 = galois_double_theta_translate base_field ((w : ℤ) • X.K + 0) := rfl
    have exists_weighted_homogeneous_monic_relation : ((w : ℤ) • X.K + 0).finrank_adjoin_le_card_of_galois_labels = w * (2 * g - 2) := by
      rw [add_zero, ← hL.algebraic_extension_condition_2 base_field K X]
      simp only [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
      rw [Finsupp.sum_smul_index (fun _ => rfl), Finsupp.mul_sum]
    have hw' : (2 : ℤ) ≤ w := by exact_mod_cast hw
    have hg' : (2 : ℤ) ≤ g := by exact_mod_cast hg
    have := hL.field_algebra_condition_16 base_field K ((w : ℤ) • X.K + 0) (by
      rw [exists_weighted_homogeneous_monic_relation]
      nlinarith [mul_le_mul_of_nonneg_right hw' (show (0 : ℤ) ≤ 2 * g - 2 by linarith)])
    rw [exists_weighted_homogeneous_monic_relation] at this
    rw [e]
    show finrank base_field (galois_double_theta_translate base_field _) = (2 * w - 1) * (g - 1)
    zify [show 1 ≤ 2 * w by omega, show 1 ≤ g by omega]
    rw [this]
    ring
  have hbound : ∀ (N : ℕ) (e : Fin N → K₀), LinearIndependent F e → (∀ i, e i ∈ S) →
      N ≤ finrank base_field (X.R w 0) := by
    intro N e he hS'
    have hi := hind N e he
    let v : Fin N → X.R w 0 := fun i => ⟨algebraMap K₀ K (e i), hS' i⟩
    have hcomp : algebraMap K₀ K ∘ e = (X.R w 0).subtype ∘ v := rfl
    rw [hcomp] at hi
    have wed_100 : LinearIndependent base_field v := LinearIndependent.of_comp _ hi
    simpa using wed_100.fintype_card_le_finrank
  have hfin : FiniteDimensional F S := by
    let coordinate_weight_family := Basis.ofVectorSpace F S
    have : Finite (Basis.ofVectorSpaceIndex F S) := by
      by_contra hinf
      rw [not_finite_iff_infinite] at hinf
      let em := Infinite.natEmbedding (Basis.ofVectorSpaceIndex F S)
      let e : Fin (finrank base_field (X.R w 0) + 1) → K₀ := fun j => (coordinate_weight_family (em j) : K₀)
      have he : LinearIndependent F e :=
        (coordinate_weight_family.linearIndependent.comp _ (em.injective.comp Fin.val_injective)).map' S.subtype
          (Submodule.ker_subtype S)
      have := hbound _ e he (fun j => (coordinate_weight_family (em j)).2)
      omega
    exact Module.Finite.of_basis coordinate_weight_family
  let map_polynomial_family_comp := Module.finBasis F S
  let e0 : Fin (finrank F S) → K₀ := fun i => (map_polynomial_family_comp i : K₀)
  have he0 : LinearIndependent F e0 := map_polynomial_family_comp.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
  have h_loc_20099 : Submodule.span F (Set.range e0) = S := by
    have : Set.range e0 = S.subtype '' Set.range map_polynomial_family_comp := by rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, map_polynomial_family_comp.span_eq, Submodule.map_top, Submodule.range_subtype]
  have h_le_3549 : finrank F S ≤ finrank base_field (X.R w 0) := hbound _ e0 he0 (fun i => (map_polynomial_family_comp i).2)
  have h_loc_10168 : finrank base_field (X.R w 0) ≤ finrank F S := by
    have : FiniteDimensional base_field (Submodule.span base_field (Set.range (algebraMap K₀ K ∘ e0))) :=
      FiniteDimensional.span_of_finite base_field (Set.finite_range _)
    have hsub : X.R w 0 ≤ Submodule.span base_field (Set.range (algebraMap K₀ K ∘ e0)) := by
      rw [hlo_136 w, Submodule.span_le]
      rintro _ ⟨φ, hφ, rfl⟩
      have h_loc_13001 : φ ∈ Submodule.span F (Set.range e0) := by rw [h_loc_20099]; exact (hS φ).2 hφ
      have hm : ιF φ ∈ (Submodule.span F (Set.range e0)).map ιF :=
        Submodule.mem_map_of_mem h_loc_13001
      rw [Submodule.map_span, ← Set.range_comp] at hm
      exact Submodule.span_le_restrictScalars F base_field _ hm
    calc finrank base_field (X.R w 0)
        ≤ finrank base_field (Submodule.span base_field (Set.range (algebraMap K₀ K ∘ e0))) :=
          Submodule.finrank_mono hsub
      _ ≤ Fintype.card (Fin (finrank F S)) := finrank_range_le_card _
      _ = finrank F S := Fintype.card_fin _
  have hN : finrank F S = dim g w := by rw [← h_loc_11218]; omega
  have hsurj : Function.Surjective (Fin.cast hN.symm) := fun i => ⟨Fin.cast hN i, by simp⟩
  refine ⟨e0 ∘ Fin.cast hN.symm, he0.comp _ (Fin.cast_injective _), fun φ => ?_⟩
  rw [hsurj.range_comp, h_loc_20099, hS]

end w_arith.ValuedFieldExtensions_5.Scheme
