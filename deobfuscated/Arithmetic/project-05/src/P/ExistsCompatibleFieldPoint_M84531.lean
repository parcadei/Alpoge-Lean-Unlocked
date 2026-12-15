module
public import P.GrowthDualityHypotheses_M48503
public import P.OneMatrixAction_M60378
public import P.ExistsCountableCompatibleExtension_M38419

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.normalized_valuation_condition_2
open MvPolynomial HomogeneousCoefficientSystem

variable (S : SmoothHomogeneousPresentation) {Ω C : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω] [IsScalarTower S.E C Ω]
  [IsScalarTower S.k C Ω] {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem exists_compatible_field_point {K M : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] {A : Type} [CommRing A] [Algebra S.E A]
    (i : A →ₐ[S.E] K) (hi : Function.Injective i) (φ : A →ₐ[S.E] M) {x : Fin (S.r + 1) → A} {o : Fin (S.r + 1)}
    (ho : S.ω.projective_chart_condition_1 o fun l => i (x l)) : ∃ p : S.G.FieldValuedPoint M, p.BaseChangeCompatibility fun l => φ (x l) := by
  refine FieldValuedPoint.exists_point_of_homogeneous_zero S.homogeneous (fun j => ?_) ⟨o, ho.1, ?_⟩
  · have h1 : aeval (fun l => i (x l)) (map (algebraMap S.k S.E) (S.ρ j)) = 0 := by
      rw [aeval_map_algebraMap]
      exact ho.2.2 j
    rw [intermediate_field_condition_108.aeval_alg_hom_apply] at h1
    have h2 : aeval x (map (algebraMap S.k S.E) (S.ρ j)) = 0 := hi (h1.trans (map_zero i).symm)
    have h3 := intermediate_field_condition_108.aeval_alg_hom_apply φ x (map (algebraMap S.k S.E) (S.ρ j))
    rwa [h2, map_zero, aeval_map_algebraMap] at h3
  · have hxo : x o = 1 := hi (by rw [map_one]; exact ho.2.1)
    show φ (x o) ≠ 0
    rw [hxo, map_one]
    exact one_ne_zero

private theorem extend_hom_from_evaluation_range {E Ω M : Type} [Field E] [Field Ω] [Algebra E Ω] [Field M] [Algebra E M]
    [IsAlgClosed M] {n : ℕ} (definable_exists_of_reindexing k : Fin n → Ω) (x : Fin n → M)
    (φ₀ : (aeval definable_exists_of_reindexing : MvPolynomial (Fin n) E →ₐ[E] Ω).range →ₐ[E] M)
    (hφ₀ : ∀ l, φ₀ ⟨definable_exists_of_reindexing l, MvPolynomial.X l, aeval_X definable_exists_of_reindexing l⟩ = x l)
    (R : Fin n → Polynomial (MvPolynomial (Fin n) ℤ)) (hR : ∀ l, (R l).eval₂ (aeval definable_exists_of_reindexing).toRingHom (k l) = 0)
    (hlead : ∀ l, aeval x (R l).leadingCoeff ≠ 0) :
    ∃ χ : (Algebra.adjoin E (Set.range definable_exists_of_reindexing ∪ Set.range k) →ₐ[E] M),
      ∀ l, χ ⟨definable_exists_of_reindexing l, Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)⟩ = x l := by
  classical
  let A := (aeval definable_exists_of_reindexing : MvPolynomial (Fin n) E →ₐ[E] Ω).range
  have h_loc_21359 : Function.Injective (algebraMap A Ω) := Subtype.val_injective
  let ι : MvPolynomial (Fin n) ℤ →+* A :=
    (aeval definable_exists_of_reindexing : MvPolynomial (Fin n) E →ₐ[E] Ω).rangeRestrict.toRingHom.comp (MvPolynomial.map (algebraMap ℤ E))
  have h_loc_14221 : ∀ l, ι (MvPolynomial.X l) = ⟨definable_exists_of_reindexing l, MvPolynomial.X l, aeval_X definable_exists_of_reindexing l⟩ := fun l =>
    Subtype.ext (by simp [ι])
  have h_loc_15815 : (algebraMap A Ω).comp ι = (aeval definable_exists_of_reindexing : MvPolynomial (Fin n) ℤ →ₐ[ℤ] Ω).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun l => ?_
    · exact RingHom.congr_fun (RingHom.ext_int (((algebraMap A Ω).comp ι).comp MvPolynomial.C)
        ((aeval definable_exists_of_reindexing : MvPolynomial (Fin n) ℤ →ₐ[ℤ] Ω).toRingHom.comp MvPolynomial.C)) c
    · show ((ι (MvPolynomial.X l) : A) : Ω) = aeval definable_exists_of_reindexing (MvPolynomial.X l)
      rw [h_loc_14221, aeval_X]
  have h_loc_24636 : φ₀.toRingHom.comp ι = (aeval x : MvPolynomial (Fin n) ℤ →ₐ[ℤ] M).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun l => ?_
    · exact RingHom.congr_fun (RingHom.ext_int ((φ₀.toRingHom.comp ι).comp MvPolynomial.C)
        ((aeval x : MvPolynomial (Fin n) ℤ →ₐ[ℤ] M).toRingHom.comp MvPolynomial.C)) c
    · show φ₀ (ι (MvPolynomial.X l)) = aeval x (MvPolynomial.X l)
      rw [h_loc_14221, hφ₀, aeval_X]
  have h_ne_zero_199 : ∀ l, φ₀ (ι (R l).leadingCoeff) ≠ 0 := fun l => by
    have := RingHom.congr_fun h_loc_24636 (R l).leadingCoeff
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [this]
    exact hlead l
  set f : A := ∏ l, ι (R l).leadingCoeff with h_arg_5757
  have h_ne_zero_347 : φ₀ f ≠ 0 := by
    rw [h_arg_5757, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => h_ne_zero_199 l
  have hf : f ≠ 0 := fun h => h_ne_zero_347 (by rw [h, map_zero])
  have hint : ∀ l, IsIntegral A (f • k l) := by
    intro l
    have eva_108 : ι (R l).leadingCoeff ≠ 0 := fun h => h_ne_zero_199 l (by rw [h, map_zero])
    have hp : Polynomial.aeval (k l) ((R l).map ι) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, h_loc_15815]
      exact hR l
    have h1 := isIntegral_leadingCoeff_smul _ _ hp
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ι eva_108] at h1
    rw [h_arg_5757, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), mul_comm, mul_smul]
    exact h1.smul _
  let T := Algebra.adjoin E (Set.range definable_exists_of_reindexing ∪ Set.range k)
  have h_le_675 : A ≤ T := by
    show (aeval definable_exists_of_reindexing : MvPolynomial (Fin n) E →ₐ[E] Ω).range ≤ T
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact Algebra.adjoin_mono Set.subset_union_left
  letI : Algebra A T := (Subalgebra.inclusion h_le_675).toRingHom.toAlgebra
  haveI : IsScalarTower E A T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let χ : T →ₐ[A] Ω := { T.val.toRingHom with commutes' := fun _ => rfl }
  have hχ : ∀ y : T, ∃ m : ℕ, IsIntegral A (f ^ m • χ y) := by
    rintro ⟨y, hy⟩
    show ∃ m : ℕ, IsIntegral A (f ^ m • y)
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · exact ⟨0, by
          rw [pow_zero, one_smul]
          exact isIntegral_algebraMap (x := (⟨definable_exists_of_reindexing l, MvPolynomial.X l, aeval_X definable_exists_of_reindexing l⟩ : A))⟩
      · exact ⟨1, by rw [pow_one]; exact hint l⟩
    | algebraMap e =>
      exact ⟨0, by rw [pow_zero, one_smul]; exact isIntegral_algebraMap (x := algebraMap E A e)⟩
    | add a b _ _ ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨j, hj⟩ := hb
      refine ⟨m + j, ?_⟩
      have e : f ^ (m + j) • (a + b) = f ^ j • (f ^ m • a) + f ^ m • (f ^ j • b) := by
        rw [smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm j m]
      rw [e]
      exact (hm.smul _).add (hj.smul _)
    | mul a b _ _ ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨j, hj⟩ := hb
      refine ⟨m + j, ?_⟩
      rw [pow_add, ← smul_mul_smul_comm]
      exact hm.mul hj
  obtain ⟨ψ, hψ, -⟩ := integral_specialization.exists_countable_compatible_extension (F := Ω) h_loc_21359 χ f hf hχ φ₀.toRingHom h_ne_zero_347
  have h_loc_23242 : ∀ a : A, ψ (algebraMap A T a) = φ₀ a := fun a => RingHom.congr_fun hψ a
  have hcomm : ∀ e : E, ψ (algebraMap E T e) = algebraMap E M e := fun e => by
    have := h_loc_23242 (algebraMap E A e)
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes] at this
    exact this
  exact ⟨{ ψ with commutes' := hcomm }, fun l => (h_loc_23242 ⟨definable_exists_of_reindexing l, MvPolynomial.X l, aeval_X definable_exists_of_reindexing l⟩).trans (hφ₀ l)⟩

theorem integral_generation_of_empty_index_set (δ : S.G.FieldValuedPoint L) (tripotent_period_estimate : S.G.FieldValuedPoint Ω) (h_loc_18639 : Fin (S.r + 1))
    (definable_exists_of_reindexing : Fin (S.r + 1) → Ω) (hx : tripotent_period_estimate.BaseChangeCompatibility definable_exists_of_reindexing) (hxo : definable_exists_of_reindexing h_loc_18639 = 1) (hΛ : S.ω.Λ h_loc_18639 = ∅)
    (hgen : ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.FieldValuedPoint M),
      tripotent_period_estimate.Specialises_1 S.E X)
    (κ : S.G.FieldValuedPoint C) (dot_product_ad_eq : Fin (S.r + 1) → C) (hκ : κ.BaseChangeCompatibility dot_product_ad_eq) (h_loc_19498 : dot_product_ad_eq h_loc_18639 = 1)
    (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ))
    (hR : ∀ l, (R l).eval₂ (aeval definable_exists_of_reindexing).toRingHom (algebraMap C Ω (dot_product_ad_eq l)) = 0)
    (hδ : δ.Specialises_1 S.E (tripotent_period_estimate - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ))
    (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] [IsAlgClosed M]
    (X : S.G.FieldValuedPoint M) (x : Fin (S.r + 1) → M) (hX : X.BaseChangeCompatibility x) (h_arg_2222 : x h_loc_18639 = 1)
    (hlead : ∀ l, aeval x (R l).leadingCoeff ≠ 0) :
    ∃ (η : S.G.FieldValuedPoint M) (y : Fin (S.r + 1) → M), κ.Specialises_1 S.E η ∧ δ.Specialises_1 S.E (X - η) ∧ η.BaseChangeCompatibility y ∧
      y h_loc_18639 = 1 := by
  obtain ⟨φ₀, hφ₀⟩ := intermediate_field_condition_108.exists_range_hom (E := S.E) definable_exists_of_reindexing x
    ((FieldValuedPoint.specialises_iff_vanishing hx hX hxo h_arg_2222).1 (hgen M X))
  obtain ⟨χ, h_loc_24488⟩ := extend_hom_from_evaluation_range definable_exists_of_reindexing (fun l => algebraMap C Ω (dot_product_ad_eq l)) x φ₀ hφ₀ R hR hlead
  let T := Algebra.adjoin S.E (Set.range definable_exists_of_reindexing ∪ Set.range fun l => algebraMap C Ω (dot_product_ad_eq l))
  let complex_cross_ratio : Fin (S.r + 1) → T := fun l => ⟨definable_exists_of_reindexing l, Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)⟩
  let trace_ad_mul_ad_eq_dot_product : Fin (S.r + 1) → T := fun l => ⟨algebraMap C Ω (dot_product_ad_eq l), Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)⟩
  have h_loc_16285 : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ).BaseChangeCompatibility fun l => T.val (trace_ad_mul_ad_eq_dot_product l) :=
    S.G.base_change_compatibility_map S.homogeneous _ hκ
  have h_loc_8766 : S.ω.projective_chart_condition_1 h_loc_18639 fun l => T.val (trace_ad_mul_ad_eq_dot_product l) :=
    ⟨hΛ, by simp [trace_ad_mul_ad_eq_dot_product, h_loc_19498], fun i => h_loc_16285.polynomial_window_estimate S.homogeneous i⟩
  obtain ⟨η, hη⟩ := exists_compatible_field_point S T.val Subtype.val_injective χ h_loc_8766
  have hyo : χ (trace_ad_mul_ad_eq_dot_product h_loc_18639) = 1 := by
    have : trace_ad_mul_ad_eq_dot_product h_loc_18639 = 1 := Subtype.ext (by simp [trace_ad_mul_ad_eq_dot_product, h_loc_19498])
    rw [this, map_one]
  have hκη : κ.Specialises_1 S.E η := by
    refine (FieldValuedPoint.specialises_iff_vanishing hκ hη h_loc_19498 hyo).2 fun q hq => ?_
    have h1 := intermediate_field_condition_108.aeval_alg_hom_apply (IsScalarTower.toAlgHom S.E C Ω) dot_product_ad_eq q
    rw [hq, map_zero] at h1
    have h2 := intermediate_field_condition_108.aeval_alg_hom_apply T.val trace_ad_mul_ad_eq_dot_product q
    have h3 : aeval trace_ad_mul_ad_eq_dot_product q = 0 := Subtype.val_injective (h2.symm.trans h1)
    rw [intermediate_field_condition_108.aeval_alg_hom_apply, h3, map_zero]
  obtain ⟨J, blo_104, -⟩ := S.exists_joint_measure_of_steps T.val Subtype.val_injective χ
  have h1 : (tripotent_period_estimate, X) ∈ J := (blo_104 _ _).2 ⟨complex_cross_ratio, hx, by convert hX using 1; exact funext h_loc_24488⟩
  have h2 : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ, η) ∈ J := (blo_104 _ _).2 ⟨trace_ad_mul_ad_eq_dot_product, h_loc_16285, hη⟩
  have h3 := J.sub_mem h1 h2
  rw [Prod.mk_sub_mk] at h3
  obtain ⟨z, coordinate_height_bound_one, hz2⟩ := (blo_104 _ _).1 h3
  exact ⟨η, _, hκη, hδ.trans (FieldValuedPoint.point_specialization_of_base_change T.val Subtype.val_injective χ z coordinate_height_bound_one hz2), hη, hyo⟩

end Corollaries_1.LogCotangent_1.normalized_valuation_condition_2
