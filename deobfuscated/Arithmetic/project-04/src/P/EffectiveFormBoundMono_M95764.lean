import P.ResidueBasisLifts_M39371
import P.Place_M37035
import P.ExistsCoordinateDerivationBasis_M41917
import P.ValEqHomOfMem_M81964
import P.FiniteDimensionalAdjoinAndRankBound_M50700
import P.MapAevalInt_M82627

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open MvPolynomial Module w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition
private theorem exists_restricted_place {K F M : Type} [Field K] [Field F] [Field M] [Algebra F M] (z : AbsoluteValueExtensionPoint K M)
    (E : IntermediateField F M) : ∃ z' : AbsoluteValueExtensionPoint K E, (∀ y, y ∈ z'.A ↔ y ∈ z.A ∧ z.val y ∈ E) ∧
      ∀ y ∈ z'.A, ((z'.val y : E) : M) = z.val y := by
  classical
  let B : Subring z.A := (E.toSubalgebra.toSubring).comap z.φ
  let e := B.equivMapOfInjective z.A.subtype Subtype.val_injective
  let h_mem_1110 : B →+* E := (z.φ.comp B.subtype).codRestrict E (fun b => Subring.mem_comap.mp b.2)
  have com_102 : ∀ {y : K} (hy : y ∈ z.A), z.val y = z.φ ⟨y, hy⟩ := fun hy => by simp [AbsoluteValueExtensionPoint.val, hy]
  refine ⟨⟨B.map z.A.subtype, h_mem_1110.comp e.symm.toRingHom⟩, ?_, ?_⟩
  · intro y
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨b.2, ?_⟩
      show z.val (b : K) ∈ E
      rw [com_102 b.2]
      simpa [B] using hb
    · rintro ⟨hy, h_loc_18099⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      rw [com_102 hy] at h_loc_18099
      exact h_loc_18099
  · intro y hy
    have hyA : y ∈ z.A := by
      obtain ⟨b, -, rfl⟩ := hy
      exact b.2
    have hb : ((e.symm ⟨y, hy⟩ : B) : z.A) = ⟨y, hyA⟩ := by
      apply Subtype.ext
      have := Subring.coe_equivMapOfInjective_apply B z.A.subtype Subtype.val_injective (e.symm ⟨y, hy⟩)
      rw [RingEquiv.apply_symm_apply] at this
      exact this.symm
    have h1 : (⟨B.map z.A.subtype, h_mem_1110.comp e.symm.toRingHom⟩ : AbsoluteValueExtensionPoint K E).val y = h_mem_1110 (e.symm ⟨y, hy⟩) := by
      simp [AbsoluteValueExtensionPoint.val, hy]
    rw [h1, com_102 hyA]
    show z.φ ((e.symm ⟨y, hy⟩ : B) : z.A) = z.φ ⟨y, hyA⟩
    rw [hb]

private theorem effective_form_bound_mono {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 a P) (hab : a ≤ b) :
    Bounded_1 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem exceptional_mono_1 {σ R : Type} [CommRing R] {a b : ℕ} {t : σ → R} (h : Exceptional_1 a t)
    (hab : a ≤ b) : Exceptional_1 b t := by
  obtain ⟨H, h0, hb, hz⟩ := h
  exact ⟨H, h0, effective_form_bound_mono hb hab, hz⟩

private theorem alg_111 {ι R : Type} [CommRing R] {a b : ℕ} {y : ι → R} {x : R} (h : Alg_102 a y x)
    (hab : a ≤ b) : Alg_102 b y x :=
  exceptional_mono_1 h hab

private theorem aeval_int_comp_ring_hom {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : σ → R)
    (P : MvPolynomial σ ℤ) : aeval (f ∘ x) P = f (aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aeval_int_mem_subring {σ R : Type} [CommRing R] (A : Subring R) (x : σ → R) (hx : ∀ i, x i ∈ A)
    (P : MvPolynomial σ ℤ) : aeval x P ∈ A := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [intCast_mem A a]
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact A.mul_mem hp (hx i)

private theorem exceptional_of_injective_extension {σ F M : Type} [Field F] [Field M] {a : ℕ} {t : σ → F}
    (f : F →+* M) (h : Exceptional_1 a (f ∘ t)) : Exceptional_1 a t := by
  obtain ⟨H, h0, hb, hz⟩ := h
  refine ⟨H, h0, hb, f.injective ?_⟩
  rw [← aeval_int_comp_ring_hom, hz, map_zero]

private theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (Function.id_le_iterate_of_id_le (fun x => prime_power_window_bounds_1 hG x) k b : b ≤ G^[k] b)

private theorem weighted_absolute_value_extension_val_zero {K M : Type} [Field K] [Field M] (z : AbsoluteValueExtensionPoint K M) : z.val 0 = 0 := by
  simp only [AbsoluteValueExtensionPoint.val, z.A.zero_mem, dite_true]
  exact map_zero z.φ


theorem number_field_polynomial_descent_1 : polynomial_interpolation_condition_10 := by
  intro hD hE h_loc_11310 G G' hL hS hC hV s e n F _ _ t hns lie_weight_generator hex
  have hG := hL.1
  have local_valuation_transfer_of_variable_family : ∀ b, b ≤ G b := prime_power_window_bounds_1 hG
  have h_loc_11490 : ∀ b, b ≤ G' b := fun b =>
    (maj_100 hG (Nat.zero_le 99) b).trans (hL.2 b)
  have h_loc_809 : G (G e) ≤ G' e := (maj_100 hG (by norm_num : 2 ≤ 99) e).trans (hL.2 e)
  have h2s : G (G s) ≤ G' s := (maj_100 hG (by norm_num : 2 ≤ 99) s).trans (hL.2 s)
  have h_le_2672 : G s ≤ G e := hG.1 lie_weight_generator
  set e' := max e (G s) with lie_bracket_eq_zero_of_ne
  have h_le_6035 : e' ≤ G e := max_le (local_valuation_transfer_of_variable_family e) h_le_2672
  have h_le_4694 : G e' ≤ G' e := (hG.1 h_le_6035).trans h_loc_809
  have hee' : e ≤ e' := le_max_left _ _
  have h_le_6548 : G s ≤ e' := le_max_right _ _
  have hs1 : 1 ≤ s := by omega
  have continuous_matrix_eq : G 1 ≤ e' := (hG.1 hs1).trans h_le_6548
  have h_le_8141 : s ≤ e' := lie_weight_generator.trans hee'
  obtain ⟨K, _, _, τ, hτ, hfg, r, w, hr, hw, h_loc_3489, hgen, hlift⟩ := IntermediateFieldMvPolynomial_1.exists_bounded_field_generators G hC s n hns.le
  obtain ⟨Isr_100, h_loc_6143⟩ := is_defined_over_subfield_1.exists_coordinate_derivation_basis_1 hD hE τ hτ
  let X : Mie_100 n := ⟨K, τ, Isr_100, hτ, h_loc_6143, hfg⟩
  let Ω := AlgebraicClosure F
  let t' : Fin n → Ω := algebraMap F Ω ∘ t
  have h_loc_7625 : ∀ a ≤ G' e, ¬ Exceptional_1 a t' := fun a ha h =>
    hex (exceptional_mono_1 (exceptional_of_injective_extension (algebraMap F Ω) h) ha)
  obtain ⟨z', h_loc_11307, h_ne_zero_105⟩ := h_loc_11310 n K Ω τ t' hτ.1
  have h_loc_8050 : ∀ a ≤ G' e, ∀ f, Alg_102 a τ f → f ∈ z'.A := fun a ha f hf => h_ne_zero_105 a (h_loc_7625 a ha) f hf
  have h0 : Alg_102 1 τ (0 : K) := by
    refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨by simp, ?_⟩, by simp⟩
    simp [MvPolynomial.support_X, MvPolynomial.coeff_X]
  have h_mem_2368 : ∀ l, Alg_102 (G 1) τ (τ l) :=
    (hS.1 { K := K, τ := Fin n, y := τ, indep := hτ.1 } 1 0 0 h0 h0).2.2.2.2.1
  obtain ⟨-, -, h_mem_291⟩ := hV e' n X Ω z' (hns.le.trans h_le_8141) (fun f hf => h_loc_8050 _ h_le_4694 f hf)
  have h_loc_23557 : z'.val ∘ τ = t' := funext fun l => (h_loc_11307 l).2
  have com_102 : ∀ P : MvPolynomial (Fin n) ℤ, z'.val (aeval τ P) = aeval t' P := fun P => by
    rw [((h_mem_291 (Fin n) τ fun l => alg_111 (h_mem_2368 l) continuous_matrix_eq).1 P).1]
    exact congrArg (fun u => aeval u P) h_loc_23557
  have hle : s ≤ G' e := lie_weight_generator.trans (h_loc_11490 e)
  have h_loc_6437 : ∀ x : Ω, Alg_102 s t' x → ∃ a, Alg_102 s τ a ∧ z'.val a = x :=
    PolynomialDiscriminant.eval_coordinate_section_1 τ z' s t' hlift (fun f hf => h_loc_8050 s hle f hf) com_102 (h_loc_7625 s hle)
  let h_loc_147 : Set Ω := Set.range (fun i => z'.val (w i))
  have h_loc_14230 : ∀ i, Alg_102 s t' (z'.val (w i)) := by
    intro i
    obtain ⟨H, h_ne_zero_173, hb, hz⟩ := hw i
    refine ⟨H, h_ne_zero_173, hb, ?_⟩
    have extended_function_family : ∀ o : Option (Fin n), Alg_102 e' X.τ (o.elim (w i) τ) := by
      intro o
      cases o with
      | none => exact alg_111 (hw i) h_le_8141
      | some l => exact alg_111 (h_mem_2368 l) continuous_matrix_eq
    have key := ((h_mem_291 (Option (Fin n)) (fun o => o.elim (w i) τ) extended_function_family).1 H).1
    have h_loc_24996 : (fun o : Option (Fin n) => o.elim (z'.val (w i)) t') = z'.val ∘ fun o => o.elim (w i) τ := by
      funext o
      cases o with
      | none => rfl
      | some l => exact (h_loc_11307 l).2.symm
    rw [h_loc_24996, ← key]
    change z'.val (aeval (fun o : Option (Fin n) => o.elim (w i) τ) H) = 0
    rw [hz, weighted_absolute_value_extension_val_zero]
  have scaled_root_bound : ∀ v ∈ h_loc_147, ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ s ∧ Polynomial.aeval v q = 0 ∧
      ∀ y : Ω, Polynomial.aeval y q = 0 → y ∈ h_loc_147 := by
    rintro v ⟨i, rfl⟩
    obtain ⟨q, tan_101, h_loc_3709, hqv, h_loc_14388⟩ :=
      PolynomialDiscriminant.exists_annihilator_of_degree_le t (fun h => hex (exceptional_mono_1 h hle)) _ (h_loc_14230 i)
    refine ⟨q, tan_101, h_loc_3709, hqv, fun y hy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := h_loc_6437 y (h_loc_14388 y hy)
    obtain ⟨j, rfl⟩ := h_loc_3489 a ha
    exact ⟨j, rfl⟩
  obtain ⟨h_finite_24, h_loc_22745, exists_weighted_homogeneous_monic_relation⟩ := IntegralExtension_1.exists_annihilator_degree_le_1 h_loc_147 (Set.finite_range _) s scaled_root_bound
  set E := IntermediateField.adjoin F h_loc_147 with h_loc_18443
  have := h_finite_24
  have hNF : NumberField E :=
    { to_charZero := inferInstance, to_finiteDimensional := Module.Finite.trans F E }
  obtain ⟨z, hmem, h_loc_612⟩ := exists_restricted_place z' E
  have h_mem_1736 : ∀ f, Alg_102 e' τ f → z'.val f ∈ E := by
    intro f hf
    have hc := (h_mem_291 (Fin r) w (fun i => alg_111 (hw i) h_le_8141)).2 (by simpa using hr.trans h_le_6548) f
      (by rw [hgen]; trivial) hf
    have hsub : Subfield.closure (Set.range (z'.val ∘ w)) ≤ E.toSubfield :=
      Subfield.closure_le.mpr (by rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin F h_loc_147 ⟨i, rfl⟩)
    exact hsub hc
  have h_mem_1649 : ∀ f, Alg_102 e τ f → f ∈ z.A := fun f hf =>
    (hmem f).2 ⟨h_loc_8050 e (h_loc_11490 e) f hf, h_mem_1736 f (alg_111 hf hee')⟩
  have h_mem_890 : ∀ l, τ l ∈ z.A := fun l =>
    (hmem _).2 ⟨(h_loc_11307 l).1, by rw [(h_loc_11307 l).2]; exact E.algebraMap_mem (t l)⟩
  have h_le_3157 : z.val ∘ τ = algebraMap F E ∘ t :=
    funext fun l => Subtype.ext (by rw [Function.comp_apply, h_loc_612 _ (h_mem_890 l), (h_loc_11307 l).2]; rfl)
  have h_loc_9823 : ∀ P : MvPolynomial (Fin n) ℤ, aeval t' P = algebraMap F Ω (aeval t P) := fun P =>
    aeval_int_comp_ring_hom (algebraMap F Ω) t P
  have h_loc_6969 : ∀ P : MvPolynomial (Fin n) ℤ, aeval τ P ∈ z.A := fun P =>
    (hmem _).2 ⟨aeval_int_mem_subring z'.A τ (fun l => (h_loc_11307 l).1) P,
      by rw [com_102, h_loc_9823]; exact E.algebraMap_mem _⟩
  have h_loc_4695 : ∀ P : MvPolynomial (Fin n) ℤ, z.val (aeval τ P) = algebraMap F E (aeval t P) := fun P =>
    Subtype.ext (by rw [h_loc_612 _ (h_loc_6969 P), com_102, h_loc_9823]; rfl)
  have h_loc_15751 : h_loc_147.ncard ≤ r := by
    have := Set.ncard_image_le (s := (Set.univ : Set (Fin r))) (f := fun i => z'.val (w i)) (Set.toFinite _)
    rwa [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  have h_loc_13957 : finrank F E ≤ G' s := by
    calc finrank F E ≤ s ^ h_loc_147.ncard := exists_weighted_homogeneous_monic_relation
      _ ≤ s ^ r := Nat.pow_le_pow_right hs1 h_loc_15751
      _ ≤ s ^ G s := Nat.pow_le_pow_right hs1 hr
      _ ≤ (G s + 2) ^ (G s + 2) :=
        (Nat.pow_le_pow_left (by linarith [local_valuation_transfer_of_variable_family s]) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G s) := hG.2 (G s)
      _ ≤ G' s := h2s
  have h_lt_62 : ∀ i, w i ∈ z.A := fun i => h_mem_1649 _ (alg_111 (hw i) lie_weight_generator)
  have himage : E.val '' Set.range (z.val ∘ w) = h_loc_147 := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (h_loc_612 _ (h_lt_62 i)).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, h_loc_612 _ (h_lt_62 i)⟩
  have over_object : X.Over z F (G' s) := by
    refine ⟨hns.le.trans (h_loc_11490 s), fun l => ⟨t l, ?_⟩, r, w,
      ⟨hr.trans ((local_valuation_transfer_of_variable_family (G s)).trans h2s), fun i => alg_111 (hw i) (h_loc_11490 s)⟩, hgen, ?_⟩
    · exact (congrFun h_le_3157 l).symm
    · apply IntermediateField.map_injective E.val
      rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val, himage]
  have h_loc_7966 : X.ResidueBasisLifts z.val s := by
    intro L _ ρ x hx
    let h_loc_13534 : AbsoluteValueExtensionPoint K L := ⟨z.A, ρ.comp z.φ⟩
    have hzρ : ∀ y, h_loc_13534.val y = ρ (z.val y) := by
      intro y
      by_cases hy : y ∈ z.A
      · simp [AbsoluteValueExtensionPoint.val, hy, h_loc_13534]
      · simp [AbsoluteValueExtensionPoint.val, hy, h_loc_13534]
    have h_loc_23429 : ρ ∘ z.val ∘ τ = (ρ.comp (algebraMap F E)) ∘ t := by
      rw [h_le_3157]
      rfl
    obtain ⟨a, ha, hax⟩ := PolynomialDiscriminant.eval_coordinate_section_1 τ h_loc_13534 s (ρ ∘ z.val ∘ τ) hlift
      (fun f hf => h_mem_1649 f (alg_111 hf lie_weight_generator))
      (fun P => by rw [hzρ, h_loc_4695, h_loc_23429, aeval_int_comp_ring_hom]; rfl)
      (by rw [h_loc_23429]; exact fun h => hex (exceptional_mono_1 (exceptional_of_injective_extension _ h) hle)) x hx
    exact ⟨a, ha, by rw [← hzρ]; exact hax⟩
  exact ⟨X, E, inferInstance, hNF, inferInstance, z, h_loc_22745, h_loc_13957, over_object, h_mem_1649, h_le_3157,
    fun L _ ρ x hx => hlift L ρ x hx, h_loc_7966⟩

end w_arith.PolynomialLinearAlgebra_1.Cone
