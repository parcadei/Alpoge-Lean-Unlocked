import P.FiberDegreeBounds_M00430

noncomputable section

namespace w_arith.AbelianHeights_1.WeierstrassModelHeights

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace dedekind_weierstrass_condition_2

theorem fiber_completed_square {R : Type} [CommRing R] {t : ℕ} {x y : R} (h : FiberDegreeBounds t x y) :
    (2 * y + x) ^ 2 = x * (4 * x + 1) * (x + 4 * t) := by
  unfold FiberDegreeBounds at h
  linear_combination 4 * h

theorem volume_pi_fin_succ (h : ℂ → ℝ≥0∞) (hh : Measurable h) :
    ∀ n : ℕ, ∫⁻ z : Fin n → ℂ, ∏ i, h (z i) = (∫⁻ w, h w) ^ n
  | 0 => by simp [volume_pi]
  | n + 1 => by
    rw [volume_pi, ← ((measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => (volume : Measure ℂ)) 0).symm).lintegral_comp_emb
        (MeasurableEquiv.measurableEmbedding _)]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
      Fin.zero_succAbove, cast_eq, Fin.cons_zero]
    rw [lintegral_prod_mul (f := h) (g := fun v : Fin n → ℂ => ∏ i, h (v i)) hh.aemeasurable
      (Finset.measurable_prod _ fun i _ => hh.comp (measurable_pi_apply i)).aemeasurable,
      ← volume_pi, volume_pi_fin_succ h hh n, pow_succ']

theorem elliptic_relation_descent {T : Type*} {g : ℕ} (c : Fin g → ℂ) (v : T → Fin g → ℂ)
    (wed_100 : Function.Injective v) (hsq : ∀ τ i, v τ i ^ 2 = c i) : ENat.card T ≤ 2 ^ g := by
  classical
  let R : Fin g → Finset ℂ := fun i => (Polynomial.X ^ 2 - Polynomial.C (c i)).roots.toFinset
  have hmem : ∀ τ i, v τ i ∈ R i := by
    intro τ i
    simp only [R, Multiset.mem_toFinset]
    rw [Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero two_pos _)]
    simp [hsq]
  let u : T → ((i : Fin g) → R i) := fun τ i => ⟨v τ i, hmem τ i⟩
  have hu : Function.Injective u := fun a b hab =>
    wed_100 (funext fun i => congrArg Subtype.val (congrFun hab i))
  have hR : ∀ i, (R i).card ≤ 2 := fun i =>
    (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (by rw [Polynomial.natDegree_X_pow_sub_C]))
  calc ENat.card T ≤ ENat.card ((i : Fin g) → R i) := ENat.card_le_card_of_injective hu
    _ = ∏ i, ((R i).card : ℕ∞) := by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_pi]; simp
    _ ≤ ∏ _i : Fin g, (2 : ℕ∞) := Finset.prod_le_prod fun i _ => by
        exact_mod_cast hR i
    _ = 2 ^ g := by simp

theorem exists_hom_adjoin_inv {K F : Type} [Field K] [Field F] [Algebra K F] (B : Subalgebra K F) {p : F}
    (h_monic_25 : p ∈ B) (hp : p ≠ 0) (φ : B →+* ℂ) (hφ : φ ⟨p, h_monic_25⟩ ≠ 0) :
    ∃ ψ : Algebra.adjoin K ((B : Set F) ∪ {p⁻¹}) →+* ℂ,
      ∀ b (hb : b ∈ B), ψ ⟨b, Algebra.subset_adjoin (Or.inl hb)⟩ = φ ⟨b, hb⟩ := by
  set R := Algebra.adjoin K ((B : Set F) ∪ {p⁻¹})
  have h_loc_22355 : B ≤ R := fun b hb => Algebra.subset_adjoin (Or.inl hb)
  let _ : Algebra B R := (Subalgebra.inclusion h_loc_22355).toRingHom.toAlgebra
  have h_loc_15546 : p⁻¹ ∈ R := Algebra.subset_adjoin (Or.inr rfl)
  have key : ∀ r ∈ R, ∃ n : ℕ, r * p ^ n ∈ B := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      rcases hr with hr | hr
      · exact ⟨0, by simpa using hr⟩
      · rw [Set.mem_singleton_iff] at hr
        subst hr
        exact ⟨1, by rw [pow_one, inv_mul_cancel₀ hp]; exact B.one_mem⟩
    | algebraMap k => exact ⟨0, by simp⟩
    | add r s _ _ hr hs =>
      obtain ⟨n, hn⟩ := hr
      obtain ⟨m, hm⟩ := hs
      refine ⟨n + m, ?_⟩
      have e : (r + s) * p ^ (n + m) = r * p ^ n * p ^ m + s * p ^ m * p ^ n := by ring
      rw [e]
      exact B.add_mem (B.mul_mem hn (B.pow_mem h_monic_25 m)) (B.mul_mem hm (B.pow_mem h_monic_25 n))
    | mul r s _ _ hr hs =>
      obtain ⟨n, hn⟩ := hr
      obtain ⟨m, hm⟩ := hs
      refine ⟨n + m, ?_⟩
      have e : (r * s) * p ^ (n + m) = (r * p ^ n) * (s * p ^ m) := by ring
      rw [e]
      exact B.mul_mem hn hm
  have hloc : IsLocalization.Away (⟨p, h_monic_25⟩ : B) R := by
    refine ⟨⟨?_, ?_, ?_⟩⟩
    · rintro ⟨y, n, rfl⟩
      show IsUnit (algebraMap B R (⟨p, h_monic_25⟩ ^ n))
      rw [map_pow]
      refine IsUnit.pow _ (IsUnit.of_mul_eq_one (b := ⟨p⁻¹, h_loc_15546⟩) (Subtype.ext ?_))
      show p * p⁻¹ = 1
      exact mul_inv_cancel₀ hp
    · intro r
      obtain ⟨n, hn⟩ := key r r.2
      refine ⟨(⟨r * p ^ n, hn⟩, ⟨⟨p, h_monic_25⟩ ^ n, n, rfl⟩), Subtype.ext ?_⟩
      show (r : F) * ((⟨p, h_monic_25⟩ ^ n : B) : F) = r * p ^ n
      simp
    · intro a b h
      exact ⟨1, by simpa using Subalgebra.inclusion_injective h_loc_22355 h⟩
  refine ⟨IsLocalization.Away.lift (⟨p, h_monic_25⟩ : B) (g := φ) (isUnit_iff_ne_zero.mpr hφ),
    fun b hb => ?_⟩
  exact IsLocalization.Away.lift_eq (⟨p, h_monic_25⟩ : B) (isUnit_iff_ne_zero.mpr hφ) ⟨b, hb⟩

end dedekind_weierstrass_condition_2

namespace dedekind_weierstrass_condition_2

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem finite_monomial_family_bound {g t : ℕ} {x y : Fin g → F} (hc : ∀ i, FiberDegreeBounds t (x i) (y i)) :
    ∀ b ∈ Algebra.adjoin K (Set.range x ∪ Set.range y),
      IsIntegral (Algebra.adjoin K (Set.range x)) b := by
  set A := Algebra.adjoin K (Set.range x)
  intro b hb
  have hle : Algebra.adjoin K (Set.range x ∪ Set.range y) ≤
      (integralClosure A F).restrictScalars K := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (isIntegral_algebraMap :
        IsIntegral A (algebraMap A F ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩))
    · let a : A := ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
      show IsIntegral A (y i)
      refine ⟨Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X -
        Polynomial.C (a ^ 3 + 4 * t * a ^ 2 + t * a), ?_, ?_⟩
      · monicity!
      · have h := hc i
        unfold FiberDegreeBounds at h
        have finite_prime_condition_of_max_valuation_diff : ((4 : A) : F) = 4 := map_ofNat A.val 4
        simp [a, finite_prime_condition_of_max_valuation_diff]
        linear_combination h
  exact hle hb

theorem is_algebraic_of_null_ratios {g t : ℕ} {x y : Fin g → F} (hgen : coordinate_pair_condition K t x y) :
    Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) F := by
  refine ⟨fun f => ?_⟩
  have hf : f ∈ IntermediateField.adjoin K (Set.range x ∪ Set.range y) := by
    rw [hgen.2]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hf
  rw [div_eq_mul_inv]
  exact (finite_monomial_family_bound hgen.1 r hr).isAlgebraic.mul
    (IsAlgebraic.inv_iff.mpr (finite_monomial_family_bound hgen.1 s hs).isAlgebraic)

theorem exists_integer_basis_of_coeff_bound {g t : ℕ} {x y b : Fin g → F} (hgen : coordinate_pair_condition K t x y)
    (hb : AlgebraicIndependent K b) : IsTranscendenceBasis K x := by
  have := is_algebraic_of_null_ratios hgen
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K x hb.cardinalMk_le_trdeg

theorem two_mul_y_add_x_ne_zero [CharZero K] {g t : ℕ} {x y : Fin g → F} (hx : AlgebraicIndependent K x)
    (hc : ∀ i, FiberDegreeBounds t (x i) (y i)) (i : Fin g) : 2 * y i + x i ≠ 0 := by
  intro h0
  have h := fiber_completed_square (hc i)
  rw [h0] at h
  have hz : x i * (4 * x i + 1) * (x i + 4 * t) = 0 := by rw [← h]; ring
  apply hx.transcendental i
  have h4 : (4 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (show (4 : K) ≠ 0 by norm_num)
    rwa [map_ofNat] at this
  rcases mul_eq_zero.mp hz with hz | hz
  · rcases mul_eq_zero.mp hz with hz | hz
    · rw [hz]; exact isAlgebraic_zero
    · have e : x i = algebraMap K F (-1 / 4) := by
        rw [map_div₀, map_neg, map_one, map_ofNat]
        field_simp
        linear_combination hz
      rw [e]; exact isAlgebraic_algebraMap _
  · have e : x i = algebraMap K F (-(4 * t)) := by
      rw [map_neg, map_mul, map_ofNat, map_natCast]
      linear_combination hz
    rw [e]; exact isAlgebraic_algebraMap _

theorem enorm_sq_eq_prod_inv {g : ℕ} (u : ℂ) (v : Fin g → ℂ) (h : u ^ 2 * ∏ i, v i = 1) :
    (‖u‖₊ : ℝ≥0∞) ^ 2 = ∏ i, (‖v i‖₊ : ℝ≥0∞)⁻¹ := by
  have h' : ‖u‖₊ ^ 2 * ∏ i, ‖v i‖₊ = 1 := by
    have := congrArg (‖·‖₊) h
    simpa [nnnorm_mul, nnnorm_pow, nnnorm_prod] using this
  have eva_108 : ∏ i, ‖v i‖₊ ≠ 0 := right_ne_zero_of_mul_eq_one h'
  rw [← ENNReal.coe_pow, eq_inv_of_mul_eq_one_left h', ENNReal.coe_inv eva_108,
    ENNReal.ofNNReal_finsetProd, ENNReal.prod_inv_distrib]
  exact fun _ _ _ _ _ => Or.inr ENNReal.coe_ne_top

theorem hom_ext_adjoin_insert (G : Set F) (w : F)
    (φ₁ φ₂ : Algebra.adjoin K ((Algebra.adjoin K G : Set F) ∪ {w}) →+* ℂ)
    (hk : ∀ k, φ₁ (algebraMap K _ k) = φ₂ (algebraMap K _ k))
    (hG : ∀ a (ha : a ∈ G),
      φ₁ ⟨a, Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin ha))⟩ =
        φ₂ ⟨a, Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin ha))⟩)
    (hw : φ₁ ⟨w, Algebra.subset_adjoin (Or.inr rfl)⟩ =
      φ₂ ⟨w, Algebra.subset_adjoin (Or.inr rfl)⟩) :
    φ₁ = φ₂ := by
  have hB : ∀ a (ha : a ∈ Algebra.adjoin K G),
      φ₁ ⟨a, Algebra.subset_adjoin (Or.inl ha)⟩ = φ₂ ⟨a, Algebra.subset_adjoin (Or.inl ha)⟩ := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact hG a ha
    | algebraMap k => exact hk k
    | add a b ha hb iha ihb =>
      have e : (⟨a + b, Algebra.subset_adjoin (Or.inl (Subalgebra.add_mem _ ha hb))⟩ :
          Algebra.adjoin K ((Algebra.adjoin K G : Set F) ∪ {w})) =
          ⟨a, Algebra.subset_adjoin (Or.inl ha)⟩ +
            ⟨b, Algebra.subset_adjoin (Or.inl hb)⟩ := rfl
      rw [e, map_add, map_add, iha, ihb]
    | mul a b ha hb iha ihb =>
      have e : (⟨a * b, Algebra.subset_adjoin (Or.inl (Subalgebra.mul_mem _ ha hb))⟩ :
          Algebra.adjoin K ((Algebra.adjoin K G : Set F) ∪ {w})) =
          ⟨a, Algebra.subset_adjoin (Or.inl ha)⟩ *
            ⟨b, Algebra.subset_adjoin (Or.inl hb)⟩ := rfl
      rw [e, map_mul, map_mul, iha, ihb]
  ext ⟨r, hr⟩
  induction hr using Algebra.adjoin_induction with
  | mem r hr =>
    rcases hr with hr | hr
    · exact hB r hr
    · rw [Set.mem_singleton_iff] at hr
      subst hr
      exact hw
  | algebraMap k => exact hk k
  | add a b ha hb iha ihb =>
    have e : (⟨a + b, Subalgebra.add_mem _ ha hb⟩ :
        Algebra.adjoin K ((Algebra.adjoin K G : Set F) ∪ {w})) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [e, map_add, map_add, iha, ihb]
  | mul a b ha hb iha ihb =>
    have e : (⟨a * b, Subalgebra.mul_mem _ ha hb⟩ :
        Algebra.adjoin K ((Algebra.adjoin K G : Set F) ∪ {w})) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [e, map_mul, map_mul, iha, ihb]

end dedekind_weierstrass_condition_2

namespace dedekind_weierstrass_condition_2

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem exists_group_hom_of_mul_on_points {g t : ℕ} {x y : Fin g → F} (hc : ∀ i, FiberDegreeBounds t (x i) (y i))
    (hx : AlgebraicIndependent K x) (h_ne_zero_1249 : ∏ i, (2 * y i + x i) ≠ 0) (s : K →+* ℂ)
    (z : Fin g → ℂ) (hz : ∀ i, z i * (4 * z i + 1) * (z i + 4 * t) ≠ 0) :
    ∃ φ : Algebra.adjoin K ((Algebra.adjoin K (Set.range x ∪ Set.range y) : Set F) ∪
        {((∏ i, (2 * y i + x i)) ^ 2)⁻¹}) →+* ℂ,
      φ.comp (algebraMap K _) = s ∧
        ∀ i, φ ⟨x i, Algebra.subset_adjoin
          (Or.inl (Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)))⟩ = z i := by
  set A := Algebra.adjoin K (Set.range x)
  set B := Algebra.adjoin K (Set.range x ∪ Set.range y)
  have hAB : A ≤ B := Algebra.adjoin_mono Set.subset_union_left
  have hxB : ∀ i, x i ∈ B := fun i => Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
  have h_mem_824 : ∀ i, y i ∈ B := fun i => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  let _ : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  have hint : Algebra.IsIntegral A B := by
    refine ⟨fun b => ?_⟩
    let f : B →ₐ[A] F := { B.val.toRingHom with commutes' := fun _ => rfl }
    exact (isIntegral_algHom_iff f Subtype.val_injective).mp (finite_monomial_family_bound hc b b.2)
  let h_loc_16503 : A →+* ℂ := (MvPolynomial.eval₂Hom s z).comp
    (hx.aevalEquiv.symm : A ≃ₐ[K] MvPolynomial (Fin g) K).toAlgHom.toRingHom
  have h_loc_18357 : ∀ i, h_loc_16503 ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ = z i := by
    intro i
    have e : hx.aevalEquiv (MvPolynomial.X i) = ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :=
      Subtype.ext ((hx.algebraMap_aevalEquiv _).trans (by simp))
    simp [h_loc_16503, ← e]
  have h_loc_9213 : ∀ k, h_loc_16503 (algebraMap K A k) = s k := by
    intro k
    simp [h_loc_16503]
  have exists_det_difference_representation : RingHom.ker (algebraMap A B) ≤ RingHom.ker h_loc_16503 := by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    have : a = 0 := Subalgebra.inclusion_injective hAB (ha.trans (map_zero _).symm)
    simp [this]
  have : (RingHom.ker h_loc_16503).IsPrime := RingHom.ker_isPrime h_loc_16503
  obtain ⟨Q, hQ, h_le_4957⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (RingHom.ker h_loc_16503) exists_det_difference_representation
  have hc' : Q.comap (algebraMap A B) = RingHom.ker h_loc_16503 := h_le_4957
  have hlift : ∀ a ∈ Q.comap (algebraMap A B), h_loc_16503 a = 0 := fun a ha => by
    rw [hc'] at ha; exact ha
  let instC : Algebra (A ⧸ Q.comap (algebraMap A B)) ℂ :=
    (Ideal.Quotient.lift _ h_loc_16503 hlift).toAlgebra
  let _ : Module (A ⧸ Q.comap (algebraMap A B)) ℂ := instC.toModule
  let h_loc_23844 : Algebra (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q) := Ideal.quotientAlgebra
  let _ : Module (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q) := h_loc_23844.toModule
  have : Algebra.IsIntegral (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q) :=
    Algebra.IsIntegral.quotient
  have : Algebra.IsAlgebraic (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q) :=
    Algebra.IsIntegral.isAlgebraic
  have : IsTorsionFree (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr Ideal.algebraMap_quotient_injective
  have : IsTorsionFree (A ⧸ Q.comap (algebraMap A B)) ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (RingHom.lift_injective_of_ker_le_ideal _ hlift hc'.ge)
  let σ := IsAlgClosed.lift (M := ℂ) (R := A ⧸ Q.comap (algebraMap A B)) (S := B ⧸ Q)
  let h_mem_1110 : B →+* ℂ := σ.toRingHom.comp (Ideal.Quotient.mk Q)
  have h_ne_zero_686 : ∀ a : A, h_mem_1110 (algebraMap A B a) = h_loc_16503 a := by
    intro a
    show σ (Ideal.Quotient.mk Q (algebraMap A B a)) = h_loc_16503 a
    rw [show Ideal.Quotient.mk Q (algebraMap A B a) = algebraMap (A ⧸ Q.comap (algebraMap A B))
      (B ⧸ Q) (Ideal.Quotient.mk _ a) from rfl, σ.commutes]
    exact Ideal.Quotient.lift_mk _ _ _
  have h_loc_20884 : ∀ i, h_mem_1110 ⟨x i, hxB i⟩ = z i := fun i => (h_ne_zero_686 _).trans (h_loc_18357 i)
  have h_loc_3979 : ∀ k, h_mem_1110 (algebraMap K B k) = s k := fun k => (h_ne_zero_686 _).trans (h_loc_9213 k)
  have h_loc_13642 : ∀ i, FiberDegreeBounds t (⟨x i, hxB i⟩ : B) ⟨y i, h_mem_824 i⟩ := by
    intro i
    have h := hc i
    unfold FiberDegreeBounds at h ⊢
    apply Subtype.ext
    push_cast
    exact h
  have h_mem_2112 : (∏ i, (2 * y i + x i)) ^ 2 ∈ B := by
    refine B.pow_mem (B.prod_mem fun i _ => ?_) 2
    have := B.add_mem (B.add_mem (h_mem_824 i) (h_mem_824 i)) (hxB i)
    rwa [← two_mul] at this
  have e2 : ((2 : B) : F) = 2 := map_ofNat B.val 2
  have height_bound_prod : (⟨_, h_mem_2112⟩ : B) = ∏ i, (2 * (⟨y i, h_mem_824 i⟩ : B) + ⟨x i, hxB i⟩) ^ 2 := by
    apply Subtype.ext
    push_cast
    rw [Finset.prod_pow, e2]
  have com_102 : h_mem_1110 ⟨_, h_mem_2112⟩ = ∏ i, z i * (4 * z i + 1) * (z i + 4 * t) := by
    rw [height_bound_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [fiber_completed_square (h_loc_13642 i)]
    simp [h_loc_20884, map_ofNat h_mem_1110 4]
  obtain ⟨ψ, hψ⟩ := exists_hom_adjoin_inv B h_mem_2112 (pow_ne_zero 2 h_ne_zero_1249) h_mem_1110
    (by rw [com_102]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hz i)
  refine ⟨ψ, RingHom.ext fun k => ?_, fun i => ?_⟩
  · exact (hψ _ (B.algebraMap_mem k)).trans (h_loc_3979 k)
  · exact (hψ (x i) (hxB i)).trans (h_loc_20884 i)

end dedekind_weierstrass_condition_2

namespace dedekind_weierstrass_condition_2

section Norm

variable {K F : Type} [Field K] [Field F] [Algebra K F] {g t : ℕ} (m : AffineFunctionFieldModel K F g)
  (Y : Fin g → m.ring) (W : m.ring)

theorem curve_coordinate_square_factorization (hXY : ∀ i, FiberDegreeBounds t (m.coord i) (Y i)) (z : Fin g → ℂ) (φ : m.ring →+* ℂ)
    (hφ : ∀ j, φ (m.coord j) = z j) (i : Fin g) :
    φ (2 * Y i + m.coord i) ^ 2 = z i * (4 * z i + 1) * (z i + 4 * t) := by
  rw [← map_pow, fiber_completed_square (hXY i)]
  simp [hφ, map_ofNat φ 4]

theorem value_1 (hXY : ∀ i, FiberDegreeBounds t (m.coord i) (Y i)) (hW : W * ∏ i, (2 * Y i + m.coord i) ^ 2 = 1)
    (hcoeff : m.coeff = W * ∏ i, (2 * Y i + m.coord i)) (z : Fin g → ℂ) (φ : m.ring →+* ℂ)
    (hφ : ∀ j, φ (m.coord j) = z j) :
    (‖φ m.coeff‖₊ : ℝ≥0∞) ^ 2 = ∏ i, (‖z i * (4 * z i + 1) * (z i + 4 * t)‖₊ : ℝ≥0∞)⁻¹ := by
  apply enorm_sq_eq_prod_inv _ (fun i => z i * (4 * z i + 1) * (z i + 4 * t))
  have h1 := congrArg φ hW
  rw [map_mul, map_prod, map_one] at h1
  simp_rw [map_pow] at h1
  rw [← Finset.prod_congr rfl fun i _ => curve_coordinate_square_factorization m Y hXY z φ hφ i, hcoeff, map_mul, map_prod,
    Finset.prod_pow]
  rw [Finset.prod_pow] at h1
  linear_combination (φ W * (∏ i, φ (2 * Y i + m.coord i)) ^ 2 + 1) * h1

theorem card (hXY : ∀ i, FiberDegreeBounds t (m.coord i) (Y i)) (hW : W * ∏ i, (2 * Y i + m.coord i) ^ 2 = 1)
    (ring_hom_ext_of_surjective_mod : ∀ φ₁ φ₂ : m.ring →+* ℂ, φ₁.comp (algebraMap K m.ring) = φ₂.comp (algebraMap K m.ring) →
      (∀ i, φ₁ (m.coord i) = φ₂ (m.coord i)) → (∀ i, φ₁ (Y i) = φ₂ (Y i)) → φ₁ W = φ₂ W → φ₁ = φ₂)
    (s : K →+* ℂ) (z : Fin g → ℂ) :
    ENat.card {φ : m.ring →+* ℂ // φ.comp (algebraMap K m.ring) = s ∧
      ∀ j, φ (m.coord j) = z j} ≤ 2 ^ g := by
  refine elliptic_relation_descent (fun i => z i * (4 * z i + 1) * (z i + 4 * t))
    (fun φ i => φ.1 (2 * Y i + m.coord i)) ?_ (fun φ i => curve_coordinate_square_factorization m Y hXY z φ.1 φ.2.2 i)
  intro φ₁ φ₂ wed_100
  have hv' : ∀ i, φ₁.1 (2 * Y i + m.coord i) = φ₂.1 (2 * Y i + m.coord i) := fun i => congrFun wed_100 i
  have hW' : ∀ φ : m.ring →+* ℂ, φ W * ∏ i, φ (2 * Y i + m.coord i) ^ 2 = 1 := by
    intro φ
    have h1 := congrArg φ hW
    rw [map_mul, map_prod, map_one] at h1
    simpa [map_pow] using h1
  apply Subtype.ext
  refine ring_hom_ext_of_surjective_mod φ₁.1 φ₂.1 (φ₁.2.1.trans φ₂.2.1.symm) (fun i => (φ₁.2.2 i).trans (φ₂.2.2 i).symm)
    (fun i => ?_) ?_
  · have e := hv' i
    rw [map_add, map_add, map_mul, map_mul, φ₁.2.2 i, φ₂.2.2 i, map_ofNat, map_ofNat] at e
    linear_combination e / 2
  · have a₁ := hW' φ₁.1
    have a₂ := hW' φ₂.1
    simp_rw [hv'] at a₁
    exact (eq_inv_of_mul_eq_one_left a₁).trans (eq_inv_of_mul_eq_one_left a₂).symm

theorem compare_local_measure_profiles (hXY : ∀ i, FiberDegreeBounds t (m.coord i) (Y i)) (hW : W * ∏ i, (2 * Y i + m.coord i) ^ 2 = 1)
    (hcoeff : m.coeff = W * ∏ i, (2 * Y i + m.coord i))
    (ring_hom_ext_of_surjective_mod : ∀ φ₁ φ₂ : m.ring →+* ℂ, φ₁.comp (algebraMap K m.ring) = φ₂.comp (algebraMap K m.ring) →
      (∀ i, φ₁ (m.coord i) = φ₂ (m.coord i)) → (∀ i, φ₁ (Y i) = φ₂ (Y i)) → φ₁ W = φ₂ W → φ₁ = φ₂)
    (s : K →+* ℂ) : m.archimedean_contribution s ≤ (2 * exists_injective_partition_area_formula t) ^ g := by
  let h : ℂ → ℝ≥0∞ := fun w => (‖w * (4 * w + 1) * (w + 4 * t)‖₊ : ℝ≥0∞)⁻¹
  have hh : Measurable h := by fun_prop
  have h_loc_4681 : Measurable fun z : Fin g → ℂ => ∏ i, h (z i) :=
    Finset.measurable_prod _ fun i _ => hh.comp (measurable_pi_apply i)
  unfold AffineFunctionFieldModel.archimedean_contribution
  calc _ ≤ ∫⁻ z : Fin g → ℂ, 2 ^ g * ∏ i, h (z i) := by
        apply lintegral_mono
        intro z
        beta_reduce
        have wed_100 : ∀ φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap K m.ring) = s ∧
            ∀ j, φ (m.coord j) = z j}, (‖φ.1 m.coeff‖₊ : ℝ≥0∞) ^ 2 = ∏ i, h (z i) :=
          fun φ => value_1 m Y W hXY hW hcoeff z φ.1 φ.2.2
        simp only [wed_100]
        rw [ENNReal.tsum_const]
        gcongr
        calc (ENat.card _ : ℝ≥0∞) ≤ ((2 ^ g : ℕ∞) : ℝ≥0∞) :=
              ENat.toENNReal_le.mpr (card m Y W hXY hW ring_hom_ext_of_surjective_mod s z)
          _ = 2 ^ g := by simp
    _ = (2 * exists_injective_partition_area_formula t) ^ g := by
        rw [lintegral_const_mul _ h_loc_4681, volume_pi_fin_succ h hh g, mul_pow]
        rfl

theorem cubic_ne_zero_on_polydisc (z : Fin g → ℂ)
    (hz : z ∈ Set.univ.pi (fun _ : Fin g => Metric.ball (1 : ℂ) (1 / 2)))
    (i : Fin g) : z i * (4 * z i + 1) * (z i + 4 * t) ≠ 0 := by
  have hi := hz i (Set.mem_univ i)
  rw [Metric.mem_ball, Complex.dist_eq] at hi
  have twisted_real_part_cosine_bound : 1 / 2 < (z i).re := by
    have h1 := Complex.abs_re_le_norm (z i - 1)
    rw [Complex.sub_re, Complex.one_re] at h1
    have h2 := neg_abs_le ((z i).re - 1)
    linarith
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> intro h0 <;>
    have := congrArg Complex.re h0 <;> simp at this <;> linarith

theorem eventually_plane_integral_estimate (hXY : ∀ i, FiberDegreeBounds t (m.coord i) (Y i)) (hW : W * ∏ i, (2 * Y i + m.coord i) ^ 2 = 1)
    (hcoeff : m.coeff = W * ∏ i, (2 * Y i + m.coord i)) (s : K →+* ℂ)
    (hex : ∀ z : Fin g → ℂ, (∀ i, z i * (4 * z i + 1) * (z i + 4 * t) ≠ 0) →
      ∃ φ : m.ring →+* ℂ, φ.comp (algebraMap K m.ring) = s ∧ ∀ i, φ (m.coord i) = z i) :
    0 < m.archimedean_contribution s := by
  let h : ℂ → ℝ≥0∞ := fun w => (‖w * (4 * w + 1) * (w + 4 * t)‖₊ : ℝ≥0∞)⁻¹
  have hh : Measurable h := by fun_prop
  have h_loc_4681 : Measurable fun z : Fin g → ℂ => ∏ i, h (z i) :=
    Finset.measurable_prod _ fun i _ => hh.comp (measurable_pi_apply i)
  let U := Set.univ.pi (fun _ : Fin g => Metric.ball (1 : ℂ) (1 / 2))
  have h_lt_989 : 0 < volume U := by
    rw [volume_pi, Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
      (Metric.measure_ball_pos _ _ (by norm_num)).ne')
  have hmeas : Measurable (U.indicator fun z => ∏ i, h (z i)) :=
    h_loc_4681.indicator (MeasurableSet.univ_pi fun _ => measurableSet_ball)
  unfold AffineFunctionFieldModel.archimedean_contribution
  calc (0 : ℝ≥0∞) < ∫⁻ z, U.indicator (fun z => ∏ i, h (z i)) z := by
        rw [lintegral_pos_iff_support hmeas]
        refine h_lt_989.trans_le (measure_mono fun z hz => ?_)
        rw [Function.mem_support, Set.indicator_of_mem hz]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top
    _ ≤ _ := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ U
        · rw [Set.indicator_of_mem hz]
          obtain ⟨φ, hφ1, hφ2⟩ := hex z (cubic_ne_zero_on_polydisc z hz)
          exact (value_1 m Y W hXY hW hcoeff z φ hφ2).symm.le.trans (ENNReal.le_tsum
            (f := fun φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap K m.ring) = s ∧
              ∀ j, φ (m.coord j) = z j} => (‖φ.1 m.coeff‖₊ : ℝ≥0∞) ^ 2) ⟨φ, hφ1, hφ2⟩)
        · rw [Set.indicator_of_notMem hz]
          positivity

end Norm

end dedekind_weierstrass_condition_2

theorem dedekind_weierstrass_condition_holds_4 : dedekind_weierstrass_condition_2 := by
  intro K F _ _ _ _ g t x y b hgen hb
  have hbasis := dedekind_weierstrass_condition_2.exists_integer_basis_of_coeff_bound hgen hb
  have hx := hbasis.1
  have hc := hgen.1
  have h_ne_zero_1249 : ∏ i, (2 * y i + x i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => dedekind_weierstrass_condition_2.two_mul_y_add_x_ne_zero hx hc i
  set B := Algebra.adjoin K (Set.range x ∪ Set.range y) with h_arg_4920
  set R := Algebra.adjoin K ((B : Set F) ∪ {((∏ i, (2 * y i + x i)) ^ 2)⁻¹}) with h_loc_18331
  have hxB : ∀ i, x i ∈ B := fun i => Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
  have h_mem_824 : ∀ i, y i ∈ B := fun i => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  have h_loc_22355 : B ≤ R := fun _ hb => Algebra.subset_adjoin (Or.inl hb)
  let X : Fin g → R := fun i => ⟨x i, h_loc_22355 (hxB i)⟩
  let Y : Fin g → R := fun i => ⟨y i, h_loc_22355 (h_mem_824 i)⟩
  let W : R := ⟨((∏ i, (2 * y i + x i)) ^ 2)⁻¹, Algebra.subset_adjoin (Or.inr rfl)⟩
  have e2 : ((2 : R) : F) = 2 := map_ofNat R.val 2
  have h_loc_8274 : ∀ i, ((X i : R) : F) = x i := fun i => rfl
  have h_exists_169 : ∀ i, ((Y i : R) : F) = y i := fun i => rfl
  have h_cont_42 : ((W : R) : F) = ((∏ i, (2 * y i + x i)) ^ 2)⁻¹ := rfl
  have hXY : ∀ i, FiberDegreeBounds t (X i) (Y i) := by
    intro i
    have h := hc i
    unfold FiberDegreeBounds at h ⊢
    apply Subtype.ext
    push_cast
    rw [h_loc_8274, h_exists_169]
    exact h
  have hW : W * ∏ i, (2 * Y i + X i) ^ 2 = 1 := by
    apply Subtype.ext
    push_cast
    simp only [e2, h_loc_8274, h_exists_169, h_cont_42]
    rw [Finset.prod_pow]
    exact inv_mul_cancel₀ (pow_ne_zero 2 h_ne_zero_1249)
  have hcoeff : ((W * ∏ i, (2 * Y i + X i) : R) : F) = ∏ i, (2 * y i + x i)⁻¹ := by
    push_cast
    simp only [e2, h_loc_8274, h_exists_169, h_cont_42]
    rw [Finset.prod_inv_distrib]
    field_simp
  let m : AffineFunctionFieldModel K F g :=
    { ring := R
      algebra_map_compatibility := by
        refine Subalgebra.fg_def.mpr ⟨Set.range x ∪ Set.range y ∪ {((∏ i, (2 * y i + x i)) ^ 2)⁻¹},
          ((Set.finite_range x).union (Set.finite_range y)).union (Set.finite_singleton _), ?_⟩
        apply le_antisymm
        · refine Algebra.adjoin_le ?_
          rintro _ ((h | h) | h)
          · exact h_loc_22355 (Algebra.subset_adjoin (Or.inl h))
          · exact h_loc_22355 (Algebra.subset_adjoin (Or.inr h))
          · exact Algebra.subset_adjoin (Or.inr h)
        · refine Algebra.adjoin_le ?_
          rintro _ (h | h)
          · exact Algebra.adjoin_mono Set.subset_union_left h
          · exact Algebra.subset_adjoin (Or.inr h)
      isFractionRing := by
        refine ⟨⟨?_, ?_, ?_⟩⟩
        · rintro ⟨r, hr⟩
          refine IsUnit.mk0 _ fun h0 => nonZeroDivisors.ne_zero hr (Subtype.ext h0)
        · intro f
          have hf : f ∈ IntermediateField.adjoin K (Set.range x ∪ Set.range y) := by
            rw [hgen.2]; trivial
          obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hf
          by_cases hs0 : s = 0
          · exact ⟨(0, 1), by simp [hs0]⟩
          · refine ⟨(⟨r, h_loc_22355 hr⟩, ⟨⟨s, h_loc_22355 hs⟩, mem_nonZeroDivisors_of_ne_zero
              fun h => hs0 (congrArg Subtype.val h)⟩), ?_⟩
            show r / s * s = r
            field_simp
        · intro a b h
          exact ⟨1, by rw [Subtype.ext h]⟩
      coord := X
      isTranscendenceBasis := hbasis
      coeff := W * ∏ i, (2 * Y i + X i)
      coeff_ne_zero := by
        intro h0
        have := congrArg Subtype.val h0
        rw [hcoeff] at this
        exact (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero
          (dedekind_weierstrass_condition_2.two_mul_y_add_x_ne_zero hx hc i)) this }
  refine ⟨m, fun i => rfl, hcoeff, fun s => ⟨dedekind_weierstrass_condition_2.eventually_plane_integral_estimate m Y W hXY hW rfl s ?_,
    dedekind_weierstrass_condition_2.compare_local_measure_profiles m Y W hXY hW rfl ?_ s⟩⟩
  · intro z hz
    exact dedekind_weierstrass_condition_2.exists_group_hom_of_mul_on_points hc hx h_ne_zero_1249 s z hz
  · intro φ₁ φ₂ hk hX hY h_loc_15393
    refine dedekind_weierstrass_condition_2.hom_ext_adjoin_insert (Set.range x ∪ Set.range y) _ φ₁ φ₂ (fun k => RingHom.congr_fun hk k)
      ?_ h_loc_15393
    rintro a (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hX i
    · exact hY i

end w_arith.AbelianHeights_1.WeierstrassModelHeights
