import P.DifferentialGeneratingSystem_M97374

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.ModularGeometry
open AbelianSetting_1 CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative
open SiegelGeometry (power_series_order_ideal)
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100)

theorem reduce_matrix_mul_1 {I : Type} [Fintype I] [DecidableEq I] (n : ℕ+) (a b : Matrix I I compatible_residues) :
    pow_100 n (a * b) = pow_100 n a * pow_100 n b :=
  Matrix.map_mul (f := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp compatible_residues.subtype)

variable {K : Ground_1}

theorem smooth_mollifier_commutator_deriv_bound (e : Algebraic_1 →+* ℂ) {k : Equ_100} (r : ThetaLevelHypotheses k →* compatible_group_actions K) (c : ThetaLevelHypotheses k →* ThetaLevelHypotheses k) (hr : BasedComparisonFamily e r)
    (hc : theta_endomorphism_condition c) (s : ThetaLevelHypotheses k) (x : Algebraic_1) (hx : IsCM_1 x) : r (c s) x = r s x := by
  obtain ⟨y, hy⟩ := hx
  have h : e (r s y) = starRingEnd ℂ (e (r s x)) := hy (e.comp (r s : Algebraic_1 →+* Algebraic_1))
  apply e.injective
  calc e (r (c s) x) = (c s).1 (e x) := hr _ _
    _ = starRingEnd ℂ (s.1 (starRingEnd ℂ (e x))) := hc _ _
    _ = starRingEnd ℂ (e (r s y)) := by rw [← hy e, hr]
    _ = e (r s x) := by rw [h, Complex.conj_conj]

theorem exi_110 {A : AbelianVariety_1 K} {g : ℕ} (Φ : DifferentialGeneratingSystem A g) (e : Algebraic_1 →+* ℂ) {k : Equ_100} (r : ThetaLevelHypotheses k →* compatible_group_actions K)
    (c : ThetaLevelHypotheses k →* ThetaLevelHypotheses k) (hr : BasedComparisonFamily e r) (hc : theta_endomorphism_condition c) (n : ℕ+) (p : power_series_order_ideal g → ZMod n)
    (hP : ∀ s : compatible_group_actions K, (∀ x, IsCM_1 x → s x = x) → arithmeticAction_1 s (Φ.t n (ofAdd p)) = Φ.t n (ofAdd p)) (s : ThetaLevelHypotheses k) :
    pow_100 n ((Φ.L.exi_108 r).ρ (c s)) *ᵥ p = pow_100 n ((Φ.L.exi_108 r).ρ s) *ᵥ p := by
  have hu : ∀ x, IsCM_1 x → ((r s)⁻¹ * r (c s)) x = x := fun x hx => by
    rw [AlgEquiv.mul_apply, smooth_mollifier_commutator_deriv_bound e r c hr hc s x hx, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  have h1 : pow_100 n (Φ.L.ρ ((r s)⁻¹ * r (c s))) *ᵥ p = p := by
    have h := hP _ hu
    rw [Φ.law] at h
    exact ofAdd.injective ((Φ.exists_intertwining_endomorphism n).1 h)
  show pow_100 n (Φ.L.ρ (r (c s))) *ᵥ p = pow_100 n (Φ.L.ρ (r s)) *ᵥ p
  conv_lhs => rw [← mul_inv_cancel_left (r s) (r (c s))]
  rw [map_mul, reduce_matrix_mul_1, ← Matrix.mulVec_mulVec, h1]

def thi_100 (K : Ground_1) : Over.mk (specMap_1 (algebraMap K Algebraic_1)) ⟶ Over.mk (specMap_1 (RingHom.id K)) :=
  Over.homMk (specMap_1 (algebraMap K Algebraic_1)) (by simp [specMap_1])

theorem frame_precomposition_injective {A : AbelianVariety_1 K} : Function.Injective fun P : A.FieldValuedPoint (RingHom.id K) => thi_100 K ≫ P := by
  intro P Q h
  haveI : Epi (specMap_1 (algebraMap K Algebraic_1)) := Flat.epi_of_flat_of_surjective _
  have h' : specMap_1 (algebraMap K Algebraic_1) ≫ P.left = specMap_1 (algebraMap K Algebraic_1) ≫ Q.left :=
    congrArg CommaMorphism.left h
  exact Over.OverMorphism.ext ((cancel_epi _).1 h')

theorem arithmetic_action_base_point {A : AbelianVariety_1 K} (s : compatible_group_actions K) (P : A.FieldValuedPoint (RingHom.id K)) : arithmeticAction_1 s (thi_100 K ≫ P) = thi_100 K ≫ P := by
  unfold arithmeticAction_1
  rw [← Category.assoc]
  congr 1
  ext
  simp only [Over.comp_left, Over.homMk_left, thi_100, specMap_1, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)

theorem finite_order_base_change {A : AbelianVariety_1 K} (P : A.FieldValuedPoint (RingHom.id K)) (h : IsOfFinOrder P) :
    IsOfFinOrder (thi_100 K ≫ P) := by
  obtain ⟨n, hn, h_mem_1963⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [← MonObj.comp_pow, h_mem_1963, MonObj.comp_one]⟩

end TorsionPoints_1.P.ModularGeometry

open AbelianSetting_1 CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative in
theorem TorsionPoints_1.P.torsion_points_arithmetic_scheme_condition : TorsionPoints_1.arithmetic_scheme_condition_3 := by
  unfold TorsionPoints_1.arithmetic_scheme_condition_3 TorsionPoints_1.RelationTerm
  intro K _ A _ e g Φ k r c X Y hr hc hXY ht
  obtain ⟨m, hm⟩ : ∃ m : ℕ+, (m : ℕ) = X.factorial := ⟨⟨X.factorial, Nat.factorial_pos X⟩, rfl⟩
  obtain ⟨N, lie_103, hNX, hN⟩ := ht m
  have key : ∀ P : TorsionPoints_1.TranslatedThresholdFamily A, (∀ s : TorsionPoints_1.compatible_group_actions K, (∀ x, TorsionPoints_1.IsCM_1 x → s x = x) → TorsionPoints_1.arithmeticAction_1 s P = P) → ∀ n : ℕ+,
      P ^ (n : ℕ) = 1 → ∃ p, Φ.t n (ofAdd p) = P ∧
        ∀ s, TorsionPoints_1.pow_100 n ((Φ.L.exi_108 r).ρ (c s)) *ᵥ p = TorsionPoints_1.pow_100 n ((Φ.L.exi_108 r).ρ s) *ᵥ p := by
    intro P hfix n hn
    obtain ⟨p, hp⟩ := MonoidHom.mem_range.1 (((Φ.exists_intertwining_endomorphism n).2 P).2 hn)
    have hp' : Φ.t n (ofAdd (toAdd p)) = P := by simpa using hp
    exact ⟨toAdd p, hp', TorsionPoints_1.P.ModularGeometry.exi_110 Φ e r c hr hc n _ (fun s hs => by rw [hp']; exact hfix s hs)⟩
  have hS : {P : TorsionPoints_1.TranslatedThresholdFamily A | IsOfFinOrder P ∧ ∀ s : TorsionPoints_1.compatible_group_actions K, (∀ x, TorsionPoints_1.IsCM_1 x → s x = x) → TorsionPoints_1.arithmeticAction_1 s P = P} ⊆
      (fun p => Φ.t m (ofAdd p)) ''
        ↑(Fintype.piFinset fun _ : SiegelGeometry.power_series_order_ideal g => Finset.univ.filter fun x : ZMod m => N • x = 0) := by
    rintro P ⟨hf, hfix⟩
    obtain ⟨n0, form_nonneg_of_mem⟩ : ∃ n0 : ℕ+, (n0 : ℕ) = orderOf P := ⟨⟨orderOf P, hf.orderOf_pos⟩, rfl⟩
    obtain ⟨p0, hp0, height_cons_one_le_sum⟩ := key P hfix n0 (by rw [form_nonneg_of_mem]; exact pow_orderOf_eq_one P)
    obtain ⟨is_compatible_lie_extension, h_loc_19828, h_loc_2595, h0⟩ := ht n0
    have hP0 : P ^ is_compatible_lie_extension = 1 := by rw [← hp0, ← map_pow, ← ofAdd_nsmul, h0 p0 height_cons_one_le_sum, ofAdd_zero, map_one]
    obtain ⟨j, hj⟩ := Nat.dvd_factorial h_loc_19828 h_loc_2595
    obtain ⟨p, hp, wed_100⟩ := key P hfix m (by rw [hm, hj, pow_mul, hP0, one_pow])
    refine ⟨p, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩), hp⟩
    have := congrFun (hN p wed_100) i
    simpa using this
  have nor_101 : ((Fintype.piFinset fun _ : SiegelGeometry.power_series_order_ideal g => Finset.univ.filter fun x : ZMod m => N • x = 0).card : ℕ∞) ≤ Y := by
    have : (Fintype.piFinset fun _ : SiegelGeometry.power_series_order_ideal g => Finset.univ.filter fun x : ZMod m => N • x = 0).card ≤
        N ^ Fintype.card (SiegelGeometry.power_series_order_ideal g) := by
      rw [Fintype.card_piFinset, ← Finset.card_univ]
      refine Finset.prod_le_pow_card _ _ _ fun _ _ => ?_
      convert IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod m) lie_103 using 2
    exact_mod_cast this.trans ((Nat.pow_le_pow_left hNX _).trans hXY)
  have h1 : {P : TorsionPoints_1.TranslatedThresholdFamily A | IsOfFinOrder P ∧ ∀ s : TorsionPoints_1.compatible_group_actions K, (∀ x, TorsionPoints_1.IsCM_1 x → s x = x) → TorsionPoints_1.arithmeticAction_1 s P = P}.encard
      ≤ Y :=
    (Set.encard_le_encard hS).trans ((Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard]; exact nor_101))
  refine ⟨h1, le_trans ?_ h1⟩
  have hinj : Set.InjOn (fun P : A.FieldValuedPoint (RingHom.id K) => TorsionPoints_1.P.ModularGeometry.thi_100 K ≫ P) {P | IsOfFinOrder P} :=
    fun _ _ _ _ h => TorsionPoints_1.P.ModularGeometry.frame_precomposition_injective h
  rw [← hinj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨P, hP, rfl⟩
  exact ⟨TorsionPoints_1.P.ModularGeometry.finite_order_base_change P hP, fun s _ => TorsionPoints_1.P.ModularGeometry.arithmetic_action_base_point s P⟩
