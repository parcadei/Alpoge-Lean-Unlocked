module
public import P.DirectionalValuationBoundOfTop_M16101

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.equivariant_radial_contraction_condition
open MvPolynomial w_arith.V.EffectiveForm_1 Matrix TrivSqZeroExt

section Laws
variable {𝒞 : Cone} {g : ℕ} (𝓗 : ConePolynomialSystem 𝒞 g) {S S' : Type} [CommRing S] [CommRing S']

theorem aeval_comp_alg_hom {σ : Type} (h : S →+* S') (x : σ → S) (P : MvPolynomial σ ℤ) :
    aeval (h ∘ x) P = h (aeval x P) := by
  simp only [aeval_def]
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem map_conjugate_dual_list (h : S →+* S') (x v : 𝒞.θ ⊕ 𝒞.η → S) (a e e') :
    𝓗.conjugate_dual_list_criterion (h ∘ x) a (h ∘ v) e e' = h (𝓗.conjugate_dual_list_criterion x a v e e') := by
  simp [ConePolynomialSystem.conjugate_dual_list_criterion, aeval_comp_alg_hom, map_sum]

theorem translate_comp_hom (h : S →+* S') (x : 𝒞.θ ⊕ 𝒞.η → S) (E₀ e j) :
    𝓗.exists_torsion_scalar_translate (h ∘ x) E₀ e j = h (𝓗.exists_torsion_scalar_translate x E₀ e j) := aeval_comp_alg_hom h x _

theorem dual_pairing_sum_smul {ι : Type} (s : Finset ι) (x : 𝒞.θ ⊕ 𝒞.η → S) (c : ι → S) (w : ι → 𝒞.θ ⊕ 𝒞.η → S)
    (a e e') : 𝓗.conjugate_dual_list_criterion x a (fun l => ∑ i ∈ s, c i * w i l) e e' = ∑ i ∈ s, c i * 𝓗.conjugate_dual_list_criterion x a (w i) e e' := by
  simp only [ConePolynomialSystem.conjugate_dual_list_criterion, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem dual_list_criterion_smul (x v : 𝒞.θ ⊕ 𝒞.η → S) (r : S) (a e e') :
    𝓗.conjugate_dual_list_criterion x a (fun l => r * v l) e e' = r * 𝓗.conjugate_dual_list_criterion x a v e e' := by
  simp only [ConePolynomialSystem.conjugate_dual_list_criterion, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem tangent_condition_map (h : S →+* S') {x v : 𝒞.θ ⊕ 𝒞.η → S} (H : 𝓗.sum_indexed_coordinate_pair_condition x v) :
    𝓗.sum_indexed_coordinate_pair_condition (h ∘ x) (h ∘ v) := by
  intro a e e'
  obtain ⟨h₁, h₂, h₃⟩ := H a e e'
  refine ⟨by rw [map_conjugate_dual_list, map_conjugate_dual_list, h₁], fun b => ?_, fun E₀ => ?_⟩
  · simp only [map_conjugate_dual_list, Function.comp_apply]
    simpa only [map_mul, map_pow] using congrArg h (h₂ b)
  · simp only [map_conjugate_dual_list, translate_comp_hom, aeval_comp_alg_hom]
    simpa only [map_mul, map_sum] using congrArg h (h₃ E₀)

theorem tangent_condition_of_map (h : S →+* S') (hh : Function.Injective h) {x v : 𝒞.θ ⊕ 𝒞.η → S}
    (H : 𝓗.sum_indexed_coordinate_pair_condition (h ∘ x) (h ∘ v)) : 𝓗.sum_indexed_coordinate_pair_condition x v := by
  intro a e e'
  obtain ⟨h₁, h₂, h₃⟩ := H a e e'
  refine ⟨hh (by rwa [map_conjugate_dual_list, map_conjugate_dual_list] at h₁), fun b => hh ?_, fun E₀ => hh ?_⟩
  · rw [map_mul, map_mul, map_pow, map_pow]
    simpa only [map_conjugate_dual_list, Function.comp_apply] using h₂ b
  · rw [map_mul, map_sum]
    simp only [map_mul]
    simpa only [map_conjugate_dual_list, translate_comp_hom, aeval_comp_alg_hom] using h₃ E₀

theorem polynomial_condition_linear_combination {ι : Type} (s : Finset ι) {x : 𝒞.θ ⊕ 𝒞.η → S} (c : ι → S) (w : ι → 𝒞.θ ⊕ 𝒞.η → S)
    (H : ∀ i ∈ s, 𝓗.sum_indexed_coordinate_pair_condition x (w i)) : 𝓗.sum_indexed_coordinate_pair_condition x fun l => ∑ i ∈ s, c i * w i l := by
  intro a e e'
  simp only [dual_pairing_sum_smul]
  refine ⟨Finset.sum_congr rfl fun i hi => by rw [(H i hi a e e').1], fun b => ?_, fun E₀ => ?_⟩
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by linear_combination c i * (H i hi a e e').2.1 b
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := (H i hi a e e').2.2 E₀
    calc aeval x (𝓗.D E₀) * (c i * 𝓗.conjugate_dual_list_criterion x a (w i) e e')
        = c i * (aeval x (𝓗.D E₀) * 𝓗.conjugate_dual_list_criterion x a (w i) e e') := by ring
      _ = ∑ j, c i * (𝓗.exists_torsion_scalar_translate x E₀ e j * 𝓗.conjugate_dual_list_criterion x a (w i) (E₀ j) e') := by rw [h, Finset.mul_sum]
      _ = _ := Finset.sum_congr rfl fun j _ => by ring

theorem tangent_condition_of_smul {F : Type} [Field F] {x v : 𝒞.θ ⊕ 𝒞.η → F} {r : F} (hr : r ≠ 0)
    (H : 𝓗.sum_indexed_coordinate_pair_condition x fun l => r * v l) : 𝓗.sum_indexed_coordinate_pair_condition x v := by
  intro a e e'
  obtain ⟨h₁, h₂, h₃⟩ := H a e e'
  simp only [dual_list_criterion_smul] at h₁ h₂ h₃
  refine ⟨mul_left_cancel₀ hr h₁, fun b => mul_left_cancel₀ hr ?_, fun E₀ => mul_left_cancel₀ hr ?_⟩
  · linear_combination h₂ b
  · rw [Finset.mul_sum]
    have hs : ∑ j, r * (𝓗.exists_torsion_scalar_translate x E₀ e j * 𝓗.conjugate_dual_list_criterion x a v (E₀ j) e') =
        ∑ j, 𝓗.exists_torsion_scalar_translate x E₀ e j * (r * 𝓗.conjugate_dual_list_criterion x a v (E₀ j) e') :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hs]
    linear_combination h₃ E₀

end Laws

section Dual
variable {σ S B L : Type} [CommRing S] [CommRing B] [CommRing L]

def directional_evaluation_hom (x v : σ → S) : MvPolynomial σ ℤ →+* TrivSqZeroExt S S :=
  (aeval fun l => inl (x l) + inr (v l) : MvPolynomial σ ℤ →ₐ[ℤ] TrivSqZeroExt S S).toRingHom

theorem fst_dual_eval_eq_aeval (x v : σ → S) (P : MvPolynomial σ ℤ) : (directional_evaluation_hom x v P).fst = aeval x P := by
  have h : (fstHom ℤ S S).comp (aeval fun l => inl (x l) + inr (v l)) = aeval x :=
    MvPolynomial.algHom_ext fun l => by simp
  exact DFunLike.congr_fun h P

theorem dual_eval_snd [Fintype σ] [DecidableEq σ] (x v : σ → S) (P : MvPolynomial σ ℤ) :
    (directional_evaluation_hom x v P).snd = ∑ l, v l * aeval x (pderiv l P) := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [directional_evaluation_hom]
  | add p q hp hq => simp only [map_add, snd_add, hp, hq, Finset.sum_add_distrib, mul_add]
  | mul_X p l hp =>
    have h₁ : (directional_evaluation_hom x v (X l)).fst = x l := by simp [directional_evaluation_hom]
    have h₂ : (directional_evaluation_hom x v (X l)).snd = v l := by simp [directional_evaluation_hom]
    rw [map_mul, snd_mul, hp, h₁, h₂, fst_dual_eval_eq_aeval]
    have hs : ∀ m, v m * aeval x (pderiv m (p * X l)) =
        v m * aeval x (pderiv m p) * x l + if m = l then v l * aeval x p else 0 := by
      intro m
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : m = l
      · subst h
        simp
        ring
      · simp [Pi.single_apply, Ne.symm h, h]
        ring
    simp only [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul,
      smul_eq_mul, op_smul_eq_mul]
    ring

def derivation_square_zero_lift {R : Type} [CommRing R] [Algebra R L] (h : B →+* L) (d : Derivation R L L) :
    B →+* TrivSqZeroExt L L where
  toFun b := inl (h b) + inr (d (h b))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Derivation.leibniz, smul_eq_mul, op_smul_eq_mul]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext
    · simp
    · simp

theorem snd_eq_sum_partial_mul {ι : Type} [Fintype ι] [DecidableEq ι] [inst : Algebra ℤ B] {f : ι → B} {W : B}
    (DifferentialGeneratingSystem : valuation_level_condition.ScaledCoordinateDerivations ℤ f W) (ψ : B →+* TrivSqZeroExt L L) (b : B) :
    (ψ W).fst * (ψ b).snd = ∑ i, (ψ (DifferentialGeneratingSystem.part i b)).fst * (ψ (f i)).snd := by
  obtain rfl : inst = Ring.toIntAlgebra B := Subsingleton.elim _ _
  letI : Algebra B L := ((fstHom ℤ L L).toRingHom.comp ψ).toAlgebra
  let δ : B →+ L := { toFun := fun b => (ψ b).snd, map_zero' := by simp, map_add' := fun a b => by simp }
  let D : Derivation ℤ B L := Derivation.mk' δ.toIntLinearMap fun a b => by
    simp [δ, snd_mul, Algebra.smul_def, RingHom.algebraMap_toAlgebra, op_smul_eq_mul]
    ring
  have key := congrArg D.liftKaehlerDifferential (DifferentialGeneratingSystem.expand b)
  simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, Algebra.smul_def,
    RingHom.algebraMap_toAlgebra] at key
  simpa [D, δ] using key

end Dual

theorem polynomial_specialization_12 : homogeneous_opposite_map_criterion := by
  intro g M s T R U _ _ _ hU hgen F _ _ x hx v wed_100
  obtain ⟨α, hα⟩ := hx.2
  obtain ⟨n, b, hn, hΔ⟩ := (hU α).2
  have h_ne_zero_285 : aeval x (T.cone.Δ α) ≠ 0 := by
    rw [hΔ, map_nsmul, nsmul_eq_mul]
    refine mul_ne_zero ?_ hα.ne_zero
    exact_mod_cast (Nat.pos_of_dvd_of_pos hn (pow_pos (Nat.factorial_pos s) b)).ne'
  obtain ⟨k, f, E, h_loc_18103, -, q, hq⟩ := T.exists_product_dvd_delta α
  have h_ne_zero_1263 : aeval x (T.ch k) ≠ 0 := fun h => h_ne_zero_285 (by rw [hq]; simp [h])
  have hWx : aeval x (T.cone.W f) ≠ 0 := fun h => h_ne_zero_285 (by rw [hq]; simp [h])
  set u : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ := C (T.N₀ : ℤ) * T.ch k with hu
  have h_loc_24253 : aeval x u ≠ 0 := by
    have hC : aeval x (C (T.N₀ : ℤ) : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) = (T.N₀ : F) := by simp
    rw [hu, map_mul, hC]
    exact mul_ne_zero (by exact_mod_cast T.initial_index_pos.ne') h_ne_zero_1263
  let ι := algebraMap T.cone.generated_field_subalgebra (T.cone.polynomial_aux_type u)
  let DifferentialGeneratingSystem : valuation_level_condition.ScaledCoordinateDerivations ℤ (fun s => ι (T.cone.coordinate_ring_quotient_mk (X (.inl (T.index_equiv_3.symm (T.frame_equiv f s))))))
      (ι (T.cone.coordinate_ring_quotient_mk (T.cone.W f))) := T.univariate_coordinate_grading T.N₀ dvd_rfl k f h_loc_18103
  have hI : ∀ G ∈ T.cone.I, directional_evaluation_hom x v G = 0 := fun G hG => by
    ext
    · rw [fst_dual_eval_eq_aeval, hx.1 G hG]
      rfl
    · rw [dual_eval_snd]
      exact wed_100 G hG
  let h_loc_16503 : T.cone.generated_field_subalgebra →+* TrivSqZeroExt F F := Ideal.Quotient.lift T.cone.I (directional_evaluation_hom x v) hI
  have h_integrable_36 : IsUnit (h_loc_16503 (T.cone.coordinate_ring_quotient_mk u)) := by
    rw [isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
    simpa [h_loc_16503, fst_dual_eval_eq_aeval] using h_loc_24253
  let ψ : T.cone.polynomial_aux_type u →+* TrivSqZeroExt F F := IsLocalization.Away.lift (T.cone.coordinate_ring_quotient_mk u) h_integrable_36
  have hψ : ∀ P, ψ (ι (T.cone.coordinate_ring_quotient_mk P)) = directional_evaluation_hom x v P := fun P => by
    simp [ψ, h_loc_16503, ι, IsLocalization.Away.lift_eq]
  let φ : T.cone.polynomial_aux_type u →+* F := (fstHom ℤ F F).toRingHom.comp ψ
  have hφ : ∀ P, φ (ι (T.cone.coordinate_ring_quotient_mk P)) = aeval x P := fun P => by
    simp [φ, hψ, fst_dual_eval_eq_aeval]
  have h_mem_2123 : ∀ G ∈ T.cone.I, T.ρ G = 0 := fun G hG => by
    rw [← RingHom.mem_ker, T.evaluation_identity_1]
    exact hG
  let ρ₀ : T.cone.generated_field_subalgebra →+* relative_polynomial g := Ideal.Quotient.lift T.cone.I T.ρ h_mem_2123
  have h_le_1312 : Function.Injective ρ₀ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, ← T.evaluation_identity_1]
    exact ha
  have h_loc_20264 : IsUnit (ρ₀ (T.cone.coordinate_ring_quotient_mk u)) := by
    rw [isUnit_iff_ne_zero]
    intro h
    have hmem : u ∈ T.cone.I := (Ideal.Quotient.eq_zero_iff_mem).mp (h_le_1312 (h.trans (map_zero ρ₀).symm))
    have hch : T.ρ (T.ch k) ≠ 0 := fun h' => T.polynomial_ne_zero_1 k (by rw [← T.evaluation_identity_1]; exact h')
    have hN : (T.N₀ : relative_polynomial g) ≠ 0 := by
      rw [← map_natCast (algebraMap ℚ (relative_polynomial g))]
      exact (map_ne_zero _).mpr (by exact_mod_cast T.initial_index_pos.ne')
    have h_loc_7930 := h_mem_2123 u hmem
    rw [hu, map_mul, show T.ρ (C (T.N₀ : ℤ)) = (T.N₀ : relative_polynomial g) by simp] at h_loc_7930
    exact mul_ne_zero hN hch h_loc_7930
  let ρ₁ : T.cone.polynomial_aux_type u →+* relative_polynomial g := IsLocalization.Away.lift (T.cone.coordinate_ring_quotient_mk u) h_loc_20264
  have h_le_7006 : ∀ P, ρ₁ (ι (T.cone.coordinate_ring_quotient_mk P)) = T.ρ P := fun P => by
    simp [ρ₁, ρ₀, ι, IsLocalization.Away.lift_eq]
  have h_loc_21259 : ∀ a, ρ₁ (ι a) = ρ₀ a := fun a => IsLocalization.Away.lift_eq _ _ a
  have hinj : Function.Injective ρ₁ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S := T.cone.polynomial_aux_type u) (Submonoid.powers (T.cone.coordinate_ring_quotient_mk u)) y
    dsimp only at hy ⊢
    have h := congrArg ρ₁ (IsLocalization.mk'_spec (T.cone.polynomial_aux_type u) a s)
    rw [map_mul, hy, zero_mul, h_loc_21259, eq_comm, ← map_zero ρ₀] at h
    rw [h_le_1312 h, IsLocalization.mk'_zero]
  let h_loc_15748 : polynomial_grid g → T.cone.θ ⊕ T.cone.η := fun i => .inl (T.index_equiv_3.symm (T.frame_equiv f i))
  let wt : polynomial_grid g → T.cone.θ ⊕ T.cone.η → relative_polynomial g := fun i l => ρ₁ (DifferentialGeneratingSystem.part i (ι (T.cone.coordinate_ring_quotient_mk (X l))))
  let invariant_form_period : polynomial_grid g → T.cone.θ ⊕ T.cone.η → relative_polynomial g := fun t l => grid_derivation_2 g t (T.ρ (X l))
  let coordinate_relation_set : Matrix (polynomial_grid g) (polynomial_grid g) (relative_polynomial g) := Matrix.of fun i t => invariant_form_period t (h_loc_15748 i)
  have hgexp : ∀ t l, T.ρ (T.cone.W f) * invariant_form_period t l = ∑ i, wt i l * coordinate_relation_set i t := by
    intro t l
    have h := snd_eq_sum_partial_mul DifferentialGeneratingSystem (derivation_square_zero_lift ρ₁ (grid_derivation_2 g t)) (ι (T.cone.coordinate_ring_quotient_mk (X l)))
    simp only [derivation_square_zero_lift, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, fst_add, snd_add, fst_inl, fst_inr,
      snd_inl, snd_inr, add_zero, zero_add, h_le_7006] at h
    exact h
  have blo_104 : coordinate_relation_set.det ≠ 0 := by
    intro h0
    have h_loc_2086 : w_arith.AnalyticHypotheses.holomorphic_subalgebra.complement_jacobian (fun s => theta_constant M (T.frame_equiv f s)) = 0 := by
      apply IsFractionRing.injective (polynomial_index_space_1 g) (relative_polynomial g)
      rw [map_zero, ← h0, w_arith.AnalyticHypotheses.holomorphic_subalgebra.complement_jacobian, RingHom.map_det]
      congr 1
      ext i t
      simp [coordinate_relation_set, invariant_form_period, h_loc_15748, grid_derivation_2, T.map_X_inl, w_arith.AnalyticHypotheses.Derivation.square_zero_lift_algebra_map]
    apply h_loc_18103
    rw [← T.evaluation_identity_1, RingHom.mem_ker, T.map_cone_weight, frame_index, combine_polynomial_indices, h_loc_2086]
    simp
  have hwt : ∀ i, wt i = fun l => ∑ t, (T.ρ (T.cone.W f) * coordinate_relation_set⁻¹ t i) * invariant_form_period t l := by
    intro i
    funext l
    have hinv : coordinate_relation_set * coordinate_relation_set⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr blo_104)
    calc wt i l = ∑ j, wt j l * (coordinate_relation_set * coordinate_relation_set⁻¹) j i := by simp [hinv, Matrix.one_apply]
      _ = ∑ t, (∑ j, wt j l * coordinate_relation_set j t) * coordinate_relation_set⁻¹ t i := by
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := Finset.sum_congr rfl fun t _ => by rw [← hgexp t l]; ring
  have hB : ∀ i, (framed_cone_polynomial_condition T R U).sum_indexed_coordinate_pair_condition (fun l => ι (T.cone.coordinate_ring_quotient_mk (X l)))
      fun l => DifferentialGeneratingSystem.part i (ι (T.cone.coordinate_ring_quotient_mk (X l))) := by
    intro i
    refine tangent_condition_of_map _ ρ₁ hinj ?_
    have e₁ : (ρ₁ ∘ fun l => ι (T.cone.coordinate_ring_quotient_mk (X l))) = fun l => T.ρ (X l) := funext fun l => h_le_7006 _
    have e₂ : (ρ₁ ∘ fun l => DifferentialGeneratingSystem.part i (ι (T.cone.coordinate_ring_quotient_mk (X l)))) = wt i := rfl
    rw [e₁, e₂, hwt i]
    exact polynomial_condition_linear_combination _ _ _ _ fun t _ => hgen t
  have hx' : (φ ∘ fun l => ι (T.cone.coordinate_ring_quotient_mk (X l))) = x := funext fun l => by simp [hφ]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (fun l => aeval x (T.cone.W f) * v l) =
      fun l => ∑ i, v (h_loc_15748 i) * φ (DifferentialGeneratingSystem.part i (ι (T.cone.coordinate_ring_quotient_mk (X l)))) := by
    funext l
    have h := snd_eq_sum_partial_mul DifferentialGeneratingSystem ψ (ι (T.cone.coordinate_ring_quotient_mk (X l)))
    have h₂ : ∀ l, (directional_evaluation_hom x v (X l)).snd = v l := fun l => by simp [directional_evaluation_hom]
    simp only [hψ, fst_dual_eval_eq_aeval, h₂] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine tangent_condition_of_smul _ hWx ?_
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
  refine polynomial_condition_linear_combination _ _ _ _ fun i _ => ?_
  have := tangent_condition_map _ φ (hB i)
  rwa [hx'] at this

end w_arith.AbelianHeights_1.GradedOperatorExpansion.equivariant_radial_contraction_condition
