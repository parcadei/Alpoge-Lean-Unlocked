module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.Core_M99929
public import P.GaloisFieldMeasureCondition_M09036
public import P.AbsNormEqPowAndDegreeBounds_M16074
public import P.BoundOfGaloisAction_M48304

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace RingOfIntegers_4

def semilinear_degree_transfer (p : PadicComplexValuation L) (τ : L ≃ₐ[ℚ] L) : PadicComplexValuation L :=
  ⟨⟨p.1.P, p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)⟩, p.2⟩

theorem semilinear_transfer_apply (p : PadicComplexValuation L) (τ : L ≃ₐ[ℚ] L) (a : 𝓞 L) : (semilinear_degree_transfer p τ).1.ι a = p.1.ι (τ • a) := rfl

theorem conjugate_ideal_eq_ker (p : PadicComplexValuation L) (τ : L ≃ₐ[ℚ] L) :
    (semilinear_degree_transfer p τ).1.pol_102 = RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) := rfl

theorem card_quotient_kernel_galois (p : PadicComplexValuation L) (τ : L ≃ₐ[ℚ] L) :
    Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Nat.card (𝓞 L ⧸ (semilinear_degree_transfer p τ).1.pol_102) := by
  have hr : (semilinear_degree_transfer p τ).1.ι.range = p.1.ι.range := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨τ • x, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨τ⁻¹ • x, ?_⟩
      rw [semilinear_transfer_apply, smul_inv_smul]
  calc Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Nat.card p.1.ι.range :=
        Nat.card_congr (RingHom.quotientKerEquivRange p.1.ι).toEquiv
    _ = Nat.card (semilinear_degree_transfer p τ).1.ι.range := (congrArg (fun S : Subring (prime_field_alg_closure (semilinear_degree_transfer p τ).1.P) => Nat.card S) hr).symm
    _ = Nat.card (𝓞 L ⧸ (semilinear_degree_transfer p τ).1.pol_102) :=
        (Nat.card_congr (RingHom.quotientKerEquivRange (semilinear_degree_transfer p τ).1.ι).toEquiv).symm

theorem conjugate_ne_negative_int (σ : L ≃ₐ[ℚ] L) {a : 𝓞 L} (ha : ∀ n : ℤ, a = (n : 𝓞 L) → 0 ≤ n) (n : ℤ)
    (hn : n < 0) : σ • a ≠ (n : 𝓞 L) := by
  intro h
  have h_loc_5199 : σ • ((n : ℤ) : 𝓞 L) = (n : 𝓞 L) := map_intCast (MulSemiringAction.toRingHom _ _ σ) n
  rw [← h_loc_5199] at h
  have := ha n (MulAction.injective σ h)
  omega

theorem residue_equality_of_equal_kernels (p : PadicComplexValuation L) {τ τ' : L ≃ₐ[ℚ] L}
    (exists_det_difference_representation : RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')))
    {a b : 𝓞 L} (h : p.1.ι (τ' • a) = p.1.ι (τ' • b)) : p.1.ι (τ • a) = p.1.ι (τ • b) := by
  have h1 : a - b ∈ RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) :=
    (RingHom.sub_mem_ker_iff (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))).2 h
  rw [← exists_det_difference_representation] at h1
  exact (RingHom.sub_mem_ker_iff (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ))).1 h1

theorem abs_norm_semilinear_transfer_le (E : BlowupSequenceOpenCover L) (τ : L ≃ₐ[ℚ] L) :
    (Ideal.absNorm (semilinear_degree_transfer E.p τ).1.pol_102 : ℝ) ≤ E.Z := by
  obtain ⟨hN, -, hfd⟩ := Quantitative_1.subspace_bound_condition.abs_norm_eq_pow_and_degree_bounds (semilinear_degree_transfer E.p τ)
  have hd : Module.finrank ℚ L = Fintype.card E.w.D := Module.finrank_eq_card_basis E.w.b
  have hP1 : (1 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast E.p.1.P.2.one_lt.le
  rw [hN]
  push_cast
  calc ((E.p.1.P : ℕ) : ℝ) ^ prime_ideal_index L (semilinear_degree_transfer E.p τ).1.P (semilinear_degree_transfer E.p τ).1.pol_102
      ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_right₀ hP1 (hd ▸ hfd)
    _ ≤ E.Z := E.pow_le

theorem prime_le_witt_height (E : BlowupSequenceOpenCover L) : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
  have hd : Module.finrank ℚ L = Fintype.card E.w.D := Module.finrank_eq_card_basis E.w.b
  have hP1 : (1 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast E.p.1.P.2.one_lt.le
  have h_loc_9470 : 1 ≤ Fintype.card E.w.D := by rw [← hd]; exact Module.finrank_pos
  calc ((E.p.1.P : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_right₀ hP1 h_loc_9470
    _ ≤ E.Z := E.pow_le

theorem small_pow_le_height (E : BlowupSequenceOpenCover L) {k : ℕ} (hk : k ≤ 10) : E.w.extension_set_of_finset ^ k ≤ E.Z := by
  have hc1 : 1 ≤ E.w.extension_set_of_finset := (EquivariantRadialContraction.bound_of_galois_action E.w.radial_contraction 1).one_le
  exact le_trans (pow_le_pow_right₀ hc1 hk) E.extension_set_le

theorem height_bounds_of_affine_relation (E : BlowupSequenceOpenCover L) (hE : E.AffineRelationSystem 1) : 1 ≤ E.Z ∧ E.Z ≤ E.sc.T := by
  refine ⟨le_trans (by norm_num) E.number_field_measure_eq, ?_⟩
  simpa using hE.2.1

theorem exi_117 {D : Type} [Fintype D] (b : Module.Basis D ℤ (𝓞 L)) {c Z : ℝ} (hb : ResidueRepresentativeBound b c)
    (h_loc_5869 : c ^ 3 ≤ Z) {𝔞 : Ideal (𝓞 L)} (depth_mul_dist_le : 𝔞 ≠ ⊥) (hN : (Ideal.absNorm 𝔞 : ℝ) ≤ Z ^ 2) (x : 𝓞 L) :
    ∃ y : 𝓞 L, y - x ∈ 𝔞 ∧ NumberField.house (y : L) ≤ Z ^ 3 := by
  obtain ⟨rep, hrep, h_arg_4139⟩ := hb.differential_cover_transform depth_mul_dist_le
  have hd : Fintype.card D = Module.finrank ℚ L := by
    rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank]
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card D := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  have hc1 : 1 ≤ c := hb.one_le
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm 𝔞 := by
    have : Ideal.absNorm 𝔞 ≠ 0 := (Ideal.absNorm_eq_zero_iff (I := 𝔞)).not.2 depth_mul_dist_le
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have scaled_root_bound : (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ Z ^ 2 := by
    calc (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ (Ideal.absNorm 𝔞 : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hN1
          rw [div_le_one (by linarith)]; exact exists_normalized_moment_derivative
      _ ≤ Z ^ 2 := by rw [Real.rpow_one]; exact hN
  refine ⟨rep (Ideal.Quotient.mk 𝔞 x), Ideal.Quotient.eq.1 (hrep _), ?_⟩
  calc NumberField.house ((rep (Ideal.Quotient.mk 𝔞 x) : 𝓞 L) : L)
      ≤ c ^ 2 * basis_coordinate_size b (rep (Ideal.Quotient.mk 𝔞 x)) := hb.house_le_basis_coordinate_size _
    _ ≤ c ^ 2 * (c * Z ^ 2) := by
        gcongr
        exact (h_arg_4139 _).trans (mul_le_mul_of_nonneg_left scaled_root_bound (by linarith))
    _ = c ^ 3 * Z ^ 2 := by ring
    _ ≤ Z * Z ^ 2 := by gcongr
    _ = Z ^ 3 := by ring

end RingOfIntegers_4

open RingOfIntegers_4

theorem conjugate_kernel_equality : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ τ τ' : L ≃ₐ[ℚ] L,
    RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c₀ v₁ : C) (ul : C → 𝓞 L),
      ul c₀ = 0 ∧ ul v₁ = 1 ∧ Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) = Fintype.card C ∧
      (Fintype.card C : ℝ) ≤ E.sc.T ∧ Function.Injective (fun v => E.p.1.ι (τ • ul v)) ∧
      Function.Injective (fun v => E.p.1.ι (τ' • ul v)) ∧
      (∀ v (n : ℤ), n < 0 → τ • ul v ≠ (n : 𝓞 L)) ∧ (∀ v (n : ℤ), n < 0 → τ' • ul v ≠ (n : 𝓞 L)) ∧
      ∀ v, NumberField.house (ul v : L) ≤ E.sc.T ^ 62 := by
  classical
  refine ⟨1, fun E hE τ τ' exists_det_difference_representation => ?_⟩
  have hb := EquivariantRadialContraction.bound_of_galois_action E.w.radial_contraction 1
  obtain ⟨C, hC, c₀, ul, h0, hinj, hsurj, hcard, -, h_loc_2879, hneg⟩ := Quantitative_1.subspace_bound_condition.exists_injective_residue_lifts _ hb (semilinear_degree_transfer E.p τ)
  obtain ⟨v₁, hv₁⟩ := hsurj 1
  rw [map_one] at hv₁
  obtain ⟨map_zeta_ratio, hZT⟩ := height_bounds_of_affine_relation E hE
  have pol_110 : 1 ≤ E.sc.T := le_trans map_zeta_ratio hZT
  let h_loc_594 : C → 𝓞 L := Function.update ul v₁ 1
  have hι : ∀ v, (semilinear_degree_transfer E.p τ).1.ι (h_loc_594 v) = (semilinear_degree_transfer E.p τ).1.ι (ul v) := by
    intro v
    by_cases wed_100 : v = v₁
    · subst wed_100
      simp only [h_loc_594, Function.update_self, hv₁, map_one]
    · simp only [h_loc_594, Function.update_of_ne wed_100]
  have hc₀ : c₀ ≠ v₁ := by
    intro h
    rw [← h, h0, map_zero] at hv₁
    exact zero_ne_one hv₁
  have h_inj_67 : Function.Injective (fun v => E.p.1.ι (τ • h_loc_594 v)) := by
    intro v w hvw
    have h' : (semilinear_degree_transfer E.p τ).1.ι (h_loc_594 v) = (semilinear_degree_transfer E.p τ).1.ι (h_loc_594 w) := hvw
    rw [hι, hι] at h'
    exact hinj h'
  have hnn : ∀ v (n : ℤ), h_loc_594 v = (n : 𝓞 L) → 0 ≤ n := by
    intro v n hn
    by_cases wed_100 : v = v₁
    · subst wed_100
      simp only [h_loc_594, Function.update_self] at hn
      have : n = 1 := by exact_mod_cast hn.symm
      omega
    · simp only [h_loc_594, Function.update_of_ne wed_100] at hn
      exact hneg v n hn
  have h_loc_16043 : (Fintype.card C : ℝ) ≤ E.Z := by
    rw [hcard]; exact abs_norm_semilinear_transfer_le E τ
  refine ⟨C, hC, inferInstance, c₀, v₁, h_loc_594, ?_, ?_, ?_, le_trans h_loc_16043 hZT, h_inj_67, ?_, ?_, ?_, ?_⟩
  · simp only [h_loc_594, Function.update_of_ne hc₀, h0]
  · simp only [h_loc_594, Function.update_self]
  · rw [card_quotient_kernel_galois E.p τ, hcard, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  · intro v w hvw
    exact h_inj_67 (residue_equality_of_equal_kernels E.p exists_det_difference_representation hvw)
  · exact fun v n hn => conjugate_ne_negative_int τ (hnn v) n hn
  · exact fun v n hn => conjugate_ne_negative_int τ' (hnn v) n hn
  · intro v
    have hZ2 : E.Z ^ 2 ≤ E.sc.T ^ 62 :=
      le_trans (pow_le_pow_left₀ (by linarith) hZT 2) (pow_le_pow_right₀ pol_110 (by norm_num))
    by_cases wed_100 : v = v₁
    · subst wed_100
      simp only [h_loc_594, Function.update_self]
      have h1 : NumberField.house (((1 : 𝓞 L) : L)) = 1 := by
        simpa using NumberField.house_intCast (K := L) (1 : ℤ)
      rw [h1]
      exact one_le_pow₀ pol_110
    · simp only [h_loc_594, Function.update_of_ne wed_100]
      calc NumberField.house (ul v : L) ≤ E.w.extension_set_of_finset ^ 5 * ((E.p.1.P : ℕ) : ℝ) := h_loc_2879 v
        _ ≤ E.Z * E.Z := mul_le_mul (small_pow_le_height E (by norm_num)) (prime_le_witt_height E) (by positivity)
            (by linarith)
        _ = E.Z ^ 2 := by ring
        _ ≤ E.sc.T ^ 62 := hZ2

theorem distinct_kernel_bound : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ τ τ' : L ≃ₐ[ℚ] L,
    RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) ≠
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ v : 𝓞 L, E.p.1.ι (τ • v) = 0 ∧ E.p.1.ι (τ' • v) = 1 ∧ NumberField.house (v : L) ≤ E.sc.T ^ 62 := by
  refine ⟨1, fun E hE τ τ' exists_det_difference_representation => ?_⟩
  have hb := EquivariantRadialContraction.bound_of_galois_action E.w.radial_contraction 1
  obtain ⟨map_zeta_ratio, hZT⟩ := height_bounds_of_affine_relation E hE
  have pol_110 : 1 ≤ E.sc.T := le_trans map_zeta_ratio hZT
  have hmax : ∀ σ : L ≃ₐ[ℚ] L, (semilinear_degree_transfer E.p σ).1.pol_102.IsMaximal := fun σ =>
    (ker_maximal_and_lies_over ((semilinear_degree_transfer E.p σ).1.P : ℕ) (semilinear_degree_transfer E.p σ).1.ι).1
  have hbot : ∀ σ : L ≃ₐ[ℚ] L, (semilinear_degree_transfer E.p σ).1.pol_102 ≠ ⊥ := by
    intro σ h
    have hmem : (((semilinear_degree_transfer E.p σ).1.P : ℕ) : 𝓞 L) ∈ (semilinear_degree_transfer E.p σ).1.pol_102 := prime_mem_ker _
    rw [h, Ideal.mem_bot] at hmem
    exact (semilinear_degree_transfer E.p σ).1.P.2.ne_zero (by exact_mod_cast hmem)
  have eva_108 : (semilinear_degree_transfer E.p τ).1.pol_102 ≠ (semilinear_degree_transfer E.p τ').1.pol_102 := by
    rw [conjugate_ideal_eq_ker, conjugate_ideal_eq_ker]; exact exists_det_difference_representation
  have htop := (hmax τ).coprime_of_ne (hmax τ') eva_108
  have h_loc_6630 : (1 : 𝓞 L) ∈ (semilinear_degree_transfer E.p τ).1.pol_102 ⊔ (semilinear_degree_transfer E.p τ').1.pol_102 := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb', hab⟩ := Submodule.mem_sup.1 h_loc_6630
  have h_ne_152 : (semilinear_degree_transfer E.p τ).1.pol_102 * (semilinear_degree_transfer E.p τ').1.pol_102 ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨hbot τ, hbot τ'⟩
  have hN : (Ideal.absNorm ((semilinear_degree_transfer E.p τ).1.pol_102 * (semilinear_degree_transfer E.p τ').1.pol_102) : ℝ) ≤ E.Z ^ 2 := by
    rw [map_mul]; push_cast
    rw [pow_two]
    exact mul_le_mul (abs_norm_semilinear_transfer_le E τ) (abs_norm_semilinear_transfer_le E τ') (by positivity) (by linarith)
  obtain ⟨y, hya, hy⟩ := exi_117 _ hb (small_pow_le_height E (by norm_num)) h_ne_152 hN a
  have h_le_3549 : (semilinear_degree_transfer E.p τ).1.pol_102 * (semilinear_degree_transfer E.p τ').1.pol_102 ≤ (semilinear_degree_transfer E.p τ).1.pol_102 :=
    Ideal.mul_le_inf.trans inf_le_left
  have h_loc_10168 : (semilinear_degree_transfer E.p τ).1.pol_102 * (semilinear_degree_transfer E.p τ').1.pol_102 ≤ (semilinear_degree_transfer E.p τ').1.pol_102 :=
    Ideal.mul_le_inf.trans inf_le_right
  have hy1 : y - a ∈ (semilinear_degree_transfer E.p τ).1.pol_102 := h_le_3549 hya
  have hy2 : y - a ∈ (semilinear_degree_transfer E.p τ').1.pol_102 := h_loc_10168 hya
  refine ⟨y, ?_, ?_, ?_⟩
  · have polynomial_descent_of_dehomogenization : y ∈ RingHom.ker (semilinear_degree_transfer E.p τ).1.ι := by
      have h := (semilinear_degree_transfer E.p τ).1.pol_102.add_mem hy1 ha
      rwa [sub_add_cancel] at h
    rw [← semilinear_transfer_apply]
    exact RingHom.mem_ker.1 polynomial_descent_of_dehomogenization
  · have analytic_polynomial_condition_of_special_linear : (semilinear_degree_transfer E.p τ').1.ι b = 0 := RingHom.mem_ker.1 (show b ∈ RingHom.ker (semilinear_degree_transfer E.p τ').1.ι from hb')
    have h_loc_6756 : (semilinear_degree_transfer E.p τ').1.ι y = (semilinear_degree_transfer E.p τ').1.ι a :=
      (RingHom.sub_mem_ker_iff (semilinear_degree_transfer E.p τ').1.ι).1 hy2
    have hab' := congrArg (semilinear_degree_transfer E.p τ').1.ι hab
    rw [map_add, analytic_polynomial_condition_of_special_linear, add_zero, map_one] at hab'
    exact (semilinear_transfer_apply E.p τ' y).symm.trans (h_loc_6756.trans hab')
  · calc NumberField.house (y : L) ≤ E.Z ^ 3 := hy
      _ ≤ E.sc.T ^ 3 := pow_le_pow_left₀ (by linarith) hZT 3
      _ ≤ E.sc.T ^ 62 := pow_le_pow_right₀ pol_110 (by norm_num)

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
