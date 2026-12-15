module
public import P.ResidueFourierCoefficient_M33339
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open UpperHalfPlane Matrix CongruenceSubgroup EisensteinSeries ModularForm Filter Complex
open scoped MatrixGroups Manifold

namespace exists_eisenstein_series

variable {N : ℕ}

def congruence_lattice (N : ℕ) (a : Fin 2 → ZMod N) : Set (Fin 2 → ℤ) :=
  {v | (↑) ∘ v = a}

def residue_matrix_action (a : Fin 2 → ZMod N) (M : Matrix (Fin 2) (Fin 2) ℤ) : Fin 2 → ZMod N :=
  a ᵥ* M.map (Int.castRingHom (ZMod N))

lemma vec_mul_mem_residue_class {a : Fin 2 → ZMod N} {v : Fin 2 → ℤ} (wed_100 : v ∈ congruence_lattice N a)
    (M : Matrix (Fin 2) (Fin 2) ℤ) : v ᵥ* M ∈ congruence_lattice N (residue_matrix_action a M) := by
  change (↑) ∘ (v ᵥ* M) = a ᵥ* M.map (Int.castRingHom (ZMod N))
  ext i
  have hv' : (fun j => ((v j : ℤ) : ZMod N)) = a := wed_100
  have := (Int.castRingHom (ZMod N)).map_vecMul M v i
  rw [← hv']
  simpa [Function.comp_def] using this

lemma residue_action_mul (a : Fin 2 → ZMod N) (M M' : Matrix (Fin 2) (Fin 2) ℤ) :
    residue_matrix_action (residue_matrix_action a M) M' = residue_matrix_action a (M * M') := by
  simp only [residue_matrix_action, vecMul_vecMul, Matrix.map_mul]

lemma residue_action_one_1 (a : Fin 2 → ZMod N) : residue_matrix_action a 1 = a := by
  simp [residue_matrix_action]

lemma residue_action_gamma (a : Fin 2 → ZMod N) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ(N)) :
    residue_matrix_action a γ = a := by
  rw [Gamma_mem] at hγ
  obtain ⟨h_loc_19828, hei_103, hlo_156, h_loc_5274⟩ := hγ
  have h : (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod N)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h_loc_19828, hei_103, hlo_156, h_loc_5274]
  rw [residue_matrix_action, h, vecMul_one]

lemma modular_matrix_mul_inverse (γ : SL(2, ℤ)) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [Matrix.mul_adjugate]

lemma coe_inv_mul_eq_one (γ : SL(2, ℤ)) :
    ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [Matrix.adjugate_mul]

def residue_class_equiv (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    congruence_lattice N a ≃ congruence_lattice N (residue_matrix_action a γ) where
  toFun v := ⟨v.1 ᵥ* γ, vec_mul_mem_residue_class v.2 γ⟩
  invFun v := ⟨v.1 ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ), by
      have := vec_mul_mem_residue_class v.2 ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
      rwa [residue_action_mul, modular_matrix_mul_inverse, residue_action_one_1] at this⟩
  left_inv v := by
    apply Subtype.ext
    change (v.1 ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = v.1
    rw [vecMul_vecMul, modular_matrix_mul_inverse, vecMul_one]
  right_inv v := by
    apply Subtype.ext
    change (v.1 ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ) = v.1
    rw [vecMul_vecMul, coe_inv_mul_eq_one, vecMul_one]

lemma coe_residue_reindex (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (v : congruence_lattice N a) :
    (residue_class_equiv a γ v : Fin 2 → ℤ) = v.1 ᵥ* γ := rfl

noncomputable def residue_eisenstein_series (a : Fin 2 → ZMod N) (k : ℤ) (z : ℍ) : ℂ :=
  ∑' x : congruence_lattice N a, eisSummand k x z

lemma slash_residue_eisenstein (a : Fin 2 → ZMod N) (k : ℤ) (γ : SL(2, ℤ)) :
    residue_eisenstein_series a k ∣[k] γ = residue_eisenstein_series (residue_matrix_action a γ) k := by
  ext1 z
  simp_rw [SL_slash_apply, _root_.zpow_neg,
    mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero _ <| denom_ne_zero _ z),
    residue_eisenstein_series, eisSummand_SL2_apply, tsum_mul_left, mul_comm (_ ^ k)]
  congr 1
  rw [← (residue_class_equiv a γ).tsum_eq (eisSummand k · z)]
  simp only [coe_residue_reindex]

noncomputable def eisenstein_slash_form (a : Fin 2 → ZMod N) (k : ℤ) : SlashInvariantForm (Gamma N) k where
  toFun := residue_eisenstein_series a k
  slash_action_eq' A hA := by
    obtain ⟨A, (hA : A ∈ Γ(N)), rfl⟩ := hA
    simp [SpecialLinearGroup.mapGL, ← SL_slash, slash_residue_eisenstein, residue_action_gamma a hA]

lemma eisenstein_function_apply (a : Fin 2 → ZMod N) (k : ℤ) (z : ℍ) :
    eisenstein_slash_form a k z = residue_eisenstein_series a k z := rfl

lemma tendsto_eisenstein_partial_sums {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    TendstoLocallyUniformly (fun (s : Finset (congruence_lattice N a)) ↦ (∑ x ∈ s, eisSummand k x ·))
      (residue_eisenstein_series a k ·) Filter.atTop := by
  have hk' : (2 : ℝ) < k := by norm_cast
  have primrec_rel_parity_cases : Summable fun x : congruence_lattice N a ↦ ‖x.val‖ ^ (-k) :=
    mod_cast (summable_one_div_norm_rpow hk').subtype (· ∈ congruence_lattice N a)
  simp only [tendstoLocallyUniformly_iff_forall_isCompact, residue_eisenstein_series]
  intro K hK
  obtain ⟨A, B, hB, h_arg_13177⟩ := subset_verticalStrip_of_isCompact hK
  refine (tendstoUniformlyOn_tsum (hu := primrec_rel_parity_cases.mul_left <| r ⟨⟨A, B⟩, hB⟩ ^ (-k : ℝ))
    (fun p z hz ↦ ?_)).mono h_arg_13177
  simpa only [eisSummand, one_div, ← _root_.zpow_neg, norm_zpow, ← Real.rpow_intCast,
    Int.cast_neg] using summand_bound_of_mem_verticalStrip (by positivity) p hB hz

lemma tendsto_eisenstein_complex_sums {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    TendstoLocallyUniformlyOn (fun (s : Finset (congruence_lattice N a)) ↦
      ↑ₕ(fun (z : ℍ) ↦ ∑ x ∈ s, eisSummand k x z)) (↑ₕ(eisenstein_slash_form a k))
          Filter.atTop {z : ℂ | 0 < z.im} := by
  rw [← upperHalfPlaneSet, ← UpperHalfPlane.range_coe, ← Set.image_univ]
  apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _ (OpenPartialHomeomorph.continuousOn_symm _)
  · simp only [Set.top_eq_univ, tendstoLocallyUniformlyOn_univ]
    exact tendsto_eisenstein_partial_sums hk a
  · simp only [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, Set.top_eq_univ,
      Set.mapsTo_range_iff, Set.mem_univ, forall_const]

theorem mdiff_eisenstein_series {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    MDiff (eisenstein_slash_form a k) := by
  intro τ
  suffices DifferentiableAt ℂ (↑ₕeisenstein_slash_form a k) τ.1 by
    convert!
      MDifferentiableAt.comp τ (DifferentiableAt.mdifferentiableAt this) τ.mdifferentiable_coe
    exact funext fun z ↦ (comp_ofComplex (eisenstein_slash_form a k) z).symm
  refine DifferentiableOn.differentiableAt ?_ (isOpen_upperHalfPlaneSet.mem_nhds τ.2)
  exact (tendsto_eisenstein_complex_sums hk a).differentiableOn
    (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum
    fun _ _ ↦ eisSummand_extension_differentiableOn _ _) isOpen_upperHalfPlaneSet

lemma norm_eisenstein_le_tsum (a : Fin 2 → ZMod N) {k : ℤ} (hk : 3 ≤ k) (z : ℍ) :
    ‖residue_eisenstein_series a k z‖ ≤ ∑' (x : Fin 2 → ℤ), ‖eisSummand k x z‖ :=
  le_trans (norm_tsum_le_tsum_norm ((summable_norm_eisSummand hk z).subtype _))
    (Summable.tsum_subtype_le (fun (x : Fin 2 → ℤ) ↦ ‖(eisSummand k x z)‖) _ (fun _ ↦ norm_nonneg _)
      (summable_norm_eisSummand hk z))

theorem bounded_at_infty_slash_eisenstein [NeZero N] (a : Fin 2 → ZMod N) {k : ℤ}
    (hk : 3 ≤ k) (A : SL(2, ℤ)) : IsBoundedAtImInfty (eisenstein_slash_form a k ∣[k] A) := by
  simp_rw [UpperHalfPlane.isBoundedAtImInfty_iff, eisenstein_slash_form] at *
  refine ⟨∑'(x : Fin 2 → ℤ), r ⟨⟨N, 2⟩, Nat.ofNat_pos⟩ ^ (-k) * ‖x‖ ^ (-k), 2, ?_⟩
  intro z hz
  obtain ⟨n, hn⟩ := (ModularGroup_T_zpow_mem_verticalStrip z (NeZero.pos N))
  rw [SlashInvariantForm.coe_mk, slash_residue_eisenstein, ← eisenstein_function_apply,
    ← SlashInvariantForm.T_zpow_width_invariant N k n (eisenstein_slash_form (residue_matrix_action a A) k) z]
  apply le_trans (norm_eisenstein_le_tsum (residue_matrix_action a A) hk _)
  have hk' : (2 : ℝ) < k := by norm_cast
  apply (summable_norm_eisSummand hk _).tsum_le_tsum _
  · exact_mod_cast (summable_one_div_norm_rpow hk').mul_left <| r ⟨⟨N, 2⟩, Nat.ofNat_pos⟩ ^ (-k)
  · intro x
    simp_rw [eisSummand, norm_zpow]
    exact_mod_cast
      summand_bound_of_mem_verticalStrip (lt_trans two_pos hk').le x two_pos
      (verticalStrip_anti_right N hz hn)

noncomputable def eisenstein_modular_form [NeZero N] {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    ModularForm Γ(N) k where
  toFun := eisenstein_slash_form a k
  slash_action_eq' := (eisenstein_slash_form a k).slash_action_eq'
  holo' := mdiff_eisenstein_series hk a
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    exact fun γ _ ↦ bounded_at_infty_slash_eisenstein a hk γ

end exists_eisenstein_series

open exists_eisenstein_series in
theorem eisenstein_series_exists : exists_eisenstein_series := by
  intro p k _ hk a
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ^ k ≠ 0 := by
    apply pow_ne_zero
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨((2 * (Real.pi : ℂ) * Complex.I) ^ k)⁻¹ • eisenstein_modular_form hk' a, fun τ => ?_⟩
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  change ∑' x : congruence_lattice p a, eisSummand k x τ = _
  rw [tsum_subtype (congruence_lattice p a) (fun v => eisSummand k v τ)]
  refine tsum_congr fun v => ?_
  by_cases wed_100 : (fun i => (v i : ZMod p)) = a
  · simp [Set.indicator_of_mem (show v ∈ congruence_lattice p a from wed_100), wed_100]
  · simp [Set.indicator_of_notMem (show v ∉ congruence_lattice p a from wed_100), wed_100]

end w_arith.Variants_1.is_surjective_mod_prime
