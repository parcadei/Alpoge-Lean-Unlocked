module
public import P.ExistsJointModularModel_M48907

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.MatrixImplicationChain

namespace MatrixImplicationChain

theorem derivation_span_vanishes_on_subfield {K : Type} [Field K] [CharZero K] {s : Set (Derivation ℚ K K)} {x : K}
    (hs : ∀ d ∈ s, d x = 0) {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K s) : d x = 0 := by
  induction hd using Submodule.span_induction with
  | mem d h => exact hs d h
  | zero => simp
  | add d e _ _ hd he => simp [hd, he]
  | smul c d _ hd => simp [hd]

theorem exists_derivation_witness {K L : Type} [Field K] [CharZero K] [Field L] (ι : K →+* L) (wronskian : polynomial_reduction_condition)
    {r : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ] (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (hx : derivations_and_finite_family_condition v x) (y : τ → L) (hy : y ≠ 0) :
    ∃ (m : ℕ) (a : Fin m → Fin r), ∑ b, y b * ι (exists_eventual_affine_exponent (v ∘ a) (x b)) ≠ 0 := by
  obtain ⟨m, a, dif_105⟩ := wronskian K r τ v x hx
  set M : Matrix τ τ K := Matrix.of fun b l => exists_eventual_affine_exponent (v ∘ a b) (x l) with h_arg_5284
  have hM : (ι.mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero ι).mpr dif_105
  have eva_108 : Matrix.mulVec (ι.mapMatrix M) y ≠ 0 := by
    intro h
    apply hy
    apply Matrix.mulVec_injective_of_det_ne_zero hM
    rw [h, Matrix.mulVec_zero]
  obtain ⟨b, hb⟩ := Function.ne_iff.mp eva_108
  refine ⟨m b, a b, fun h => hb ?_⟩
  simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, h_arg_5284, Matrix.of_apply,
    Pi.zero_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end MatrixImplicationChain

theorem mvpoly_relation_holds : field_extension_of_theta_locus := by
  intro commuting span wronskian independent small order 𝒮 X Φ r v lam homogeneous_pred hΦ wed_100 h_loc_24452
  by_contra hno
  obtain ⟨v', hme_109, hlo_136, hcomm⟩ := commuting 𝒮 X r v wed_100
  have h_subset_23 : ∀ Φ', X.PrimePowerFiberScaling Φ' → Φ ⊆ Φ' → X.derivation_bound_condition Φ' v' (-lam) :=
    fun Φ' h₁ h₂ => span 𝒮 X Φ' r v v' (-lam) wed_100.1 hlo_136 (h_loc_24452 Φ' h₁ h₂)
  have h_le_5983 : ¬ X.genus_indexed_derivation_family_condition v' := by
    rintro ⟨b, t, hb, ht, h_loc_5765⟩
    refine hno ⟨b, t, hb, ht, fun a k => ?_⟩
    refine MatrixImplicationChain.derivation_span_vanishes_on_subfield (s := Set.range v') ?_ ?_
    · rintro d ⟨c, rfl⟩
      exact h_loc_5765 c k
    · rw [hlo_136]
      exact Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨t, exc_101, hind⟩ := independent 𝒮 X r v' hme_109 h_le_5983
  obtain ⟨H, hH⟩ := order 𝒮 X (r + 1) t exc_101
  obtain ⟨k, y, hy0, h_arg_14433, h_mem_816⟩ := small 𝒮 X r v' t (⌈H / lam⌉₊ + 1) hme_109 hcomm
  have hk : 0 < k := Nat.pos_of_ne_zero (by
    rintro rfl
    exact hy0 (funext fun b => (b 0).elim0))
  classical
  have hex : ∃ m, ∃ a : Fin m → Fin r, ∑ b, y b * X.ι (exists_eventual_affine_exponent (v' ∘ a) (exists_joint_modular_model t b)) ≠ 0 :=
    MatrixImplicationChain.exists_derivation_witness X.ι wronskian v' (exists_joint_modular_model t) (hind k) y hy0
  have hm : (Nat.find hex : ℝ) * lam ≤ k * H := hH Φ r k (Nat.find hex) v' lam y hΦ hme_109 h_subset_23 h_arg_14433
    (fun j hj a => by
      by_contra h
      exact Nat.find_min hex hj ⟨a, h⟩)
    (Nat.find_spec hex)
  have h_loc_2316 : (⌈H / lam⌉₊ + 1) * k ≤ Nat.find hex := by
    by_contra h
    obtain ⟨a, ha⟩ := Nat.find_spec hex
    exact ha (h_mem_816 _ (not_le.mp h) a)
  have h_loc_5677 : ((⌈H / lam⌉₊ : ℝ) + 1) * k ≤ Nat.find hex := by exact_mod_cast h_loc_2316
  have hA : H < ((⌈H / lam⌉₊ : ℝ) + 1) * lam := by
    have h := Nat.le_ceil (H / lam)
    rw [div_le_iff₀ homogeneous_pred] at h
    nlinarith
  have h_loc_23798 : (0 : ℝ) < k := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_right h_loc_5677 homogeneous_pred.le, mul_lt_mul_of_pos_left hA h_loc_23798]

end w_arith.V.weighted_order_bound.MatrixImplicationChain
