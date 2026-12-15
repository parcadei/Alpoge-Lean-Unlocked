module
public import P.EllipticLocalBound_M81770
public import P.ProjectiveMatrixDescent_M59614
public import P.ExistsNumberFieldCubeRoot_M42048
public import P.FinitePlaceValuationNatCastLeOne_M26054
public import P.GaloisActionMul_M09967
public import P.ExistsEmbeddingTensorRetraction_M23022

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module Matrix WeierstrassCurve
open scoped MatrixGroups
open Corollaries_1.WeierstrassModel_2

private theorem log_and_pow_le_of_degree_bound (p : ℕ) (hp : weierstrass_degree_bound_1 ≤ p) :
    1000 ≤ log p ∧ (2 : ℝ) ^ 200 ≤ p := by
  have h1 : 2 ^ 2000 ≤ weierstrass_degree_bound_1 :=
    weierstrass_degree_bound_eq_index_1 ▸ two_pow_le_weierstrass_index 160 (by norm_num)
  have h2 : (2 : ℝ) ^ 2000 ≤ p := by exact_mod_cast le_trans h1 hp
  have h3 : (2 : ℝ) ^ 200 ≤ p := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h2
  refine ⟨?_, h3⟩
  have h := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h
  linarith

open Classical in
private theorem torsion_basis_galois_representation {F : Type} [Field F] [NumberField F] (h_loc_17789 : torsion_basis_product_formula)
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (hΔ : W.Δ ≠ 0) (hp3 : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W) (he : torsion_basis_condition_1 W p e)
    (r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p))
    (hr : ∀ σ v, galois_action_on_points W σ (e v) = e ((r σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v))
    (hidx : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex r.range ≤ 60) :
    ∃ K : IntermediateField F (AlgebraicClosure F), FiniteDimensional F K ∧ finrank F K ≤ 60 ∧
      ∀ σ ∈ K.fixingSubgroup, ∀ T : weierstrass_representation_space W, p • T = 0 →
        galois_action_on_points W σ T ∈ AddSubgroup.zmultiples T := by
  obtain ⟨L, h_finite_129, -, hL⟩ := w_arith.Variants_1.is_surjective_mod_prime.weierstrass_reduction h_loc_17789 F W p hΔ hp3
  set N := (Subgroup.center (GL (Fin 2) (ZMod p))).subgroupOf r.range with hN
  set q := (QuotientGroup.mk' N).comp r.rangeRestrict with hq
  have exists_det_difference_representation : ∀ σ, σ ∈ q.ker ↔ r σ ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
    intro σ
    rw [MonoidHom.mem_ker, hq, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, hN, Subgroup.mem_subgroupOf, MonoidHom.coe_rangeRestrict]
  have h_loc_13970 : L.fixingSubgroup ≤ q.ker := by
    intro σ hσ
    rw [exists_det_difference_representation]
    have hfix := (hL σ).1 hσ
    have h1 : r σ = 1 := by
      refine Units.ext (Matrix.toLin'.injective (LinearMap.ext fun v => ?_))
      apply he.1
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Units.val_one, Matrix.one_mulVec, ← hr]
      apply hfix
      rw [← map_nsmul, prime_smul_pair_eq_zero, map_zero]
    rw [h1]
    exact Subgroup.one_mem _
  have hopen : IsOpen (q.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) :=
    Subgroup.isOpen_mono h_loc_13970 L.fixingSubgroup_isOpen
  let H : ClosedSubgroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
    ⟨q.ker, Subgroup.isClosed_of_isOpen _ hopen⟩
  have hfix : (IntermediateField.fixedField H.toSubgroup).fixingSubgroup = q.ker :=
    InfiniteGalois.fixingSubgroup_fixedField H
  have hfin : FiniteDimensional F (IntermediateField.fixedField H.toSubgroup) :=
    (InfiniteGalois.isOpen_iff_finite _).1 (hfix ▸ hopen)
  refine ⟨_, hfin, ?_, fun σ hσ T hT => ?_⟩
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, hfix, Subgroup.index_ker]
    have : Finite (↥r.range ⧸ N) := inferInstance
    calc Nat.card q.range ≤ Nat.card (↥r.range ⧸ N) := Subgroup.card_le_card_group _
      _ = (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex r.range := rfl
      _ ≤ 60 := hidx
  · rw [hfix, exists_det_difference_representation] at hσ
    obtain ⟨μ, hμ⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hσ
    obtain ⟨v, rfl⟩ := he.2 T hT
    refine galois_matrix_action W p e σ (r σ) (hr σ) v μ ?_
    rw [← hμ]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, scalar_apply, diagonal_apply]

theorem dedekind_model_bound : weierstrass_height_hypothesis := by
  classical
  intro h_loc_17789 differential_condition h_loc_18474 h_loc_16116 hIn h_mem_2328 hTS hSc h_le_7064 h_loc_24474 F _ _ W p hΔ hp h_loc_6340 hpd h_loc_15676
  obtain ⟨hL, h_le_1434⟩ := log_and_pow_le_of_degree_bound p h_loc_6340
  have hh : 0 ≤ ht (jInv_1 W) := by unfold ht; positivity
  have coefficient_norm_4 : 1 ≤ log p := by linarith
  have period_coordinates_2 : log p ^ 3 ≤ log p ^ 21 := pow_le_pow_right₀ coefficient_norm_4 (by norm_num)
  have h_le_2234 : log p ≤ log p ^ 3 := le_self_pow₀ coefficient_norm_4 (by norm_num)
  have h_loc_2213 : 1 ≤ log p ^ 3 := one_le_pow₀ coefficient_norm_4
  have exponential_coordinates : 1000 * log p ^ 3 ≤ log p ^ 4 := by
    rw [pow_succ]
    exact mul_comm (log p ^ 3) 1000 ▸ mul_le_mul_of_nonneg_left hL (by positivity)
  have hp2 : (2 : ℝ) ^ 200 ≥ 2000 := by norm_num
  have hpr : (2 : ℝ) / (p + 1) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h_loc_18042 : 2 / ((p : ℝ) + 1) * ht (jInv_1 W) ≤ 1 / 1000 * ht (jInv_1 W) :=
    mul_le_mul_of_nonneg_right hpr hh
  have h_loc_14774 : (1 : ℝ) / p ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h_loc_408 : 1 / (p : ℝ) * ht (jInv_1 W) ≤ 1 / 1000 * ht (jInv_1 W) :=
    mul_le_mul_of_nonneg_right h_loc_14774 hh
  have five_le_prime_1 : 5 ≤ p := by
    have : (5 : ℝ) ≤ p := by linarith
    exact_mod_cast this
  have h_loc_23654 := h_loc_24474 F W p hΔ hp h_loc_6340 hpd h_loc_15676
  have hL2 : log p ^ 2 ≤ log p ^ 3 := pow_le_pow_right₀ coefficient_norm_4 (by norm_num)
  by_cases hc : W.c₄ = 0 ∨ W.c₆ = 0
  · exact Or.inl (height_special_j_le_log_pow W p hΔ h_le_1434 hc)
  push Not at hc
  obtain ⟨hlo_110, h_loc_21023⟩ := hc
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, -⟩ := h_loc_17789 F W p hΔ (by omega)
  obtain ⟨r, hr⟩ := dedekind_curve_hypothesis_holds F W p e he
  set G := r.range with h_loc_7129
  have hG : ∀ σ, ∃ g ∈ G, ∀ v, galois_action_on_points W σ (e v) = e (g.1 *ᵥ v) :=
    fun σ => ⟨r σ, ⟨σ, rfl⟩, hr σ⟩
  have hG' : ∀ g ∈ G, ∃ σ, ∀ v, galois_action_on_points W σ (e v) = e (g.1 *ᵥ v) := by
    rintro g ⟨σ, rfl⟩
    exact ⟨σ, hr σ⟩
  obtain ⟨h_arg_5122, h_arg_13710, h_arg_6411⟩ := h_mem_2328 F W p hΔ hlo_110 h_loc_21023 hp five_le_prime_1
  have theta : (ht (jInv_1 W) ≤ log p ^ 21 ∨ elliptic_prime_power_condition W p (if p % 3 = 2 then 2 else 10)) →
      (p % 3 = 1 → ht (jInv_1 W) ≤ log p ^ 3 ∨
        weierstrass_prime_weight W p 3 ≤ 59 * (ht (jInv_1 W) / 5000 + log p ^ 3)) →
      ht (jInv_1 W) ≤ log p ^ 21 ∨
        logarithmicRadical_1 (jInv_1 W / 1728) ≤ 47 / 48 * ht (jInv_1 W) + log p ^ 4 := by
    have hp3 : p % 3 ≠ 2 → p % 3 = 1 := by
      intro h2
      have h0 : p % 3 ≠ 0 := fun h0 => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h0)
        omega
      omega
    rintro (h1 | h1) h3
    · exact Or.inl h1
    · by_cases h_loc_7850 : p % 3 = 2
      · simp only [h_loc_7850, ↓reduceIte] at h1
        have := h_arg_13710 h1
        right; linarith
      · simp only [h_loc_7850, ↓reduceIte] at h1
        rcases h3 (hp3 h_loc_7850) with h4 | h4
        · exact Or.inl (h4.trans period_coordinates_2)
        · have := h_arg_6411 h1
          right; linarith
  by_cases height_ratio_le : p ∣ Nat.card G
  · rcases differential_condition p G height_ratio_le with ⟨v, height_cons_one_le_sum, wed_100⟩ | special_linear
    · obtain ⟨h_loc_3358, hTs⟩ := galois_orbit_of_torsion_vector W p e he G hG v height_cons_one_le_sum wed_100
      have hE : ∀ k, k = 2 ∨ k = 3 → ht (jInv_1 W) ≤ log p ^ 3 ∨
          weierstrass_prime_weight W p k ≤ ((({e v} : Finset (weierstrass_representation_space W)).card : ℕ) : ℝ) *
            (ht (jInv_1 W) / 5000 + log p ^ 3) := fun k hk =>
        large_prime_exceptional_case h_loc_17789 h_loc_16116 hIn W p k {e v} hΔ hlo_110 h_loc_21023 hp h_loc_6340 hk (by simp [h_loc_3358])
          (fun τ _ _ => ⟨e v, by simp, hTs τ⟩)
      rcases hE 2 (Or.inl rfl) with h2 | h2
      · exact Or.inl (h2.trans period_coordinates_2)
      rcases hE 3 (Or.inr rfl) with h3 | h3
      · exact Or.inl (h3.trans period_coordinates_2)
      simp only [Finset.card_singleton, Nat.cast_one, one_mul] at h2 h3
      right; linarith
    · exfalso
      apply h_loc_15676
      refine ⟨e, he, fun g => ?_⟩
      obtain ⟨σ, hσ⟩ := hG' _ (special_linear g)
      exact ⟨σ, fun v => by simpa using hσ v⟩
  · rcases h_loc_18474 p G five_le_prime_1 height_ratio_le with ⟨J, hJt, h_loc_12285, blo_104⟩ | ⟨hidx, -⟩
    · by_cases commuting_matrix_polynomial_relation : ∃ a : ZMod p, a ^ 2 + J.det = 0
      · obtain ⟨a, ha⟩ := commuting_matrix_polynomial_relation
        obtain ⟨T, h_loc_3358, pol_110, h_mem_894, combined_bound_eq⟩ := galois_torsion_subgroup_bound W p five_le_prime_1 e he G hG J hJt h_loc_12285 blo_104 a ha
        refine theta (hTS F W p T hΔ hp h_loc_6340 (by omega) h_loc_3358 pol_110 h_mem_894) fun _ => ?_
        rcases large_prime_exceptional_case h_loc_17789 h_loc_16116 hIn W p 3 {T 0} hΔ hlo_110 h_loc_21023 hp h_loc_6340 (Or.inr rfl)
          (by simp [h_loc_3358]) (fun τ h3 _ => ⟨T 0, by simp, combined_bound_eq τ h3⟩) with h4 | h4
        · exact Or.inl h4
        · simp only [Finset.card_singleton, Nat.cast_one, one_mul] at h4
          right; linarith
      · push Not at commuting_matrix_polynomial_relation
        rcases h_le_7064 F W p hΔ hp h_loc_6340 (by omega) (galois_action_torsion_matrix W p e he G hG J hJt blo_104 commuting_matrix_polynomial_relation)
          with h1 | h1
        · exact Or.inl h1
        · have e1 : (23 / 24 + 1 / (p : ℝ)) * ht (jInv_1 W) =
              23 / 24 * ht (jInv_1 W) + 1 / p * ht (jInv_1 W) := by ring
          right; linarith
    · exfalso
      have h_le_2297 : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ≤ 60 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
        omega
      obtain ⟨K, h_finite_71, h_le_1885, hKs⟩ := torsion_basis_galois_representation h_loc_17789 W p hΔ (by omega) e he r hr h_le_2297
      have h_le_7115 : 20 ≤ p := by
        have : (20 : ℝ) ≤ p := by linarith
        exact_mod_cast this
      have h_loc_21698 := hSc F W p K hΔ hp h_le_7115 h_finite_71 hKs
      have hK : 12 * finrank F K * finrank ℚ F ≤ 12 * 60 * finrank ℚ F :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h_le_1885)
      omega

end Corollaries_1
