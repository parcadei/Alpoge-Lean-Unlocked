module
public import P.FinitePlaceValuationNatCastLeOne_M68946
public import P.ExistsScaledBasisBound_M27579
public import P.ExistsModularBoundInBall_M56538
public import P.Value_M26443

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain AbcStatement_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

open compatible_sections_subring in
theorem LocalFrameFamily.exists_uniform_local_frame_exponent (m d : ℕ) : ∃ c : ℕ,
    ∀ (Φ : Type) [Finite Φ] (n D B k : ℕ) (Ω : Type) (F K : Ω → Type) [∀ o, Field (F o)] [∀ o, NumberField (F o)]
      [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] (J : Ω → ℝ) (S : ∀ o, LocalFrameFamily (F o) (K o) Φ)
      (E : ∀ o, Submodule (F o) (K o)) (b : ∀ o, Fin m → K o) (C₀ : ℝ), n * D ≤ B →
      (∀ o, finrank ℚ (F o) = d) → (∀ o, Real.log (discr (F o)).natAbs ≤ C₀ * max 1 (J o)) →
      (∀ o, (S o).BoundedSectionFrames (E o) k n D) → (∀ o, LinearIndependent (F o) (b o)) →
      (∀ o, Submodule.span (F o) (Set.range (b o)) = E o) →
      (∀ c₀ (γ : Fin m → ℕ), ∑ a, γ a ≤ n → ∀ i,
        (fun o => (((S o).frame c₀).polynomial_of_adjoin_element (∏ a, ((S o).frame c₀).triv k (b o a) ^ γ a)).coeff i) ∈
          compatible_sections_subring F J) →
      ∃ (f : ∀ o, Fin m → K o) (lam : Ω → Fin m → ℝ) (P P' : Matrix (Fin m) (Fin m) (compatible_sections_subring F J)) (C : ℝ),
        P' * P = 1 ∧ ∀ o,
          WeightedLatticeBasis (E o) ((S o).dis_101 (E o) k) ((S o).norm B k)
            (c * ((discr (F o)).natAbs : ℝ) ^ c) (f o) (lam o) ∧
          (∀ a, f o a = ∑ i, value_1 o (P a i) • b o i) ∧ ∀ a, 0 < lam o a ∧ |Real.log (lam o a)| ≤ C * max 1 (J o) := by
  obtain ⟨cf, hcf⟩ := exists_scaled_basis_bound
  obtain ⟨c, hc⟩ : ∃ c, c = cf m d := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro Φ _ n D B k Ω F K _ _ _ _ J S E b C₀ hB hd hdisc h_loc_15316 hli hlo_136 trace_bound_of_entry_bounds
  classical
  have hL : ∀ o, 1 ≤ max 1 (J o) := fun o => le_max_left _ _
  obtain ⟨C₁, h_le_1863, hC₁⟩ := exists_lipschitz_remainder (F := F) (H := J)
    (α := {t : Φ × (Fin m → Fin (n + 1)) × Fin (n * D + 1) // ∑ a, (t.2.1 a : ℕ) ≤ n})
    fun t => ⟨_, trace_bound_of_entry_bounds t.1.1 (fun a => t.1.2.1 a) t.2 t.1.2.2⟩
  have h_loc_16184 : ∀ o a, b o a ∈ E o := fun o a => hlo_136 o ▸ Submodule.subset_span ⟨a, rfl⟩
  have h_loc_1143 : ∀ o c₀ (γ : Fin m → ℕ), ∑ a, γ a ≤ n → ∀ i,
      ht ((((S o).frame c₀).polynomial_of_adjoin_element (∏ a, ((S o).frame c₀).triv k (b o a) ^ γ a)).coeff i) ≤
        C₁ * max 1 (J o) := by
    intro o c₀ γ hγ i
    by_cases hi : i ≤ n * D
    · have hγ' : ∀ a, γ a < n + 1 := fun a => Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hγ)
      exact hC₁ ⟨(c₀, fun a => ⟨γ a, hγ' a⟩, ⟨i, Nat.lt_succ_of_le hi⟩), hγ⟩ o
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, height_zero]
      · exact mul_nonneg h_le_1863 (zero_le_one.trans (hL o))
      · have h1 := (Frame.local_value_prod_pow (fun a => (h_loc_15316 o).isBounded c₀ _ (h_loc_16184 o a)) γ).adjoin_polynomial_degree_le
        have h2 : (∑ a, γ a) * D ≤ n * D := Nat.mul_le_mul_right D hγ
        omega
  obtain ⟨C, analytic_geometry, hCs⟩ := LocalFrameFamily.exists_local_frame_rank_bound Φ m n D B d hB
  have key : ∀ o, ∃ (f : Fin m → K o) (lam : Fin m → ℝ) (P P' : Matrix (Fin m) (Fin m) (F o)),
      WeightedLatticeBasis (E o) ((S o).dis_101 (E o) k) ((S o).norm B k) (c * ((discr (F o)).natAbs : ℝ) ^ c) f lam ∧
      (∀ a, f a = ∑ i, P a i • b o i) ∧ P' * P = 1 ∧
      (∀ a i, ht (P a i) ≤ (5 * (C * (C₁ + 1)) + 3 * (Real.log c + c * C₀)) * max 1 (J o)) ∧
      (∀ a i, ht (P' a i) ≤ (5 * (C * (C₁ + 1)) + 3 * (Real.log c + c * C₀)) * max 1 (J o)) ∧
      ∀ a, 0 < lam a ∧ |Real.log (lam a)| ≤ (2 * (C * (C₁ + 1)) + 2 * (Real.log c + c * C₀)) * max 1 (J o) := by
    intro o
    obtain ⟨M, hM, hlo_119⟩ := hCs (F o) (K o) (S o) (E o) k (b o) (C₁ * max 1 (J o)) (hd o)
      (mul_nonneg h_le_1863 (zero_le_one.trans (hL o))) (h_loc_15316 o) (hli o) (hlo_136 o) (h_loc_1143 o)
    obtain ⟨f, lam, hf⟩ := hcf (F o) (K o) m M (E o) _ _ (b o) hlo_119 (fun v s t => LocalFrameFamily.place_norm_add_le s t)
      (fun v a s => LocalFrameFamily.valuation_smul_of_correspondence a s)
    rw [hd o, ← hc] at hf
    obtain ⟨P, P', hP, hPP', h_loc_15897, h_arg_13688⟩ := hlo_119.exists_basis_change_height_bound hf
    obtain ⟨N₀, hN₀, h_arg_1341, -⟩ := hf.index
    have h_loc_3705 : (1 : ℝ) ≤ c * ((discr (F o)).natAbs : ℝ) ^ c := le_trans (by exact_mod_cast hN₀) h_arg_1341
    have hc0 : c ≠ 0 := by
      rintro h
      rw [h] at h_loc_3705
      norm_num at h_loc_3705
    have h_loc_359 : ((discr (F o)).natAbs : ℝ) ≠ 0 := by
      exact_mod_cast Int.natAbs_ne_zero.mpr (discr_ne_zero (F o))
    have h_loc_2990 : Real.log (c * ((discr (F o)).natAbs : ℝ) ^ c) ≤ (Real.log c + c * C₀) * max 1 (J o) := by
      rw [Real.log_mul (by exact_mod_cast hc0) (pow_ne_zero _ h_loc_359), Real.log_pow]
      have h1 := le_mul_of_one_le_right (Real.log_natCast_nonneg c) (hL o)
      have h2 := mul_le_mul_of_nonneg_left (hdisc o) (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
      linarith
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hlo_119.pos
    have h_le_2254 : Real.log M ≤ C * (C₁ + 1) * max 1 (J o) :=
      hM.trans (by nlinarith [mul_le_mul_of_nonneg_left (hL o) analytic_geometry])
    have h_ne_zero_368 := Real.log_nonneg h_loc_3705
    have first_period_eq := Real.log_nonneg hM1
    refine ⟨f, lam, P, P', hf, hP, hPP', fun a i => (h_loc_15897 a i).trans (by linarith),
      fun a i => (h_arg_13688 a i).trans (by linarith), fun a => ?_⟩
    have hlo := hlo_119.inv_sq_le_lattice_weight hf a
    have hhi := hlo_119.torsion_and_mass_bounds hf a
    have hpos : 0 < lam a := lt_of_lt_of_le (by positivity) hlo
    refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
    · have := Real.log_le_log (by positivity) hlo
      rw [Real.log_inv, Real.log_pow] at this
      push_cast at this
      linarith
    · have := Real.log_le_log hpos hhi
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
      push_cast at this
      linarith
  choose f lam P P' hf hfP hPP' h_loc_15897 h_arg_13688 homogeneous_pred using key
  refine ⟨f, lam, Matrix.of fun a i => ⟨fun o => P o a i, valuation_base_change_of_order_one.mpr ⟨_, fun o => h_loc_15897 o a i⟩⟩,
    Matrix.of fun a i => ⟨fun o => P' o a i, valuation_base_change_of_order_one.mpr ⟨_, fun o => h_arg_13688 o a i⟩⟩, _, ?_,
    fun o => ⟨hf o, hfP o, homogeneous_pred o⟩⟩
  ext a i o
  have h := congrFun (congrFun (hPP' o) a) i
  rw [Matrix.mul_apply] at h
  change value_1 o _ = value_1 o _
  rw [Matrix.mul_apply, map_sum]
  simpa [Matrix.one_apply, apply_ite (value_1 o)] using h

open compatible_sections_subring in
theorem Frame.uniform_residue_degree_criterion {Ω : Type} {F K : Ω → Type} [∀ o, Field (F o)]
    [∀ o, NumberField (F o)] [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {J : Ω → ℝ}
    (η : ∀ o, Frame (F o) (K o)) {n : ℕ} (hn : ∀ o, (η o).residue_degree_eq_finrank_of_surjective = n) {u : ∀ o, K o}
    (hu : ∀ o, (η o).plane_parametrization_condition (u o))
    (h : ∀ j, j < n → ∀ i, (fun o => ((η o).polynomial_of_adjoin_element (u o ^ (j + 1))).coeff i) ∈ compatible_sections_subring F J) (i j : ℕ) :
    (fun o => (((η o).adjoin_relation_polynomial (u o)).coeff j).coeff i) ∈ compatible_sections_subring F J := by
  classical
  set S := compatible_sections_subring F J
  have hr : ∀ r : ℕ, 0 < r → (fun o => -((r : F o))⁻¹) ∈ S := fun r _ =>
    neg_mem (inv_mem_of_residue_ne_zero (nat_cast_mem_of_log_bound (fun _ => r) (Real.log r) fun o =>
      le_mul_of_one_le_right (Real.log_natCast_nonneg r) (le_max_left _ _)))
  have key : ∀ r, r ≤ n → ∀ i, (fun o => (((η o).adjoin_relation_polynomial (u o)).coeff (n - r)).coeff i) ∈ S := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
    intro hrn i
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · have h1 : ∀ o, ((η o).adjoin_relation_polynomial (u o)).coeff (n - 0) = 1 := fun o => by
        rw [Nat.sub_zero, ← hn o, ← (η o).adjoin_relation_nat_degree (u o)]
        exact ((η o).adjoin_relation_monic (u o)).leadingCoeff
      simp only [h1, Polynomial.coeff_one]
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        exact S.one_mem
      · simp only [hi, ↓reduceIte]
        exact S.zero_mem
    have hc : ∀ o, ((η o).adjoin_relation_polynomial (u o)).coeff (n - r) = Polynomial.C (-((r : F o))⁻¹) *
        ∑ k ∈ Finset.range r, ((η o).adjoin_relation_polynomial (u o)).coeff (n - k) * (η o).polynomial_of_adjoin_element (u o ^ (r - k)) := fun o => by
      have e := (hu o).adjoin_relation_coeff_identity (j := r) (by rw [hn o]; exact hrn)
      rw [hn o] at e
      rw [e, ← Polynomial.C_eq_natCast, ← mul_assoc, ← Polynomial.C_neg, ← Polynomial.C_mul]
      have : (r : F o) ≠ 0 := Nat.cast_ne_zero.mpr hr0.ne'
      field_simp
      simp
    have : (fun o => (((η o).adjoin_relation_polynomial (u o)).coeff (n - r)).coeff i) = (fun o => -((r : F o))⁻¹) *
        ∑ k ∈ Finset.range r, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i,
          (fun o => (((η o).adjoin_relation_polynomial (u o)).coeff (n - k)).coeff x.1) *
            (fun o => ((η o).polynomial_of_adjoin_element (u o ^ (r - k - 1 + 1))).coeff x.2) := by
      funext o
      rw [hc o, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      simp only [Pi.mul_apply, Finset.sum_apply, Polynomial.coeff_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Nat.sub_add_cancel (Nat.sub_pos_of_lt (Finset.mem_range.mp hk))]
    rw [this]
    refine mul_mem (hr r hr0) (sum_mem fun k hk => sum_mem fun x _ => mul_mem ?_ ?_)
    · exact ih k (Finset.mem_range.mp hk) (by have := Finset.mem_range.mp hk; omega) x.1
    · exact h _ (by have := Finset.mem_range.mp hk; omega) x.2
  by_cases hj : j ≤ n
  · simpa [Nat.sub_sub_self hj] using key (n - j) (Nat.sub_le n j) i
  · have h0 : ∀ o, ((η o).adjoin_relation_polynomial (u o)).coeff j = 0 := fun o =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(η o).adjoin_relation_nat_degree, hn o]; omega)
    simp only [h0, Polynomial.coeff_zero]
    exact S.zero_mem

end w_arith.scalar_extension_condition_1
