module
public import P.DedekindBoundLeIterate_M61430
public import P.ExistsScaledBasisBound_M62051

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain AbcStatement_1
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

private theorem weighted_lattice_basis_mono {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q Q' : ℝ} {f : Fin n → K}
    {lam : Fin n → ℝ} (h : WeightedLatticeBasis E Λ N Q f lam) (hQ : Q ≤ Q') (hN : ∀ v x, 0 ≤ N v x) :
    WeightedLatticeBasis E Λ N Q' f lam where
  linearIndependent := h.linearIndependent
  span_eq := h.span_eq
  mem := h.mem
  index := by
    obtain ⟨N₀, h0, hle, hs⟩ := h.index
    exact ⟨N₀, h0, hle.trans hQ, hs⟩
  norm_le := h.norm_le
  coeff_le_valuation_sum v c a := (h.coeff_le_valuation_sum v c a).trans (mul_le_mul_of_nonneg_right hQ (hN v _))

theorem LocalFrameFamily.local_frame_dimension_bound {G : ℕ → ℕ} (hG : Num_100 G) {b : ℕ} {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] {Φ : Type} [Finite Φ] {J : ℝ} {S : LocalFrameFamily F K Φ} {E : Submodule F K}
    {k m n D B : ℕ} {u : Fin m → K} (hΦ : Nat.card Φ ≤ b) (hm : m ≤ b) (hn : n ≤ b) (hB : B ≤ b)
    (hd : finrank ℚ F ≤ b) (h_le_3980 : n * D ≤ B) (hdisc : Real.log (discr F).natAbs ≤ max 1 J)
    (hE : S.BoundedSectionFrames E k n D) (hu : LinearIndependent F u) (hlo_136 : Submodule.span F (Set.range u) = E)
    (trace_bound_of_entry_bounds : ∀ c (γ : Fin m → ℕ), ∑ a, γ a ≤ n → (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size
      ((S.frame c).polynomial_of_adjoin_element (∏ a, (S.frame c).triv k (u a) ^ γ a)) ≤ b) :
    ∃ (f : Fin m → K) (lam : Fin m → ℝ) (P : Matrix (Fin m) (Fin m) F),
      WeightedLatticeBasis E (S.dis_101 E k) (S.norm B k)
        ((jump_1^[2] G b : ℕ) * ((discr F).natAbs : ℝ) ^ jump_1^[2] G b) f lam ∧
      (∀ a, f a = ∑ c, P a c • u c) ∧ (∀ a c, (field_weight_filtration F J).size (P a c) ≤ jump_1^[2] G b) ∧
      ∀ a, 0 < lam a ∧ |Real.log (lam a)| ≤ (jump_1^[2] G b : ℕ) * max 1 J := by
  set L := max 1 J with h_loc_21268
  have hL : (1 : ℝ) ≤ L := le_max_left _ _
  have hH := hG.jump_1
  set c := jump_1 G b with h_arg_12545
  set q := jump_1^[2] G b with h_arg_1052
  have nor_101 : 2 ≤ c := by have := hH.add_two_le_majorant_1 b; omega
  have h_loc_10309 : G^[1 + 40] b ≤ c := hG.le_jump_of_le_iterate (by norm_num) le_rfl
  have h_loc_4405 : 11 * c ≤ q := by
    have h1 : c ≤ (jump_1 G)^[2] b := hH.up (i := 1) le_rfl (by omega)
    have h2 : 11 ≤ (jump_1 G)^[2] b := hH.exists_uniform_auxiliary_threshold (i := 0) (by norm_num)
    exact hG.le_jump_succ_of_le_iterate (k := 1) (n := 3) (by norm_num) (hH.mat_101 h2 h1)
  obtain ⟨M, hM, hlo_119⟩ := LocalFrameFamily.iterated_local_frame_bound hG (i := 1) (hG.hei_100 1 hΦ) (hG.hei_100 1 hm)
    (hG.hei_100 1 hn) (hG.hei_100 1 hB) (hG.hei_100 1 hd) h_le_3980 hE hu hlo_136
    fun c γ hγ j => (field_weight_filtration F J).exp_bound_of_scale_separation hG (i := 0) (trace_bound_of_entry_bounds c γ hγ) j
  obtain ⟨f, lam, hf⟩ := hlo_119.exists_scaled_basis_bound hG hd hm (fun v s t => LocalFrameFamily.place_norm_add_le s t)
    (fun v a s => LocalFrameFamily.valuation_smul_of_correspondence a s)
  obtain ⟨P, -, hP, -, h_loc_15897, -⟩ := hlo_119.exists_basis_change_height_bound hf
  have hD1 : (1 : ℝ) ≤ ((discr F).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero F)
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have extension_size_le : (c : ℝ) ≤ c * L := le_mul_of_one_le_right hc0.le hL
  have h_loc_2990 : Real.log ((c : ℝ) * ((discr F).natAbs : ℝ) ^ c) ≤ 2 * (c * L) := by
    rw [Real.log_mul hc0.ne' (pow_ne_zero _ (by positivity)), Real.log_pow]
    have h1 := Real.log_le_self hc0.le
    have h2 := mul_le_mul_of_nonneg_left hdisc hc0.le
    linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hlo_119.pos
  have h_le_2254 : Real.log M ≤ c * L :=
    hM.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_10309) (zero_le_one.trans hL))
  have h_loc_1096 := Real.log_nonneg hM1
  have h_loc_433 : 11 * (c * L) ≤ q * L := by
    have := mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_4405 : ((11 * c : ℕ) : ℝ) ≤ q) (zero_le_one.trans hL)
    push_cast at this
    linarith
  have h_ne_zero_866 : c ≤ q := by omega
  refine ⟨f, lam, P, weighted_lattice_basis_mono hf ?_ fun v x => LocalFrameFamily.place_norm_nonneg x, hP,
    fun a i => field_size_le_iff.mpr ((h_loc_15897 a i).trans (by linarith)), fun a => ?_⟩
  · exact mul_le_mul (by exact_mod_cast h_ne_zero_866) (pow_le_pow_right₀ hD1 h_ne_zero_866) (by positivity) (by positivity)
  have hlo := hlo_119.inv_sq_le_lattice_weight hf a
  have hhi := hlo_119.torsion_and_mass_bounds hf a
  have first_period_eq : (0 : ℝ) < M := by exact_mod_cast hlo_119.pos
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

end w_arith.scalar_extension_condition_1
