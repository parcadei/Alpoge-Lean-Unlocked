module

public import P.PointedDifferentialAlgebra_M14670
import P.ReductionFiberSet_M29239
import P.ExistsBoundedEvalMultiple_M13393

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace FiniteFamilies_5
variable {H D : Type} [Fintype H] [Fintype D]

lemma card_port_fiber_le (port : D × Bool ↪ H) (b : Bool) (u : H) : #{p | port_endpoint port p b = u} ≤ card H := by
  refine (card_le_card_of_injOn (fun p : (D × Bool) × H => cond b p.2 (port p.1))
    (fun _ _ => mem_univ _) fun p hp q hq h => ?_).trans card_univ.le
  have := (mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm
  cases b
  exacts [Prod.ext (port.injective h) this, Prod.ext (port.injective this) h]

lemma sum_quadratic_estimates {X' : Type} [Fintype X'] {d h lam C S T : ℕ} {w a M s : X' → ℕ}
    (h1 : ∀ o, w o + d * (h * (d * a o ^ 2)) ≤ 2 * lam * h * s o + C) (h2 : ∑ o, s o = 2 * S)
    (h3 : ∑ o, M o ^ 2 ≤ 2 * ∑ o, a o ^ 2 + T) :
    ∑ o, (w o + d * (h * (d * M o ^ 2))) ≤ 8 * lam * h * S + 2 * C * card X' + d * h * d * T := by
  have hs := Finset.sum_le_sum fun o (_ : o ∈ univ) => h1 o
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, h2] at hs ⊢
  nlinarith [Nat.mul_le_mul_left (d * h * d) h3, Nat.zero_le (∑ o, w o)]

lemma block_complexity_product_bound (cF block_matrix_complexity_bound m K : ℕ) :
    cF * ((block_matrix_complexity_bound + 11) * (m * (K + 1)) + 1) + (block_matrix_complexity_bound * (m * (K + 1)) + 11 * (m * (K + 1))) ≤
    (cF + 1) * ((block_matrix_complexity_bound + 11) * m + 1) * (K + 1) := by
  nlinarith [Nat.zero_le (cF * K)]

lemma collect_linear_bounds (a b c e f g B Y : ℕ) :
    a * (11 * B) + (b * (c * (B + Y)) + (e * (f * (B + Y)) + 6 * (g * (B + Y)))) ≤
    (a * 11 + b * c + e * f + 6 * g) * (B + Y) := by
  nlinarith [Nat.zero_le (a * Y)]

end FiniteFamilies_5
open FiniteFamilies_5

set_option maxHeartbeats 1600000 in
theorem port_permutation_bound {H G₁ G : Type} [Fintype H] [Fintype G₁] [Fintype G] (D : Type) [Fintype D]
    [AddCommGroup H] [Nonempty G₁] [Nonempty G] {f₁ : G₁ → Equiv.Perm H} (fl : G → Equiv.Perm H)
    {β ld lam : ℕ} (port : D × Bool ↪ H)
    (hR : SubspaceDivisorData f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ c', ∀ (𝒜 : PeriodDomainRepresentation) (X X' : Type) [Fintype X] [Fintype X']
    (π : D → Equiv.Perm X) (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) v nR N K (B : ℕ) (Ψ : ℝ),
    Lift π π' ε v → 𝒜.AffineRelationSystem → 𝒜.k < 𝒜.km → finite_permutation_bound 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld →
    finite_encoding_bound 𝒜 c nR N (valuation_bound_polynomial_eval π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb → c' * (B + card X) * 𝒜.Γ.hom_100 c' ≤ 𝒜.nb →
    ∃ (pm : PointedDifferentialAlgebra G₁ G → H → Equiv.Perm X') (h_loc_5659 : PointedDifferentialAlgebra G₁ G → Equiv.Perm H) (h_loc_7724 : ℝ),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      finite_encoding_bound (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X + 𝒜.σ₁))
        (valuation_bound_polynomial_eval fun k => ad_kernel_stable ε (pm k) (h_loc_5659 k)) (c' * (K + 1)) h_loc_7724 ∧
      card G₁ * card G * h_loc_7724 ≤ (16 * lam + 2) * card H * Ψ + c' * card X + c' * (𝒜.z * 𝒜.σ₁) := by
  obtain ⟨C, hC⟩ := exists_bounded_multiplicities hR (card_port_fiber_le port)
  choose cusp_norm_bounds be hr hbe hsq mat_106 using hC
  obtain ⟨block_matrix_complexity_bound, h_loc_15537, hE⟩ := scaled_pair_sum_matrix_bound fl β ld (c + (card H * (c + 2) + c) +
    (card D * (2 * card H + 2) + 2 * card H + 6) +
    (card ((D × Bool) × H) * (c + 2) + c) + (2 * card H + 2 * β + card (H × G₁) + 9))
  obtain ⟨cF, hF⟩ := finish port (Sum.elim f₁ fl) block_matrix_complexity_bound
  obtain ⟨m, hm⟩ : ∃ m, m = C * (card ((D × Bool) × H) + 1) + card H := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (cF + 1) * ((block_matrix_complexity_bound + 11) * m + 1) + ((2 * card H + 2) * 11 +
    card H * (2 * β * card H + 1) * (2 * C) + block_matrix_complexity_bound * (2 * C + 1) +
    6 * (1 + card (H × (G₁ ⊕ G)) * (block_matrix_complexity_bound * (2 * C)))) +
    block_matrix_complexity_bound + cF + 3 +
    (4 * C + card G₁ * card G * cF) + 2 * card G * card H * card G * block_matrix_complexity_bound := ⟨_, rfl⟩
  refine ⟨t, fun 𝒜 X X' _ _ π π' ε v nR N K B Ψ hL h_loc_2816 hk h_mem_2352 h_le_7064 hz h_mem_408 hnR hnb => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, scaled_pair_sum, V, h1, hV, h2, h3, h4, h5⟩ := h_le_7064
  have hX' : card X' ≤ card X := by
    rw [← Fintype.card_congr ε, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hT : (cF + 1) * ((block_matrix_complexity_bound + 11) * m + 1) * (K + 1) ≤ t * (K + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hK1 := ((Nat.le_add_left _ _).trans (block_complexity_product_bound cF block_matrix_complexity_bound m K)).trans_lt (hT.trans_lt hz)
  let al := fun o ω (p : (D × Bool) × H) => n p.1.1 (lifted_permutation_point π' ε v o p) ω
  have hε : ∀ g : X → ℕ, ∑ o, ∑ f, g (ε (o, f)) = ∑ x, g x :=
    fun g => (Fintype.sum_prod_type' _).symm.trans (ε.sum_comp g)
  have h_loc_10560 := fun k o => fin_orthonormal_basis.wei_100 fun f => h3 k (ε (o, f))
  have hsum : ∀ {Y : Type} [Fintype Y] {g : Y → ℕ}, (∀ i, g i ≤ K) → ∑ i, g i ≤ card Y * K :=
    fun h => by simpa using sum_le_card_nsmul univ _ K fun i _ => h i
  have hHK : card H * K ≤ m * (K + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ K)
  have hCK : ∀ o κ, C * (∑ p, al o κ p + 1) ≤ m * (K + 1) := fun o κ =>
    (Nat.mul_le_mul_left C (Nat.succ_le_succ (hsum (g := al o κ) fun p => h4 _ _ _))).trans
      (by rw [hm]; nlinarith)
  have hB : ∀ κ, Num_100 𝒜.σ₁ scaled_pair_sum κ → ∑ k, ∑ x, n k x κ ≤ B := fun κ hκ => exists_quartic_decomposition (h5 κ hκ) h_mem_408
  have hO : ∀ κ, Num_100 𝒜.σ₁ scaled_pair_sum κ → ∑ o, C * (∑ p, al o κ p + 1) ≤ 2 * C * (B + card X) :=
    fun κ hκ => by
    have : ∑ o, ∑ p, al o κ p = _ := sum_reindexed_eq_twice_sum π' ε v fun k x => n k x κ
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
    nlinarith [Nat.mul_le_mul_left C (hB κ hκ), Nat.mul_le_mul_left C hX']
  obtain ⟨Λ₁, _, ce, ci, hP⟩ := lift_representation_bound port hL h_loc_10560
    (fun k o ω => by linarith [hsum fun f => h4 k (ε (o, f)) ω, Nat.zero_le (block_matrix_complexity_bound * (m * (K + 1)))])
    hB h2
  have ho₂ := fun o => fin_orthonormal_basis.wei_100 fun (p : (D × Bool) × H) => h3 p.1.1 (lifted_permutation_point π' ε v o p)
  obtain ⟨Λ₂, _, μ, bounded_weighted_family_estimate, eventually_one_le_weighted_norm_sq, h_le_1259⟩ := period_domain_cusp_estimate mat_106 ε (al := al) ho₂
    (fun o ω p => (h4 _ _ _).trans (((Nat.le_mul_of_pos_left _ Fintype.card_pos).trans hHK).trans
      (by omega))) (fun o ω => (hCK o ω).trans (by omega)) hO hP
  obtain ⟨R', h_loc_22922, _, _, extend_pair_index, V', ι, μ', M, cm, hR', hV', h_loc_19712, h_loc_189, h_le_5587, h_le_6716, hSt⟩ :=
    hE 𝒜 X X' R Λ₂ ε scaled_pair_sum V _ (fun o κ => cusp_norm_bounds (al o κ)) eventually_one_le_weighted_norm_sq _ ((2 * C + 1) * (B + card X)) h_loc_2816 hk
      h_mem_2352 hV
      (fun o => ((ho₂ o).map cusp_norm_bounds).mono (by omega))
      (fun o κ => (Nat.mul_le_mul_left block_matrix_complexity_bound ((hr _).trans (hCK o κ))).trans (by omega)) (h1.trans hnR)
      ((Nat.mul_le_mul ((Nat.le_add_left _ B).trans (Nat.le_mul_of_pos_left _ (by omega)))
        (homogeneous_vanishing_bound_mono (by omega))).trans hnb)
      (fun κ hκ => by
        have := sum_le_sum fun o (_ : o ∈ univ) => hr (al o κ)
        simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
        nlinarith [hO κ hκ, hX'])
      h_le_1259
  let h_loc_12131 := fun o (ω : R' → F) (p : H × (G₁ ⊕ G)) =>
    p.2.elim (fun i => be (al o fun r => ω (ι r)) (p.1, i)) fun _ => M o ω
  have hb : ∀ o ω p, h_loc_12131 o ω p ≤ block_matrix_complexity_bound * (C * (∑ q, al o (fun r => ω (ι r)) q + 1)) := by
    rintro o ω ⟨u, i | i⟩
    exacts [(hbe _ _).trans (Nat.le_mul_of_pos_left _ (by omega)),
      (h_le_5587 o ω).trans (Nat.mul_le_mul_left _ (hr _))]
  obtain ⟨h_loc_2804, h_arg_4173⟩ : ∃ x : ℝ, x = (8 * lam + 1) * card H * Ψ + 2 * C * card X +
    card G * card H * card G * (block_matrix_complexity_bound * (𝒜.z * 𝒜.σ₁)) := ⟨_, rfl⟩
  obtain ⟨pm, h_loc_5659, projection_intertwines_matrix, h_arg_11706⟩ := hF (𝒜.next 1) X X' R' h_loc_22922 π' ε extend_pair_index V'
    (fun k o ω => ∑ f, n k (ε (o, f)) fun i => ω (ι i)) (fun k b j => μ' (μ (ce k b j))) h_loc_12131
    (fun v s => s.1.2.elim (fun i => μ' (bounded_weighted_family_estimate v ((s.1.1, i), s.2))) fun i => cm v ((s.1.1, i), s.2))
    ((block_matrix_complexity_bound + 11) * (m * (K + 1))) _ ((1 + card (H × (G₁ ⊕ G)) * (block_matrix_complexity_bound * (2 * C))) * (B + card X)) h_loc_2804 hV'
    (fun k o => (((h_loc_10560 k o).map fun g => ∑ f, g f).comp ι).mono (by omega))
    (by
      rintro o ⟨u, i | i⟩
      exacts [(((ho₂ o).map fun g => be g (u, i)).comp ι).mono (by omega), h_loc_189 o])
    (hSt.congr fun ω a => indicator_congr (by
      simp [h_loc_12131, GradedFractionGenerators, action_endpoint, forall_and, and_assoc]))
    (fun k o ω =>
      (hsum fun f => h4 k (ε (o, f)) _).trans (hHK.trans (Nat.le_mul_of_pos_left _ (by omega))))
    (fun o ω p =>
      (hb o ω p).trans ((Nat.mul_le_mul_left _ (hCK _ _)).trans
        (Nat.mul_le_mul_right _ (by omega))))
    (((Nat.le_add_right _ _).trans ((block_complexity_product_bound cF block_matrix_complexity_bound m K).trans hT)).trans_lt hz)
    (fun ω hω => by
      have hκ := h_loc_19712 ω hω
      have h := sum_le_sum fun o (_ : o ∈ univ) => sum_le_card_nsmul univ _ _ fun p _ => hb o ω p
      simp only [smul_eq_mul, card_univ] at h
      rw [← mul_sum, ← mul_sum] at h
      nlinarith [hB _ hκ, Nat.mul_le_mul_left (card (H × (G₁ ⊕ G)) * block_matrix_complexity_bound) (hO _ hκ),
        sum_congr rfl fun k (_ : k ∈ univ) => hε fun x => n k x fun i => ω (ι i)])
    (fun ω hω => by
      have hκ := h_loc_19712 ω hω
      set κ : R → F := fun i => ω (ι i)
      have hA : ∑ k, ∑ o, (∑ f, n k (ε (o, f)) κ) ^ 2 ≤ card H * ∑ k, ∑ x, n k x κ ^ 2 := by
        rw [mul_sum]; gcongr with k
        rw [← hε fun x => n k x κ ^ 2, mul_sum]; gcongr with o
        exact sq_sum_le_card_mul_sum_sq.trans_eq (by simp)
      simp only [h_loc_12131, sum_const, card_univ, smul_eq_mul, Sum.elim_inl, Sum.elim_inr]
      refine (Nat.cast_le.2 (add_le_add hA (sum_quadratic_estimates (fun o => hsq _)
        (sum_reindexed_eq_twice_sum π' ε v fun k x => n k x κ ^ 2) (h_le_6716 ω hω)))).trans ?_
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (h5 _ hκ)
          (by positivity : (0 : ℝ) ≤ (8 * lam + 1) * card H),
        mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 hX') (by positivity : (0 : ℝ) ≤ 2 * C)])
  have hne_106 : (card G₁ * card G : ℝ) ≠ 0 := by positivity
  refine ⟨pm, h_loc_5659, _, projection_intertwines_matrix, h_arg_11706.mono (by omega) ?_ ?_ ?_ le_rfl, ?_⟩
  · nlinarith [Nat.mul_le_mul_right (card X * 𝒜.z) (by omega : 3 ≤ t)]
  · nlinarith [(collect_linear_bounds (2 * card H + 2) (card H * (2 * β * card H + 1)) (2 * C) block_matrix_complexity_bound (2 * C + 1)
      (1 + card (H × (G₁ ⊕ G)) * (block_matrix_complexity_bound * (2 * C))) B (card X)).trans
      (Nat.mul_le_mul (by omega : _ ≤ t) (Nat.le_add_right _ 𝒜.σ₁))]
  · exact (Nat.le_add_right _ _).trans ((block_complexity_product_bound cF block_matrix_complexity_bound m K).trans hT)
  · have h_loc_22351 : (4 * C + card G₁ * card G * cF : ℝ) ≤ t := by exact_mod_cast (by omega)
    have h_le_1022 : (2 * card G * card H * card G * block_matrix_complexity_bound : ℝ) ≤ t := by exact_mod_cast (by omega)
    nlinarith [mul_div_cancel₀ h_loc_2804 hne_106, mul_le_mul_of_nonneg_right h_loc_22351 (Nat.cast_nonneg (card X)),
      mul_le_mul_of_nonneg_right h_le_1022 (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)]
end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
