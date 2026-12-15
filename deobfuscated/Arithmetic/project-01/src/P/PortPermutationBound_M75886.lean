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
  cases b
  · exact card_le_card_of_injOn (t := univ) (fun p => port p.1) (by simp) fun p hp q hq h =>
      Prod.ext (port.injective h) (by simp [port_endpoint] at hp hq; grind)
  · exact card_le_card_of_injOn (t := univ) (fun p => p.2) (by simp) fun p hp q hq h =>
      Prod.ext (port.injective (by simp [port_endpoint] at hp hq; grind)) h

lemma sum_quadratic_estimates {X' : Type} [Fintype X'] {d h lam C S T : ℕ} {w a M s : X' → ℕ}
    (h1 : ∀ o, w o + d * (h * (d * a o ^ 2)) ≤ 2 * lam * h * s o + C) (h2 : ∑ o, s o = 2 * S)
    (h3 : ∑ o, M o ^ 2 ≤ 2 * ∑ o, a o ^ 2 + T) :
    ∑ o, (w o + d * (h * (d * M o ^ 2))) ≤ 8 * lam * h * S + 2 * C * card X' + d * h * d * T := by
  have k := sum_le_sum fun o (_ : o ∈ univ) => h1 o
  simp only [sum_add_distrib, ← mul_sum, h2, sum_const, card_univ, smul_eq_mul] at k ⊢
  nlinarith [Nat.mul_le_mul_left (d * h * d) h3, Nat.zero_le (∑ o, w o)]

lemma block_complexity_product_bound (cF block_matrix_complexity_bound m K : ℕ) : cF * ((block_matrix_complexity_bound + 11) * (m * (K + 1)) + 1) + (block_matrix_complexity_bound * (m * (K + 1)) + 11 * (m * (K + 1))) ≤
    (cF + 1) * ((block_matrix_complexity_bound + 11) * m + 1) * (K + 1) := by nlinarith [Nat.zero_le (cF * K)]

lemma collect_linear_bounds (a b c e f g B Y : ℕ) : a * (11 * B) + (b * (c * (B + Y)) + (e * (f * (B + Y)) + 6 * (g * (B + Y)))) ≤
    (a * 11 + b * c + e * f + 6 * g) * (B + Y) := by nlinarith [Nat.zero_le (a * Y)]

end FiniteFamilies_5
open FiniteFamilies_5

theorem port_permutation_bound {H G₁ G : Type} [Fintype H] [Fintype G₁] [Fintype G] (D : Type) [Fintype D] [AddCommGroup H]
    [Nonempty G₁] [Nonempty G] {f₁ : G₁ → Equiv.Perm H} (fl : G → Equiv.Perm H) {β ld lam : ℕ} (port : D × Bool ↪ H)
    (hR : SubspaceDivisorData f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ c', ∀ (𝒜 : PeriodDomainRepresentation) (X X' : Type) [Fintype X] [Fintype X']
    (π : D → Equiv.Perm X) (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) v nR N K (B : ℕ) (Ψ : ℝ), Lift π π' ε v →
    𝒜.AffineRelationSystem → 𝒜.k < 𝒜.km → finite_permutation_bound 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld → finite_encoding_bound 𝒜 c nR N (valuation_bound_polynomial_eval π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb → c' * (B + card X) * 𝒜.Γ.hom_100 c' ≤ 𝒜.nb →
    ∃ (pm : PointedDifferentialAlgebra G₁ G → H → Equiv.Perm X') (h_loc_5659 : PointedDifferentialAlgebra G₁ G → Equiv.Perm H) (h_loc_7724 : ℝ),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      finite_encoding_bound (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X + 𝒜.σ₁))
        (valuation_bound_polynomial_eval fun k => ad_kernel_stable ε (pm k) (h_loc_5659 k)) (c' * (K + 1)) h_loc_7724 ∧
      card G₁ * card G * h_loc_7724 ≤ (16 * lam + 2) * card H * Ψ + c' * card X + c' * (𝒜.z * 𝒜.σ₁) := by
  obtain ⟨C, hp⟩ := exists_bounded_multiplicities hR (card_port_fiber_le port)
  choose cusp_norm_bounds be hr hb hE hP using hp
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card H * (c + 2) + c := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = card ((D × Bool) × H) * (c + 2) + c := ⟨_, rfl⟩
  obtain ⟨block_matrix_complexity_bound, h_loc_15537, hep⟩ := scaled_pair_sum_matrix_bound fl β ld (c + c₁ + (card D * (2 * card H + 2) + 2 * card H + 6) + c₂ +
    (2 * card H + 2 * β + card (H × G₁) + 9))
  obtain ⟨cF, hfin⟩ := finish port (Sum.elim f₁ fl) block_matrix_complexity_bound
  obtain ⟨m, hm⟩ : ∃ m, m = C * (card ((D × Bool) × H) + 1) + card H := ⟨_, rfl⟩
  obtain ⟨coordinate_not_mem, h_le_4595⟩ : ∃ coordinate_not_mem, coordinate_not_mem = (2 * card H + 2) * 11 + card H * (2 * β * card H + 1) * (2 * C) + block_matrix_complexity_bound * (2 * C + 1) +
    6 * (1 + card (H × (G₁ ⊕ G)) * block_matrix_complexity_bound * (2 * C)) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (cF + 1) * ((block_matrix_complexity_bound + 11) * m + 1) + coordinate_not_mem + block_matrix_complexity_bound + cF + 3 + (4 * C + card G₁ * card G * cF) +
    2 * (card G * card H * card G * block_matrix_complexity_bound) := ⟨_, rfl⟩
  refine ⟨t, fun 𝒜 X X' _ _ π π' ε v nR N K B Ψ hL ok hk hH ⟨R, Λ, _, _, cl, n, scaled_pair_sum, V, h1, hV, h2, h3, h4, h5⟩
    hz hB hnR hnb => ?_⟩
  have mem_base_of_mem_dvr_localizations : 0 < t := by omega
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = m * (K + 1) := ⟨_, rfl⟩
  have hK : cF * ((block_matrix_complexity_bound + 11) * K₁ + 1) + (block_matrix_complexity_bound * K₁ + 11 * K₁) ≤ t * (K + 1) :=
    le_trans (hK₁ ▸ block_complexity_product_bound ..) (Nat.mul_le_mul_right _ (by omega : (cF + 1) * ((block_matrix_complexity_bound + 11) * m + 1) ≤ t))
  have hX : card X' ≤ card X := by
    rw [← Fintype.card_congr ε, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hW : ∀ ω, Num_100 𝒜.σ₁ scaled_pair_sum ω → ∑ k, ∑ x, n k x ω ≤ B := fun ω hω => exists_quartic_decomposition (h5 ω hω) hB
  have evr_100 : ∀ k o ω, ∑ f, n k (ε (o, f)) ω ≤ K₁ := fun k o ω =>
    (sum_le_card_nsmul _ _ K fun _ _ => h4 ..).trans (hK₁ ▸ Nat.mul_le_mul (by simp; omega) (by omega))
  let al : X' → (R → F) → (D × Bool) × H → ℕ := fun o ω p => n p.1.1 (lifted_permutation_point π' ε v o p) ω
  have blm_100 : ∀ o ω, C * (∑ p, al o ω p + 1) ≤ K₁ := fun o ω => by
    have := Nat.succ_le_succ (sum_le_card_nsmul univ (al o ω) K fun p _ => h4 ..)
    refine (Nat.mul_le_mul_left _ (this.trans (mul_add_one_le_mul_succ (Nat.lt_add_one _)))).trans ?_
    rw [← mul_assoc, hK₁]
    exact Nat.mul_le_mul_right _ (by rw [card_univ]; omega)
  have def_100 : ∀ ω, Num_100 𝒜.σ₁ scaled_pair_sum ω → ∑ o, C * (∑ p, al o ω p + 1) ≤ 2 * C * (B + card X) := fun ω hω => by
    have := hW ω hω
    rw [← mul_sum, sum_add_distrib, mul_comm 2, mul_assoc, sum_reindexed_eq_twice_sum π' ε v fun k x => n k x ω]
    exact Nat.mul_le_mul_left _ (by simp; omega)
  have def_101 : ∀ k o, fin_orthonormal_basis 𝒜.Γ c₁ fun ω f => n k (ε (o, f)) ω := fun k o => hc₁ ▸ fin_orthonormal_basis.wei_100 fun f => h3 k _
  have ist_100 : ∀ o, fin_orthonormal_basis 𝒜.Γ c₂ (al o) := fun o => hc₂ ▸ fin_orthonormal_basis.wei_100 fun p : (D × Bool) × H => h3 p.1.1 _
  obtain ⟨Λ₁, _, ce, ci, s1⟩ := lift_representation_bound port hL def_101 (fun k o ω => by have := evr_100 k o ω; omega) hW h2
  obtain ⟨Λ₂, _, μ₂, bounded_weighted_family_estimate, eventually_one_le_weighted_norm_sq, s2⟩ := period_domain_cusp_estimate hP ε ist_100 (cl := ci)
    (fun o ω p => (h4 ..).trans ((K.le_succ.trans (Nat.le_mul_of_pos_left _ mem_base_of_mem_dvr_localizations)).trans hz.le))
    (fun o ω => by have := blm_100 o ω; omega) def_100 s1
  obtain ⟨R', h_loc_22922, _, _, extend_pair_index, V', ι, μ₃, M, cm, hR', hV', hG, h_loc_14723, hM, hM2, mul_vec_eq_zero_of_det_ne_zero⟩ :=
    hep 𝒜 X X' R Λ₂ ε scaled_pair_sum V _ (fun o ω => cusp_norm_bounds (al o ω)) eventually_one_le_weighted_norm_sq _ ((2 * C + 1) * (B + card X)) ok hk hH hV
      (fun o => ((ist_100 o).map cusp_norm_bounds).mono (by omega))
      (fun o ω => (Nat.mul_le_mul_left _ ((hr _).trans (blm_100 o ω))).trans (by omega)) (h1.trans hnR)
      ((Nat.mul_le_mul ((Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ mem_base_of_mem_dvr_localizations)) (homogeneous_vanishing_bound_mono (by omega))).trans hnb)
      (fun ω hω => by
        have := (sum_le_sum fun o _ => hr (al o ω)).trans (def_100 ω hω)
        rw [sum_add_distrib, add_mul]
        simp; omega) s2
  obtain ⟨h_loc_12131, hbe⟩ : ∃ h_loc_12131 : X' → (R' → F) → H × (G₁ ⊕ G) → ℕ,
    h_loc_12131 = fun o ω p => p.2.elim (fun i => be (al o fun j => ω (ι j)) (p.1, i)) fun _ => M o ω := ⟨_, rfl⟩
  have par_102 : ∀ o ω p, h_loc_12131 o ω p ≤ block_matrix_complexity_bound * (C * (∑ p, al o (fun j => ω (ι j)) p + 1)) := by
    rintro o ω ⟨u, i | i⟩
    · exact hbe ▸ (hb ..).trans (Nat.le_mul_of_pos_left _ (by omega))
    · exact hbe ▸ (hM ..).trans (Nat.mul_le_mul_left _ (hr _))
  have key := hfin (𝒜.next 1) X X' R' h_loc_22922 π' ε extend_pair_index V'
    (fun k o ω => ∑ f, n k (ε (o, f)) fun j => ω (ι j)) (fun k b j => μ₃ (μ₂ (ce k b j))) h_loc_12131
    (fun u s => s.1.2.elim (fun i => μ₃ (bounded_weighted_family_estimate u ((s.1.1, i), s.2))) fun i => cm u ((s.1.1, i), s.2))
    ((block_matrix_complexity_bound + 11) * K₁) _ ((1 + card (H × (G₁ ⊕ G)) * block_matrix_complexity_bound * (2 * C)) * (B + card X))
    ((8 * lam + 1) * card H * Ψ + (2 * C * card X + card G * card H * card G * (block_matrix_complexity_bound * (𝒜.z * 𝒜.σ₁)) : ℕ)) hV'
    (fun k o => (((def_101 k o).comp ι).map fun s => ∑ f, s f).mono (by omega)) ?_ (mul_vec_eq_zero_of_det_ne_zero.congr fun ω a => ?_)
    (fun k o ω => (evr_100 ..).trans (Nat.le_mul_of_pos_left _ (by omega)))
    (fun o ω p => (par_102 ..).trans (Nat.mul_le_mul (by omega) (blm_100 ..))) (by dsimp only; omega)
    (fun ω hω => ?_) fun ω hω => ?_
  · obtain ⟨pm, h_loc_5659, projection_intertwines_matrix, key⟩ := key
    refine ⟨pm, h_loc_5659, _, projection_intertwines_matrix, key.mono (by omega) (hR'.trans (add_le_add h1 ?_)) ?_ (by omega) le_rfl, ?_⟩
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    · rw [add_assoc, add_assoc, add_assoc]
      refine Nat.add_le_add_left (le_trans ?_ (Nat.mul_le_mul (by omega : coordinate_not_mem ≤ t) (Nat.le_add_right ..))) _
      exact h_le_4595 ▸ collect_linear_bounds ..
    · have hG : (0 : ℝ) < card G₁ * card G := by exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
      have shifted_commutator_sandwich_eq_zero := (Nat.cast_le (α := ℝ)).2
        (Nat.mul_le_mul_right (card X) (by omega : 4 * C + card G₁ * card G * cF ≤ t))
      have mul_106 := (Nat.cast_le (α := ℝ)).2
        (Nat.mul_le_mul_right (𝒜.z * 𝒜.σ₁) (by omega : 2 * (card G * card H * card G * block_matrix_complexity_bound) ≤ t))
      rw [mul_add, mul_left_comm, mul_div_cancel₀ _ hG.ne']
      push_cast at shifted_commutator_sandwich_eq_zero mul_106 ⊢
      linarith
  · rintro o ⟨u, i | i⟩
    · exact hbe ▸ (((ist_100 o).comp ι).map (be · (u, i))).mono (by omega)
    · exact hbe ▸ h_loc_14723 o
  · simp only [hbe, FiniteCombinatorics_1.GradedFractionGenerators, Prod.forall, Sum.forall, forall_and, and_assoc, Sum.elim_inl, Sum.elim_inr, action_endpoint]
  · have shifted_commutator_sandwich_eq_zero := hW _ (hG ω hω)
    simp only [← ε.sum_comp, Fintype.sum_prod_type] at shifted_commutator_sandwich_eq_zero
    have mul_106 := Nat.mul_le_mul_left (card (H × (G₁ ⊕ G)) * block_matrix_complexity_bound) (def_100 _ (hG ω hω))
    rw [add_mul, one_mul, mul_assoc _ (2 * C)]
    refine add_le_add (shifted_commutator_sandwich_eq_zero.trans (Nat.le_add_right ..)) (le_trans ?_ mul_106)
    rw [mul_sum]
    exact sum_le_sum fun o _ => (sum_le_card_nsmul _ _ _ fun p _ => par_102 o ω p).trans_eq (mul_assoc ..).symm
  · obtain ⟨S, hS⟩ : ∃ S, S = ∑ k, ∑ x, n k x (fun j => ω (ι j)) ^ 2 := ⟨_, rfl⟩
    have com_109 : (S : ℝ) ≤ Ψ := by rw [hS]; exact_mod_cast h5 _ (hG ω hω)
    have shifted_commutator_sandwich_eq_zero : ∑ k, ∑ o, (∑ f, n k (ε (o, f)) fun j => ω (ι j)) ^ 2 ≤ card H * S := by
      simp only [hS, ← ε.sum_comp, Fintype.sum_prod_type, mul_sum (s := (univ : Finset D)),
        mul_sum (s := (univ : Finset X'))]
      exact sum_le_sum fun k _ => sum_le_sum fun o _ => sq_sum_le_card_mul_sum_sq
    have mul_106 := sum_quadratic_estimates (fun o => hE (al o fun j => ω (ι j)))
      (hS ▸ sum_reindexed_eq_twice_sum π' ε v fun k x => n k x (fun j => ω (ι j)) ^ 2) (hM2 ω hω)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := (Nat.cast_le (α := ℝ)).2 (add_le_add shifted_commutator_sandwich_eq_zero (mul_106.trans
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * C) hX) _) _)))
    simp only [hbe, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, smul_eq_mul]
    refine ad_mul_vec_eq_inclusion_mul_ad_mul_projection.trans ?_
    push_cast
    linarith [mul_le_mul_of_nonneg_left com_109 (by positivity : (0 : ℝ) ≤ (8 * lam + 1) * card H)]

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
