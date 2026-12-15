import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open w_arith.E.RationalUltrascale (is_profile_comparison)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

private theorem degree_difference_bound {A : MaskedCoefficientBounds} {c : ℝ} (hL : EquivariantRadialContraction A c) {q : Nat.Primes} {p : A.X q}
    (hp : (A.exi_101 q).compact_chart_density_gluing p = 0) {T T' : A.M.Sub Unit} (exists_weighted_homogeneous_monic_relation : A.finrank_adjoin_le_card_of_galois_labels T' = A.finrank_adjoin_le_card_of_galois_labels T) :
    A.projective_residue_value q p T - Real.log (q : ℕ) * (√(Con_101.is_term_conditional_prod T T') * dist p ProjectiveKobayashiChain.o) ≤ A.projective_residue_value q p T' := by
  have h := (hL.twist.exists_eval_growth_lipschitz q p p hp hp).2.2 T T'
  have exh_100 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 h).2 exh_100
  rw [mul_sub] at hb
  simp only [MaskedCoefficientBounds.projective_residue_value, exists_weighted_homogeneous_monic_relation]
  linarith

private theorem prime_log_product_bound {A : MaskedCoefficientBounds} {n : ℕ} {K : BlockMatrixModel A n} (hN : K.ScaleSeparationBounds_1) {q : Nat.Primes}
    {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.eval_append_rename_right 7 * K.J := by
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by have := hN.prime_pow_pos 15; positivity, ?_⟩
    rw [div_pow, one_pow, ← pow_mul]
    exact hδ
  have exh_100 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have h_loc_9582 : (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q : ℝ) ^ 7 := by rw [← pow_add]
  have h_loc_20698 := (hN.prime_pow_pos 8).ne'
  have h_loc_9734 := (hN.prime_pow_pos 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.lam * K.J) :=
        mul_le_mul hs hr (mul_nonneg exh_100 hr0) (by have := hN.prime_pow_pos 15; positivity)
    _ = K.eval_append_rename_right 7 * K.J := by
        rw [BlockMatrixModel.eval_append_rename_right, BlockMatrixModel.lam, h_loc_9582]
        field_simp

private theorem rank_one_comparison_bound (exists_ring_maps_with_nilpotent_images : specialization_number_field_matrix_condition) {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : PrimeTestData K dep τ) (hN : K.ScaleSeparationBounds_1)
    (hS : ValuativeRankOneBounds K dep τ) {T T' : A.M.Sub Unit} {U : place_system_index K dep}
    (h : a.weighted_residue_bound T U (1 / (K.Q : ℝ) ^ 32) 3) (h' : a.weighted_residue_bound T' U (1 / (K.Q : ℝ) ^ 32) 3) :
    Con_101.is_term_conditional_prod T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := hN.mul_pow_le_geometric_moment (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have hd := (exists_ring_maps_with_nilpotent_images a hN hS).2 T T' U _ _ 3 3 h h' hc
  have h_le_2297 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    div_le_div_of_nonneg_left zero_le_one (hN.prime_pow_pos 32) (hN.base_pow_mono (by norm_num))
  have h31 : 100 * (1 / (K.Q : ℝ) ^ 32) ≤ 1 / (K.Q : ℝ) ^ 31 :=
    hN.scaled_div_pow_le zero_le_one (by norm_num)
  have h_le_6153 : 1 / (K.Q : ℝ) ^ 31 ≤ 1 / (K.Q : ℝ) ^ 30 :=
    div_le_div_of_nonneg_left zero_le_one (hN.prime_pow_pos 30) (hN.base_pow_mono (by norm_num))
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := (one_div_pos.2 (hN.prime_pow_pos 32)).le
  linarith

private theorem sum_scaled_weights_le {A : MaskedCoefficientBounds} {n : ℕ} {K : BlockMatrixModel A n} (hN : K.ScaleSeparationBounds_1) :
    K.eval_append_rename_right 4 * K.J + K.eval_append_rename_right 7 * K.J + K.eval_append_rename_right 10 * K.J ≤ K.eval_append_rename_right 2 * K.J := by
  have h1 := hN.weighted_valuation_bound (i := 4) (j := 7) (by norm_num)
  have h2 := hN.weighted_valuation_bound (i := 7) (j := 10) (by norm_num)
  have h3 := hN.hundred_mul_later_le_earlier (i := 2) (j := 4) (by norm_num)
  have h4 := hN.scale_function_pos 4
  have h := mul_le_mul_of_nonneg_right (show K.eval_append_rename_right 4 + K.eval_append_rename_right 7 + K.eval_append_rename_right 10 ≤ K.eval_append_rename_right 2 by linarith)
    hN.scale_j_pos.le
  rw [add_mul, add_mul] at h
  exact h

theorem prime_bound_holds_1 : index_block_core_hypothesis := by
  intro _ exists_ring_maps_with_nilpotent_images valuation_bound_weighted_family A n ι _ _ K dep τ a hN hS V z x hz hx h_mem_2233
  obtain ⟨hxa, hW⟩ := hx
  have hb : ∀ β, x.s β ≤ 1 ∧ x.t β ≤ 1 := hW.1
  have hL := K.S.exists_bihomogeneous_coordinates
  set l := V.norm_kronecker_eq_mul x.s x.t x.β
  set T₀ := (V.x x.s x.t).step l
  have h_le_8740 : -(K.eval_append_rename_right 4 * K.J) ≤ A.projective_residue_value a.q a.Λ T₀ := V.eq_zero_of_mem_kernel _ _ _ hb
  have hadm : ∀ w, a.SmallRangeSequence w → embedding_exponent_bound K a.q a.InvolutionPreservingRepresentation 2 w := fun w hw l I => by
    have h1 := hw l I
    have hX : 0 ≤ ((a.q : ℕ) : ℝ) ^ a.InvolutionPreservingRepresentation l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by positivity
    push_cast at h1 ⊢
    linarith
  have h_loc_20785 : a.SmallRangeSequence 0 := fun i I => by
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  obtain ⟨hv1, -⟩ := valuation_bound_weighted_family a hN hS V
  have bounded_field_representation_one : ∀ T, A.exists_bounded_metric_extension (a.mv 0) T = T := fun T => by
    rw [a.eventually_bounded_scaled_displacement]
    exact A.arithmeticAction_1.one Unit T
  have h_loc_15247 : A.GeneratedSublattice T₀ := by
    have := (hv1 (a.mv 0) 0 x.s x.t l hW (a.polynomial_comparison_5 0 (hadm 0 h_loc_20785))).1.1
    rwa [bounded_field_representation_one] at this
  have hinv : ∀ g : configuration_permutation_subgroup, A.projective_residue_value a.q (g • a.Λ) (A.exists_bounded_metric_extension g T₀) = A.projective_residue_value a.q a.Λ T₀ :=
    fun g => (hL.twist.inv a.q g a.Λ).1 T₀ h_loc_15247
  have exists_weighted_homogeneous_monic_relation : ∀ g : configuration_permutation_subgroup, A.finrank_adjoin_le_card_of_galois_labels (A.exists_bounded_metric_extension g T₀) = A.finrank_adjoin_le_card_of_galois_labels T₀ := fun g => A.rank_invariant_under_extension g h_loc_15247
  have hvol : ∀ g : configuration_permutation_subgroup, (A.exi_101 a.q).compact_chart_density_gluing (g • a.Λ) = 0 :=
    fun g => (A.density_smul a.q g a.Λ).1.trans a.compact_chart_density_gluing
  have hsum := sum_scaled_weights_le hN
  have blo_104 := hN.scale_j_pos
  have h_loc_18332 := hN.scale_function_pos 7
  have h_loc_12663 := hN.scale_function_pos 10
  have h_loc_12209 := mul_pos h_loc_12663 blo_104
  change -(K.eval_append_rename_right 2 * K.J) ≤ A.projective_residue_value a.q (a.mv z • a.Λ) (A.exists_bounded_metric_extension (a.mv x.y) T₀)
  rcases h_mem_2233 with hy | ⟨hy, hst⟩ | ⟨h_loc_8439, eval2_smul_of_is_homogeneous⟩
  · rw [hy, hinv]
    nlinarith
  · rw [hy, bounded_field_representation_one]
    have pol_110 := (hv1 (a.mv z) z x.s x.t l hW (a.polynomial_comparison_5 z (hadm z hz))).2 hst
    have adj_101 := (hv1 (a.mv 0) 0 x.s x.t l hW (a.polynomial_comparison_5 0 (hadm 0 h_loc_20785))).2 hst
    rw [bounded_field_representation_one] at adj_101
    have hd : Con_101.is_term_conditional_prod (A.exists_bounded_metric_extension (a.mv z) T₀) T₀ ≤ 1 / (K.Q : ℝ) ^ 30 :=
      rank_one_comparison_bound exists_ring_maps_with_nilpotent_images a hN hS pol_110 adj_101
    have hc := degree_difference_bound hL (hvol (a.mv z)) (T := A.exists_bounded_metric_extension (a.mv z) T₀) (T' := T₀)
      (exists_weighted_homogeneous_monic_relation (a.mv z)).symm
    rw [hinv] at hc
    have hdist : dist (a.mv z • a.Λ) ProjectiveKobayashiChain.o = dist a.Λ ProjectiveKobayashiChain.o := by
      calc dist (a.mv z • a.Λ) ProjectiveKobayashiChain.o = dist (a.mv z • a.Λ) (a.mv z • (ProjectiveKobayashiChain.o : A.X a.q)) := by
            rw [(A.density_smul a.q (a.mv z) ProjectiveKobayashiChain.o).2]
        _ = dist a.Λ ProjectiveKobayashiChain.o := dist_smul _ _ _
    have hlip : Real.log (a.q : ℕ) * dist (a.mv z • a.Λ) ProjectiveKobayashiChain.o ≤
        (K.Q : ℝ) ^ 8 * K.lam * K.J := by
      rw [hdist]
      exact a.exists_eval_growth_lipschitz
    have hm : Real.log (a.q : ℕ) * (√(Con_101.is_term_conditional_prod (A.exists_bounded_metric_extension (a.mv z) T₀) T₀) *
        dist (a.mv z • a.Λ) ProjectiveKobayashiChain.o) ≤ K.eval_append_rename_right 7 * K.J := prime_log_product_bound hN hd dist_nonneg hlip
    clear hv1 pol_110 adj_101 hlip hdist hinv exists_weighted_homogeneous_monic_relation hvol bounded_field_representation_one h_loc_15247
    linarith
  · rw [h_loc_8439, a.eventually_bounded_scaled_displacement, one_smul]
    obtain ⟨h, h_le_545, hoff⟩ := a.small x.y eval2_smul_of_is_homogeneous
    have h_loc_2794 := (hv1 h x.y x.s x.t l hW hoff).1
    have h_le_1198 := (hv1 (a.mv x.y) x.y x.s x.t l hW (a.polynomial_comparison_5 x.y (hadm _ hxa))).1
    have hd : Con_101.is_term_conditional_prod (A.exists_bounded_metric_extension h T₀) (A.exists_bounded_metric_extension (a.mv x.y) T₀) ≤ 1 / (K.Q : ℝ) ^ 30 :=
      rank_one_comparison_bound exists_ring_maps_with_nilpotent_images a hN hS h_loc_2794 h_le_1198
    have hc := degree_difference_bound hL a.compact_chart_density_gluing (T := A.exists_bounded_metric_extension h T₀) (T' := A.exists_bounded_metric_extension (a.mv x.y) T₀)
      ((exists_weighted_homogeneous_monic_relation (a.mv x.y)).trans (exists_weighted_homogeneous_monic_relation h).symm)
    have hm := prime_log_product_bound hN hd dist_nonneg a.exists_eval_growth_lipschitz
    have homogeneous_component_mem_move := (hL.twist.exists_eval_growth_lipschitz a.q a.Λ (h • a.Λ) a.compact_chart_density_gluing (hvol h)).1 (A.exists_bounded_metric_extension h T₀)
    rw [hinv, dist_comm] at homogeneous_component_mem_move
    have h_cont_63 := (abs_le.1 homogeneous_component_mem_move).1
    clear hv1 h_loc_2794 h_le_1198 hoff hinv exists_weighted_homogeneous_monic_relation hvol bounded_field_representation_one h_loc_15247 homogeneous_component_mem_move
    linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm

namespace masked_coefficient_condition

theorem val_int_mul {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n) (k : ℤ) (f : K.C → ℤ) :
    K.val (fun I => k * f I) = (k : A.Pol_101) * K.val f := by
  simp only [BlockMatrixModel.val, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem exp_le_pow_mul_exp {A : MaskedCoefficientBounds} {n : ℕ} {K : BlockMatrixModel A n} (hK : K.ScaleSeparationBounds_1) {Q' : ℕ} (hQ : K.Q ^ 13 ≤ Q')
    {q x : ℝ} (hq : 0 < q) (e : ℕ) (h : (Q' : ℝ) * (x - e * Real.log q) ≤ K.J) :
    Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have h_loc_24509 : (0 : ℝ) < (Q' : ℝ) := (hK.prime_pow_pos 13).trans_le hQR
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hK.scale_j_pos (hK.prime_pow_pos 13)).le
  have h1 : x - e * Real.log q ≤ K.J / (K.Q : ℝ) ^ 13 :=
    ((le_div_iff₀' h_loc_24509).2 h).trans (div_le_div_of_nonneg_left hK.scale_j_pos.le (hK.prime_pow_pos 13) hQR)
  have h2 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 :=
    hK.scaled_div_pow_le hK.scale_j_pos.le (by norm_num)
  calc Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ Real.exp (e * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
        Real.exp_le_exp.2 (by linarith)
    _ = q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq]

end masked_coefficient_condition

theorem core_comparison_for_masked_coefficients : index_block_core_comparison_condition := by
  classical
  intro A T K a Q' M select_player_value y e hK hQ hlo_127 hι hV
  have hN := hK.num
  have tan_101 : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have exh_100 : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  obtain ⟨m, c', hm0, hm, hc'⟩ :=
    hK.finite_exponent_condition_1 (Fin select_player_value.length × T.ι) (fun p => y (select_player_value.get p.1) p.2) (by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul hlo_127 hι)
  let d : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ select_player_value then c' ((List.mem_iff_get.1 h).choose, l) else 0
  have hd : ∀ v ∈ select_player_value, ∀ l, m * y v l = K.val (d v l) ∧ (y v l = 0 → d v l = 0) ∧
      ∀ I, |(d v l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 13 + lie_hom_of_commutator (y v l)) := by
    intro v wed_100 l
    have hs := (List.mem_iff_get.1 wed_100).choose_spec
    have := hc' ((List.mem_iff_get.1 wed_100).choose, l)
    simp only [hs] at this
    simp only [d, wed_100, ↓reduceDIte]
    exact this
  have hb : ∀ v l I,
      |(d v l I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l I
    have hx := masked_coefficient_condition.exp_le_pow_mul_exp hN hQ tan_101 (e v l) (hV.adm v l).2
    by_cases wed_100 : v ∈ select_player_value
    · exact ((hd v wed_100 l).2.2 I).trans hx
    · simp only [d, wed_100, ↓reduceDIte, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
  have he : ∀ v l, e v l ≤ a.InvolutionPreservingRepresentation l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.homogeneous_relation_matrix l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.scale_j_pos.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.InvolutionPreservingRepresentation l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 exh_100
  refine ⟨m, fun v l I => ((a.q : ℕ) : ℤ) ^ (a.InvolutionPreservingRepresentation l - e v l) * d v l I,
    ⟨⟨hm0, hm⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v wed_100 => ?_, fun v wed_100 l => ?_⟩⟩
  ·
    show |(((((a.q : ℕ) : ℤ) ^ (a.InvolutionPreservingRepresentation l - e v l) * d v l I : ℤ)) : ℝ)| ≤
      ((1 : ℕ) : ℝ) * (((a.q : ℕ) : ℝ) ^ a.InvolutionPreservingRepresentation l * Real.exp (K.J / (K.Q : ℝ) ^ 12))
    push_cast
    rw [one_mul, abs_mul, abs_of_nonneg (pow_nonneg tan_101.le _)]
    calc ((a.q : ℕ) : ℝ) ^ (a.InvolutionPreservingRepresentation l - e v l) * |(d v l I : ℝ)|
        ≤ ((a.q : ℕ) : ℝ) ^ (a.InvolutionPreservingRepresentation l - e v l) *
            (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) :=
          mul_le_mul_of_nonneg_left (hb v l I) (pow_nonneg tan_101.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.InvolutionPreservingRepresentation l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [← mul_assoc, pow_sub_mul_pow _ (he v l)]
  ·
    have h0 : d v l = 0 := by
      by_cases wed_100 : v ∈ select_player_value
      · exact (hd v wed_100 l).2.1 hy
      · funext I
        simp only [d, wed_100, ↓reduceDIte, Pi.zero_apply]
    funext I
    simp [h0]
  ·
    have hs : e v = 0 := hV.small v wed_100
    refine ⟨d v, fun l I => ?_, ?_⟩
    · simpa [hs] using hb v l I
    · funext l I
      simp [hs, mul_comm]
  ·
    have h1 := (hd v wed_100 l).1
    rw [masked_coefficient_condition.val_int_mul, ← h1]
    push_cast
    ring

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

namespace arithmetic_matrix_specialization_condition

variable {ι : Type} {dep : ι → ℕ}

def normalized_weight_value {R : Type} [One R] (u : ι → R) : NormalizedWeightCoordinates dep → R
  | (_, false) => 1
  | (β, true) => u (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)

theorem is_unit_weighted_product {R : Type} [Monoid R] {u : ι → R} (hu : ∀ l, IsUnit (u l)) (α : NormalizedWeightCoordinates dep) :
    IsUnit (normalized_weight_value u α) := by
  rcases α with ⟨β, _ | _⟩
  · exact isUnit_one
  · exact hu _

theorem lifted_basis_unit_row_scale {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type} (w : Matrix σ B (witt_vector_ring p))
    (c : σ → witt_vector_ring p) (hc : ∀ α, IsUnit (c α)) (hw : IntegralDifferentialBasis w) :
    IntegralDifferentialBasis (Matrix.of fun α l => c α * w α l) := by
  let v : σ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  have h := hw.units_smul v
  unfold IntegralDifferentialBasis
  convert h using 1
  funext α l
  simp [v, WittVector.mul_coeff_zero, Units.smul_def]

end arithmetic_matrix_specialization_condition

open arithmetic_matrix_specialization_condition in
theorem residue_finiteness_1 : disjoint_index_blocks_core_hypothesis := by
  intro hR A n ι _ _ K dep P E u hP hE hu
  refine ⟨fun α l => normalized_weight_value u α * P.2 (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep) α l),
    lifted_basis_unit_row_scale _ _ (is_unit_weighted_product hu) (((hR K).1 (NormalizedWeightCoordinates dep)).frame P), fun z y s t b hy => ?_⟩
  have hfr : Matrix.of (G.exists_fraction_of_adjoin_eq dep y fun α l => normalized_weight_value u α * P.2 (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep) α l)) =
      Matrix.of fun α l => normalized_weight_value u α * P.2 (normalized_weight_polynomial K dep z α l) := by
    funext α l
    rcases α with ⟨β, _ | _⟩
    · simp [G.exists_fraction_of_adjoin_eq, normalized_weight_polynomial, normalized_weight_value, ← hy]
      ring
    · rfl
  simp only [weighted_residue_subobject, specializes_of_normalized_monomials, SubobjectIntervalQuotient.field_range_le_of_ratios_generate, hfr]
  exact congrArg (fun x => x.step (b * K.sig))
    ((K.S.cont P hP).exists_nonsingular_derivative_matrix.unit _ _ _ _ hE (((hR K).2 dep z z).2.2.2.2.1 P) (is_unit_weighted_product hu))

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

private theorem parameter_bounds_of_product_le {n Q V U p r : ℕ} (hQ : 100 ≤ Q) (hV : 1 ≤ V) (hn : 0 < n)
    (hc : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) :
    10000 ≤ U ∧ V ≤ U ∧ Q ≤ U ∧ r + 1 ≤ U := by
  have h_loc_3705 : 1 ≤ Q := by omega
  have hB : 0 < (p + 1) ^ n * (r + 1) ^ n := by positivity
  have hA : Q ^ 100 * V ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_right _ hB
  have h_loc_18083 : 0 < Q ^ 100 := by positivity
  have h_le_2823 : V ≤ Q ^ 100 * V := Nat.le_mul_of_pos_left _ h_loc_18083
  have h_le_4957 : Q ^ 100 ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  have h_le_8450 : Q ≤ Q ^ 100 := le_self_pow h_loc_3705 (by norm_num)
  have h2 : 100 ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hQ 2
  have h2' : Q ^ 2 ≤ Q ^ 100 := Nat.pow_le_pow_right h_loc_3705 (by norm_num)
  have hr : r + 1 ≤ (r + 1) ^ n := le_self_pow (by omega) hn.ne'
  have h_loc_7462 : (r + 1) ^ n ≤ (p + 1) ^ n * (r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
  have hAB : (p + 1) ^ n * (r + 1) ^ n ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  norm_num at h2
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem scaled_power_bounds_1 {J u v x z : ℝ} (hu : 0 < u) (wed_100 : v ≤ u ^ 4) (blo_104 : 0 ≤ J)
    (hx : x ≤ z) (hz : z * u ^ 4 ≤ v * J) : x ≤ z ∧ z ≤ 2 * J ∧ z ≤ v * J / u ^ 4 := by
  have h_lt_332 : 0 < u ^ 4 := by positivity
  have h1 : z ≤ v * J / u ^ 4 := (le_div_iff₀ h_lt_332).2 hz
  have h2 : v * J / u ^ 4 ≤ J := by
    rw [div_le_iff₀ h_lt_332, mul_comm J]
    exact mul_le_mul_of_nonneg_right wed_100 blo_104
  exact ⟨hx, by linarith, h1⟩

private theorem dyadic_approximation_bounds {W u x z z' : ℝ} {p : ℕ} (hx : 0 ≤ x) (hp₁ : 4 * u ^ 4 ≤ 2 ^ p)
    (hp₂ : 2 ^ p ≤ 8 * u ^ 4) (h_arg_6417 : 8 * x * u ^ 4 ≤ z) (h_mem_2367 : z ≤ W)
    (hlo : z / 2 ^ p ≤ z') (hhi : z' ≤ z / 2 ^ p + 6 * x) :
    x ≤ z' ∧ z' * u ^ 4 ≤ W := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hap : z / 2 ^ p * 2 ^ p = z := div_mul_cancel₀ z h2p.ne'
  have h_loc_8439 : 0 ≤ z := le_trans (by positivity) h_arg_6417
  have ha0 : 0 ≤ z / 2 ^ p := div_nonneg h_loc_8439 h2p.le
  constructor
  · have h1 : x * 2 ^ p ≤ x * (8 * u ^ 4) := mul_le_mul_of_nonneg_left hp₂ hx
    have h2 : x * 2 ^ p ≤ z / 2 ^ p * 2 ^ p := by linarith
    have : x ≤ z / 2 ^ p := le_of_mul_le_mul_right h2 h2p
    linarith
  · have h1 : z / 2 ^ p * (4 * u ^ 4) ≤ z / 2 ^ p * 2 ^ p := mul_le_mul_of_nonneg_left hp₁ ha0
    have h2 : z' * u ^ 4 ≤ (z / 2 ^ p + 6 * x) * u ^ 4 :=
      mul_le_mul_of_nonneg_right hhi (by positivity)
    linarith

theorem finite_sum_estimate : index_block_core_compatibility_condition := by
  intro hL F _ _ n Q V U p j₀ J t G hP
  obtain ⟨hQ, hn, h_le_2579, hV, hUt⟩ := hP.hundred_le_Q
  obtain ⟨hp₁, hp₂, -⟩ := hP.depth
  obtain ⟨blo_104, -, -, -⟩ := hP.size
  obtain ⟨-, hKW, -⟩ := hP.level
  obtain ⟨hU, hVU, h_loc_3196, h_loc_5218⟩ := parameter_bounds_of_product_le hQ (by omega) hn (hP.count G.r G.r_le)
  obtain ⟨hℓ, h_loc_7648⟩ := G.weight
  have hu : (10000 : ℝ) ≤ U := by exact_mod_cast hU
  have hu0 : (0 : ℝ) < U := by linarith
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have h_loc_10340 : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have h_le_1175 : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have h_loc_6260 : (n : ℝ) ≤ U := by exact_mod_cast h_le_2579.trans h_loc_3196
  have h_loc_16199 : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast h_loc_5218
  have hP₁ : 4 * (U : ℝ) ^ 4 ≤ 2 ^ p := by exact_mod_cast hp₁
  have hP₂ : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hp₂
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := (one_le_pow₀ hu1).trans hUt
  have pol_110 : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ mem_base_of_mem_dvr_localizations
  have hV4 : (V : ℝ) ≤ (U : ℝ) ^ 4 := h_loc_10340.trans (le_self_pow₀ hu1 (by norm_num))
  have hK : 4 ≤ E.PrimeResidueEstimates.residue_index n * 530 := by
    unfold E.PrimeResidueEstimates.residue_index
    omega
  have differential_compatibility_5 : t ^ 4 ≤ J := (pow_le_pow_right₀ mem_base_of_mem_dvr_localizations hK).trans hKW
  have h_loc_1829 : 100 * (U : ℝ) ^ 5 ≤ t :=
    calc 100 * (U : ℝ) ^ 5 ≤ U * (U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (U : ℝ) ^ 6 := by ring
      _ ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
      _ ≤ t := hUt
  have h_loc_16547 : t ≤ t ^ 2 := le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)
  have admissible_polynomial_condition_1 : 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ J :=
    calc 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ t ^ 2 * t ^ 2 :=
          mul_le_mul_of_nonneg_right (h_loc_1829.trans h_loc_16547) (sq_nonneg t)
      _ = t ^ 4 := by ring
      _ ≤ J := differential_compatibility_5
  have h_loc_16021 : 0 ≤ J := le_trans (by positivity) admissible_polynomial_condition_1
  have h_mem_788 : J ≤ V * J := le_mul_of_one_le_left h_loc_16021 (by linarith)
  have h_loc_1876 : (U : ℝ) * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hu1 (by norm_num)) (sq_nonneg t)
  have h_loc_6250 : (U : ℝ) ^ 4 * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu1 (by norm_num)) (sq_nonneg t)
  have h_le_6639 : 0 ≤ (U : ℝ) ^ 4 * t ^ 2 := by positivity
  have hW : 8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J := by linarith
  have hstart : ∀ i ∈ Finset.range (G.r + 1),
      8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J - (G.ℓ + 4 * t ^ 2) * i ∧
        V * J - (G.ℓ + 4 * t ^ 2) * i ≤ V * J := by
    intro i hi
    have hi' : (i : ℝ) ≤ G.r := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hc0 : 0 ≤ G.ℓ + 4 * t ^ 2 := by positivity
    have h1 : (G.ℓ + 4 * t ^ 2) * i ≤ (G.ℓ + 4 * t ^ 2) * G.r :=
      mul_le_mul_of_nonneg_left hi' hc0
    have h2 : t ^ 2 * G.r ≤ t ^ 2 * U := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    have h3 : 0 ≤ (G.ℓ + 4 * t ^ 2) * i := by positivity
    constructor <;> nlinarith
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [prime_scale_grid, Finset.mem_insert, Finset.mem_biUnion] at hz
    rcases hz with rfl | rfl | ⟨i, hi, hz'⟩
    · exact scaled_power_bounds_1 hu0 hV4 h_loc_16021 le_rfl (by linarith)
    · exact scaled_power_bounds_1 hu0 hV4 h_loc_16021 (by linarith) (by linarith)
    · obtain ⟨hlo, hhi⟩ := (hL (t ^ 2) p _ pol_110 (by linarith [hstart i hi])).2 z hz'
      obtain ⟨h1, h2⟩ := dyadic_approximation_bounds (sq_nonneg t) hP₁ hP₂ (hstart i hi).1
        (hstart i hi).2 hlo hhi
      exact scaled_power_bounds_1 hu0 hV4 h_loc_16021 h1 h2
  · have hcard : (prime_scale_grid p G.r (V * J) G.ℓ t).card ≤ 2 + U * (8 * U ^ 4) := by
      unfold prime_scale_grid
      refine (Finset.card_insert_le _ _).trans ?_
      refine (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans ?_
      have hb := Finset.card_biUnion_le_card_mul (Finset.range (G.r + 1))
        (fun i : ℕ => ArithmeticScaleData.complex_matrix_reduction_consequences (t ^ 2) p (V * J - (G.ℓ + 4 * t ^ 2) * i)) (2 ^ p)
        fun i hi =>
        (hL (t ^ 2) p _ pol_110 (by linarith [hstart i hi])).1
      rw [Finset.card_range] at hb
      have hm : (G.r + 1) * 2 ^ p ≤ U * (8 * U ^ 4) := Nat.mul_le_mul h_loc_5218 hp₂
      omega
    have h_loc_11165 : ((prime_scale_grid p G.r (V * J) G.ℓ t).card : ℝ) ≤ 2 + U * (8 * (U : ℝ) ^ 4) := by
      exact_mod_cast hcard
    have height_bound_prod : 100 * (n : ℝ) * (prime_scale_grid p G.r (V * J) G.ℓ t).card ≤
        100 * U * (2 + U * (8 * (U : ℝ) ^ 4)) :=
      mul_le_mul (by linarith) h_loc_11165 (Nat.cast_nonneg _) (by positivity)
    have abv_100 : (U : ℝ) ≤ (U : ℝ) ^ 6 := le_self_pow₀ hu1 (by norm_num)
    have h7 : 1000 * (U : ℝ) ^ 6 ≤ (U : ℝ) ^ 7 :=
      calc 1000 * (U : ℝ) ^ 6 ≤ U * (U : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 7 := by ring
    have h_le_2297 : (U : ℝ) ^ 7 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
    have height_affine_pair_le : t ≤ t ^ 3 := le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)
    have e : 100 * (U : ℝ) * (2 + U * (8 * (U : ℝ) ^ 4)) = 200 * U + 800 * (U : ℝ) ^ 6 := by ring
    linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end
