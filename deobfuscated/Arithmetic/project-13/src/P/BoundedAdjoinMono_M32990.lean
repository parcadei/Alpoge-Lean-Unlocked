import P.ExistsChartForParameterFiber_M12801
import P.BoundedAdjoinMono_M89857
import P.MatrixMeasureMulLe_M23272

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation polynomial_elimination_condition_70)
open w_arith.FixedDegree_1.WittEvaluationSpaces

namespace fixed_degree_polynomial_transfer

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

theorem witt_evaluation_mul_mem (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) (𝔅 : Submodule K S) {a b : ℝ}
    {y y' : S}
    (hy : y ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) w a) (hy' : y' ∈ witt_evaluation_submodule p K (m + 1) w b) :
    y * y' ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) w (a + b) := by
  have h := Submodule.mul_mem_mul hy hy'
  rw [mul_assoc] at h
  refine (Submodule.mul_le.2 fun c hc d hd => Submodule.mul_mem_mul hc ?_) h
  exact (Submodule.mul_le.2 fun c hc d hd => mul_mem_witt_evaluation_submodule hL w hc hd) hd

theorem eval_monomial_mem_weight_filtration (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {α β : Type} {c : ℕ}
    (a : Matrix α β (WittVector p S)) (ha : ∀ i k, bounded_adjoin_representation p K (m + 1) w c (a i k))
    (b : Mat_100 fun _ : α × β => m + 1) :
    ev K (fun _ : α × β => m + 1) (fun q => a q.1 q.2) (monomial b 1) ∈ witt_evaluation_submodule p K (m + 1) w
      ((c : ℝ) * (Finsupp.weight (fun v : RelationTerm (fun _ : α × β => m + 1) => p ^ v.1.2) b : ℕ) /
          p ^ m) := by
  obtain ⟨hmono, h1, hmul, -, -, -, -, -⟩ := hL p K (m + 1) η S w
  have height_bound_prod := witt_coefficient_submodule_membership.prod_pow_mem_indexed_ideal (witt_evaluation_submodule p K (m + 1) w) h1 hmul
    (fun v : RelationTerm (fun _ : α × β => m + 1) => (a v.1.1.1 v.1.1.2).coeff v.1.2)
    (fun v => (c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1)) (fun v => ha _ _ _ v.2) b
  have exi_115 : ev K (fun _ : α × β => m + 1) (fun q => a q.1 q.2) (monomial b 1) =
      b.prod fun v e => (a v.1.1.1 v.1.1.2).coeff v.1.2 ^ e := by
    simp [ev, aeval_monomial]
  rw [exi_115]
  refine hmono (le_of_eq ?_) height_bound_prod
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

omit [Fact p.Prime] in
theorem weight_of_column_sums {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    (b : Mat_100 fun _ : κ × μ => m + 1) (I : Mat_100 fun _ : μ => m + 1)
    (hcol : ∀ k, ∑ i, exists_ring_maps_with_nilpotent_images p b (i, k) = exists_ring_maps_with_nilpotent_images p I k) :
    Finsupp.weight (fun v : RelationTerm (fun _ : κ × μ => m + 1) => p ^ v.1.2) b =
      Finsupp.weight (fun v : RelationTerm (fun _ : μ => m + 1) => p ^ v.1.2) I := by
  rw [← witt_coefficient_submodule_membership.sum_coordinate_weights_eq_weight, ← witt_coefficient_submodule_membership.sum_coordinate_weights_eq_weight, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => hcol k

theorem bounded_matrix_representation {Γ θ : ℕ} (hL : polynomial_elimination_condition_70) (hΓ : 2 * m + 2 ≤ Γ)
    (w : η → WittVector p S)
    {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] {c : ℕ}
    (a : Matrix κ μ (WittVector p S)) (ha : ∀ i k, bounded_adjoin_representation p K (m + 1) w c (a i k))
    (b : Mat_100 fun _ : κ × μ => m + 1)
    (I : Mat_100 fun _ : μ => m + 1) (hcol : ∀ k, ∑ i, exists_ring_maps_with_nilpotent_images p b (i, k) = exists_ring_maps_with_nilpotent_images p I k)
    (hI : index p m Γ I < θ * p ^ m) :
    ev K (fun _ : κ × μ => m + 1) (fun q => a q.1 q.2) (monomial b 1) ∈ witt_evaluation_submodule p K (m + 1) w
        ((c * θ : ℕ) : ℝ) := by
  refine witt_evaluation_submodule_mono hL w ?_ (eval_monomial_mem_weight_filtration hL w a ha b)
  have hW := witt_coefficient_submodule_membership.weight_le_index (p := p) (m := m) (Γ := Γ) (by omega) I
  rw [weight_of_column_sums b I hcol]
  have hle : (Finsupp.weight (fun v : RelationTerm (fun _ : μ => m + 1) => p ^ v.1.2) I : ℝ) ≤
      θ * p ^ m := by
    exact_mod_cast (by omega : Finsupp.weight (fun v : RelationTerm (fun _ : μ => m + 1) => p ^ v.1.2) I ≤
                         θ * p ^ m)
  have hpos : (0 : ℝ) < p ^ m := by have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
                                    positivity
  rw [div_le_iff₀ hpos]
  have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
  push_cast
  linarith

theorem witt_coordinate_matrix_lift (hL : polynomial_elimination_condition_70) (lin : witt_coordinate_polynomial_condition) {Γ θ c : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    {ι μ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] (Q : AnalyticCoordinateData K (m + 1) ι) (x : WittCoordinateLift p ι S)
    (ν : Matrix ι μ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
    (hν : ∀ l i, bounded_adjoin_representation p K (m + 1) w c (ν l i)) (hei_109 : wit_100 p m Γ θ x Q 𝔅)
    (I : Mat_100 fun _ : μ => m + 1)
    (hI : index p m Γ I < θ * p ^ m) :
    (map_of_equiv_add_smul p m x ν Q).coeff I ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) w ((c * θ : ℕ) : ℝ) := by
  obtain ⟨M, hM, hM'⟩ := lin p m Γ K ι μ (by omega)
  rw [(hM' S ν I).2 x Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  rw [(M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  obtain ⟨-, hcol, hidx⟩ := hM I' I b hb
  rw [show monomial b ((M I' I).coeff b) = (M I' I).coeff b • monomial b (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
  exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul (hei_109 I' (by omega))
    (bounded_matrix_representation hL hΓ w ν hν b I hcol hI))

theorem product_relation_span_bound {A : Type} [CommRing A] [Algebra K A] {E₁ E₂ h_arg_8598 : Submodule K A}
    {U V U' V' X Y β C N : A}
    (hU : U * U' = 1) (hV : V * V' = 1) (hXY : X * Y = β * U * V)
    (hC : U * C ∈ Submodule.span K {X} * E₁ ⊔ h_arg_8598) (hN : V * N ∈ Submodule.span K {Y} * E₂) :
    ∃ e₁ ∈ E₁, ∃ e₂ ∈ E₂, ∃ b ∈ h_arg_8598, C * N = β * (e₁ * e₂) + b * (U' * N) := by
  obtain ⟨y, hy, b, hb, hyb⟩ := Submodule.mem_sup.1 hC
  obtain ⟨e₁, he₁, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  obtain ⟨e₂, he₂, he⟩ := Submodule.mem_span_singleton_mul.1 hN
  refine ⟨e₁, he₁, e₂, he₂, b, hb, ?_⟩
  linear_combination (-U' * N) * hyb - C * N * hU - U' * X * e₁ * N * hV - U' * X * e₁ * V' * he +
    U' * V' * e₁ * e₂ * hXY + β * e₁ * e₂ * V * V' * hU + β * e₁ * e₂ * hV

theorem valuation_le_of_differential_comparison {ι : Type} [Fintype ι] (κ : ValuativeRankOneBounds ι) {D W : ℕ} (h : κ.valuation_weight_bound W) :
    κ.coordinate_pow_mem_of_homogeneous_system D W ≤ D + 1 + W + 3 * (Fintype.card ι * W) := by
  have hs : ∑ l, (κ.e l).natAbs ≤ Fintype.card ι * W := by
    calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : ι, W := Finset.sum_le_sum fun l _ => h.1 l
      _ = Fintype.card ι * W := by simp
  have hk : ∀ i : Fin 3, ![0, D + 2 * ∑ l, (κ.e l).natAbs + 1, W + ∑ l, (κ.e l).natAbs] i ≤
      D + 1 + W + 3 * ∑ l, (κ.e l).natAbs := by
    intro i
    fin_cases i <;> simp <;> omega
  unfold ValuativeRankOneBounds.coordinate_pow_mem_of_homogeneous_system
  exact (hk κ.kind).trans (by omega)

theorem three_sq_le_four_cube {a : ℕ} (h1 : 1 ≤ a) : 3 * (a * a) ≤ 4 * a ^ 3 := by
  have : a * a * 1 ≤ a * a * a := Nat.mul_le_mul_left _ h1
  calc 3 * (a * a) = 3 * (a * a * 1) := by ring
    _ ≤ 3 * (a * a * a) := Nat.mul_le_mul_left _ this
    _ ≤ 4 * a ^ 3 := by ring_nf; omega

theorem shifted_power_bounds {a : ℕ} (h2 : 2 ≤ a) : 4 * a ^ 3 ≤ a ^ 5 ∧ a ^ 5 ≤ a ^ 10 := by
  refine ⟨?_, Nat.pow_le_pow_right (by omega) (by norm_num)⟩
  have : 4 ≤ a ^ 2 := by nlinarith
  calc 4 * a ^ 3 ≤ a ^ 2 * a ^ 3 := Nat.mul_le_mul_right _ this
    _ = a ^ 5 := by ring

end fixed_degree_polynomial_transfer

open fixed_degree_polynomial_transfer in
theorem fixed_degree_transfer : fixed_degree_polynomial_transfer := by
  intro hL lin exists_universal_support_polynomial exi_200 h_loc_7224 h_loc_12429 hCD p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f
      I hC hΓ hk h_le_2504 hB
    hI h_loc_20356 h_mem_1697
  obtain ⟨-, -, -, h_loc_17433, hσ, -⟩ := hC.deg_101
  obtain ⟨-, huv, hU⟩ := hC.units
  obtain ⟨hxE, -, hE⟩ := hC.elements
  obtain ⟨-, h_loc_15316⟩ := hC.val_111
  obtain ⟨-, -, h_loc_7991⟩ := h_loc_15316 f
  obtain ⟨-, house_zero_2, hfr, hβ⟩ := h_loc_7991 j
  obtain ⟨⟨-, u', huu', hu'⟩, ⟨wed_100, v', hvv', hv'⟩⟩ := huv (P.shape f).real
  have hsize := hC.size
  have h_loc_10976 := hC.degree_lt
  have hT : 1 ≤ T := by omega
  have h_le_7363 : θ' ≤ k := by omega
  have hu : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 :=
    Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ huu')
  have hinv : Ring.inverse (z.u (P.shape f).real) = u' := by
    calc Ring.inverse (z.u (P.shape f).real) =
          Ring.inverse (z.u (P.shape f).real) * (z.u (P.shape f).real * u') := by
          rw [huu', mul_one]
      _ = u' := by rw [← mul_assoc, mul_comm (Ring.inverse _), hu, one_mul]
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S),
      ∀ i k, a i k = z.b j f (i, k) * v' ^ P.σ j k := ⟨fun i k => _, fun _ _ => rfl⟩
  have hb : ∀ q, bounded_adjoin_representation p K (m + 1) w g (z.b j f q) := fun q => hE (some j) f (Sum.inr (some q))
  have hlo_136 : ∀ i k, bounded_adjoin_representation p K (m + 1) w (g + g * g : ℕ) (a i k) := fun i k => by
    rw [ha]
    exact boa_100 hL w (by exact_mod_cast Nat.add_le_add_left
                                 (Nat.mul_le_mul_right g ((hσ j).2 k)) g)
      (bounded_adjoin_representation_mul hL w (hb (i, k)) (bounded_adjoin_representation_pow hL w hv' (P.σ j k)))
  have h_loc_8438 : ∀ n : ℕ, z.v (P.shape f).real ^ n * v' ^ n = 1 := fun n => by
    rw [← mul_pow, hvv', one_pow]
  have hcol : P.indexed_block_matrix z j = P.exists_chart_for_parameter_fiber z j f * a := by
    refine Matrix.ext fun l k => ?_
    simp only [SplitIndexSystem.indexed_block_matrix, SplitIndexSystem.exists_chart_for_parameter_fiber, Matrix.mul_apply, ha]
    calc z.x l * P.valuation_comparison_of_linear_forms z j l k = z.x l * Ring.inverse (z.u (P.shape f).real) * v' ^ P.σ j k *
          (z.u (P.shape f).real * z.v (P.shape f).real ^ P.σ j k * P.valuation_comparison_of_linear_forms z j l k) := by
          linear_combination (-(z.x l * P.valuation_comparison_of_linear_forms z j l k *
              (z.v (P.shape f).real ^ P.σ j k * v' ^ P.σ j k))) * hu -
            z.x l * P.valuation_comparison_of_linear_forms z j l k * h_loc_8438 (P.σ j k)
      _ = _ := by
          rw [hfr l k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination (z.x l * v' ^ P.σ j k * z.b j f (i, k) * z.y j f (some l, i)) * hu
  have hy : ∀ q, bounded_adjoin_representation p K (m + 1) w g (z.y j f q) := fun q => hE (some j) f (Sum.inl (Sum.inr q))
  have hch : ∀ l i, bounded_adjoin_representation p K (m + 1) w (g + (g + g) : ℕ) (P.exists_chart_for_parameter_fiber z j f l i) := fun l i => by
    unfold SplitIndexSystem.exists_chart_for_parameter_fiber
    rw [hinv]
    refine bounded_adjoin_representation_mul hL w (hxE l).1 (bounded_adjoin_representation_add hL w ?_ ?_)
    · exact boa_100 hL w (by exact_mod_cast Nat.le_add_right g g) (hy _)
    · have h := bounded_adjoin_representation_mul hL w (bounded_adjoin_representation_mul hL w (bounded_adjoin_int_cast (K := K) hL w 0 ((P.shape f).e l))
          (hy (none, i))) hu'
      simpa using h
  obtain ⟨M, hM, hM'⟩ := lin p m Γ K (Fin (s + r)) (Fin (s + r)) (by omega)
  rw [hcol, (hM' S a I).1 _ z.x (P.exists_chart_for_parameter_fiber z j f) Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  rw [(M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b h_le_6898 => ?_
  obtain ⟨height_bihomogeneous_le, h_loc_16242, hidx⟩ := hM I' I b h_le_6898
  rw [show monomial b ((M I' I).coeff b) = (M I' I).coeff b • monomial b (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  have hI' : index p m Γ I' < (θ' + 1) * p ^ m := by omega
  have hN := bounded_matrix_representation hL hΓ w a hlo_136 b I h_loc_16242 hI
  have h_le_4383 : (g + g * g) * (θ' + 1) ≤ (g + k + 2) ^ 3 := by
    calc (g + g * g) * (θ' + 1) ≤ ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
          Nat.mul_le_mul (by nlinarith) (by omega)
      _ = (g + k + 2) ^ 3 := by ring
  have hK := shifted_power_bounds (a := g + k + 2) (by omega)
  have hright : ∀ d : ℕ, d ≤ (g + k + 2) ^ 5 →
      (map_of_equiv_add_smul p m z.x (P.exists_chart_for_parameter_fiber z j f) Q).coeff I' ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) w (d : ℝ) →
      (map_of_equiv_add_smul p m z.x (P.exists_chart_for_parameter_fiber z j f) Q).coeff I' * ev K _ (fun q => a q.1 q.2) (monomial b 1) ∈
        Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
          witt_evaluation_submodule p K (m + 1) (P.eval2_pderiv_sum_smul_map z (some j) f) (2 * (g + k + 2) ^ 10 : ℕ) ⊔
        𝔅 * witt_evaluation_submodule p K (m + 1) w (2 * (g + k + 2) ^ 10 : ℕ) := by
    intro d hd h_loc_18780
    refine Submodule.mem_sup_right ?_
    have h := witt_evaluation_mul_mem hL w 𝔅 h_loc_18780 hN
    refine (Submodule.mul_le.2 fun c hc d' hd' =>
        Submodule.mul_mem_mul hc (witt_evaluation_submodule_mono hL w ?_ hd')) h
    exact_mod_cast (by omega : d + (g + g * g) * (θ' + 1) ≤ 2 * (g + k + 2) ^ 10)
  have hsr : s + r ≤ g + k + 2 := by omega
  have h_loc_8429 : g ≤ g + k + 2 := by omega
  by_cases hlo : index p m Γ I' < θ' * p ^ m
  · refine hright _ ?_ (witt_coordinate_matrix_lift hL lin hΓ Q z.x (P.exists_chart_for_parameter_fiber z j f) w 𝔅 hch h_le_2504 I' hlo)
    calc (g + (g + g)) * θ' ≤ (3 * (g + k + 2)) * (g + k + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * ((g + k + 2) * (g + k + 2)) := by ring
      _ ≤ 4 * (g + k + 2) ^ 3 := three_sq_le_four_cube (by omega)
      _ ≤ (g + k + 2) ^ 5 := hK.1
  by_cases hUc : ∃ i, T * p ^ m ≤ exists_ring_maps_with_nilpotent_images p I' i
  · obtain ⟨i, hi⟩ := hUc
    have hQ : Q ∈ weight_filtration_1 p _ K 1 (((s + r) * (D + 1) : ℕ) : ℝ) :=
        h_loc_7224 p m K (Fin s ⊕ Fin r) Q _ fun b hb => by
      calc ∑ l, exists_ring_maps_with_nilpotent_images p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
            Finset.sum_le_sum fun l _ => hC.witt_auxiliary_polynomial_of_char_p.2.1 b hb l
        _ = (s + r) * (D + 1) * p ^ m := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_sum, mul_assoc]
    have h_lt_654 : 2 * Fintype.card (Fin s ⊕ Fin r) * ((s + r) * (D + 1)) < B := by
      have := hC.eq_zero_of_grid_vanishing
      simp only [Fintype.card_sum, Fintype.card_fin]
      calc 2 * (s + r) * ((s + r) * (D + 1)) = 2 * (s + r) ^ 2 * (D + 1) := by ring
        _ < B := this
    have h := exists_universal_support_polynomial p m Γ θ' B (T - 1) ((s + r) * (D + 1)) (g + (g + g)) K S (Fin s ⊕ Fin r)
        (Fin (s + r)) η Q z.x
      (P.exists_chart_for_parameter_fiber z j f) w 𝔅 I' i (by omega)
          (by have := hC.g_lt_prime; omega) h_lt_654 hQ hC.directional_derivative_eval hch h_le_2504 hI'
      (by rwa [Nat.sub_add_cancel hT])
    refine hright _ ?_ h
    calc (g + (g + g)) * ((s + r) * (D + 1)) ≤ (3 * (g + k + 2)) * ((g + k + 2) * (g + k + 2)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul hsr (by omega))
      _ = 3 * (g + k + 2) ^ 3 := by ring
      _ ≤ 4 * (g + k + 2) ^ 3 := by omega
      _ ≤ (g + k + 2) ^ 5 := hK.1
  by_cases h_loc_1476 : ∑ i : Fin (s + r) with j.val ≤ i.val,
      exists_ring_maps_with_nilpotent_images p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m
  · exact hright _ le_rfl (hCD p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f hC hΓ hk h_le_2504
        hB I' hI' h_loc_1476)
  simp only [not_exists, not_le] at hUc
  have height_cons_one_le_sum : (z.v (P.shape f).real).coeff 0 ≠ 0 :=
      (is_unit_coeff_zero_of_witt_expression_bound ⟨wed_100, v', hvv', hv'⟩).ne_zero
  have exists_norm_reduction : 2 * Finsupp.weight (fun q : RelationTerm (fun _ : Fin (s + r) × Fin (s + r) => m + 1) =>
      q.1.2 * p ^ q.1.2) b <
      p ^ m := by
    have : (θ' + 1) * p ^ m = θ' * p ^ m + p ^ m := by ring
    omega
  have h_loc_16003 := exi_200 p m (s + r) j T (P.y j) (P.G j) (Finset.univ.sup (P.σ j)) K S
      (fun q => a q.1 q.2) (z.b j f)
    (z.v (P.shape f).real) (P.σ j) b height_cons_one_le_sum
        (fun q => by rw [ha]; linear_combination z.b j f q * h_loc_8438 (P.σ j q.2))
    (fun q hq => house_zero_2 q hq) (fun k => Finset.le_sup (Finset.mem_univ k)) exists_norm_reduction
        (fun i => by rw [height_bihomogeneous_le i]; exact (hUc i).le)
    (fun k => by rw [h_loc_16242 k]; exact h_loc_20356 k) (by simp only [height_bihomogeneous_le]; exact not_lt.1 h_loc_1476)
        (by simp only [h_loc_16242]; exact h_mem_1697)
  have hcc := h_loc_12429 p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f I' hC hΓ hk h_le_2504 hI'
  have hXY : (∏ l, (z.x l).coeff 0) ^ (D * p ^ m) *
      (∏ i : Fin (s + r) with (j : ℕ) ≤ i.val,
          (z.b j f (i, i)).coeff 0) ^ ((T - 2 * P.y j - 1) * p ^ m) =
      (z.β (some j) f).coeff 0 ^ p ^ m *
          (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).coordinate_pow_mem_of_homogeneous_system D W * p ^ m) *
        (z.v (P.shape f).real).coeff 0 ^ (P.G j * p ^ m) := by
    have h0 := congrArg (fun x => WittVector.constantCoeff x ^ p ^ m) hβ
    simp only [map_mul, map_pow, map_prod, WittVector.constantCoeff_apply] at h0
    rw [pow_mul, pow_mul, pow_mul, pow_mul, ← mul_pow, ← h0, mul_pow, mul_pow]
  have dedekind_valuation : (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).coordinate_pow_mem_of_homogeneous_system D W * p ^ m) *
      u'.coeff 0 ^ ((P.shape f).coordinate_pow_mem_of_homogeneous_system D W * p ^ m) = 1 := by
    rw [← mul_pow, constant_coeff_mul_eq_one huu', one_pow]
  have hV1 : (z.v (P.shape f).real).coeff 0 ^ (P.G j * p ^ m) * v'.coeff
      0 ^ (P.G j * p ^ m) = 1 := by
    rw [← mul_pow, constant_coeff_mul_eq_one hvv', one_pow]
  obtain ⟨e₁, he₁, e₂, he₂, b₁, hb₁, heq⟩ := product_relation_span_bound dedekind_valuation hV1 hXY hcc h_loc_16003
  rw [heq]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
    have h_loc_576 : ∀ o : Option (Fin (s + r) × Fin (s + r)),
        bounded_adjoin_representation p K (m + 1) (P.eval2_pderiv_sum_smul_map z (some j) f) ((1 : ℕ) : ℝ)
            (o.elim (z.v (P.shape f).real) (z.b j f)) := by
      intro o
      rcases o with _ | q
      · simpa [SplitIndexSystem.eval2_pderiv_sum_smul_map] using bounded_adjoin_coordinate (K := K) (n := m + 1) hL (P.eval2_pderiv_sum_smul_map z (some j) f)
            (Sum.inr none)
      · simpa [SplitIndexSystem.eval2_pderiv_sum_smul_map] using bounded_adjoin_coordinate (K := K) (n := m + 1) hL (P.eval2_pderiv_sum_smul_map z (some j) f)
            (Sum.inr (some q))
    have h_loc_4910 := witt_evaluation_submodule_le_of_substitution hL (P.eval2_pderiv_sum_smul_map z (some j) f) _ h_loc_576 _ he₂
    refine witt_evaluation_submodule_mono hL _ ?_ (mul_mem_witt_evaluation_submodule hL _ he₁ h_loc_4910)
    have h_le_422 := (hσ j).1
    have h_loc_23778 : (s + r) * T ≤ (g + k + 2) * (g + k + 2) := Nat.mul_le_mul hsr (by omega)
    have hsq := Nat.le_mul_self (g + k + 2)
    have h3 := three_sq_le_four_cube (a := g + k + 2) (by omega)
    have h_loc_10401 : (k + 2) ^ 10 ≤ (g + k + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
    exact_mod_cast (by omega : (k + 2) ^ 10 + 1 * (P.G j + (s + r) * T) ≤ 2 * (g + k + 2) ^ 10)
  · have hu0 : u'.coeff 0 ∈ witt_evaluation_submodule p K (m + 1) w (g * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
        hu' 0 (by omega)
    have hU'' := pow_mem_witt_evaluation_submodule_1 hL w hu0 ((P.shape f).coordinate_pow_mem_of_homogeneous_system D W * p ^ m)
    have h := witt_evaluation_mul_mem hL w 𝔅 hb₁ (mul_mem_witt_evaluation_submodule hL w hU'' hN)
    refine (Submodule.mul_le.2 fun c hc d' hd' =>
        Submodule.mul_mem_mul hc (witt_evaluation_submodule_mono hL w ?_ hd')) h
    have h_loc_23654 := valuation_le_of_differential_comparison (P.shape f) (D := D) (h_loc_17433 f)
    simp only [Fintype.card_sum, Fintype.card_fin] at h_loc_23654
    have hpg : (P.shape f).coordinate_pow_mem_of_homogeneous_system D W * g ≤ 4 * (g + k + 2) ^ 3 := by
      have : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
      have hsq := Nat.le_mul_self (g + k + 2)
      have hgg : g * g ≤ (g + k + 2) * (g + k + 2) := Nat.mul_le_mul h_loc_8429 h_loc_8429
      have h1 : (P.shape f).coordinate_pow_mem_of_homogeneous_system D W ≤ 4 * ((g + k + 2) * (g + k + 2)) := by omega
      calc (P.shape f).coordinate_pow_mem_of_homogeneous_system D W * g ≤ 4 * ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
            Nat.mul_le_mul h1 h_loc_8429
        _ = 4 * (g + k + 2) ^ 3 := by ring
    have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have e1 : (((P.shape f).coordinate_pow_mem_of_homogeneous_system D W * p ^ m : ℕ) : ℝ) * (g * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) =
        (((P.shape f).coordinate_pow_mem_of_homogeneous_system D W * g : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [e1]
    have h_le_2910 : (g + k + 2) ^ 3 ≤ (g + k + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h_le_27 : 2 * (g + k + 2) ^ 5 ≤ (g + k + 2) ^ 10 := by
      have h2 : 2 ≤ (g + k + 2) ^ 5 := le_trans (by norm_num)
          (Nat.pow_le_pow_left (by omega : 2 ≤ g + k + 2) 5)
      calc 2 * (g + k + 2) ^ 5 ≤ (g + k + 2) ^ 5 * (g + k + 2) ^ 5 := Nat.mul_le_mul_right _ h2
        _ = (g + k + 2) ^ 10 := by ring
    exact_mod_cast (by omega :
      (g + k + 2) ^ 10 + ((P.shape f).coordinate_pow_mem_of_homogeneous_system D W * g + (g + g * g) * (θ' + 1)) ≤ 2 * (g + k + 2) ^ 10)

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem boa_100 (h : w_arith.V.SeparatingFormFamily.polynomial_elimination_condition_70) {c c' : ℝ} (hc : c ≤ c')
    {a : WittVector p S}
    (ha : bounded_adjoin_representation p K n w c a) : bounded_adjoin_representation p K n w c' a := by
  intro j hj
  exact (h p K n η S w).1 (by gcongr) (ha j hj)

private theorem bounded_adjoin_int_cast (h : w_arith.V.SeparatingFormFamily.polynomial_elimination_condition_70) (c : ℕ) (k : ℤ) :
    bounded_adjoin_representation p K n w (c : ℝ) (k : WittVector p S) :=
  boa_100 h (Nat.cast_nonneg c) ((h p K n η S w).2.2.2.2.1 k)

private theorem bounded_adjoin_sum (h : w_arith.V.SeparatingFormFamily.polynomial_elimination_condition_70) {ι : Type} (u : Finset ι)
    (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, bounded_adjoin_representation p K n w (c : ℝ) (f i)) : bounded_adjoin_representation p K n w (c : ℝ) (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using bounded_adjoin_int_cast (K := K) (w := w) h c 0
  | insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h p K n η S w).2.2.2.2.2.1 c _ _ (hf i (by simp))
        (ih fun k hk => hf k (by simp [hk]))).1

private theorem bounded_adjoin_prod (h : w_arith.V.SeparatingFormFamily.polynomial_elimination_condition_70) {ι : Type} (u : Finset ι)
    (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, bounded_adjoin_representation p K n w (c : ℝ) (f i)) :
    bounded_adjoin_representation p K n w ((u.card * c : ℕ) : ℝ) (∏ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using bounded_adjoin_int_cast (K := K) (w := w) h 0 1
  | insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, show (u.card + 1) * c =
        c + u.card * c by ring]
    exact (h p K n η S w).2.2.2.2.2.2.1 c (u.card * c) _ _ (hf i (by simp))
        (ih fun k hk => hf k (by simp [hk]))

private theorem bounded_adjoin_det (h : w_arith.V.SeparatingFormFamily.polynomial_elimination_condition_70) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, bounded_adjoin_representation p K n w (c : ℝ) (A a b)) :
    bounded_adjoin_representation p K n w ((Fintype.card ι * c : ℕ) : ℝ) A.det := by
  rw [Matrix.det_apply]
  refine bounded_adjoin_sum h _ _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have := (h p K n η S w).2.2.2.2.2.2.1 0 (Finset.univ.card * c) _ _
    (bounded_adjoin_int_cast h 0 (Equiv.Perm.sign σ : ℤ))
    (bounded_adjoin_prod h Finset.univ (fun i => A (σ i) i) c fun i _ => hA _ _)
  rw [Finset.card_univ, zero_add] at this
  exact this

private theorem bounded_adjoin_matrix_entry (h : w_arith.V.SeparatingFormFamily.polynomial_elimination_condition_70) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, bounded_adjoin_representation p K n w (c : ℝ) (A a b))
    (i l : ι) :
    bounded_adjoin_representation p K n w ((Fintype.card ι * c : ℕ) : ℝ) (A.adjugate i l) := by
  rw [Matrix.adjugate_apply]
  refine bounded_adjoin_det h _ c fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using bounded_adjoin_int_cast (K := K) (w := w) h c 1
    · simpa using bounded_adjoin_int_cast (K := K) (w := w) h c 0
  · exact hA a b
end

theorem polynomial_separation_criterion : polynomial_degree_condition_48 := by
  intro h p _ m D W T θ B e t g K S η _ _ _ _ s r φ P ρ Q z w j hc
  obtain ⟨hx, -, dif_105⟩ := hc.units
  obtain ⟨h_le_2620, -, -⟩ := hc.elements
  set F : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S) :=
    (P.valuation_comparison_of_linear_forms z j).submatrix finSumFinEquiv.symm id with hF
  obtain ⟨-, δ, hδ, h_mem_15⟩ := (dif_105 j).1
  choose x' hx' h_arg_2616 using fun l => (hx l).2
  have hC : P.indexed_block_matrix z j = Matrix.diagonal z.x * F.submatrix finSumFinEquiv id := by
    ext l k
    simp [SplitIndexSystem.indexed_block_matrix, F, Matrix.diagonal_mul]
  have hxx : Matrix.diagonal (fun l => x' l * z.x l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [mul_comm, hx' l]
  have hxx' : Matrix.diagonal (fun l => z.x l * x' l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [hx' l]
  have h_monic_44 : ∀ a b, bounded_adjoin_representation p K (m + 1) w (g : ℝ) (F a b) := by
    intro a b
    simp only [F, Matrix.submatrix_apply, id, SplitIndexSystem.valuation_comparison_of_linear_forms]
    split_ifs
    · exact (h_le_2620 _).2 _
    · simpa using bounded_adjoin_int_cast (K := K) (w := w) (n := m + 1) h g 1
    · simpa using bounded_adjoin_int_cast (K := K) (w := w) (n := m + 1) h g 0
  have hsr : s + r ≤ g := by have := hc.size; omega
  refine ⟨(δ • F.adjugate).submatrix id finSumFinEquiv * Matrix.diagonal x', ?_, ?_, ?_⟩
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal x'),
        Matrix.diagonal_mul_diagonal, hxx,
      Matrix.one_mul, Matrix.submatrix_mul_equiv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
          mul_comm, hδ,
      one_smul, Matrix.submatrix_id_id]
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (F.submatrix _ _),
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_smul,
      Matrix.mul_adjugate, smul_smul, mul_comm, hδ, one_smul, Matrix.submatrix_one_equiv,
          Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, hxx']
  · intro i l
    rw [Matrix.mul_diagonal, Matrix.submatrix_apply, id, Matrix.smul_apply, smul_eq_mul]
    have hadj := bounded_adjoin_matrix_entry (n := m + 1) h F g h_monic_44 i (finSumFinEquiv l)
    rw [Fintype.card_fin] at hadj
    have := (h p K (m + 1) η S w).2.2.2.2.2.2.1 _ g _ _
      ((h p K (m + 1) η S w).2.2.2.2.2.2.1 g _ _ _ h_mem_15 hadj) (h_arg_2616 l)
    refine boa_100 h ?_ this
    have : (s + r) * g ≤ g * g := Nat.mul_le_mul_right g hsr
    exact_mod_cast (by nlinarith : g + (s + r) * g + g ≤ (g + 2) ^ 3)

end w_arith.FixedDegree_1

end
