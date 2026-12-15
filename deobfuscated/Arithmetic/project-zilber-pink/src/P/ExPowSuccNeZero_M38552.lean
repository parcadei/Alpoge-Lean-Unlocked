import Mathlib
import P.ExistsFixedTripotentOfIdempotent_M34023
import P.ExistsRingMapsWithNilpotentImages_M16059

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_2

namespace IntermediateFieldVariables

open ContinuousDifferentiability_1 EllipticFunctionArithmetic AnalyticFieldExtensions_1 MvPolynomial

noncomputable section

attribute [local instance] Classical.propDecidable

theorem aeval_eq_zero_of_vanishing {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime) (F : MvPolynomial (Fin n) ℂ)
    (h : ∀ y ∈ EllipticFunctionArithmetic.complex_zero_locus_of_ideal q, aeval y F = 0) : F ∈ q := by
  have : F ∈ vanishingIdeal ℂ (zeroLocus ℂ q) := h
  rwa [vanishingIdeal_zeroLocus_eq_radical, hq.radical] at this

theorem exists_complex_zero_of_prime {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime) : ∃ y, y ∈ EllipticFunctionArithmetic.complex_zero_locus_of_ideal q := by
  by_contra h
  push Not at h
  exact hq.ne_top ((Ideal.eq_top_iff_one q).2 (aeval_eq_zero_of_vanishing hq 1 fun y hy => absurd hy (h y)))

def bilinear_indexed_matrix (phi : even_theta_relations_compatibility) (N : ℕ) : MvPolynomial (Fin 2) ℚ := if h : 1 ≤ N then (phi N h).choose else 0

theorem aeval_eq_zero_iff_complex_relation (phi : even_theta_relations_compatibility) {N : ℕ} (h : 1 ≤ N) : (bilinear_indexed_matrix phi N).totalDegree ≤ 2 * N ^ 4 ∧
    ∀ x y : ℂ, aeval ![x, y] (bilinear_indexed_matrix phi N) = 0 ↔ complex_polynomial_relation N x y := by
  unfold bilinear_indexed_matrix; rw [dif_pos h]; exact (phi N h).choose_spec

theorem total_degree_bilinear_matrix_le (phi : even_theta_relations_compatibility) (N : ℕ) : (bilinear_indexed_matrix phi N).totalDegree ≤ 2 * N ^ 4 := by
  by_cases h : 1 ≤ N
  · exact (aeval_eq_zero_iff_complex_relation phi h).1
  · unfold bilinear_indexed_matrix; rw [dif_neg h]; simp

def twisted_mul_iterate {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin n) ℂ :=
  map (algebraMap ℚ ℂ) (rename ![i, k] P)

theorem aeval_pair_substitution {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) (y : Fin n → ℂ) :
    aeval y (twisted_mul_iterate i k P) = aeval ![y i, y k] P := by
  unfold twisted_mul_iterate
  rw [aeval_map_algebraMap, aeval_rename]
  have : y ∘ ![i, k] = ![y i, y k] := by
    funext j
    fin_cases j <;> rfl
  rw [this]

theorem total_degree_twisted_mul_le {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) :
    (twisted_mul_iterate i k P).totalDegree ≤ P.totalDegree := by
  unfold twisted_mul_iterate
  refine le_trans (b := (rename ![i, k] P).totalDegree) ?_ (totalDegree_rename_le _ _)
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem twisted_mul_coeff_mem {n : ℕ} (K : IntermediateField ℚ ℂ) (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) (m : Fin n →₀ ℕ) :
    (twisted_mul_iterate i k P).coeff m ∈ (K : Set ℂ) := by
  unfold twisted_mul_iterate
  rw [coeff_map]
  exact K.algebraMap_mem _

def gen {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ)) : MvPolynomial (Fin n) ℂ :=
  if h : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q' then h.choose
  else 0

theorem gen_mem_filtration {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ))
    (h : gen K δ p q' ∉ q') : gen K δ p q' ∈ p ∧ (gen K δ p q').totalDegree ≤ δ ∧ ∀ m, (gen K δ p q').coeff m ∈ K := by
  unfold gen at h ⊢
  by_cases hx : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q'
  · rw [dif_pos hx]; exact hx.choose_spec.1
  · rw [dif_neg hx] at h; exact absurd q'.zero_mem h

theorem cartier_of_monomial_formula {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ))
    (hx : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q') :
    gen K δ p q' ∈ p ∧ gen K δ p q' ∉ q' := by
  unfold gen; rw [dif_pos hx]; exact ⟨hx.choose_spec.1.1, hx.choose_spec.2⟩

def bounded_evaluation_span (ν : ℕ → ℕ) (A D n e : ℕ) : ℕ := 4 * A * D * ν (e ^ ex n ^ (n + 1))
def rational_box_approximation_of_coordinates (ν : ℕ → ℕ) (A B D n e : ℕ) : ℕ := bounded_evaluation_span ν A D n e ^ (32 * exists_integral_lift_of_integer B)

theorem ex_pow_succ_ne_zero (n : ℕ) : ex n ^ (n + 1) ≠ 0 := by
  apply pow_ne_zero
  have : n + 8 ≤ ex n := by unfold ex; exact term_le_fibre_bound 3 (n + 8)
  omega

theorem monotone_bounded_evaluation_span {ν : ℕ → ℕ} (hν : Monotone ν) (A D n : ℕ) : Monotone (bounded_evaluation_span ν A D n) := fun a b hab => by
  unfold bounded_evaluation_span; exact Nat.mul_le_mul_left _ (hν (Nat.pow_le_pow_left hab _))

theorem le_bounded_evaluation_span {ν : ℕ → ℕ} (hν : ∀ x, x ≤ ν x) {A D : ℕ} (hA : 1 ≤ A) (hD : 1 ≤ D) (n e : ℕ) :
    e ≤ bounded_evaluation_span ν A D n e := by
  unfold bounded_evaluation_span
  have h1 : e ≤ e ^ ex n ^ (n + 1) := Nat.le_self_pow (ex_pow_succ_ne_zero n) e
  have h2 : 1 ≤ 4 * A * D := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 4 by norm_num) hA) hD
    simpa using this
  calc e ≤ ν (e ^ ex n ^ (n + 1)) := h1.trans (hν _)
    _ = 1 * ν (e ^ ex n ^ (n + 1)) := (one_mul _).symm
    _ ≤ 4 * A * D * ν (e ^ ex n ^ (n + 1)) := Nat.mul_le_mul_right _ h2

theorem reduced_gram_coordinate_bound (n : ℕ) : (n + 1) ^ 2 ≤ 2 ^ (n + 10) := by
  have key : ∀ n : ℕ, (n + 5) ^ 2 ≤ 2 ^ (n + 5) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show n + 1 + 5 = (n + 5) + 1 by omega, pow_succ 2 (n + 5)]
      have h1 : (n + 5 + 1) ^ 2 ≤ 2 * (n + 5) ^ 2 := by ring_nf; nlinarith [sq_nonneg n]
      omega
  calc (n + 1) ^ 2 ≤ (n + 5) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ 2 ^ (n + 5) := key n
    _ ≤ 2 ^ (n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem iterate_preserves_bound {g : ℕ → ℕ} (hg : ∀ x, x ≤ g x) (δ : ℕ) : ∀ j, δ ≤ g^[j] δ
  | 0 => le_rfl
  | j + 1 => by rw [Function.iterate_succ_apply']; exact (iterate_preserves_bound hg δ j).trans (hg _)

theorem ideal_degree_condition_mono {n : ℕ} {K : Set ℂ} {e e' : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (h : complex_set_ideal_degree_condition K e q)
    (he : e ≤ e') : complex_set_ideal_degree_condition K e' q := by
  unfold complex_set_ideal_degree_condition at h ⊢
  intro S hS
  obtain ⟨G, hG, h0, hd, wed_100, hc⟩ := h S hS
  exact ⟨G, hG, h0, hd.trans he, wed_100, hc⟩

theorem complex_size_condition_mono {X Y : ℝ} {x : ℂ} (h : complex_size_condition X x) (hXY : X ≤ Y) : complex_size_condition Y x := by
  unfold complex_size_condition at h ⊢
  obtain ⟨τ, a, b, c, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := h
  exact ⟨τ, a, b, c, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff.trans hXY⟩

end

end IntermediateFieldVariables

open ContinuousDifferentiability_1 EllipticFunctionArithmetic AnalyticFieldExtensions_1 MvPolynomial IntermediateFieldVariables

attribute [local instance] Classical.propDecidable in
theorem polynomial_reduction_of_local_bounds : uniform_ideal_degree_control → finite_witnesses_for_derivation_defect_drop → even_theta_relations_compatibility → non_cm_polynomial_relation_index_bound → analytic_subfield_hypothesis_1 := by
  intro tree def_101 phi trace_pairing_centralizer A B ν n δ D K p hyp hFG h_le_454 h_loc_16307 h_loc_11894
  have hA : 1 ≤ A := hyp.one
  have hD : 1 ≤ D := by
    obtain ⟨r, t, K₀, -, hfd, hfr, -⟩ := hFG
    have := Module.finrank_pos (R := EllipticFunctionArithmetic.C.NoetherianSetSystem t) (M := K₀)
    omega
  have hk : 1 ≤ exists_integral_lift_of_integer B := Nat.succ_le_of_lt (by unfold exists_integral_lift_of_integer; positivity)
  have h_loc_13353 : ∀ e, e ≤ bounded_evaluation_span ν A D n e := le_bounded_evaluation_span hyp.le hA hD n
  have h_mem_291 : Monotone (bounded_evaluation_span ν A D n) := monotone_bounded_evaluation_span hyp.mono A D n
  have hfm : Monotone (rational_box_approximation_of_coordinates ν A B D n) := fun a b hab => Nat.pow_le_pow_left (h_mem_291 hab) _
  have hfl : ∀ x, x ≤ rational_box_approximation_of_coordinates ν A B D n x := fun x =>
    (h_loc_13353 x).trans (Nat.le_self_pow (by omega) _)
  have hg : (fun e => rational_box_approximation_of_coordinates ν A B D n e ^ 2 ^ (n + 5)) = valuation_bound_of_not_integral ν A B D n := by
    funext e
    show (bounded_evaluation_span ν A D n e ^ (32 * exists_integral_lift_of_integer B)) ^ 2 ^ (n + 5) = bounded_evaluation_span ν A D n e ^ (exists_integral_lift_of_integer B * 2 ^ (n + 10))
    have hex : 32 * exists_integral_lift_of_integer B * 2 ^ (n + 5) = exists_integral_lift_of_integer B * 2 ^ (n + 10) := by
      rw [pow_add 2 n 10, pow_add 2 n 5]; ring
    rw [← pow_mul, hex]
  have h_exists_101 : ∀ x, x ≤ valuation_bound_of_not_integral ν A B D n x := fun x => by
    show x ≤ bounded_evaluation_span ν A D n x ^ (exists_integral_lift_of_integer B * 2 ^ (n + 10))
    exact (h_loc_13353 x).trans (Nat.le_self_pow (Nat.mul_pos (by omega) (by positivity)).ne' _)
  have hsep : ∀ e q', δ ≤ e → q'.IsPrime → complex_set_ideal_degree_condition (K : Set ℂ) e q' →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ rational_box_approximation_of_coordinates ν A B D n e ∧
        (∀ F ∈ Fs, power_series_evaluation_condition (K : Set ℂ) (rational_box_approximation_of_coordinates ν A B D n e) Finset.univ F ∧ F ∉ q') ∧
          ∀ q ∈ {q | ideal_rank_relation local_derivation_defect p q}, q' < q → ∃ F ∈ Fs, F ∈ q := by
    intro e q' he hq' exists_weighted_homogeneous_monic_relation
    have h_le_4927 : 2 ≤ bounded_evaluation_span ν A D n e := (h_loc_16307.trans he).trans (h_loc_13353 e)
    have hW : bounded_evaluation_span ν A D n e ≤ bounded_evaluation_span ν A D n e ^ (2 * exists_integral_lift_of_integer B) := Nat.le_self_pow (by omega) _
    set V := bounded_evaluation_span ν A D n e with h_arg_13208
    set W := V ^ (2 * exists_integral_lift_of_integer B) with h_loc_14994
    have hX : SiegelGeometryCoreHypotheses ν A B D n e = W := rfl
    have hfe : rational_box_approximation_of_coordinates ν A B D n e = V ^ (32 * exists_integral_lift_of_integer B) := rfl
    have h_le_840 : W ^ 16 ≤ rational_box_approximation_of_coordinates ν A B D n e := by
      rw [hfe, h_loc_14994, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h_loc_12647 : 2 ≤ W := h_le_4927.trans hW
    let T : Finset (MvPolynomial (Fin n) ℂ) :=
      (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (W + 1)).image
        (fun x : Fin n × Fin n × ℕ => twisted_mul_iterate x.1 x.2.1 (bilinear_indexed_matrix phi x.2.2))
    refine ⟨(insert (gen (K : Set ℂ) δ p q') T).filter (· ∉ q'), ?_, ?_, ?_⟩
    ·
      have hn : n ≤ W := h_le_454.trans (he.trans ((h_loc_13353 e).trans hW))
      calc ((insert (gen (K : Set ℂ) δ p q') T).filter (· ∉ q')).card
          ≤ (insert (gen (K : Set ℂ) δ p q') T).card := Finset.card_filter_le _ _
        _ ≤ T.card + 1 := Finset.card_insert_le _ _
        _ ≤ n * (n * (W + 1)) + 1 := by
          have h : T.card ≤ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (W + 1)).card := Finset.card_image_le
          simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range] at h
          omega
        _ ≤ W * (W * (W + 1)) + 1 := by gcongr
        _ ≤ W ^ 16 := by
          have h3 : W * (W * (W + 1)) + 1 ≤ W ^ 4 := by
            have a1 : 2 * W ^ 3 ≤ W * W ^ 3 := Nat.mul_le_mul_right _ h_loc_12647
            have a2 : 2 * W ^ 2 ≤ W * W ^ 2 := Nat.mul_le_mul_right _ h_loc_12647
            have a3 : 2 * W ≤ W * W := Nat.mul_le_mul_right _ h_loc_12647
            have e1 : W * W ^ 3 = W ^ 4 := by ring
            have e2 : W * W ^ 2 = W ^ 3 := by ring
            have spe_100 : W * (W * (W + 1)) = W ^ 3 + W * W := by ring
            have finite_prime_condition_of_max_valuation_diff : W * W = W ^ 2 := by ring
            rw [spe_100]; rw [e1] at a1; rw [e2] at a2; rw [finite_prime_condition_of_max_valuation_diff] at a3 ⊢
            omega
          exact h3.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
        _ ≤ rational_box_approximation_of_coordinates ν A B D n e := h_le_840
    · intro F hF
      rw [Finset.mem_filter] at hF
      obtain ⟨hF, hnq⟩ := hF
      have eva_108 : F ≠ 0 := fun h0 => hnq (h0 ▸ q'.zero_mem)
      rcases Finset.mem_insert.1 hF with rfl | hT
      · obtain ⟨-, hd, hc⟩ := gen_mem_filtration (K : Set ℂ) δ p q' hnq
        refine ⟨⟨eva_108, hd.trans (he.trans (hfl e)), Finset.subset_univ _, hc⟩, hnq⟩
      · obtain ⟨⟨i, k', N⟩, hmem, rfl⟩ := Finset.mem_image.1 hT
        have hN : N ≤ W := by
          simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hmem
          omega
        refine ⟨⟨eva_108, ?_, Finset.subset_univ _, twisted_mul_coeff_mem K i k' _⟩, hnq⟩
        calc (twisted_mul_iterate i k' (bilinear_indexed_matrix phi N)).totalDegree ≤ 2 * N ^ 4 := (total_degree_twisted_mul_le _ _ _).trans (total_degree_bilinear_matrix_le phi N)
          _ ≤ 2 * W ^ 4 := by gcongr
          _ ≤ W ^ 16 := by
            have h5 : 2 * W ^ 4 ≤ W ^ 5 := by
              rw [pow_succ, mul_comm 2]; exact Nat.mul_le_mul_left _ h_loc_12647
            exact h5.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
          _ ≤ rational_box_approximation_of_coordinates ν A B D n e := h_le_840
    · intro q hq hlt
      have h_loc_22326 : ideal_rank_relation local_derivation_defect p q := hq
      unfold ideal_rank_relation at h_loc_22326
      obtain ⟨hqp, hpq, h_loc_20420⟩ := h_loc_22326
      by_cases hpq' : p ≤ q'
      · have hd := h_loc_20420 q' hq' hpq' hlt
        obtain ⟨i, k', N, hN, szp_100, hnot⟩ :=
          def_101 A B ν n e D K q' q hyp hFG (h_loc_16307.trans he) hq' hqp hlt.le exists_weighted_homogeneous_monic_relation hd
        have hN1 : 1 ≤ N := by
          by_contra h0
          obtain ⟨y, hy⟩ := exists_complex_zero_of_prime hqp
          obtain ⟨τ, τ', h1, -, -⟩ := szp_100 y hy
          have h2 : (0 : ℝ) < (τ' : ℂ).im := τ'.2
          rw [h1, show N = 0 by omega] at h2
          simp at h2
        have hspec := (aeval_eq_zero_iff_complex_relation phi hN1).2
        refine ⟨twisted_mul_iterate i k' (bilinear_indexed_matrix phi N), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(i, k', N), ?_, rfl⟩), ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
            rw [← hX]; omega
          · intro hmem
            apply hnot
            intro y hy
            rw [← hspec, ← aeval_pair_substitution]
            exact hy _ hmem
        · exact aeval_eq_zero_of_vanishing hqp _ fun y hy => by rw [aeval_pair_substitution, hspec]; exact szp_100 y hy
      · have hx : ∃ F : MvPolynomial (Fin n) ℂ,
            (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ (K : Set ℂ)) ∧ F ∉ q' := by
          by_contra eva_108
          push Not at eva_108
          apply hpq'
          unfold is_bounded_polynomial_ideal at h_loc_11894
          rw [h_loc_11894]
          exact (Ideal.radical_mono (Ideal.span_le.2 fun F hF => eva_108 F hF)).trans hq'.radical.le
        obtain ⟨hg1, hg2⟩ := cartier_of_monomial_formula (K : Set ℂ) δ p q' hx
        exact ⟨gen (K : Set ℂ) δ p q', Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hg2⟩, hpq hg1⟩
  obtain ⟨hfin, hcard, exists_weighted_homogeneous_monic_relation⟩ := tree n δ K (rational_box_approximation_of_coordinates ν A B D n) {q | ideal_rank_relation local_derivation_defect p q} h_le_454 h_loc_16307 hfm hfl
    (fun q hq => by have h_loc_22326 : ideal_rank_relation local_derivation_defect p q := hq; unfold ideal_rank_relation at h_loc_22326; exact h_loc_22326.1) hsep
  rw [hg] at hcard exists_weighted_homogeneous_monic_relation
  set u := (valuation_bound_of_not_integral ν A B D n)^[n + 1] δ with hu
  have h_le_4667 : δ ≤ u := iterate_preserves_bound h_exists_101 δ (n + 1)
  have hu1 : 1 ≤ u := by omega
  have hω : (valuation_bound_of_not_integral ν A B D n)^[n + 2] δ = valuation_bound_of_not_integral ν A B D n u := Function.iterate_succ_apply' _ _ _
  have h_loc_10340 : 1 ≤ bounded_evaluation_span ν A D n u := hu1.trans (h_loc_13353 u)
  have h_loc_6260 : valuation_bound_of_not_integral ν A B D n u = bounded_evaluation_span ν A D n u ^ (exists_integral_lift_of_integer B * 2 ^ (n + 10)) := rfl
  have hb1 : u ^ (n + 1) ^ 2 ≤ valuation_bound_of_not_integral ν A B D n u := by
    rw [h_loc_6260]
    calc u ^ (n + 1) ^ 2 ≤ bounded_evaluation_span ν A D n u ^ (n + 1) ^ 2 := Nat.pow_le_pow_left (h_loc_13353 u) _
      _ ≤ bounded_evaluation_span ν A D n u ^ (exists_integral_lift_of_integer B * 2 ^ (n + 10)) := Nat.pow_le_pow_right h_loc_10340
          ((reduced_gram_coordinate_bound n).trans (Nat.le_mul_of_pos_left _ (by omega)))
  have hb2 : (2 * A * D * u) ^ exists_integral_lift_of_integer B ≤ valuation_bound_of_not_integral ν A B D n u := by
    rw [h_loc_6260]
    have h1 : 2 * A * D * u ≤ bounded_evaluation_span ν A D n u := by
      unfold bounded_evaluation_span
      have hu' : u ≤ ν (u ^ ex n ^ (n + 1)) := (Nat.le_self_pow (ex_pow_succ_ne_zero n) u).trans (hyp.le _)
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) hu'
    calc (2 * A * D * u) ^ exists_integral_lift_of_integer B ≤ bounded_evaluation_span ν A D n u ^ exists_integral_lift_of_integer B := Nat.pow_le_pow_left h1 _
      _ ≤ bounded_evaluation_span ν A D n u ^ (exists_integral_lift_of_integer B * 2 ^ (n + 10)) := Nat.pow_le_pow_right h_loc_10340
          (Nat.le_mul_of_pos_right _ (by positivity))
  rw [hω]
  unfold subgroup_growth_condition
  refine ⟨hfin, hcard.trans hb1, fun q hq => ?_⟩
  have h_loc_22326 : ideal_rank_relation local_derivation_defect p q := hq
  have hqp : q.IsPrime := by unfold ideal_rank_relation at h_loc_22326; exact h_loc_22326.1
  have hdi_100 := exists_weighted_homogeneous_monic_relation q h_loc_22326
  obtain ⟨commute_adjoin_of_commute_pow, orbit_height⟩ := trace_pairing_centralizer A B n u D K q hA hyp.abc hFG hu1 hqp hdi_100
  exact ⟨ideal_degree_condition_mono hdi_100 ((h_exists_101 u)), fun i c hc hx => complex_size_condition_mono (commute_adjoin_of_commute_pow i c hc hx) (by exact_mod_cast hb2),
    fun i k N h1 h2 => (orbit_height i k N h1 h2).trans hb2⟩

end AnalyticFieldExtensions_2
