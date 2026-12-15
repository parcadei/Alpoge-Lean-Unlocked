import P.ExistsBoundedStabilizerLift_M91705
import P.MatrixMeasureMulLe_M23272
import P.ExistsChartForParameterFiber_M12801
import P.RadicalMapMaximalIdealOfReducedFibers_M83655

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)
open shifted_hom_congruence_condition

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private lemma univariate_weight_add (a b : Mat_100 fun _ : Fin 1 => m + 1) :
    finrank_adjoin_le_card_of_galois_labels p (1 : Fin 1 → ℝ) (a + b) = finrank_adjoin_le_card_of_galois_labels p (1 : Fin 1 → ℝ) a + finrank_adjoin_le_card_of_galois_labels p (1 : Fin 1 → ℝ) b := by
  unfold finrank_adjoin_le_card_of_galois_labels
  exact map_add _ _ _

private lemma polynomial_atlas_filtration_bound {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hN : Monotone N) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) (d : ℕ)
    (P : Pol_101 S fun _ : Fin 1 => m + 1) (hP : ∀ J, P.coeff J ∈ N d) (k : ℕ) :
    ∀ J, (P ^ k).coeff J ∈ N (k * d : ℕ) := by
  classical
  induction k with
  | zero =>
    intro J
    rw [pow_zero, coeff_one]
    split_ifs
    · simpa using h1
    · exact Submodule.zero_mem _
  | succ k ih =>
    intro J
    rw [pow_succ', coeff_mul]
    refine Submodule.sum_mem _ fun q _ => ?_
    exact hN (le_of_eq (by push_cast; ring)) (hmul _ _ _ _ (hP q.1) (ih q.2))

omit [Fact p.Prime] in
private lemma polynomial_atlas_filtration_bound_1 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hN : Monotone N) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) (𝔅 : Submodule K S) (d : ℕ)
    (P : Pol_101 S fun _ : Fin 1 => m + 1) (hP : ∀ J, P.coeff J ∈ N d)
    (hB : ∀ J, finrank_adjoin_le_card_of_galois_labels p (1 : Fin 1 → ℝ) J ≤ 1 → P.coeff J ∈ 𝔅) (c : ℕ) :
    ∀ J, finrank_adjoin_le_card_of_galois_labels p (1 : Fin 1 → ℝ) J ≤ (c + 1 : ℕ) →
        (P ^ (c + 1)).coeff J ∈ 𝔅 * N ((c + 1) * d : ℕ) := by
  classical
  have hNN : ∀ a b, N a * N b ≤ N (a + b) := fun a b =>
    Submodule.mul_le.mpr fun y hy z hz => hmul _ _ _ _ hy hz
  induction c with
  | zero =>
    intro J blo_104
    rw [zero_add, pow_one]
    have hb := hB J (by simpa using blo_104)
    have h_loc_21736 : (1 : S) ∈ N ((0 + 1) * d : ℕ) := hN (by positivity) h1
    simpa using Submodule.mul_mem_mul hb h_loc_21736
  | succ c ih =>
    intro J blo_104
    rw [pow_succ', coeff_mul]
    refine Submodule.sum_mem _ fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have log_height_add_le_of_finrank_le : finrank_adjoin_le_card_of_galois_labels p (1 : Fin 1 → ℝ) J = finrank_adjoin_le_card_of_galois_labels p 1 q.1 + finrank_adjoin_le_card_of_galois_labels p 1 q.2 := by
      rw [← hq]; exact univariate_weight_add _ _
    by_cases h_loc_20534 : finrank_adjoin_le_card_of_galois_labels p (1 : Fin 1 → ℝ) q.1 ≤ 1
    · have hm := Submodule.mul_mem_mul (hB _ h_loc_20534)
        (polynomial_atlas_filtration_bound N hN h1 hmul d P hP (c + 1) q.2)
      refine mul_le_mul' le_rfl (hN ?_) hm
      push_cast; nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    · have h2 : finrank_adjoin_le_card_of_galois_labels p (1 : Fin 1 → ℝ) q.2 ≤ (c + 1 : ℕ) := by
        push_cast at blo_104 ⊢; linarith
      have hm := Submodule.mul_mem_mul (ih q.2 h2) (hP q.1)
      rw [mul_assoc] at hm
      rw [mul_comm (P.coeff q.1)]
      have hle : N (((c + 1) * d : ℕ) : ℝ) * N (d : ℝ) ≤ N (((c + 1 + 1) * d : ℕ) : ℝ) :=
        (hNN _ _).trans (hN (le_of_eq (by push_cast; ring)))
      have hle' : 𝔅 * (N (((c + 1) * d : ℕ) : ℝ) * N (d : ℝ)) ≤ 𝔅 * N (((c + 1 + 1) * d : ℕ) : ℝ) :=
        mul_le_mul' le_rfl hle
      exact hle' hm

private lemma iterate_lower_bounds_of_le (exists_bihomogeneous_coordinates : siegel_generator_iteration_bounds) (m d e : ℕ)
    (he : e ≤ hom_congruence_of_trace_nondegenerate (m + 2) 1 (4 * (m + 1) * d)) :
    e + 4 * (m + 1) * d + 1 ≤ hom_congruence_of_trace_nondegenerate (m + 2) 2 d := by
  obtain ⟨hF, -, hG⟩ := exists_bihomogeneous_coordinates (m + 2)
  obtain ⟨exists_strip_exp_power, -, hsum, -⟩ := hG _ hF
  unfold hom_congruence_of_trace_nondegenerate at he ⊢
  rw [pow_one] at he
  rw [show (9 : ℕ) ^ 2 = 81 by norm_num]
  set F := power_growth_bound (m + 2)
  set k := 4 * (m + 1) * d
  have h1 : k ≤ F^[9] k := exists_strip_exp_power 0 9 k k (by norm_num) le_rfl
  have h2 := (hsum 9 k e k he h1).1
  have h3 : k ≤ F^[1] d := by
    change k ≤ power_growth_bound (m + 2) d
    unfold power_growth_bound
    have hsq : 4 * (m + 1) * d ≤ (m + 2 + d + 2) ^ 2 := by
      zify; nlinarith [sq_nonneg ((m : ℤ) + 1 - d)]
    refine hsq.trans (Nat.pow_le_pow_right (by omega) ?_)
    nlinarith
  have h4 : F^[9 + 1] k ≤ F^[10] (F^[1] d) := exists_strip_exp_power _ 10 _ _ (by norm_num) h3
  rw [← Function.iterate_add_apply] at h4
  have h5 : F^[10 + 1] d ≤ F^[81] d := exists_strip_exp_power _ 81 d d (by norm_num) le_rfl
  have abv_100 : e + k + 1 ≤ 1000 * (e + k + e * k + 1) := by nlinarith
  calc e + k + 1 ≤ 1000 * (e + k + e * k + 1) := abv_100
    _ ≤ F^[9 + 1] k := h2
    _ ≤ F^[10 + 1] d := h4
    _ ≤ F^[81] d := h5

private lemma pow_mem_mul_index_of_mul_mem {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) {y : S} {a : ℝ} (hy : y ∈ N a) :
    ∀ n : ℕ, y ^ n ∈ N (n * a) := by
  intro n
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ]
    have := hmul _ _ _ _ ih hy
    convert this using 2
    push_cast
    ring

private lemma mul_mem_product_filtration {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b))
    (𝔅 : Submodule K S) {u v : ℝ} {a X : S} (ha : a ∈ N u) (hX : X ∈ 𝔅 * N v) :
    a * X ∈ 𝔅 * N (v + u) := by
  rw [mul_comm a X]
  have h1 : X * a ∈ 𝔅 * N v * N u := Submodule.mul_mem_mul hX ha
  rw [mul_assoc] at h1
  have hle : N v * N u ≤ N (v + u) := Submodule.mul_le.2 fun y hy z hz => hmul _ _ _ _ hy hz
  have hle' : 𝔅 * (N v * N u) ≤ 𝔅 * N (v + u) :=
    Submodule.mul_le.2 fun b hb w hw => Submodule.mul_mem_mul hb (hle hw)
  exact hle' h1

theorem polynomial_substitution_condition_holds_4 : shifted_hom_congruence_condition := by
  intro span exists_bihomogeneous_coordinates elim m d
  obtain ⟨e, he, H⟩ := elim (m + 2) 1 (m + 1) (4 * (m + 1) * d) (by omega) (by omega)
  have hG := iterate_lower_bounds_of_le exists_bihomogeneous_coordinates m d e he
  refine ⟨e, by dsimp only; omega, ?_⟩
  intro p _ hp K S ι _ _ _ _ _ _ _ Q x 𝔅 l t hQ exists_weighted_homogeneous_monic_relation hei_109
  dsimp only at hp ⊢
  classical
  obtain ⟨b₀, hb₀, hmax⟩ := Q.support.exists_max_image
    (fun b => Finsupp.weight (relation_term_degree_1 (p := p) l) b)
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hQ))
  have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)) m
  obtain ⟨α, h_loc_7181⟩ : ∃ α, α = shift_exponent_at l b₀ := ⟨_, rfl⟩
  have h_loc_174 : Finsupp.weight (relation_term_degree_1 (p := p) l) α =
      Finsupp.weight (relation_term_degree_1 (p := p) l) b₀ := by
    have h := lift_add_shift_eq l b₀
    rw [← h_loc_7181] at h
    conv_rhs => rw [← h]
    suffices h0 : Finsupp.weight (relation_term_degree_1 (p := p) l)
        (Finsupp.mapDomain (tower_relation_index l) (exists_bounded_stabilizer_lift l b₀)) = 0 by
      rw [map_add, h0, zero_add]
    rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
      (fun _ _ _ => by rw [add_smul])]
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [relation_term_degree_1, tower_relation_index]
  have hα : ∀ b ∈ Q.support, Finsupp.weight (relation_term_degree_1 (p := p) l) b ≤
      Finsupp.weight (relation_term_degree_1 (p := p) l) α := fun b hb => h_loc_174 ▸ hmax b hb
  have h_integrable_19 : ∀ v : RelationTerm (fun _ : ι => m + 1), v.1.1 = l → α v = 0 := by
    intro v wed_100
    simp [h_loc_7181, shift_exponent_at, wed_100]
  obtain ⟨f, h_arg_5757⟩ : ∃ f, f = single_coordinate_data l α Q := ⟨_, rfl⟩
  have hf : f ≠ 0 := by rw [h_arg_5757, h_loc_7181]; exact shifted_coefficient_ne_zero l Q hb₀
  have h_le_5830 : ∀ a ∈ f.support, exists_ring_maps_with_nilpotent_images p a 0 ≤ d * p ^ m := h_arg_5757 ▸ coefficient_support_degree_le l α Q exists_weighted_homogeneous_monic_relation
  have h_loc_13924 : ∀ a ∈ f.support, finrank_adjoin_le_card_of_galois_labels p (1 : Fin 1 → ℝ) a ≤ d := by
    intro a ha
    rw [mv_polynomial_criterion_2.adjoint_weight_one_eq_sum, Fin.sum_univ_one, div_le_iff₀ projection_intertwines_matrix]
    exact_mod_cast h_le_5830 a ha
  have h_loc_16142 : ∀ n : ℕ, f ^ n ∈ weight_filtration_1 p (fun _ : Fin 1 => m + 1) K 1 (n * d : ℕ) := by
    intro n
    induction n with
    | zero =>
      refine mem_iff_support_weight_le.2 fun a ha => ?_
      rw [pow_zero, support_one, Finset.mem_singleton] at ha
      subst ha
      simp [finrank_adjoin_le_card_of_galois_labels]
    | succ n ih =>
      rw [pow_succ]
      have := mul_mem_weight_filtration_add_2 ih (mem_iff_support_weight_le.2 h_loc_13924)
      convert this using 2
      push_cast
      ring
  have hep : e < p := by omega
  obtain ⟨M, J, A, h, log_height_linear_family, h_le_6853, h_loc_16210, hme_112⟩ := H p hep K (f ^ (4 * (m + 1))) (pow_ne_zero _ hf)
    (by simpa [mul_assoc] using h_loc_16142 (4 * (m + 1)))
  obtain ⟨y, h_arg_2900⟩ : ∃ y : WittCoordinateLift p (Fin 1) S, y = fun _ => x l := ⟨_, rfl⟩
  obtain ⟨z, h_arg_1171⟩ : ∃ z : S, z = (x l).coeff 0 ^ p ^ m := ⟨_, rfl⟩
  obtain ⟨h_mono_11, h_le_6454, h_arg_12321, h_loc_11222, -, -, -, h_arg_2401⟩ := span p K (m + 1) (Fin 1) S y
  obtain ⟨-, -, -, h_arg_5484, -, -, -, h_arg_7834⟩ := span p K (m + 1) ι S x
  obtain ⟨sum_vanishes_iff_on_uniqueness_sets, h_arg_2444⟩ : ∃ sum_vanishes_iff_on_uniqueness_sets : Unit → WittVector p S,
      sum_vanishes_iff_on_uniqueness_sets = fun _ => WittVector.teichmuller p ((x l).coeff 0) := ⟨_, rfl⟩
  obtain ⟨h_loc_9421, pol_110, h_arg_14736, h_arg_9139, -, -, -, -⟩ := span p K (m + 1) Unit S sum_vanishes_iff_on_uniqueness_sets
  have hYX : ∀ k : ℝ, witt_evaluation_submodule p K (m + 1) y k ≤ witt_evaluation_submodule p K (m + 1) x k := by
    intro k
    have := h_arg_7834 (Fin 1) y 1 k (fun _ => by simpa [h_arg_2900] using h_arg_5484 l)
    simpa using this
  have hTY : ∀ k : ℝ, witt_evaluation_submodule p K (m + 1) sum_vanishes_iff_on_uniqueness_sets k ≤ witt_evaluation_submodule p K (m + 1) y k := by
    intro k
    have := h_arg_2401 Unit sum_vanishes_iff_on_uniqueness_sets 1 k (fun _ j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [h_arg_2444, WittVector.teichmuller_coeff_zero]
        simpa [h_arg_2900] using h_loc_11222 0 0 (Nat.succ_pos m)
      · simp only [h_arg_2444, WittVector.teichmuller_coeff_pos _ _ _ hj0]
        exact Submodule.zero_mem _)
    simpa using this
  have h_loc_16434 : ∀ k : ℕ, z ^ k ∈ witt_evaluation_submodule p K (m + 1) sum_vanishes_iff_on_uniqueness_sets k := by
    intro k
    have h0 := h_arg_9139 () 0 (Nat.succ_pos m)
    have e0 : (sum_vanishes_iff_on_uniqueness_sets ()).coeff 0 = (x l).coeff 0 := by rw [h_arg_2444, WittVector.teichmuller_coeff_zero]
    rw [e0] at h0
    have := pow_mem_mul_index_of_mul_mem _ pol_110 h_arg_14736 h0 (p ^ m * k)
    rw [h_arg_1171, ← pow_mul]
    convert this using 2
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
    push_cast
    field_simp
    ring
  obtain ⟨P, h_loc_20177⟩ : ∃ P, P = shift p m y f := ⟨_, rfl⟩
  have hPc : ∀ I, P.coeff I = ev K _ y (D p K I f) :=
      fun I => h_loc_20177 ▸ mv_polynomial_criterion_2.fourier_coeff_translate y f I
  have hPN : ∀ I, P.coeff I ∈ witt_evaluation_submodule p K (m + 1) y (d : ℕ) := by
    intro I
    rw [hPc]
    refine Submodule.mem_map.2 ⟨D p K I f, mem_iff_support_weight_le.2 fun a ha => ?_, rfl⟩
    obtain ⟨b, hb, hbt⟩ := exists_support_of_derivative_support ha
    have h1 := h_le_5830 b hb
    have h2 : exists_ring_maps_with_nilpotent_images p a 0 ≤ exists_ring_maps_with_nilpotent_images p b 0 := by rw [hbt, Pi.add_apply]; exact Nat.le_add_right _ _
    rw [mv_polynomial_criterion_2.adjoint_weight_one_eq_sum, Fin.sum_univ_one, div_le_iff₀ projection_intertwines_matrix]
    exact_mod_cast h2.trans h1
  have h_loc_24806 : ∀ I, finrank_adjoin_le_card_of_galois_labels p (1 : Fin 1 → ℝ) I ≤ 1 → P.coeff I ∈ 𝔅 := by
    intro I hI
    rw [hPc, h_arg_2900, h_arg_5757, coefficient_weight_bound l x Q α hα h_integrable_19 I, ← mv_polynomial_criterion_2.fourier_coeff_translate]
    refine hei_109 _ ?_
    have := tower_degree_bound (p := p) l I b₀ (exists_weighted_homogeneous_monic_relation b₀ hb₀)
    rw [← h_loc_7181] at this
    push_cast at this ⊢
    linarith
  have ten_101 := polynomial_atlas_filtration_bound_1 _ h_mono_11 h_le_6454 h_arg_12321 𝔅 d P hPN h_loc_24806 (4 * m + 3)
  have h4 : 4 * m + 3 + 1 = 4 * (m + 1) := by ring
  rw [h4] at ten_101
  have h_loc_17417 : ev K (fun _ : Fin 1 => m + 1) y (disjoint_average_norm_dist_bounds p _ K h) = aeval (fun _ : Fin 1 => z) h := by
    simp only [disjoint_average_norm_dist_bounds]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    refine congrArg (fun g => aeval g h) (funext fun i => ?_)
    rw [Nat.add_sub_cancel, map_pow, h_arg_1171]
    congr 1
    have hu := mv_polynomial_criterion_2.universal_witt_coeff (p := p) (m := m) (S := K)
      (⟨(i, 0), Nat.succ_pos m⟩ : RelationTerm fun _ : Fin 1 => m + 1)
    simp only at hu
    rw [hu]
    simp only [ev, h_arg_2900]
    exact aeval_X _ _
  have h_loc_9833 : aeval (fun _ : Fin 1 => z) h ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) y
      ((4 * (m + 1) * d : ℕ) + e) := by
    rw [← h_loc_17417, h_loc_16210, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_mul]
    have hA : ev K _ y (A i) ∈ witt_evaluation_submodule p K (m + 1) y e := Submodule.mem_map.2 ⟨A i, (hme_112 i).2, rfl⟩
    have hD : ev K _ y (D p K (J i) (f ^ (4 * (m + 1)))) = (P ^ (4 * (m + 1))).coeff (J i) := by
      rw [← mv_polynomial_criterion_2.fourier_coeff_translate, h_loc_20177, h_arg_5757, shift, shift, map_pow]
    rw [hD]
    have blo_104 := (hme_112 i).1
    have := mul_mem_product_filtration _ h_arg_12321 𝔅 hA (ten_101 (J i) (by push_cast at blo_104 ⊢; linarith))
    simpa [mul_assoc] using this
  obtain ⟨s₀, hs₀, stable_subspace_of_commuting_span⟩ := h.support.exists_min_image (fun s => s 0)
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp log_height_linear_family))
  have hc₀ : h.coeff s₀ ≠ 0 := mem_support_iff.mp hs₀
  have hsum : ∀ s : Fin 1 →₀ ℕ, (s.sum fun _ n => n) = s 0 := by
    intro s
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_one]
  have hle : ∀ s ∈ h.support, s 0 ≤ e := by
    intro s hs
    have := le_totalDegree hs
    rw [hsum] at this
    omega
  have height_bound_prod : ∀ s : Fin 1 →₀ ℕ, (s.prod fun _ k => z ^ k) = z ^ s 0 := by
    intro s
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_one]
  have hgt : ∀ s ∈ h.support.erase s₀, s₀ 0 + 1 ≤ s 0 := by
    intro s hs
    obtain ⟨eva_108, hs⟩ := Finset.mem_erase.mp hs
    have h1 := stable_subspace_of_commuting_span s hs
    have h2 : s 0 ≠ s₀ 0 := fun heq =>
      eva_108 (Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; exact heq)
    omega
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : S,
      w₀ = ∑ s ∈ h.support.erase s₀, h.coeff s • z ^ (s 0 - s₀ 0 - 1) := ⟨_, rfl⟩
  have hH : aeval (fun _ : Fin 1 => z) h = h.coeff s₀ • z ^ s₀ 0 + z ^ (s₀ 0 + 1) * w₀ := by
    conv_lhs => rw [h.as_sum]
    rw [map_sum, ← Finset.add_sum_erase _ _ hs₀, hw₀, Finset.mul_sum]
    congr 1
    · rw [aeval_monomial, height_bound_prod, Algebra.smul_def]
    · refine Finset.sum_congr rfl fun s hs => ?_
      rw [aeval_monomial, height_bound_prod, Algebra.smul_def, mul_left_comm, ← pow_add]
      have := hgt s hs
      rw [show s₀ 0 + 1 + (s 0 - s₀ 0 - 1) = s 0 by omega]
  have h_mem_997 : w₀ ∈ witt_evaluation_submodule p K (m + 1) sum_vanishes_iff_on_uniqueness_sets e := by
    rw [hw₀]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (h_loc_9421 ?_ (h_loc_16434 _))
    have h2 := hle s (Finset.mem_of_mem_erase hs)
    exact_mod_cast (by omega : s 0 - s₀ 0 - 1 ≤ e)
  have h_loc_4458 : ∀ a b : ℝ, a ≤ b →
      𝔅 * witt_evaluation_submodule p K (m + 1) y a ≤ 𝔅 * witt_evaluation_submodule p K (m + 1) y b := fun a b hab =>
    Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu (h_mono_11 hab hw)
  have h_le_549 : ∀ n : ℕ, ∃ q ∈ witt_evaluation_submodule p K (m + 1) sum_vanishes_iff_on_uniqueness_sets (n * e : ℕ),
      ∃ β ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) y (((4 * (m + 1) * d : ℕ) + e) + n * (e + 1) : ℝ),
        z ^ e = z ^ (e + n) * q + β := by
    intro n
    induction n with
    | zero => exact ⟨1, by simpa using pol_110, 0, Submodule.zero_mem _, by simp⟩
    | succ n ih =>
      obtain ⟨q, hq, β, hβ, h_loc_22856⟩ := ih
      obtain ⟨k, hk⟩ : ∃ k, k = e + n - s₀ 0 := ⟨_, rfl⟩
      have h_loc_8433 := hle s₀ hs₀
      have val_151 : z ^ (e + n) = z ^ k * z ^ s₀ 0 := by rw [← pow_add]; congr 1; omega
      have valuation_condition_of_analytic_hypotheses : z ^ (e + (n + 1)) = z ^ k * z ^ (s₀ 0 + 1) := by rw [← pow_add]; congr 1; omega
      refine ⟨-((h.coeff s₀)⁻¹ • (w₀ * q)), ?_,
        β + (h.coeff s₀)⁻¹ • (z ^ k * q * aeval (fun _ : Fin 1 => z) h), ?_, ?_⟩
      · refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
        refine h_loc_9421 ?_ (h_arg_14736 _ _ _ _ h_mem_997 hq)
        push_cast
        exact le_of_eq (by ring)
      · have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
        refine Submodule.add_mem _ (h_loc_4458 _ _ ?_ hβ) (Submodule.smul_mem _ _ ?_)
        · push_cast
          linarith
        · have integral_linear_independence : z ^ k * q ∈ witt_evaluation_submodule p K (m + 1) y ((k : ℝ) + (n * e : ℕ)) :=
            h_arg_12321 _ _ _ _ (hTY _ (h_loc_16434 k)) (hTY _ hq)
          refine h_loc_4458 _ _ ?_ (mul_mem_product_filtration _ h_arg_12321 𝔅 integral_linear_independence h_loc_9833)
          have hk' : (k : ℝ) ≤ e + n := by exact_mod_cast (by omega : k ≤ e + n)
          have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          push_cast at hk' ⊢
          linarith
      · rw [h_loc_22856, val_151, valuation_condition_of_analytic_hypotheses, hH]
        have hai : algebraMap K S (h.coeff s₀)⁻¹ * algebraMap K S (h.coeff s₀) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hc₀, map_one]
        simp only [Algebra.smul_def]
        linear_combination (-(z ^ k * z ^ s₀ 0 * q)) * hai
  obtain ⟨q, hq, β, hβ, h_loc_22856⟩ := h_le_549 t
  have hxz : ∀ n : ℕ, (x l).coeff 0 ^ (n * p ^ m) = z ^ n := fun n => by
    rw [h_arg_1171, ← pow_mul, mul_comm]
  rw [hxz, hxz, h_loc_22856]
  obtain ⟨G, h_loc_10555⟩ : ∃ G, G = hom_congruence_of_trace_nondegenerate (m + 2) 2 d := ⟨_, rfl⟩
  rw [← h_loc_10555] at hG ⊢
  have hN : 4 * (m + 1) * d + e + t * (e + 1) ≤ G * (t + 1) := by
    have := Nat.mul_le_mul_left t (show e + 1 ≤ G by omega)
    nlinarith
  have hN' : t * e ≤ G * (t + 1) := by
    have := Nat.mul_le_mul_left t (show e ≤ G by omega)
    nlinarith
  refine Submodule.add_mem_sup (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_) ?_
  · have := h_loc_9421 (show ((t * e : ℕ) : ℝ) ≤ ((G * (t + 1) : ℕ) : ℝ) from
      by exact_mod_cast hN') hq
    rwa [h_arg_2444] at this
  · refine (Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu (hYX _ (h_mono_11 ?_ hw))) hβ
    have hR : ((4 * (m + 1) * d + e + t * (e + 1) : ℕ) : ℝ) ≤ ((G * (t + 1) : ℕ) : ℝ) := by
      exact_mod_cast hN
    push_cast at hR ⊢
    linarith

end w_arith.FixedDegree_1

end

namespace w_arith.FixedDegree_1

theorem submodule_field_condition : filtered_submodule_of_generators := by
  intro K S φ _ _ _ 𝒪 𝓡 𝓕 len G h1 hG hlast
  refine ⟨fun a => Submodule.span K (⋃ b < a, G b), by simp, fun a ha => ⟨?_, fun f => ?_⟩, hlast⟩
  · rw [Submodule.span_le, Set.iUnion₂_subset_iff]
    intro b hb y hy
    exact (hG b (by omega) y hy).1
  · rw [Submodule.span_le, Set.iUnion₂_subset_iff]
    intro b hb y hy
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · have h_loc_14410 : y ∈ Submodule.span K (⋃ b < a, G b) :=
        Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨b, hb, hy⟩)
      have hmul := Submodule.mul_mem_mul (Submodule.mem_sup_left h_loc_14410 : y ∈ _ ⊔ 𝓡) h1
      rw [mul_one] at hmul
      exact Submodule.mem_sup_right hmul
    · exact (hG b ha y hy).2 f

end w_arith.FixedDegree_1

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData wronskian_bounds_of_group_data)

namespace is_polynomial_relation

private theorem weighted_polynomial_submodule_mono {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {t t' : ℝ}
    (h : t' ≤ t) :
    weighted_polynomial_submodule_1 p dep K 1 t ≤ weighted_polynomial_submodule_1 p dep K 1 t' :=
  restrictSupport_mono K fun _ ha => le_trans h ha

private theorem mem_weight_filtration_of_le_5 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {k k' : ℝ}
    (h : k ≤ k') :
    weight_filtration_1 p dep K 1 k ≤ weight_filtration_1 p dep K 1 k' :=
  restrictSupport_mono K fun _ ha => le_trans ha h

private theorem wronskian_bounds_mono_1 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {ι κ : Type}
    {t t' : ℝ} {k k' : ℕ} (ht : t' ≤ t) (hk : k ≤ k') (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) :
    wronskian_bounds_of_group_data p K n t k r ≤ wronskian_bounds_of_group_data p K n t' k' r :=
  Submodule.map_mono (inf_le_inf (weighted_polynomial_submodule_mono ht) (mem_weight_filtration_of_le_5 (by exact_mod_cast hk)))

end is_polynomial_relation

open is_polynomial_relation in
theorem polynomial_relation_holds : is_polynomial_relation := by
  intro p _ m K σ ν _ _ _ _ ρ θ θ' k k' Q hθ hk ⟨E, hE, hQ⟩
  exact ⟨E, hE.trans hk, mul_le_mul' (wronskian_bounds_mono_1 p K (m + 1) (by exact_mod_cast hθ) hk _)
    (mem_weight_filtration_of_le_5 (by exact_mod_cast hk)) hQ⟩

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses

theorem prime_finite_criterion : map_of_equiv_add_smul_one_eq_shift := by
  intro p _ m K S ι _ _ _ _ _ x Q
  show ev K _ _ Q = ev K _ _ Q
  have h : (fun l => WittVector.map (C : S →+* Pol_101 S fun _ : ι => m + 1) (x l) +
      ∑ k, WittVector.map C ((1 : Matrix ι ι (WittVector p S)) l k) * exists_universal_support_polynomial p
          (fun _ : ι => m + 1) S k) =
      WittCoordinateLift.map (C : S →+* Pol_101 S fun _ : ι => m + 1) x + exists_universal_support_polynomial p _ S := by
    funext l
    simp only [Matrix.one_apply, apply_ite (WittVector.map _), map_one, map_zero, ite_mul, one_mul,
        zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.add_apply]
    rfl
  exact congrArg (fun y => ev K _ y Q) h

end w_arith.FixedDegree_1

end

namespace w_arith.FixedDegree_1
open w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.RelativeForm_1

namespace exists_normalized_presentation

private noncomputable def standard_pointed_extension (d : ℕ) : PointedFieldExtension (Fin d) 0 :=
  PointedFieldExtension.mk Empty Empty.elim d (Function.Embedding.refl _) (fun _ => 0) Fin.elim0

private theorem mem_map_standard_extension (d : ℕ) (i : Fin d) :
    i ∈ Finset.map (standard_pointed_extension d).e Finset.univ := by
  simp only [standard_pointed_extension, Finset.mem_map]
  exact ⟨i, Finset.mem_univ i, rfl⟩

private theorem separated_basis_of_nonvanishing (d : ℕ) : (standard_pointed_extension d).Pol_100 0 := by
  refine ⟨(Fintype.card_eq_zero : Fintype.card Empty = 0).le, fun _ => ?_, fun i => Fin.elim0 i⟩
  simp [standard_pointed_extension, Bounded_1]

private theorem height_empty (k : Type) [Field k] [NumberField k] (c : Empty → k) :
    height_1 c = 1 := by
  simp [height_1]

private theorem standard_extension_satisfies_relations (k : Type) [Field k] (d : ℕ) (c : (standard_pointed_extension d).γ → k)
    (a : Fin d → k) : coordinate_polynomial_relations (standard_pointed_extension d) c a := by
  refine ⟨fun i hi => absurd (mem_map_standard_extension d i) hi, fun v wed_100 _ => funext fun l => wed_100 l (mem_map_standard_extension d l)⟩

end exists_normalized_presentation

open exists_normalized_presentation in
theorem normalized_presentation_exists : exists_normalized_presentation := fun k _ _ d =>
  ⟨standard_pointed_extension d, Empty.elim, rfl, separated_basis_of_nonvanishing d, height_empty k _, standard_extension_satisfies_relations k d _⟩

end w_arith.FixedDegree_1
