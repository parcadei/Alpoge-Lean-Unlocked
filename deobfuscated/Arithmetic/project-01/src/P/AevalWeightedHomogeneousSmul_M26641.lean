module
public import P.ThetaFrameLocus_M78757

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial Module

variable {g M : ℕ}

private abbrev genus_space (g : ℕ) : Type := {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ}

private def frame_rank_coordinates (M : ℕ) (p : ℂ × genus_space g) : Der_100 g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => p.1 * theta_value_at_level M p.2.1 c)
    (fun f => p.1 ^ matrix_size_bound_3 g * derivation_divergence M p.2.1 f)

private def theta_polynomial_evaluation (g M : ℕ) :
    MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ →ₗ[ℂ] (ℂ × genus_space g → ℂ) :=
  LinearMap.pi fun p => (aeval (frame_rank_coordinates M p)).toLinearMap

private def evaluate_frame_polynomial (g M : ℕ) :
    MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ →ₗ[ℂ] (genus_space g → ℂ) :=
  LinearMap.pi fun τ => (aeval (period_frame_coordinates M τ.1)).toLinearMap

private def lift_matrix_function (g k : ℕ) : (genus_space g → ℂ) →ₗ[ℂ] (ℂ × genus_space g → ℂ) :=
  LinearMap.pi fun p => p.1 ^ k • LinearMap.proj p.2

private def period_bound_condition_2 (g M : ℕ) (K : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ s : Finset (MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ),
    (∀ G ∈ s, G.IsWeightedHomogeneous (frame_index_degree g M) k) →
    LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} =>
      aeval (period_frame_coordinates M τ.1) G.1) →
    (s.card : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2)

private lemma period_frame_coordinates_scale (M : ℕ) (p : ℂ × genus_space g) :
    frame_rank_coordinates M p = fun x => p.1 ^ frame_index_degree g M x * period_frame_coordinates M p.2.1 x := by
  funext x
  cases x <;> simp [frame_rank_coordinates, frame_index_degree, period_frame_coordinates]

private lemma frame_index_degree_ne_zero (x : Der_100 g M ⊕ Frame g M) :
    frame_index_degree g M x ≠ 0 := by
  cases x <;> simp [frame_index_degree, matrix_size_bound_3]

private lemma frame_index_degree_le_size (x : Der_100 g M ⊕ Frame g M) :
    frame_index_degree g M x ≤ matrix_size_bound_3 g := by
  rcases x with x | x
  · simp only [frame_index_degree, Sum.elim_inl, matrix_size_bound_3]
    omega
  · simp [frame_index_degree]

private lemma aeval_weighted_homogeneous_smul_1 {σ : Type*} {w : σ → ℕ}
    {G : MvPolynomial σ ℂ} {k : ℕ} (hG : G.IsWeightedHomogeneous w k) (s : ℂ) (v : σ → ℂ) :
    aeval (fun i => s ^ w i * v i) G = s ^ k * aeval v G := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = k := hG (mem_support_iff.1 hd)
  calc G.coeff d * ∏ i ∈ d.support, (s ^ w i * v i) ^ d i
      = G.coeff d * ((∏ i ∈ d.support, s ^ (d i * w i)) * ∏ i ∈ d.support, v i ^ d i) := by
        rw [← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [mul_pow, ← pow_mul, mul_comm (w i)]
    _ = s ^ k * (G.coeff d * ∏ i ∈ d.support, v i ^ d i) := by
        rw [Finset.prod_pow_eq_pow_sum, ← hw, Finsupp.weight_apply, Finsupp.sum]
        simp only [smul_eq_mul]
        ring

private lemma weighted_frame_eval_eq {G : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ} {k : ℕ}
    (hG : G.IsWeightedHomogeneous (frame_index_degree g M) k) :
    theta_polynomial_evaluation g M G = lift_matrix_function g k (evaluate_frame_polynomial g M G) := by
  funext p
  change aeval (frame_rank_coordinates M p) G = p.1 ^ k * aeval (period_frame_coordinates M p.2.1) G
  rw [period_frame_coordinates_scale]
  exact aeval_weighted_homogeneous_smul_1 hG _ _

private lemma frame_independent_family_bound {K : ℝ} (hK : period_bound_condition_2 g M K) {k : ℕ} (hk : 1 ≤ k)
    {ι : Type*} [Fintype ι] (G : ι → MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ)
    (hG : ∀ i, (G i).IsWeightedHomogeneous (frame_index_degree g M) k)
    (hli : LinearIndependent ℂ (evaluate_frame_polynomial g M ∘ G)) :
    (Fintype.card ι : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2) := by
  classical
  have hinj : Function.Injective G := hli.injective.of_comp
  have hcard : (Finset.univ.image G).card = Fintype.card ι :=
    Finset.card_image_of_injective _ hinj
  have hon : LinearIndepOn ℂ (evaluate_frame_polynomial g M) (Set.range G) := by
    have h := (linearIndepOn_univ_iff.2 hli).image_of_comp G (evaluate_frame_polynomial g M)
    rwa [Set.image_univ] at h
  have h_loc_4613 : ((Finset.univ.image G : Finset _) : Set _) = Set.range G := by simp
  rw [← h_loc_4613] at hon
  rw [← hcard]
  refine hK k hk _ ?_ hon
  intro G' hG'
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hG'
  exact hG i

private def period_function_subspace (g M k : ℕ) : Submodule ℂ (ℂ × genus_space g → ℂ) :=
  (weightedHomogeneousSubmodule ℂ (frame_index_degree g M) k).map (theta_polynomial_evaluation g M)

private lemma rank_degree_zero_le_one : Module.rank ℂ (period_function_subspace g M 0) ≤ (1 : ℕ) := by
  have hle : period_function_subspace g M 0 ≤ ℂ ∙ (fun _ => 1 : ℂ × genus_space g → ℂ) := by
    rintro _ ⟨G, hG, rfl⟩
    have hG' : G.IsWeightedHomogeneous (frame_index_degree g M) 0 :=
      (mem_weightedHomogeneousSubmodule _ _ _ _).1 hG
    have hC := hG'.weightedHomogeneousComponent_same
    rw [weightedHomogeneousComponent_zero (hw := frame_index_degree_ne_zero)] at hC
    refine Submodule.mem_span_singleton.2 ⟨G.coeff 0, ?_⟩
    rw [← hC]
    funext p
    simp [theta_polynomial_evaluation]
  calc Module.rank ℂ (period_function_subspace g M 0)
      ≤ Module.rank ℂ (ℂ ∙ (fun _ => 1 : ℂ × genus_space g → ℂ)) := Submodule.rank_mono hle
    _ ≤ (1 : ℕ) := by simpa using rank_span_le ({fun _ => 1} : Set (ℂ × genus_space g → ℂ))

private lemma rank_weighted_piece_le {K : ℝ} (hK : period_bound_condition_2 g M K) {k : ℕ} (hk : 1 ≤ k) :
    Module.rank ℂ (period_function_subspace g M k) ≤ (⌊K * (k : ℝ) ^ (g * (g + 1) / 2)⌋₊ : ℕ) := by
  refine rank_le fun s hs => ?_
  have hmem : ∀ v : s, ∃ G, G ∈ weightedHomogeneousSubmodule ℂ (frame_index_degree g M) k ∧
      theta_polynomial_evaluation g M G = ((v : period_function_subspace g M k) : ℂ × genus_space g → ℂ) :=
    fun v => Submodule.mem_map.1 (v : period_function_subspace g M k).2
  choose G h_loc_16545 h_loc_10308 using hmem
  have hhom : ∀ v, (G v).IsWeightedHomogeneous (frame_index_degree g M) k :=
    fun v => (mem_weightedHomogeneousSubmodule _ _ _ _).1 (h_loc_16545 v)
  have hli : LinearIndependent ℂ (evaluate_frame_polynomial g M ∘ G) := by
    refine LinearIndependent.of_comp (lift_matrix_function g k) ?_
    have hcomp : (lift_matrix_function g k ∘ evaluate_frame_polynomial g M ∘ G) =
        (period_function_subspace g M k).subtype ∘ fun v : s => (v : period_function_subspace g M k) := by
      funext v
      simp only [Function.comp_apply, Submodule.subtype_apply]
      rw [← weighted_frame_eval_eq (hhom v), h_loc_10308 v]
    rw [hcomp]
    exact hs.map' _ (Submodule.ker_subtype _)
  have h := frame_independent_family_bound hK hk G hhom hli
  simp only [Fintype.card_coe] at h
  exact Nat.le_floor h

private lemma finite_dimensional_of_rank_bound {V : Submodule ℂ (ℂ × genus_space g → ℂ)} {b : ℕ}
    (h : Module.rank ℂ V ≤ b) : FiniteDimensional ℂ V ∧ finrank ℂ V ≤ b :=
  ⟨Module.rank_lt_aleph0_iff.1 (h.trans_lt (Cardinal.natCast_lt_aleph0)),
    Module.finrank_le_of_rank_le h⟩

private def cumulative_polynomial_submodule (g M : ℕ) : ℕ → Submodule ℂ (ℂ × genus_space g → ℂ)
  | 0 => period_function_subspace g M 0
  | L + 1 => cumulative_polynomial_submodule g M L ⊔ period_function_subspace g M (L + 1)

private lemma weighted_piece_le_filtration {k L : ℕ} (h : k ≤ L) : period_function_subspace g M k ≤ cumulative_polynomial_submodule g M L := by
  induction L with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact le_rfl
  | succ L ih =>
    rcases Nat.lt_or_ge k (L + 1) with hk | hk
    · exact (ih (by omega)).trans le_sup_left
    · obtain rfl : k = L + 1 := by omega
      exact le_sup_right

private lemma rank_filtration_le {K : ℝ} (hK : period_bound_condition_2 g M K) (hK0 : 0 ≤ K) (L : ℕ) :
    FiniteDimensional ℂ (cumulative_polynomial_submodule g M L) ∧
      (finrank ℂ (cumulative_polynomial_submodule g M L) : ℝ) ≤ 1 + K * (L : ℝ) ^ (g * (g + 1) / 2 + 1) := by
  set n := g * (g + 1) / 2
  induction L with
  | zero =>
    obtain ⟨h1, h2⟩ := finite_dimensional_of_rank_bound (rank_degree_zero_le_one (g := g) (M := M))
    refine ⟨h1, ?_⟩
    change (finrank ℂ (period_function_subspace g M 0) : ℝ) ≤ 1 + K * ((0 : ℕ) : ℝ) ^ (n + 1)
    have h3 : (finrank ℂ (period_function_subspace g M 0) : ℝ) ≤ 1 := by exact_mod_cast h2
    simpa using h3
  | succ L ih =>
    obtain ⟨hf, hb⟩ := ih
    obtain ⟨hf', hb'⟩ := finite_dimensional_of_rank_bound (rank_weighted_piece_le hK (k := L + 1) (by omega))
    have hfl := Nat.floor_le (a := K * ((L + 1 : ℕ) : ℝ) ^ n) (by positivity)
    have hsum := Submodule.finrank_add_le_finrank_add_finrank (cumulative_polynomial_submodule g M L)
      (period_function_subspace g M (L + 1))
    refine ⟨Submodule.finiteDimensional_sup _ _, ?_⟩
    change (finrank ℂ ↥(cumulative_polynomial_submodule g M L ⊔ period_function_subspace g M (L + 1)) : ℝ) ≤ _
    have hcast : (finrank ℂ ↥(cumulative_polynomial_submodule g M L ⊔ period_function_subspace g M (L + 1)) : ℝ) ≤
        (finrank ℂ (cumulative_polynomial_submodule g M L) : ℝ) + (finrank ℂ (period_function_subspace g M (L + 1)) : ℝ) := by
      exact_mod_cast hsum
    have h_loc_11389 : (finrank ℂ (period_function_subspace g M (L + 1)) : ℝ) ≤ K * ((L : ℝ) + 1) ^ n := by
      have h4 : (finrank ℂ (period_function_subspace g M (L + 1)) : ℝ) ≤
          (⌊K * ((L + 1 : ℕ) : ℝ) ^ n⌋₊ : ℝ) := by exact_mod_cast hb'
      push_cast at h4 hfl
      linarith
    have ten_101 : (L : ℝ) ^ n ≤ ((L : ℝ) + 1) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h5 : K * (L : ℝ) ^ (n + 1) ≤ K * ((L : ℝ) * ((L : ℝ) + 1) ^ n) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ten_101 (by positivity)) hK0
    have abv_100 : K * ((L : ℝ) * ((L : ℝ) + 1) ^ n) + K * ((L : ℝ) + 1) ^ n =
        K * ((L : ℝ) + 1) ^ (n + 1) := by ring
    push_cast
    linarith

private lemma weighted_component_eq_zero_of_degree_lt {σ : Type*} {w : σ → ℕ}
    {W k : ℕ} (hw : ∀ i, w i ≤ W) (G : MvPolynomial σ ℂ) (hk : W * G.totalDegree < k) :
    weightedHomogeneousComponent w k G = 0 := by
  refine weightedHomogeneousComponent_eq_zero' k G fun d hd => ?_
  have h1 : Finsupp.weight w d ≤ W * d.sum (fun _ e => e) := by
    rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_right _ (hw i)
  exact ((h1.trans (Nat.mul_le_mul_left W (le_totalDegree hd))).trans_lt hk).ne

private lemma frame_eval_mem_filtration {G : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ}
    {L : ℕ} (hL : matrix_size_bound_3 g * G.totalDegree ≤ L) : theta_polynomial_evaluation g M G ∈ cumulative_polynomial_submodule g M L := by
  classical
  have hsupp : (Function.support fun k => weightedHomogeneousComponent (frame_index_degree g M) k G)
      ⊆ (Finset.range (L + 1) : Set ℕ) := by
    intro k hk
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h_le_3510
    exact hk (weighted_component_eq_zero_of_degree_lt frame_index_degree_le_size G
      (hL.trans_lt (by omega)))
  have hG := sum_weightedHomogeneousComponent (frame_index_degree g M) G
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hG
  rw [← hG, map_sum]
  refine Submodule.sum_mem _ fun k hk => ?_
  exact weighted_piece_le_filtration (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    (Submodule.mem_map_of_mem (weightedHomogeneousComponent_mem _ _ _))

theorem frame_polynomial_condition_2 : polynomial_family_condition_9 := by
  classical
  intro hS g M
  obtain ⟨K₀, hK₀⟩ := hS g M
  set n := g * (g + 1) / 2
  intro q
  by_contra eva_108
  set K := max K₀ 0
  have hK0 : 0 ≤ K := le_max_right _ _
  have hK : period_bound_condition_2 g M K := fun k hk s hs hli =>
    (hK₀ k hk s hs hli).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have exists_det_difference_representation : LinearMap.ker ((theta_polynomial_evaluation g M).comp (aeval q).toLinearMap) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun R hR => ?_
    by_contra hlo_118
    refine eva_108 ⟨R, hlo_118, ?_⟩
    rw [frame_relation_ideal, mem_vanishingIdeal_iff]
    rintro x ⟨τ, hτ, s, rfl⟩
    simpa [theta_polynomial_evaluation, frame_rank_coordinates] using congr_fun hR (s, ⟨τ, hτ⟩)
  set D := ∑ j, (q j).totalDegree
  set c := matrix_size_bound_3 g * ((n + 2) * D) with hc
  obtain ⟨m, hm⟩ : ∃ m : ℕ, K * (c : ℝ) ^ (n + 1) < m :=
    ⟨⌈K * (c : ℝ) ^ (n + 1)⌉₊ + 1, by push_cast; linarith [Nat.le_ceil (K * (c : ℝ) ^ (n + 1))]⟩
  let exists_polynomial_gl_curve_of_nilpotent : (Fin (n + 2) → Fin (m + 1)) → (Fin (n + 2) →₀ ℕ) :=
    fun a => Finsupp.equivFunOnFinite.symm fun i => (a i : ℕ)
  have h_inj_131 : Function.Injective exists_polynomial_gl_curve_of_nilpotent := by
    intro a b hab
    have h := Finsupp.equivFunOnFinite.symm.injective hab
    funext i
    exact Fin.ext (congr_fun h i)
  have hmono : ∀ a, aeval q (monomial (exists_polynomial_gl_curve_of_nilpotent a) (1 : ℂ)) = ∏ i, q i ^ (a i : ℕ) := by
    intro a
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp [exists_polynomial_gl_curve_of_nilpotent]
  have exists_weighted_homogeneous_monic_relation : ∀ a, matrix_size_bound_3 g * (aeval q (monomial (exists_polynomial_gl_curve_of_nilpotent a) (1 : ℂ))).totalDegree ≤ c * m := by
    intro a
    rw [hmono]
    have h : (∏ i, q i ^ (a i : ℕ)).totalDegree ≤ (n + 2) * (m * D) := by
      calc (∏ i, q i ^ (a i : ℕ)).totalDegree ≤ ∑ i, (q i ^ (a i : ℕ)).totalDegree :=
            totalDegree_finsetProd _ _
        _ ≤ ∑ _i : Fin (n + 2), m * D := Finset.sum_le_sum fun i _ =>
            (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.lt_succ_iff.1 (a i).2)
              (Finset.single_le_sum (fun j _ => Nat.zero_le ((q j).totalDegree))
                (Finset.mem_univ i)))
        _ = (n + 2) * (m * D) := by simp
    calc matrix_size_bound_3 g * (∏ i, q i ^ (a i : ℕ)).totalDegree
        ≤ matrix_size_bound_3 g * ((n + 2) * (m * D)) := Nat.mul_le_mul_left _ h
      _ = c * m := by rw [hc]; ring
  obtain ⟨hfin, hbound⟩ := rank_filtration_le hK hK0 (c * m)
  let f : (Fin (n + 2) → Fin (m + 1)) → cumulative_polynomial_submodule g M (c * m) :=
    fun a => ⟨theta_polynomial_evaluation g M (aeval q (monomial (exists_polynomial_gl_curve_of_nilpotent a) 1)), frame_eval_mem_filtration (exists_weighted_homogeneous_monic_relation a)⟩
  have hli : LinearIndependent ℂ f := by
    refine LinearIndependent.of_comp (cumulative_polynomial_submodule g M (c * m)).subtype ?_
    have h := ((basisMonomials (Fin (n + 2)) ℂ).linearIndependent.comp exists_polynomial_gl_curve_of_nilpotent h_inj_131).map' _ exists_det_difference_representation
    convert h using 1
    funext a
    simp [f, coe_basisMonomials]
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  have h_loc_17422 : ((m : ℝ) + 1) ^ (n + 2) ≤ 1 + K * (c : ℝ) ^ (n + 1) * (m : ℝ) ^ (n + 1) := by
    have h := (Nat.cast_le (α := ℝ)).2 hcard
    push_cast at h hbound
    have h' : K * ((c : ℝ) * m) ^ (n + 1) = K * (c : ℝ) ^ (n + 1) * (m : ℝ) ^ (n + 1) := by ring
    linarith
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have h1 : K * (c : ℝ) ^ (n + 1) * (m : ℝ) ^ (n + 1) < (m : ℝ) * (m : ℝ) ^ (n + 1) :=
    mul_lt_mul_of_pos_right hm (by positivity)
  have h2 : (m : ℝ) ^ (n + 1) ≤ ((m : ℝ) + 1) ^ (n + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h3 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ (n + 1) := one_le_pow₀ (by linarith)
  have h4 : ((m : ℝ) + 1) ^ (n + 2) = (m : ℝ) * ((m : ℝ) + 1) ^ (n + 1) + ((m : ℝ) + 1) ^ (n + 1) :=
    by ring
  have h5 : (m : ℝ) * (m : ℝ) ^ (n + 1) ≤ (m : ℝ) * ((m : ℝ) + 1) ^ (n + 1) :=
    mul_le_mul_of_nonneg_left h2 hm0.le
  linarith

end w_arith.AbelianHeights_1
