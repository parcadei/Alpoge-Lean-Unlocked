module
public import P.UnivariateSpecializationCondition_M85885

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.exists_symplectic_action_with_shift.Core

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem mem_weight_filtration_of_le_4 {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : AnalyticCoordinateData K n ι} (h : A ∈ weight_filtration_1 p _ K ω x)
    (hxy : x ≤ y) : A ∈ weight_filtration_1 p _ K ω y :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans hxy

private theorem prod_mem_weight_filtration_5 {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → AnalyticCoordinateData K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ weight_filtration_1 p _ K ω (d i)) : ∏ i ∈ s, A i ∈ weight_filtration_1 p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_weight_filtration_add_2 (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private theorem mul_mem_weight_filtration_product_1 {ι : Type} {M : Submodule K (AnalyticCoordinateData K n ι)} {c c' : ℝ} {x y : AnalyticCoordinateData K n ι}
    (hx : x ∈ M * weight_filtration_1 p _ K 1 c) (hy : y ∈ weight_filtration_1 p _ K 1 c') : x * y ∈ M * weight_filtration_1 p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (mul_mem_weight_filtration_add_2 hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz

private theorem associated_submodule_mul_filtration_le {ι κ : Type} (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k)
    (hc : c ≤ c') : associated_submodule_2 p K n b r * weight_filtration_1 p _ K 1 c ≤ associated_submodule_2 p K n k r * weight_filtration_1 p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => mem_weight_filtration_of_le_4 h (by exact_mod_cast hb)))
    fun _ h => mem_weight_filtration_of_le_4 h hc

private theorem wronskian_mul_filtration_le {ι κ : Type} (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) (t : ℝ) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k)
    (hc : c ≤ c') : wronskian_bounds_of_group_data p K n t b r * weight_filtration_1 p _ K 1 c ≤ wronskian_bounds_of_group_data p K n t k r * weight_filtration_1 p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => mem_weight_filtration_of_le_4 h (by exact_mod_cast hb)))
    fun _ h => mem_weight_filtration_of_le_4 h hc

private def exists_torsion_scalar_translate {ι : Type} (l : ι) (j : ℕ) (h : j < n) : RelationTerm fun _ : ι => n := ⟨(l, j), h⟩

private theorem constant_coeff_pow_mem_filtration {ι : Type} (hn : 0 < n) (l : ι) :
    (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1) ∈ weight_filtration_1 p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0 = (X (exists_torsion_scalar_translate l 0 hn) : AnalyticCoordinateData K n ι) := dif_pos hn
  rw [hu, X_pow_eq_monomial]
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [exists_monic_division_degree_bound, exists_torsion_scalar_translate, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

private theorem universal_coeff_inl {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((exists_universal_support_polynomial p (fun _ : α => n) K a).coeff j) =
      (exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (exists_universal_support_polynomial p (fun _ : α => n) K a).coeff j = X (exists_torsion_scalar_translate a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (exists_universal_support_polynomial p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]

private def witt_component_hom_2 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

private theorem witt_projection_eq_coeff_zero_pow {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    witt_component_hom_2 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

private theorem sum_coordinate_degree_bound [CharP K p] {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)}
    {N : ℕ} (hden : den.totalDegree ≤ N) : sum_coordinate_data p K n (β := β) den ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 N := by
  have key : sum_coordinate_data p K n (β := β) den = ((witt_component_hom_2 p n (AnalyticCoordinateData K n (α ⊕ β))).comp
      (witt_vector_mv_polynomial_eval p K fun a => exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, witt_vector_mv_polynomial_eval, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((witt_component_hom_2 p n (AnalyticCoordinateData K n (α ⊕ β))).comp (WittVector.map (algebraMap K (AnalyticCoordinateData K n (α ⊕ β)))))
      (den.coeff m) = algebraMap K (AnalyticCoordinateData K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, witt_projection_eq_coeff_zero_pow, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_weight_filtration_of_le_4 (prod_mem_weight_filtration_5 _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => pow_mem_weight_filtration_4 (constant_coeff_pow_mem_filtration (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

theorem polynomial_expansion_criterion : filtered_congruence_after_clearing_denominators := by
  intro n k θ a p _ K _ _ α β _ _ den num T P R u₀ _ growth_duality_hypotheses_of_size_bounds h_arg_1775 hn hθ hden hnum _ spec hP hR hV E k' hE hk' X hX
  obtain ⟨c, rfl⟩ : ∃ c, θ = c + 1 := ⟨θ - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (a + (c + 1)) * (k + 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = n * (b - (c + 1)) * (c + 1) := ⟨_, rfl⟩
  have hloc : pullback_elimination_degree_bound n k (c + 1) a = n * b * (c + 1) := by rw [pullback_elimination_degree_bound, hb]
  have exists_weighted_homogeneous_monic_relation : finite_place_index_1 n k (c + 1) a =
      (k + 2) * (b * (n * k + 1)) + a + (a + (c + 1)) * k + (n * k + k + 2) * (c + 1) := by rw [finite_place_index_1, hb]
  rw [exists_weighted_homogeneous_monic_relation] at hk'
  have h_loc_12994 : c + 1 ≤ b := by
    rw [hb]
    exact le_trans (Nat.le_add_left _ a) (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
  have hbc : b ≤ b * (n * k + 1) := Nat.le_mul_of_pos_right b (Nat.succ_pos _)
  have h_loc_18205 : e ≤ E := by
    rw [he]
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) ?_
    rw [← hloc]
    exact hE
  have pullback_vector_eq : k * (n * (b - (c + 1))) * (c + 1) + (E - e) * k = k * E := by
    have h1 : k * (n * (b - (c + 1))) * (c + 1) = k * e := by rw [he]; ring
    rw [h1, mul_comm (E - e) k, ← Nat.mul_add, Nat.add_sub_cancel' h_loc_18205]
  have h2 : (n * k + k + 2) * (c + 1) = (n * k + k + 1) * (c + 1) + (c + 1) := by ring
  have hU : left_coordinate_data p K n (β := β) u₀ ∈ weight_filtration_1 p _ K 1 1 := constant_coeff_pow_mem_filtration (p := p) (K := K) hn (Sum.inl u₀ : α ⊕ β)
  have h_exists_127 : sum_coordinate_data p K n (β := β) den ∈ weight_filtration_1 p _ K 1 k := sum_coordinate_degree_bound hn hden
  have positive_matrix_family_data : left_coordinate_data p K n (β := β) u₀ = pull p K n Sum.inl ((exists_universal_support_polynomial p (fun _ : α => n) K u₀).coeff 0 ^ p ^ (n - 1)) := by
    show (exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl u₀)).coeff 0 ^ p ^ (n - 1) = _
    rw [map_pow, universal_coeff_inl]
  have hg : (witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K) (MvPolynomial.X (Sum.inl u₀))).coeff 0 ^ p ^ (n - 1) =
      left_coordinate_data p K n (β := β) u₀ := by
    show _ = (exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl u₀)).coeff 0 ^ p ^ (n - 1)
    rw [witt_vector_mv_polynomial_eval, eval₂Hom_X']
  have h_loc_4696 : flag_vanishing_condition p K n den num
      (P ^ (a + (c + 1)) - left_coordinate_data p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1))) := by
    intro S _ _ x h0 hrel
    have h := hV S x h0 hrel
    rw [map_sub, sub_eq_zero] at h
    simp only [map_sub, map_mul, map_pow, h, mul_pow, sub_self]
  have h_le_6842 : P ^ (a + (c + 1)) - left_coordinate_data p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1)) ∈
      weight_filtration_1 p _ K 1 (b : ℝ) := by
    have h1 : (a + (c + 1)) * k ≤ b := by rw [hb]; exact Nat.mul_le_mul_left _ (Nat.le_succ k)
    have h3 : (a + (c + 1)) * 1 + (a + (c + 1)) * k ≤ b := le_of_eq (by rw [hb]; ring)
    refine sub_mem (mem_weight_filtration_of_le_4 (pow_mem_weight_filtration_4 hP _) ?_) (mem_weight_filtration_of_le_4 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hU _) (pow_mem_weight_filtration_4 hR _)) ?_)
    · exact_mod_cast h1
    · exact_mod_cast h3
  have h_loc_11000 : T (P ^ (a + (c + 1)) - left_coordinate_data p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1))) =
      T (P ^ (a + (c + 1))) - left_coordinate_data p K n (β := β) u₀ ^ (a + (c + 1)) * T (R ^ (a + (c + 1))) := by
    rw [map_sub, positive_matrix_family_data, ← map_pow (pull p K n (Sum.inl : α → α ⊕ β)), spec.pull]
  have pol_110 := spec.wronskian_bounds_of_group_data b _ h_loc_12994 h_le_6842 h_loc_4696
  have h_le_1422 : sum_coordinate_data p K n (β := β) den ^ (n * (b - (c + 1))) *
      T (P ^ (a + (c + 1)) - left_coordinate_data p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1))) - 0 * 0 ∈
      wronskian_bounds_of_group_data p K n ((c + 1 : ℕ) : ℝ) (b * (n * k + 1)) (rel p K n den num) *
        weight_filtration_1 p _ K 1 ((b * (n * k + 1) : ℕ) : ℝ) := by
    rw [mul_zero, sub_zero]
    exact wronskian_mul_filtration_le _ _ hbc (by exact_mod_cast (le_of_eq (by ring) : b + n * k * b ≤ b * (n * k + 1))) pol_110
  have hW := spec.deg 1 1 _ (R ^ (a + (c + 1))) zero_le_one (fun _ => ⟨zero_le_one, le_rfl⟩) (pow_mem_weight_filtration_4 hR _)
  have gen : ∀ I : Mat_100 fun _ : α ⊕ β => n, finrank_adjoin_le_card_of_galois_labels p 1 I ≤ ((c + 1 : ℕ) : ℝ) - 1 →
      ∃ B ∈ weight_filtration_1 p _ K 1 k', left_coordinate_data p K n (β := β) u₀ ^ a * B ∈ weight_filtration_1 p _ K 1 k' ∧
        sum_coordinate_data p K n (β := β) den ^ E * (D p K I (T (P ^ (a + (c + 1)))) - left_coordinate_data p K n (β := β) u₀ ^ a * B) ∈
          associated_submodule_2 p K n k' (rel p K n den num) * weight_filtration_1 p _ K 1 k' := by
    intro I hI
    have hIc : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ (c : ℝ) := by push_cast at hI; linarith
    have h_lt_645 : finrank_adjoin_le_card_of_galois_labels p 1 I < ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hC := h_arg_1775 growth_duality_hypotheses_of_size_bounds p K n α β den num k (n * (b - (c + 1))) c (b * (n * k + 1)) _ 0 0 I hn hden hnum
      (zero_mem _) h_le_1422 hIc
    have hC' := (mul_le_mul' (sup_le (show Submodule.span K _ ≤ associated_submodule_2 p K n (b * (n * k + 1)) (rel p K n den num) by
      rw [Submodule.span_le]
      rintro x ⟨I', -, rfl⟩
      rw [map_zero]
      exact zero_mem _) le_rfl) le_rfl) hC
    obtain ⟨-, h_loc_12207⟩ := (growth_duality_hypotheses_of_size_bounds p K n).2.2.1 (MvPolynomial.X (Sum.inl u₀) : MvPolynomial (α ⊕ β) (WittVector p K)) 1
      (c + 1) (T (R ^ (a + (c + 1)))) I hn (totalDegree_X _).le h_lt_645
    have h3 := h_loc_12207 a _ hW
    rw [hg] at h3
    obtain ⟨B, hB, h_loc_24475⟩ := Submodule.mem_span_singleton_mul.1 h3
    have h_le_3745 : (a + (c + 1)) * k + 1 * ((n * k + k + 1) * (c + 1)) + 1 * (c + 1) ≤ k' := by omega
    refine ⟨B, mem_weight_filtration_of_le_4 hB (by exact_mod_cast h_le_3745), mem_weight_filtration_of_le_4 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hU a) hB) ?_, ?_⟩
    · have h4 : a * 1 + ((a + (c + 1)) * k + 1 * ((n * k + k + 1) * (c + 1)) + 1 * (c + 1)) ≤ k' := by omega
      exact_mod_cast h4
    have hX : D p K I (T (P ^ (a + (c + 1)))) - left_coordinate_data p K n (β := β) u₀ ^ a * B =
        D p K I (T (P ^ (a + (c + 1)) - left_coordinate_data p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1)))) := by
      rw [h_loc_24475, h_loc_11000, map_sub]
    have hsplit : ∀ Y : AnalyticCoordinateData K n (α ⊕ β), sum_coordinate_data p K n (β := β) den ^ E * Y =
        sum_coordinate_data p K n (β := β) den ^ (n * (b - (c + 1)) * (c + 1)) * Y * sum_coordinate_data p K n (β := β) den ^ (E - e) := by
      intro Y
      rw [he] at h_loc_18205 ⊢
      rw [mul_comm _ (sum_coordinate_data p K n (β := β) den ^ (E - _)), ← mul_assoc, ← pow_add, Nat.sub_add_cancel h_loc_18205]
    rw [hX, hsplit]
    have h5 : (k + 2) * (b * (n * k + 1)) + k * (n * (b - (c + 1))) * (c + 1) + (E - e) * k ≤ k' := by
      rw [add_assoc, pullback_vector_eq]
      exact le_trans (by omega) hk'
    have h_loc_1268 : b * (n * k + 1) ≤ k' :=
      le_trans (Nat.le_mul_of_pos_left (b * (n * k + 1)) (by omega : 0 < k + 2)) (le_trans (by omega) hk')
    refine associated_submodule_mul_filtration_le _ h_loc_1268 ?_ (mul_mem_weight_filtration_product_1 hC' (pow_mem_weight_filtration_4 h_exists_127 _))
    exact_mod_cast h5
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    exact gen I hI
  | zero =>
    refine ⟨0, zero_mem _, by rw [mul_zero]; exact zero_mem _, ?_⟩
    rw [mul_zero, sub_zero, mul_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    obtain ⟨B₁, hB₁, hU₁, h₁⟩ := hx
    obtain ⟨B₂, hB₂, hU₂, h₂⟩ := hy
    refine ⟨B₁ + B₂, add_mem hB₁ hB₂, by rw [mul_add]; exact add_mem hU₁ hU₂, ?_⟩
    have e' : sum_coordinate_data p K n (β := β) den ^ E * (x + y - left_coordinate_data p K n (β := β) u₀ ^ a * (B₁ + B₂)) =
        sum_coordinate_data p K n (β := β) den ^ E * (x - left_coordinate_data p K n (β := β) u₀ ^ a * B₁) +
          sum_coordinate_data p K n (β := β) den ^ E * (y - left_coordinate_data p K n (β := β) u₀ ^ a * B₂) := by ring
    rw [e']
    exact add_mem h₁ h₂
  | smul r x _ hx =>
    obtain ⟨B, hB, hU', h⟩ := hx
    refine ⟨r • B, Submodule.smul_mem _ r hB, by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hU', ?_⟩
    rw [mul_smul_comm, ← smul_sub, mul_smul_comm]
    exact Submodule.smul_mem _ r h

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
