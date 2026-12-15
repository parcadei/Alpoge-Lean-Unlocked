module
public import P.IndependentTriple_M16869

@[expose] public section

noncomputable section
namespace w_arith.V.is_adapted_family
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition

namespace ArithmeticPolynomials_4
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem mem_binary_padic_weight_filtration_of_le {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : AnalyticCoordinateData K n ι} (h : A ∈ weight_filtration_1 p _ K ω x) (hxy : x ≤ y) :
    A ∈ weight_filtration_1 p _ K ω y := mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans hxy

theorem fin_prod_mem_weight_filtration_mul {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → AnalyticCoordinateData K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ weight_filtration_1 p _ K ω (d i)) : ∏ i ∈ s, A i ∈ weight_filtration_1 p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_weight_filtration_add_2 (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem fin_prod_mem_weight_filtration {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → AnalyticCoordinateData K n ι)
    (h : ∀ j, A j ∈ weight_filtration_1 p _ K ω γ) : ∏ j, A j ∈ weight_filtration_1 p _ K ω (a * γ) := by
  have := fin_prod_mem_weight_filtration_mul Finset.univ A (fun _ => γ) fun j _ => h j
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

theorem mul_mem_mul_weight_filtration {ι : Type} {M : Submodule K (AnalyticCoordinateData K n ι)} {c c' : ℝ} {x y : AnalyticCoordinateData K n ι}
    (hx : x ∈ M * weight_filtration_1 p _ K 1 c) (hy : y ∈ weight_filtration_1 p _ K 1 c') : x * y ∈ M * weight_filtration_1 p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (mul_mem_weight_filtration_add_2 hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz

theorem filtration_product_le {ι κ : Type} (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k) (hc : c ≤ c') :
    associated_submodule_2 p K n b r * weight_filtration_1 p _ K 1 c ≤ associated_submodule_2 p K n k r * weight_filtration_1 p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => mem_binary_padic_weight_filtration_of_le h (by exact_mod_cast hb)))
    fun _ h => mem_binary_padic_weight_filtration_of_le h hc

def exists_torsion_scalar_translate {ι : Type} (l : ι) (j : ℕ) (h : j < n) : RelationTerm fun _ : ι => n := ⟨(l, j), h⟩

def integral_model_variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : AnalyticCoordinateData K n ι :=
  (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

def witt_component_hom_1 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem witt_component_eq_coeff_pow {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    witt_component_hom_1 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

theorem generator_mem_weight_filtration_2 {ι : Type} (hn : 0 < n) (l : ι) : integral_model_variable p K n l ∈ weight_filtration_1 p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0 = (X (exists_torsion_scalar_translate l 0 hn) : AnalyticCoordinateData K n ι) := dif_pos hn
  rw [integral_model_variable, hu, X_pow_eq_monomial]
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [exists_monic_division_degree_bound, exists_torsion_scalar_translate, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
theorem universal_coeff_inl_1 {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((exists_universal_support_polynomial p (fun _ : α => n) K a).coeff j) =
      (exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (exists_universal_support_polynomial p (fun _ : α => n) K a).coeff j = X (exists_torsion_scalar_translate a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (exists_universal_support_polynomial p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]

theorem flag_relation_of_common_factor {α β : Type} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {a : ℕ} (P R : Fin a → AnalyticCoordinateData K n (α ⊕ β)) (g : AnalyticCoordinateData K n (α ⊕ β))
    (h : ∀ j, flag_vanishing_condition p K n den num (P j - g * R j)) :
    flag_vanishing_condition p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    have := h j S x h0 hrel
    rwa [map_sub, map_mul, sub_eq_zero] at this
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj, Finset.prod_mul_distrib, Fin.prod_const,
    sub_self]

theorem flag_vanishing_difference_pow {α β : Type} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {Y Z : AnalyticCoordinateData K n (α ⊕ β)} (a : ℕ) (h : flag_vanishing_condition p K n den num (Y - Z)) :
    flag_vanishing_condition p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem left_coordinate_apply {α β : Type} (u : α) :
    left_coordinate_data p K n (β := β) u = pull p K n Sum.inl (integral_model_variable p K n u) := by
  rw [integral_model_variable, map_pow, universal_coeff_inl_1]
  rfl

theorem sum_coordinate_data_of_denominator {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    sum_coordinate_data p K n (β := β) den =
      pull p K n Sum.inl ((witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1)) := by
  rw [map_pow, sum_coordinate_data]
  congr 1
  have is_unit_of_matrix_base_change : (WittVector.map (pull p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : α => n) K)) = witt_vector_mv_polynomial_eval p K fun a => exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [witt_vector_mv_polynomial_eval, comp_eval₂Hom, witt_vector_mv_polynomial_eval]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff]
      exact universal_coeff_inl_1 a j
  rw [← is_unit_of_matrix_base_change, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem sum_coordinate_of_degree_le {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)} {N : ℕ}
    (hden : den.totalDegree ≤ N) : sum_coordinate_data p K n (β := β) den ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 N := by
  have key : sum_coordinate_data p K n (β := β) den =
      ((witt_component_hom_1 p n (AnalyticCoordinateData K n (α ⊕ β))).comp (witt_vector_mv_polynomial_eval p K fun a => exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, witt_vector_mv_polynomial_eval, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((witt_component_hom_1 p n (AnalyticCoordinateData K n (α ⊕ β))).comp (WittVector.map (algebraMap K (AnalyticCoordinateData K n (α ⊕ β))))) (den.coeff m) =
      algebraMap K (AnalyticCoordinateData K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, witt_component_eq_coeff_pow, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_binary_padic_weight_filtration_of_le (fin_prod_mem_weight_filtration_mul _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => pow_mem_weight_filtration_4 (generator_mem_weight_filtration_2 (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end ArithmeticPolynomials_4

open ArithmeticPolynomials_4 in
theorem arithmetic_polynomial_condition_45 : arithmetic_polynomial_of_growth_duality := by
  intro growth_duality_hypotheses_of_size_bounds n N hn
  refine ⟨(n * N + N + 1) * 1, fun k κ a => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = a * (N + κ + 2 * k + 1) + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  refine ⟨n * (b - 1) + n + a, b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1, ?_⟩
  intro p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum h_loc_16210 hτ extended_function_family
  classical
  obtain ⟨m, P, R, A, h, hPR, log_height_linear_family, hhom, hY⟩ := extended_function_family
  obtain ⟨h_arg_253, -, -, h_loc_8750, -⟩ := growth_duality_hypotheses_of_size_bounds p K n
  obtain ⟨T, h_arg_6821, pol_110, h_loc_24393, h_arg_1323⟩ := h_arg_253 α β den num N 1 hn one_pos hden hnum h_loc_16210
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := sum_coordinate_data p K n (β := β) den with h_arg_1973
  set H : AnalyticCoordinateData K n (α ⊕ β) := disjoint_average_norm_dist_bounds p _ K (rename (fun s => Sum.inl (e s)) h) with h_arg_11003
  set filtration_height_data : AnalyticCoordinateData K n (α ⊕ β) := left_coordinate_data p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have bounded_field_representation_one : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 N := sum_coordinate_of_degree_le hn hden
  have hH : H ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := homogeneous_transform_mem (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn) (hhom.rename_isHomogeneous
      (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact mem_iff_support_weight_le.2 fun c hc => le_of_eq (mem_weighted_polynomial_subspace_iff.1 h1 c hc)
  have h_mem_234 : filtration_height_data ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 1 := generator_mem_weight_filtration_2 hn (Sum.inl u : α ⊕ β)
  have h_loc_21427 : ∀ x : AnalyticCoordinateData K n α, x ∈ weight_filtration_1 p _ K 1 (a * k) →
      pull p K n Sum.inl x ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (h_loc_8750 Sum.inl Sum.inl_injective).1 1 _ x hx
  have h_mem_1604 : ∀ x : AnalyticCoordinateData K n (α ⊕ β), x ∈ weight_filtration_1 p _ K 1 (a * k) → T x ∈ weight_filtration_1 p _ K 1 k' := fun x hx =>
    mem_binary_padic_weight_filtration_of_le (h_loc_24393 1 1 _ x zero_le_one bounded_field_representation_one hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (AnalyticCoordinateData K n (α ⊕ β)) := Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have h_le_1422 : ∀ c : ℕ, wronskian_bounds_of_group_data p K n ((1 : ℕ) : ℝ) c (rel p K n den num) = associated_submodule_2 p K n c (rel p K n den num) :=
    fun c => by simp only [wronskian_bounds_of_group_data, associated_submodule_2, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, log_height_linear_family, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h_mem_1604 _ (fin_prod_mem_weight_filtration _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h_loc_24393 τ t₀ _ _ ht₀ hτ (fin_prod_mem_weight_filtration _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - filtration_height_data ^ a * B) ∈
          associated_submodule_2 p K n k' (rel p K n den num) * weight_filtration_1 p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), h_mem_1604 _ (fin_prod_mem_weight_filtration _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have h_mem_816 := flag_relation_of_common_factor (den := den) (num := num) (fun j => P (f j)) (fun j => R (f j)) filtration_height_data
        fun j => (hPR (f j)).2.2.2.2
      have exists_weighted_homogeneous_monic_relation : ∏ j, P (f j) - filtration_height_data ^ a * ∏ j, R (f j) ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (mem_binary_padic_weight_filtration_of_le (fin_prod_mem_weight_filtration _ fun j => (hPR (f j)).2.1) ?_)
          (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_mem_234 a) (fin_prod_mem_weight_filtration _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := h_arg_1323 b _ hb1 exists_weighted_homogeneous_monic_relation h_mem_816
      rw [h_le_1422] at hT
      have h_mem_380 : T (∏ j, P (f j) - filtration_height_data ^ a * ∏ j, R (f j)) = T (∏ j, P (f j)) - filtration_height_data ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, left_coordinate_apply, ← map_pow, h_arg_6821]
      rw [h_mem_380] at hT
      have hmul := mul_mem_mul_weight_filtration hT (pow_mem_weight_filtration_4 hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - filtration_height_data ^ a * T (∏ j, R (f j))) * D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - filtration_height_data ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine filtration_product_le _ (by rw [hk']; omega) ?_ hmul
      have h1 : b + n * N * b + (a + n) * N ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact gen f
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨B₁, hB₁, h₁⟩ := hx
      obtain ⟨B₂, hB₂, h₂⟩ := hy
      refine ⟨B₁ + B₂, add_mem hB₁ hB₂, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (x + y - filtration_height_data ^ a * (B₁ + B₂)) =
          D ^ (n * (b - 1) + n + a) * (x - filtration_height_data ^ a * B₁) + D ^ (n * (b - 1) + n + a) * (y - filtration_height_data ^ a * B₂) := by ring
      rw [e]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (c • x - filtration_height_data ^ a * (c • B)) =
          c • (D ^ (n * (b - 1) + n + a) * (x - filtration_height_data ^ a * B)) := by
        simp only [Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.smul_mem _ c h₁
  · set Y : AnalyticCoordinateData K n (α ⊕ β) := ∑ i, pull p K n Sum.inl (A i) * P i with h_loc_21456
    have h_loc_20638 : Y ^ a = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [h_loc_21456, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => pull p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have h_mem_816 : flag_vanishing_condition p K n den num ((D * H) ^ a - Y ^ a) := flag_vanishing_difference_pow a hY
    have h_le_4947 : Y ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => mul_mem_weight_filtration_add_2 ((h_loc_8750 Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have exists_weighted_homogeneous_monic_relation : (D * H) ^ a - Y ^ a ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (mem_binary_padic_weight_filtration_of_le (pow_mem_weight_filtration_4 (mul_mem_weight_filtration_add_2 hD hH) a) ?_) (mem_binary_padic_weight_filtration_of_le (pow_mem_weight_filtration_4 h_le_4947 a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := h_arg_1323 b _ hb1 exists_weighted_homogeneous_monic_relation h_mem_816
    rw [h_le_1422] at hT
    have h_loc_20087 : (D * H) ^ a = pull p K n Sum.inl
        (((witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * disjoint_average_norm_dist_bounds p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (h_loc_8750 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename, ← sum_coordinate_data_of_denominator]
      rfl
    have h_loc_21371 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), h_loc_20087, h_arg_6821, pol_110, ← h_loc_20087]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [h_loc_20638, map_sum]
      exact Finset.sum_congr rfl fun f _ => h_arg_6821 _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, h_loc_21371, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) * (pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) =
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        associated_submodule_2 p K n k' (rel p K n den num) * weight_filtration_1 p _ K 1 k' ≤ (𝒳 ⊔ associated_submodule_2 p K n k' (rel p K n den num)) * _) ?_
      refine filtration_product_le _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hD _) (h_loc_21427 _ (fin_prod_mem_weight_filtration _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith

end w_arith.V.is_adapted_family
