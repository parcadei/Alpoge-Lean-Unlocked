import P.WittCoordinateEqFrobeniusPow_M25719
import P.IntegralPolynomialModelProperty_M85731
import P.MemBinaryPadicWeightFiltrationOfLe_M50092

noncomputable section

namespace ExplicitBounds_1.height_bound_with_error.is_adapted_family

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open ExplicitBounds_1.IntegralPolynomialModel (polynomial_coordinate_index vanishes_on_witt_graph torus_approximation_of_linear_maps sum_variable_polynomial left_variable witt_vector_mv_polynomial_eval
    right_witt_coordinate_lift witt_coordinate_submodule)

section Helpers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem mem_binary_padic_weight_filtration_of_le {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : polynomial_coordinate_index K n ι}
    (h : A ∈ weight_filtration_1 p _ K ω x) (hxy : x ≤ y) : A ∈ weight_filtration_1 p _ K ω y :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans hxy

theorem fin_prod_mem_weight_filtration {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → polynomial_coordinate_index K n ι)
    (h : ∀ j, A j ∈ weight_filtration_1 p _ K ω γ) : ∏ j, A j ∈ weight_filtration_1 p _ K ω (a * γ) := by
  simpa using ExplicitBounds_1.PolynomialElimination_2.fin_prod_mem_weight_filtration_mul Finset.univ A (fun _ => γ) fun j _ => h j

theorem mul_mem_mul_weight_filtration {ι : Type} {M : Submodule K (polynomial_coordinate_index K n ι)} {c c' : ℝ}
    {x y : polynomial_coordinate_index K n ι} (hx : x ∈ M * weight_filtration_1 p _ K 1 c) (hy : y ∈ weight_filtration_1 p _ K 1 c') :
    x * y ∈ M * weight_filtration_1 p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd => simpa only [mul_assoc] using Submodule.mul_mem_mul hm (mul_mem_weight_filtration_add_2 hd hy)
  | add x _ z _ hx hz => simpa only [add_mul] using add_mem hx hz

theorem filtration_product_le {ι κ : Type} (r : WittCoordinateLift p κ (polynomial_coordinate_index K n ι)) {b k : ℕ} {c c' : ℝ}
    (hb : b ≤ k) (hc : c ≤ c') :
    w_arith.associated_submodule_2 p K n b r * weight_filtration_1 p _ K 1 c ≤ w_arith.associated_submodule_2 p K n k r * weight_filtration_1 p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h =>
    mem_binary_padic_weight_filtration_of_le h (by exact_mod_cast hb))) fun _ h => mem_binary_padic_weight_filtration_of_le h hc

private def exists_torsion_scalar_translate {ι : Type} (l : ι) (j : ℕ) (h : j < n) : RelationTerm fun _ : ι => n := ⟨(l, j), h⟩

theorem generator_mem_weight_filtration_2 {ι : Type} (hn : 0 < n) (l : ι) :
    integral_model_variable p K n l ∈ weight_filtration_1 p _ K 1 1 := by
  have hu : (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0 = (X (exists_torsion_scalar_translate l 0 hn) : polynomial_coordinate_index K n ι) :=
    dite_eq_left hn
  rw [integral_model_variable, hu, X_pow_eq_monomial]
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [exists_monic_division_degree_bound, exists_torsion_scalar_translate, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
private theorem universal_coeff_inl_1 {α β : Type} (a : α) (j : ℕ) :
    torus_approximation_of_linear_maps p K n (Sum.inl : α → α ⊕ β) ((exists_universal_support_polynomial p (fun _ : α => n) K a).coeff j) =
      (exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (exists_universal_support_polynomial p (fun _ : α => n) K a).coeff j = X (exists_torsion_scalar_translate a j h) := dite_eq_left h
    rw [e, torus_approximation_of_linear_maps, ev, aeval_X]
    rfl
  · have e : (exists_universal_support_polynomial p (fun _ : α => n) K a).coeff j = 0 := dite_eq_right h
    have e' : (exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dite_eq_right h
    rw [e, e', map_zero]

theorem flag_relation_of_common_factor {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {a : ℕ} (P R : Fin a → polynomial_coordinate_index K n (α ⊕ β))
    (g : polynomial_coordinate_index K n (α ⊕ β)) (h : ∀ j, vanishes_on_witt_graph p K n den num (P j - g * R j)) :
    vanishes_on_witt_graph p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    simpa [sub_eq_zero] using h j S x h0 hrel
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj,
    Finset.prod_mul_distrib, Fin.prod_const, sub_self]

theorem flag_vanishing_difference_pow {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {Y Z : polynomial_coordinate_index K n (α ⊕ β)} (a : ℕ)
    (h : vanishes_on_witt_graph p K n den num (Y - Z)) :
    vanishes_on_witt_graph p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem left_coordinate_apply {α β : Type} (u : α) :
    left_variable p K n (β := β) u = torus_approximation_of_linear_maps p K n Sum.inl (integral_model_variable p K n u) := by
  rw [integral_model_variable, map_pow, universal_coeff_inl_1]
  rfl

theorem sum_coordinate_data_of_denominator {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    sum_variable_polynomial p K n (β := β) den =
      torus_approximation_of_linear_maps p K n Sum.inl ((witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : α => n) K) den).coeff 0 ^
        p ^ (n - 1)) := by
  rw [map_pow, sum_variable_polynomial]
  congr 1
  have is_unit_of_matrix_base_change : (WittVector.map (torus_approximation_of_linear_maps p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : α => n) K)) =
        witt_vector_mv_polynomial_eval p K fun a => exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [witt_vector_mv_polynomial_eval, comp_eval₂Hom, witt_vector_mv_polynomial_eval]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      exact WittVector.ext fun j => (WittVector.map_coeff _ _ _).trans (universal_coeff_inl_1 a j)
  rw [← is_unit_of_matrix_base_change, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem sum_coordinate_of_degree_le {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)}
    {N : ℕ} (hden : den.totalDegree ≤ N) :
    sum_variable_polynomial p K n (β := β) den ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 N := by
  have key : sum_variable_polynomial p K n (β := β) den = ((witt_ghost_component p n (polynomial_coordinate_index K n (α ⊕ β))).comp
      (witt_vector_mv_polynomial_eval p K fun a => exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, witt_vector_mv_polynomial_eval, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((witt_ghost_component p n (polynomial_coordinate_index K n (α ⊕ β))).comp
      (WittVector.map (algebraMap K (polynomial_coordinate_index K n (α ⊕ β))))) (den.coeff m) =
        algebraMap K (polynomial_coordinate_index K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, witt_coordinate_eq_frobenius_pow, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_binary_padic_weight_filtration_of_le
    (ExplicitBounds_1.PolynomialElimination_2.fin_prod_mem_weight_filtration_mul _ _ (fun i => (m i : ℝ) * 1)
      fun i _ => pow_mem_weight_filtration_4 (generator_mem_weight_filtration_2 (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end Helpers

theorem witt_polynomial_presentation (n N : ℕ) (hn : 0 < n) : ∃ t : ℕ, ∀ k κ a : ℕ, ∃ E k' : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
      (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
      (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N →
      (∀ l, (num l).totalDegree ≤ N) → sum_variable_polynomial p K n (β := β) den ≠ 0 →
      (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → witt_polynomial_weight_bound p K n den num e u τ γ κ k →
      weighted_witt_fraction_bound p K n den num e u τ (a * γ + t₀ * t) a a κ E k' := by
  refine ⟨(n * N + N + 1) * 1, fun k κ a => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = a * (N + κ + 2 * k + 1) + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  refine ⟨n * (b - 1) + (n + a), b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1, ?_⟩
  intro p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum h_loc_16210 hτ extended_function_family
  classical
  obtain ⟨m, P, R, A, h, hPR, log_height_linear_family, hhom, hY⟩ := extended_function_family
  obtain ⟨h_arg_253, -, -, h_loc_8750, -⟩ := integral_polynomial_model_property p K n
  obtain ⟨T, h_arg_6821, pol_110, h_loc_24393, h_arg_1323⟩ := h_arg_253 α β den num N 1 hn one_pos hden hnum h_loc_16210
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := sum_variable_polynomial p K n (β := β) den
  set H : polynomial_coordinate_index K n (α ⊕ β) := disjoint_average_norm_dist_bounds p _ K (rename (fun s => Sum.inl (e s)) h)
  set filtration_height_data : polynomial_coordinate_index K n (α ⊕ β) := left_variable p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have bounded_field_representation_one : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 :=
    fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 N := sum_coordinate_of_degree_le hn hden
  have hH : H ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := homogeneous_transform_mem (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn)
      (hhom.rename_isHomogeneous (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact mem_iff_support_weight_le.2 fun c hc => le_of_eq (mem_weighted_polynomial_subspace_iff.1 h1 c hc)
  have h_mem_234 : filtration_height_data ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 1 := generator_mem_weight_filtration_2 hn (Sum.inl u : α ⊕ β)
  have positive_matrix_family_data : ∀ (c : ℝ) (x : polynomial_coordinate_index K n α), x ∈ weight_filtration_1 p _ K 1 c →
      torus_approximation_of_linear_maps p K n Sum.inl x ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 c :=
    fun c x hx => (h_loc_8750 Sum.inl Sum.inl_injective).1 1 c x hx
  have h_mem_1604 : ∀ x : polynomial_coordinate_index K n (α ⊕ β), x ∈ weight_filtration_1 p _ K 1 (a * k) → T x ∈ weight_filtration_1 p _ K 1 k' := by
    refine fun x hx => mem_binary_padic_weight_filtration_of_le (h_loc_24393 1 1 _ x zero_le_one bounded_field_representation_one hx) ?_
    have : ((a * k + (n * N + N + 1) * 1 : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : _ ≤ k')
    push_cast at this ⊢
    linarith
  have h_le_1422 : ∀ c : ℕ, witt_coordinate_submodule p K n ((1 : ℕ) : ℝ) c (right_witt_coordinate_lift p K n den num) =
      w_arith.associated_submodule_2 p K n c (right_witt_coordinate_lift p K n den num) :=
    fun c => by simp only [witt_coordinate_submodule, w_arith.associated_submodule_2, Nat.cast_one]
  let 𝒳 : Submodule K (polynomial_coordinate_index K n (α ⊕ β)) :=
    Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  refine ⟨𝒳, ?_, ?_, ?_, h, log_height_linear_family, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h_mem_1604 _ (fin_prod_mem_weight_filtration _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h_loc_24393 τ t₀ _ _ ht₀ hτ (fin_prod_mem_weight_filtration _ fun j => (hPR (f j)).1)
  ·
    have gen : ∀ f : Fin a → Fin m, ∃ B ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + (n + a)) * (T (∏ j, P (f j)) - filtration_height_data ^ a * B) ∈
          w_arith.associated_submodule_2 p K n k' (right_witt_coordinate_lift p K n den num) * weight_filtration_1 p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), h_mem_1604 _ (fin_prod_mem_weight_filtration _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have h_mem_816 := flag_relation_of_common_factor (den := den) (num := num) (fun j => P (f j))
        (fun j => R (f j)) filtration_height_data fun j => (hPR (f j)).2.2.2.2
      have exists_weighted_homogeneous_monic_relation : ∏ j, P (f j) - filtration_height_data ^ a * ∏ j, R (f j) ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (mem_binary_padic_weight_filtration_of_le (fin_prod_mem_weight_filtration _ fun j => (hPR (f j)).2.1) ?_)
          (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_mem_234 a)
            (fin_prod_mem_weight_filtration _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have : ((a * (1 + k) : ℕ) : ℝ) ≤ b := by exact_mod_cast hab (1 + k) (by omega)
          push_cast at this ⊢
          linarith
      have hT := h_arg_1323 b _ hb1 exists_weighted_homogeneous_monic_relation h_mem_816
      have h_mem_380 : T (∏ j, P (f j) - filtration_height_data ^ a * ∏ j, R (f j)) =
          T (∏ j, P (f j)) - filtration_height_data ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, left_coordinate_apply, ← map_pow, h_arg_6821]
      rw [h_le_1422, h_mem_380] at hT
      have hmul := mul_mem_mul_weight_filtration hT (pow_mem_weight_filtration_4 hD (n + a))
      rw [mul_right_comm (D ^ _), ← pow_add] at hmul
      refine filtration_product_le _ (by omega) ?_ hmul
      have : b + n * N * b + (a + n) * N ≤ k' := by omega
      have h2 : ((b + n * N * b + (a + n) * N : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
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
      rw [mul_add, add_sub_add_comm, mul_add]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      rw [mul_smul_comm, ← smul_sub, mul_smul_comm]
      exact Submodule.smul_mem _ c h₁
  ·
    set Y : polynomial_coordinate_index K n (α ⊕ β) := ∑ i, torus_approximation_of_linear_maps p K n Sum.inl (A i) * P i with h_loc_21456
    have h_loc_20638 : Y ^ a =
        ∑ f : Fin a → Fin m, torus_approximation_of_linear_maps p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [h_loc_21456, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => torus_approximation_of_linear_maps p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun f _ => by rw [Finset.prod_mul_distrib, map_prod]
    have h_mem_816 : vanishes_on_witt_graph p K n den num ((D * H) ^ a - Y ^ a) := flag_vanishing_difference_pow a hY
    have h_le_4947 : Y ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => mul_mem_weight_filtration_add_2 (positive_matrix_family_data _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have exists_weighted_homogeneous_monic_relation : (D * H) ^ a - Y ^ a ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (mem_binary_padic_weight_filtration_of_le (pow_mem_weight_filtration_4 (mul_mem_weight_filtration_add_2 hD hH) a) ?_)
        (mem_binary_padic_weight_filtration_of_le (pow_mem_weight_filtration_4 h_le_4947 a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := h_arg_1323 b _ hb1 exists_weighted_homogeneous_monic_relation h_mem_816
    rw [h_le_1422] at hT
    have h_loc_20087 : (D * H) ^ a = torus_approximation_of_linear_maps p K n Sum.inl
        (((witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) *
          disjoint_average_norm_dist_bounds p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (h_loc_8750 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename,
        ← sum_coordinate_data_of_denominator]
      rfl
    have h_loc_21371 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), h_loc_20087, h_arg_6821, pol_110, ← h_loc_20087]
    have hTY : T (Y ^ a) =
        ∑ f : Fin a → Fin m, torus_approximation_of_linear_maps p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [h_loc_20638, map_sum]
      exact Finset.sum_congr rfl fun f _ => h_arg_6821 _ _
    have heq : D ^ (n * (b - 1) + (n + a)) * H ^ a = D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
        ∑ f : Fin a → Fin m,
          D ^ (n * (b - 1)) * (torus_approximation_of_linear_maps p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) := by
      rw [map_sub, h_loc_21371, hTY, mul_sub, Finset.mul_sum]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        w_arith.associated_submodule_2 p K n k' (right_witt_coordinate_lift p K n den num) * weight_filtration_1 p _ K 1 k' ≤ (𝒳 ⊔ _) * _) ?_
      refine filtration_product_le _ (by omega) ?_ hT
      have : b + n * N * b ≤ k' := by omega
      exact_mod_cast this
    · rw [← mul_assoc, mul_comm (D ^ (n * (b - 1)) * _) (T _)]
      refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (Submodule.subset_span ⟨f, rfl⟩)) ?_
      refine mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hD _)
        (positive_matrix_family_data _ _ (fin_prod_mem_weight_filtration _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : ((n * (b - 1) * N + a * k : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : _ ≤ k')
      push_cast at h3 ⊢
      linarith

end ExplicitBounds_1.height_bound_with_error.is_adapted_family
